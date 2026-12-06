// Parallel, checkpointed exhaustive exact-cover search.
// Preserves the exact pruning, branching order, and node count of research/census.cpp.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask board = (Mask(1) << 49) - 1;
constexpr int factors = 12; // 11, and 13 through 24, are internal to table groups.
constexpr int maxgroups = 32;
constexpr int inf = 1000000;

struct Option {
    Mask occupied = 0;
    int loss = 0;
    std::array<int, 7> cells{};
    std::array<int, factors + 1> x{}, y{};
};

struct Group {
    std::vector<int> labels;
    std::vector<Option> options;
};

using Domain = std::vector<int>;
using Domains = std::array<Domain, maxgroups>;
using Moments = std::array<int, factors + 1>;

struct Range {
    int xmin = inf, xmax = -inf, ymin = inf, ymax = -inf;
};
using Ranges = std::array<Range, factors + 1>;

struct Frame {
    Domains next;
    std::array<std::vector<int>, maxgroups> cost;
    std::array<int, maxgroups> minima{};
    std::array<Mask, maxgroups> possible{};
    std::array<Ranges, maxgroups> ranges;
    std::array<std::array<int, factors + 1>, maxgroups> closed{}, open{};
    std::array<int, maxgroups> closed_n{}, open_n{};
};

struct Task {
    Domains domain;
    unsigned active = 0;
    Mask occupied = 0;
    int budget = 0;
    Moments sx{}, sy{};
    std::array<int, maxgroups> chosen{};
    int depth = 0;
};

std::vector<Group> groups;
std::array<int, factors + 1> phi{}, participants{};
int threshold = 0;
std::mutex io_mtx;

inline int dist0(int lo, int hi) { return std::max({lo, 0, -hi}); }

struct WorkerState {
    std::array<Frame, maxgroups + 2> frames;
    std::array<int, maxgroups> chosen{};
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;

    void validate_and_emit() {
        std::array<int, 49> b{};
        for (int g = 0; g < int(groups.size()); ++g) {
            const auto &group = groups[g];
            const auto &op = group.options.at(chosen[g]);
            for (int j = 0; j < int(group.labels.size()); ++j)
                b.at(op.cells[j]) = group.labels[j];
        }
        int score = 0;
        for (int i = 0; i < 49; ++i)
            for (int j = 0; j < i; ++j) {
                int x = i / 7 - j / 7, y = i % 7 - j % 7;
                score += std::gcd(b[i], b[j]) * (x * x + y * y);
            }
        if (score < threshold)
            throw std::runtime_error("score mismatch");
        {
            std::lock_guard<std::mutex> lock(io_mtx);
            std::cout << score;
            for (int n : b)
                std::cout << " " << n;
            std::cout << std::endl;
        }
        ++leaves;
    }

    // Returns pick group index, or -1 if pruned / leaf handled.
    int propagate(const Domains &domain, unsigned active, Mask occupied, int budget,
                  const Moments &sx, const Moments &sy, int depth) {
        ++nodes;
        if (!active) {
            if (occupied != board)
                throw std::runtime_error("incomplete board");
            validate_and_emit();
            return -1;
        }
        std::array<int, maxgroups> ids{};
        int count = 0;
        for (unsigned a = active; a; a &= a - 1)
            ids[count++] = __builtin_ctz(a);

        Frame &f = frames[depth];
        Moments xmin = sx, xmax = sx, ymin = sy, ymax = sy;

        for (int k = 0; k < count; ++k) {
            int g = ids[k];
            f.closed_n[g] = 0;
            f.open_n[g] = 0;
            f.next[g].clear();
            f.cost[g].clear();
            f.possible[g] = 0;
        }

        for (int d = 2; d <= factors; ++d) {
            unsigned rem = participants[d] & active;
            if (!rem)
                continue;
            if (!(rem & (rem - 1))) {
                int g = __builtin_ctz(rem);
                f.closed[g][f.closed_n[g]++] = d;
            } else {
                for (; rem; rem &= rem - 1) {
                    int g = __builtin_ctz(rem);
                    f.open[g][f.open_n[g]++] = d;
                    f.ranges[g][d] = Range{};
                }
            }
        }

        int minsum = 0;
        Mask any = occupied, multi = 0;
        for (int k = 0; k < count; ++k) {
            int g = ids[k], best = inf;
            const auto &opts = groups[g].options;
            const int cn = f.closed_n[g];
            const int on = f.open_n[g];
            for (int i : domain[g]) {
                const auto &op = opts[i];
                if (op.occupied & occupied)
                    continue;
                int v = op.loss;
                for (int ci = 0; ci < cn; ++ci) {
                    int d = f.closed[g][ci];
                    int x = sx[d] + op.x[d], y = sy[d] + op.y[d];
                    v += phi[d] * (x * x + y * y);
                }
                if (v > budget)
                    continue;
                best = std::min(best, v);
                f.next[g].push_back(i);
                f.cost[g].push_back(v);
                f.possible[g] |= op.occupied;
                for (int oi = 0; oi < on; ++oi) {
                    int d = f.open[g][oi];
                    auto &r = f.ranges[g][d];
                    r.xmin = std::min(r.xmin, op.x[d]);
                    r.xmax = std::max(r.xmax, op.x[d]);
                    r.ymin = std::min(r.ymin, op.y[d]);
                    r.ymax = std::max(r.ymax, op.y[d]);
                }
            }
            f.minima[g] = best;
            minsum += best;
            if (minsum > budget)
                return -1;
            multi |= any & f.possible[g];
            any |= f.possible[g];
            for (int oi = 0; oi < on; ++oi) {
                int d = f.open[g][oi];
                const auto &r = f.ranges[g][d];
                xmin[d] += r.xmin;
                xmax[d] += r.xmax;
                ymin[d] += r.ymin;
                ymax[d] += r.ymax;
            }
        }
        if (any != board)
            return -1;

        Moments base{};
        for (int d = 2; d <= factors; ++d) {
            unsigned rem = participants[d] & active;
            if (rem & (rem - 1)) {
                int x = dist0(xmin[d], xmax[d]), y = dist0(ymin[d], ymax[d]);
                base[d] = phi[d] * (x * x + y * y);
                minsum += base[d];
            }
        }
        if (minsum > budget)
            return -1;

        int pick = -1;
        for (int k = 0; k < count; ++k) {
            int g = ids[k];
            Mask must = f.possible[g] & ~multi;
            size_t kept = 0;
            const int on = f.open_n[g];
            const size_t sz = f.next[g].size();
            for (size_t j = 0; j < sz; ++j) {
                int i = f.next[g][j];
                const auto &op = groups[g].options[i];
                if ((op.occupied & must) != must)
                    continue;
                int extra = f.cost[g][j] - f.minima[g];
                for (int oi = 0; oi < on; ++oi) {
                    int d = f.open[g][oi];
                    const auto &r = f.ranges[g][d];
                    int x = dist0(xmin[d] - r.xmin + op.x[d], xmax[d] - r.xmax + op.x[d]);
                    int y = dist0(ymin[d] - r.ymin + op.y[d], ymax[d] - r.ymax + op.y[d]);
                    extra += phi[d] * (x * x + y * y) - base[d];
                }
                if (minsum + extra > budget)
                    continue;
                f.next[g][kept] = i;
                f.cost[g][kept++] = f.cost[g][j];
            }
            f.next[g].resize(kept);
            if (!kept)
                return -1;
            if (pick < 0 || kept < f.next[pick].size())
                pick = g;
        }
        return pick;
    }

    void search(const Domains &domain, unsigned active, Mask occupied, int budget,
                const Moments &sx, const Moments &sy, int depth) {
        int pick = propagate(domain, active, occupied, budget, sx, sy, depth);
        if (pick < 0)
            return;
        Frame &f = frames[depth];
        const size_t sz = f.next[pick].size();
        const int on = f.open_n[pick];
        for (size_t j = 0; j < sz; ++j) {
            int i = f.next[pick][j];
            const auto &op = groups[pick].options[i];
            Moments x = sx, y = sy;
            for (int oi = 0; oi < on; ++oi) {
                int d = f.open[pick][oi];
                x[d] += op.x[d];
                y[d] += op.y[d];
            }
            chosen[pick] = i;
            search(f.next, active ^ (1u << pick), occupied | op.occupied,
                   budget - f.cost[pick][j], x, y, depth + 1);
        }
    }

    void collect_tasks(const Domains &domain, unsigned active, Mask occupied, int budget,
                       const Moments &sx, const Moments &sy, int depth, int split_depth,
                       std::vector<Task> &tasks) {
        int pick = propagate(domain, active, occupied, budget, sx, sy, depth);
        if (pick < 0)
            return;
        Frame &f = frames[depth];
        const size_t sz = f.next[pick].size();
        const int on = f.open_n[pick];
        for (size_t j = 0; j < sz; ++j) {
            int i = f.next[pick][j];
            const auto &op = groups[pick].options[i];
            Moments x = sx, y = sy;
            for (int oi = 0; oi < on; ++oi) {
                int d = f.open[pick][oi];
                x[d] += op.x[d];
                y[d] += op.y[d];
            }
            chosen[pick] = i;
            unsigned next_active = active ^ (1u << pick);
            Mask next_occ = occupied | op.occupied;
            int next_budget = budget - f.cost[pick][j];
            if (depth + 1 >= split_depth) {
                Task t;
                t.domain = f.next;
                t.active = next_active;
                t.occupied = next_occ;
                t.budget = next_budget;
                t.sx = x;
                t.sy = y;
                t.chosen = chosen;
                t.depth = depth + 1;
                tasks.push_back(std::move(t));
            } else {
                collect_tasks(f.next, next_active, next_occ, next_budget, x, y,
                              depth + 1, split_depth, tasks);
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "usage: census_par layouts.txt threshold [--threads N] [--split-depth D] "
                     "[--start-anchor A] [--end-anchor B] [--checkpoint path]\n";
        return 1;
    }
    std::string layouts_path = argv[1];
    threshold = std::stoi(argv[2]);
    int num_threads = 8;
    int split_depth = 3;
    int start_anchor = 1;
    int end_anchor = -1;
    std::string checkpoint_path;

    for (int i = 3; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            num_threads = std::stoi(argv[++i]);
        } else if (arg == "--split-depth" && i + 1 < argc) {
            split_depth = std::stoi(argv[++i]);
        } else if (arg == "--start-anchor" && i + 1 < argc) {
            start_anchor = std::stoi(argv[++i]);
        } else if (arg == "--end-anchor" && i + 1 < argc) {
            end_anchor = std::stoi(argv[++i]);
        } else if (arg == "--checkpoint" && i + 1 < argc) {
            checkpoint_path = argv[++i];
        } else {
            throw std::runtime_error("unknown arg: " + arg);
        }
    }

    std::ifstream in(layouts_path);
    if (!in)
        throw std::runtime_error("cannot open " + layouts_path);
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        std::string field;
        if (!(row >> field))
            continue;
        if (field == "group") {
            groups.emplace_back();
            int label;
            while (row >> label)
                groups.back().labels.push_back(label);
        } else {
            auto &g = groups.back();
            Option op;
            op.loss = std::stoi(field);
            for (size_t j = 0; j < g.labels.size(); ++j) {
                int c;
                if (!(row >> c) || c < 0 || c >= 49)
                    throw std::runtime_error("cell");
                op.cells.at(j) = c;
                op.occupied |= Mask(1) << c;
                for (int d = 2; d <= factors; ++d)
                    if (d != 11 && g.labels[j] % d == 0) {
                        op.x[d] += c / 7 - 3;
                        op.y[d] += c % 7 - 3;
                    }
            }
            g.options.push_back(op);
        }
    }
    if (groups.empty() || groups.size() >= maxgroups)
        throw std::runtime_error("groups");

    Domains base_domains;
    for (int d = 2; d <= factors; ++d) {
        for (int i = 1; i <= d; ++i)
            phi[d] += std::gcd(i, d) == 1;
        if (d == 11)
            continue;
        for (size_t g = 0; g < groups.size(); ++g)
            for (int n : groups[g].labels)
                if (n % d == 0)
                    participants[d] |= 1u << g;
    }
    for (size_t g = 0; g < groups.size(); ++g) {
        base_domains[g].resize(groups[g].options.size());
        std::iota(base_domains[g].begin(), base_domains[g].end(), 0);
    }

    int total_anchors = int(base_domains[0].size());
    if (end_anchor < 0 || end_anchor > total_anchors)
        end_anchor = total_anchors;
    if (start_anchor < 1 || start_anchor > end_anchor)
        throw std::runtime_error("invalid anchor range");

    std::ofstream ckpt;
    if (!checkpoint_path.empty()) {
        ckpt.open(checkpoint_path, std::ios::app);
        if (!ckpt)
            throw std::runtime_error("cannot open checkpoint " + checkpoint_path);
    }

    auto t_start = std::chrono::steady_clock::now();
    std::uint64_t cum_nodes = 0, cum_leaves = 0;
    unsigned all_active = (1u << groups.size()) - 1;
    int init_budget = 57262 - threshold;

    for (int a = start_anchor - 1; a < end_anchor; ++a) {
        auto t_anchor = std::chrono::steady_clock::now();
        Domains dom = base_domains;
        dom[0] = {a};

        WorkerState collector;
        std::vector<Task> tasks;
        if (split_depth <= 0 || num_threads <= 1) {
            collector.search(dom, all_active, 0, init_budget, {}, {}, 0);
        } else {
            collector.collect_tasks(dom, all_active, 0, init_budget, {}, {}, 0, split_depth, tasks);
        }

        std::uint64_t anchor_nodes = collector.nodes;
        std::uint64_t anchor_leaves = collector.leaves;

        if (!tasks.empty()) {
            std::atomic<size_t> next_idx{0};
            int nthreads = std::min(num_threads, int(tasks.size()));
            std::vector<std::thread> pool;
            std::vector<std::uint64_t> w_nodes(nthreads, 0), w_leaves(nthreads, 0);
            pool.reserve(nthreads);
            for (int t = 0; t < nthreads; ++t) {
                pool.emplace_back([&, t]() {
                    WorkerState ws;
                    while (true) {
                        size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                        if (idx >= tasks.size())
                            break;
                        const Task &task = tasks[idx];
                        ws.chosen = task.chosen;
                        ws.search(task.domain, task.active, task.occupied, task.budget,
                                  task.sx, task.sy, task.depth);
                    }
                    w_nodes[t] = ws.nodes;
                    w_leaves[t] = ws.leaves;
                });
            }
            for (auto &th : pool)
                th.join();
            for (int t = 0; t < nthreads; ++t) {
                anchor_nodes += w_nodes[t];
                anchor_leaves += w_leaves[t];
            }
        }

        cum_nodes += anchor_nodes;
        cum_leaves += anchor_leaves;
        auto now = std::chrono::steady_clock::now();
        double dt_anchor = std::chrono::duration<double>(now - t_anchor).count();
        double dt_total = std::chrono::duration<double>(now - t_start).count();

        std::ostringstream msg;
        msg << "anchor " << (a + 1) << "/" << total_anchors
            << " tasks " << tasks.size()
            << " anchor_nodes " << anchor_nodes
            << " nodes " << cum_nodes
            << " anchor_boards " << anchor_leaves
            << " boards " << cum_leaves
            << " anchor_s " << std::fixed << std::setprecision(2) << dt_anchor
            << " total_s " << dt_total;
        std::cerr << msg.str() << std::endl;
        if (ckpt.is_open()) {
            ckpt << msg.str() << std::endl;
            ckpt.flush();
        }
    }
    return 0;
}
