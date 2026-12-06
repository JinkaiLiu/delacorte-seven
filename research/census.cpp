// Exhaustive exact-cover search. Every remaining layout belongs to one label group.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = std::uint64_t;
constexpr Mask board = (Mask(1) << 49) - 1;
constexpr int factors = 12; // 11, and 13 through 24, are internal to table groups.
constexpr int maxgroups = 32;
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
std::vector<Group> groups;
std::array<int, factors + 1> phi{}, participants{};
using Domain = std::vector<int>;
using Domains = std::array<Domain, maxgroups>;
using Moments = std::array<int, factors + 1>;
std::array<int, maxgroups> chosen{};
std::uint64_t nodes = 0, leaves = 0;
int threshold;
constexpr int inf = 1000000;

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
    std::cout << score;
    for (int n : b)
        std::cout << " " << n;
    std::cout << std::endl;
    ++leaves;
}

// Lower bound on a sum of squares when the two coordinates lie in intervals.
int dist0(int lo, int hi) { return std::max({lo, 0, -hi}); }
struct Range {
    int xmin = inf, xmax = -inf, ymin = inf, ymax = -inf;
};
using Ranges = std::array<Range, factors + 1>;

void search(const Domains &domain, unsigned active, Mask occupied, int budget, const Moments &sx,
            const Moments &sy) {
    ++nodes;
    if (!active) {
        if (occupied != board)
            throw std::runtime_error("incomplete board");
        validate_and_emit();
        return;
    }
    std::array<int, maxgroups> ids{};
    int count = 0;
    for (unsigned a = active; a; a &= a - 1)
        ids[count++] = __builtin_ctz(a);
    Domains next;
    std::array<std::vector<int>, maxgroups> cost;
    std::array<int, maxgroups> minima{};
    std::array<Mask, maxgroups> possible{};
    std::array<Ranges, maxgroups> ranges;
    Moments xmin = sx, xmax = sx, ymin = sy, ymax = sy;
    std::array<std::vector<int>, maxgroups> closed, open;
    for (int d = 2; d <= factors; ++d) {
        unsigned rem = participants[d] & active;
        if (!rem)
            continue;
        if (!(rem & (rem - 1)))
            closed[__builtin_ctz(rem)].push_back(d);
        else
            for (; rem; rem &= rem - 1)
                open[__builtin_ctz(rem)].push_back(d);
    }
    int minsum = 0;
    Mask any = occupied, multi = 0;
    for (int k = 0; k < count; ++k) {
        int g = ids[k], best = inf;
        const auto &opts = groups[g].options;
        for (int i : domain[g]) {
            const auto &op = opts[i];
            if (op.occupied & occupied)
                continue;
            int v = op.loss;
            for (int d : closed[g]) {
                int x = sx[d] + op.x[d], y = sy[d] + op.y[d];
                v += phi[d] * (x * x + y * y);
            }
            if (v > budget)
                continue;
            best = std::min(best, v);
            next[g].push_back(i);
            cost[g].push_back(v);
            possible[g] |= op.occupied;
            for (int d : open[g]) {
                auto &r = ranges[g][d];
                r.xmin = std::min(r.xmin, op.x[d]);
                r.xmax = std::max(r.xmax, op.x[d]);
                r.ymin = std::min(r.ymin, op.y[d]);
                r.ymax = std::max(r.ymax, op.y[d]);
            }
        }
        minima[g] = best;
        minsum += best;
        if (minsum > budget)
            return;
        multi |= any & possible[g];
        any |= possible[g];
        for (int d : open[g]) {
            const auto &r = ranges[g][d];
            xmin[d] += r.xmin;
            xmax[d] += r.xmax;
            ymin[d] += r.ymin;
            ymax[d] += r.ymax;
        }
    }
    if (any != board)
        return;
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
        return;
    int pick = -1;
    for (int k = 0; k < count; ++k) {
        int g = ids[k];
        Mask must = possible[g] & ~multi;
        size_t kept = 0;
        for (size_t j = 0; j < next[g].size(); ++j) {
            int i = next[g][j];
            const auto &op = groups[g].options[i];
            if ((op.occupied & must) != must)
                continue;
            int extra = cost[g][j] - minima[g];
            for (int d : open[g]) {
                const auto &r = ranges[g][d];
                int x = dist0(xmin[d] - r.xmin + op.x[d], xmax[d] - r.xmax + op.x[d]);
                int y = dist0(ymin[d] - r.ymin + op.y[d], ymax[d] - r.ymax + op.y[d]);
                extra += phi[d] * (x * x + y * y) - base[d];
            }
            if (minsum + extra > budget)
                continue;
            next[g][kept] = i;
            cost[g][kept++] = cost[g][j];
        }
        next[g].resize(kept);
        if (!kept)
            return;
        if (pick < 0 || kept < next[pick].size())
            pick = g;
    }
    for (size_t j = 0; j < next[pick].size(); ++j) {
        int i = next[pick][j];
        const auto &op = groups[pick].options[i];
        Moments x = sx, y = sy;
        for (int d : open[pick]) {
            x[d] += op.x[d];
            y[d] += op.y[d];
        }
        chosen[pick] = i;
        search(next, active ^ (1u << pick), occupied | op.occupied, budget - cost[pick][j], x, y);
    }
}

int main(int argc, char **argv) {
    if (argc != 3)
        throw std::runtime_error("usage: census layouts.txt threshold");
    threshold = std::stoi(argv[2]);
    std::ifstream in(argv[1]);
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        std::string field;
        row >> field;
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
    Domains domains;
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
        domains[g].resize(groups[g].options.size());
        std::iota(domains[g].begin(), domains[g].end(), 0);
    }
    // Split on the canonical anchor. These disjoint roots cover its whole domain.
    auto anchors = domains[0];
    for (int a : anchors) {
        domains[0] = {a};
        search(domains, (1u << groups.size()) - 1, 0, 57262 - threshold, {}, {});
        std::cerr << "anchor " << a + 1 << "/" << anchors.size() << " nodes " << nodes << " boards "
                  << leaves << std::endl;
    }
}
