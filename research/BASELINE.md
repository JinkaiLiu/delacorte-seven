# 七阶基准复核

巴黎起点 2026-12-06T15:01:40+01:00，截止 2026-12-13T15:01:40+01:00，共 168 小时。已在当前聊天安排一次截止报告，已核对调度器的下一次运行时间，折算巴黎时间正好是上述截止时刻。

## 原题与公开结果

原题把不同格子的无序对各计一次。OEIS 的二分之一修正的是有序双和。竞赛终报的七阶最大样例和 57,192 逐格抄自 2024-02-27 存档。官网终报在本次访问返回 HTTP 500，竞赛定义页可读。[竞赛定义](https://azspcs.com/Contest/DelacorteNumbers) · [终报存档](https://web.archive.org/web/20240227065655/http://azspcs.com/Contest/DelacorteNumbers/FinalReport) · [OEIS](https://oeis.org/A261177)

whitefox 给出按公约数分解的方差恒等式，Pavlovsky 给出 57,400 径向上界并讨论角点和各组惩罚。后者也报告过八阶的穷举。本轮仅研究七阶。[方差公式](https://dxdy.ru/topic88308-75.html#p930921) · [径向界](https://dxdy.ru/topic88308-225.html) · [七阶讨论](https://dxdy.ru/topic88308-300.html) · [八阶讨论](https://dxdy.ru/topic88308-360.html#p1052195)

Magicalliuning 的七阶 Lean 证书固定在 48c927ea3fd8e892259c50677eceac23433c6633。三个 Node.js 脚本检查了组扣分、整数价格和布局，分别给出 57,286、57,262 及末块的最小扣分 10。最终 57,254 依赖 Lean 合并各组的不等式。作者的 verify-order-seven.sh 在临时目录编译原题和六个模块，再检验最终声明的类型与公理。原题文件留有全序列的 sorry，需看最终定理的依赖审计。[固定 Gist](https://gist.github.com/Magicalliuning/9d1c9ce13c91f859c1a8efb8acffc89c/48c927ea3fd8e892259c50677eceac23433c6633)

Abomination81 在 2026-11-30 的 PR 评论中公开七阶精确证书。固定代码和证明提交 a39e509b63bb49eb8c9e097d7f2472ce4d0a0cee。PR 合并的是归约，七阶文件另存于作者仓库。H1 要求所有 3 至 13 阶上界。PR #185392 和 #187543 涉及 Markus Sigg 的二十阶下界。已阅读原题、H1、相关 PR、竞赛及论坛；所查来源中未见对全部七阶最优棋盘的分类。[七阶评论](https://github.com/lefttosolve2/open-math-agents/pull/137944#issuecomment-7269462696) · [证据包](https://github.com/Abomination81/open-math-agents/tree/a39e509b63bb49eb8c9e097d7f2472ce4d0a0cee/evidence/oeis-a261177/side-7) · [H1](https://lefttosolve.com/p/oeis-a261177.R1.H1) · [PR 185392](https://github.com/lefttosolve2/open-math-agents/pull/185392) · [PR 187543](https://github.com/lefttosolve2/open-math-agents/pull/187543)

## 本机复现

在项目根目录执行以下命令。Python 计分器直接验证七行七列和标签排列，再逐对算 gcd 和距离。输入取自 evidence/contest-final.html，已与 Gist 及精确证书的棋盘逐格核对。

```sh
python3 research/score.py evidence/contest-board.txt
for part in Bounds Coupled Twelve; do
    node "sources/seven/DelacorteSeven${part}.verify.ts"
done
export PATH="$PWD/.lean-env/lean-4.33.1-darwin_aarch64/bin:$PATH"
bash sources/seven/verify-order-seven.sh "$PWD/.lean-env/mathlib4"
python3 -B sources/side-7/independent_audit.py
python3 -B sources/side-7/replay.py --veripb "$PWD"/.lean-env/checker/VeriPB-*/target/release/veripb
```

Mathlib 为 0df444a360eaa60ab8c11dca51a86af692955474。Node.js 为 v26.0.0。精确证书用 Python、NumPy、C++17、zstd，以及用 cargo build --locked --release 构建的 VeriPB 3.0.2，源码版本 fec3e4c9f58e551642c2d9fa26ed915837064be7。本机重新生成整数模型与布局表，核对模型和解压后证明的 SHA-256。181 个叶子的 UNSAT 都通过，NumPy 复核 31 组、8,659 个局部布局、39 个主分支及 181 个叶子的覆盖。输出在 evidence/side7-replay.log、side7-audit.log 和 upstream-*.json。由此复核既有的精确值 57,192。外部验证器检查每个布尔模型，棋盘到模型的映射依赖原作者的数学论证和生成器。

## 两种上界的差别

Gist 用欧拉函数展开 gcd 后，将得分写成径向项减去各因数倍数的坐标和平方。它为 14/21、11/22、10/15/20 和 12/18/24 等块计入不可避免的损失。最终仍允许不同局部块在同一个格子上分别达到理想值，也没有对所有小因数的坐标和作联合优化。精确证书用全盘占位约束和其余矩来处理这些自由度。对竞赛棋盘按其 31 组分解，57,262 与棋盘得分的 70 分之差由 34 分的组内损失和 36 分的其余矩损失组成。排除更高分时的预算是 69，研究全部等号情形时必须重建预算为 70 的表。

## 贡献记录

用户选定题目、研究期限、评审标准和公开提交权限，指出本地工具链路径并提供来源线索。项目日志记录此前的 Codex 会话安装了 Lean 和 Mathlib。竞赛棋盘、方差分解、两个公开证书分别归属上述作者；精确证据包注明其 Codex workers 的贡献。当前聊天的 Codex（运行时标识 GPT-6，未核实更细的模型版本）检索、复跑、独立实现计分器，提出等号分类并编写和执行本地验证程序。本轮没有公开提交。

对固定竞赛棋盘按 Gist 的最终分组逐项核算，剩余 62 分中，28 分来自未用的标签借差（6、9、25、35 各贡献 2、6、6、14），28 分来自未计入的小因数矩（2、4、5、6、8、9 各贡献 4、4、4、2、8、6），还有 6 分来自因数 17 的块实际花费 16 而下限为 10。其余八块均达到各自下限。这一分解针对给定棋盘，各项能在别的棋盘之间转移。重放命令为 `python3 research/check_baseline_loss.py`。

截至本轮开工的优先权核查还包括 Jurczyk 与 Eckrot 的混合优化会议摘要、Meyer 关于五阶幻方的论文页面，以及按七阶数值、对称、唯一性和布局个数检索的公开结果。前者讨论优化算法，后者将布局限制为五阶幻方。所查资料中未找到本研究说明所述的七阶全体等号分类；这项结论的优先权仍可接受同行提供更早来源核对。[DPG 会议摘要](https://www.dpg-verhandlungen.de/year/2015/conference/berlin/static/dy.pdf#page=88) · [Meyer 的五阶幻方](https://www.hbmeyer.de/backtrack/mq5/mag5the.htm)

开发轨道排除证书时，两个粗分支的未压缩轨迹合计超过 10 GiB，遂对其增加位置分支。新分支中有九个模型含“空和等于 1”的要求，RoundingSat 初次给出的提示未获 VeriPB 接受。最终生成器先从该等式导出显式矛盾，再交给 VeriPB；失败的轨迹不作证明依据。轻量复核包保留另一条从零枚举的路线。

固定 Gist 的 verify-order-seven.sh 已以退出码 0 完成。最终类型为 `OMA.S_oeis_a261177.a 7 ≤ 57254`，Lean 对 `DelacorteSevenTwelve.upper_seven` 的公理审计只列出 propext、Classical.choice、Quot.sound。最终定理独立于原题文件中全序列的占位声明。原始输出保存在 evidence/upstream-lean.log。
