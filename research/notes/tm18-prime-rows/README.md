# 18 态哥德巴赫图灵机 · 两条指令的修补限制与 LiftSix

[行为挑战 #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) · [上游研究笔记 #10349](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10349) · [两格排除定理](PatchBook.lean#L196)

**阶段研究，尚未解出 18 态整题。** 这份笔记研究能否把 #10349 处理左数 2 的方法用在另一张表 LiftSix 上。两表各有已证的正面结果，也各有必须改动的路径。下文的排除只涉及明确指定的表和假设，不申请验收或积分。

**English summary.** For the pinned `Restoring.T` of PR #10349, fixing entry 14 and the other 34 commands leaves no valid completion of Y1 and Q0. Lean checks all 5,329 choices without a time bound on the required runs. Separately, LiftSix fails exactly on left input 2 with composite right input at least 6. An encounter criterion for arbitrary deterministic implementations explains why special-casing finitely many left inputs cannot preserve universal descent on all larger rows.

## 为什么要改动更多指令

用 C(p,q) 表示题面指定的完整局面，包括状态、读头以及相对纸带。H(n) 是指定的终止局面。题目允许中途经过其他局面。

[Marscarponetomako 的原表](https://github.com/Marscarponetomako/goldbach-proofs/blob/9ddc78d8aa5c1731544c98ea38adc471d1617391/research/notes/goldbach-tm18/Controllers.lean#L1991-L2010)已处理全部双素和全部左数为 2 的输入。沿该表的空带启动、C(1,2) 到停机及 C(3,7) 到 C(10,2) 三段轨迹逐步记录，分别用时 15、2、369 步。连同最后核对停机在内，这三个有限样例共用到 34 格，留下 **Y 读 1 和 Q 读 0** 两格。

[PortCheck.Keeps](PatchInputs.lean#L27) 精确定义保留的 34 格。[PortCheck.no_completion](PatchBook.lean) 证明入口固定为 14 时，余下两格任填都无法满足成对转移、单位输入和终止规则。证明不需要空带启动假设，允许任意终止状态。这与原作者对部分构造的结论一致。

- 每格有 72 个写位、方向、后继的组合，加上停机共 73 种。
- Y1 有 72 种取值可完全避开对 Q0 的依赖，每种一份反例。余下的 Y1 = `0RY` 时逐一检验 Q0 的 73 种取值。共 145 份证书覆盖 73² 张表。
- [PatchModel](PatchModel.lean) 与 [PatchTests](PatchTests.lean) 证明两栈执行、错误停机、不同终点汇轨及无限漂移的检查规则。[PatchInputs](PatchInputs.lean) 给出 20 个输入的强制终点。[PatchBook](PatchBook.lean) 用 `decide +kernel` 复核覆盖与证书。漂移证书允许未读一侧的任意内容，证明后继可以无限重复。

原表还有一个直观例子。[AfterRestore.collapse](AfterRestore.lean) 证明从 `turnaround p q` 出发，p ≥ 3 时再过 p+8 步，分隔消失，得到仅取决于总和的连续墨段。于是 (3,25) 和 (7,21) 会合。前者必须停于 H(28)，后者会经过 (5,23) 并到达 (28,2)，无法停在 H(28)。

## LiftSix 和一般判据

[LiftSixStandalone](LiftSixStandalone.lean#L677) 提供本组的单表构造，空带从状态 13 启动 15 步，入口 0，单位输入 2 步到终止状态 2。全部双素合并成立。[LiftSixCut.exact_scope](LiftSixCut.lean) 证明在 p,q ≥ 2 上，恰好 p=2 且 q 为至少 6 的合数时到不了目标。这里沿用局部证明的启动编号。

例如 LiftSix 经过 (3,5) → (2,6) → (8,2) 完成合并。合法表上的 (2,6) 必须到 (1,7)，继而停在 H(8)。因此修补 (2,6) 时也要改 (3,5) 的路径。

[PrimeRows.meet_iff](PrimeRows.lean) 给出一般解释。总和同为 n 的两个合法输入，其轨道能在任意两个时刻相遇，当且仅当它们对以下问题的回答相同。

> 在 2 ≤ i ≤ 当前左数的范围内，有没有 i 与 n−i 同为素数？

有则必到 C(n,2)，无则必到 H(n)。证明只用确定性、题设的成对与终止规则及输出的单射性，无需假定哥德巴赫猜想。

[PrimeRowsWheel.periodic_iff](PrimeRowsWheel.lean) 进一步证明，对固定 p ≥ 2，谓词「C(p,q) 是否曾到达 C(p−1,q+1)」关于 q 最终周期当且仅当 p 是合数。若 p 为素数，可在 q ≡ 1 (mod p!) 上排掉所有较小的左素数。由此也排除左数超过某界后一律先减一的所有方案。

## 复核方法

在本仓库 `lean/` 目录、Lean 4.36.0 和已配好的 [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 环境下，用 Python 3.10 或更高版本运行。选下列任意一种方式。

```sh
# 只核本组的四个独立模块，无需下载上游文件
lake env python ../research/notes/tm18-prime-rows/verify.py

# 复核全部十个模块，下载并校验上游固定版
lake env python ../research/notes/tm18-prime-rows/verify.py --fetch

# 也可使用已经下载的同版原件
lake env python ../research/notes/tm18-prime-rows/verify.py --controllers /path/to/Controllers.lean
```

[脚本](verify.py) 在临时目录编译。完整复核使用 [#10349 固定提交 9ddc78d](https://github.com/Marscarponetomako/goldbach-proofs/blob/9ddc78d8aa5c1731544c98ea38adc471d1617391/research/notes/goldbach-tm18/Controllers.lean) 的原件，仅把首行 `import Mathlib` 换成八个较窄的导入，校验变更前后 SHA-256。上游证明及其许可和归属说明保留在原文件中。关键定理在编译时打印公理依赖。

本组 LiftSix 由本地 Erdős 小组的证明及 DualC24、Cub 系列基础引理整理而来。感谢 #10349 作者及其列出的 Goldbach19、Core12 与工作台引理作者。
