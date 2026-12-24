# Ring Theory

[进入游戏](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh) · [世界地图](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&map=1) · [高斯整数成环](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-1-2&lang=zh&mode=blocks)

游戏共 46 关。新玩家从 [World 0 · ITP introduction](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-1&lang=zh&mode=blocks) 开始，熟悉 Lean 的玩家可以从地图直接进入 [World 1](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-1-1&lang=zh&mode=blocks)。World 1–5 各有 4 道环论题，共 20 道。可按主题练习，也可以从[逐关复习表](design/ring-reference.md)直接进入任一关。

## World 0 · ITP introduction

用 26 道关于自然数、命题逻辑和递推数列的题目练习 18 种策略，覆盖 World 1 使用的全部 16 种积木，另外保留 `obtain` 和 `induction`。每关最多引入一种新积木，之前出现的积木会留在工具箱里。点「获取提示」先读数学思路，展开「操作指南」再查看要选的字段、操作顺序和预期结果。

| 关卡 | 新策略 | 练习内容 |
|---|---|---|
| 0-1 至 0-2 | `rfl` | 比较相同的式子，核对 2 + 2 = 4 |
| 0-3 至 0-4 | `rw` | 按等式正向和反向替换 |
| 0-5 至 0-6 | `simp` | 分别化简目标和假设 |
| [0-7](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-7&lang=zh&mode=blocks) | `intro` | 先任取 b，再假设 n + a = n + b，证明加法左消去律 |
| [0-8](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-8&lang=zh&mode=blocks) | `exact` | 给定 h1 : Q 和 h2 : P，选出 P 的证明 |
| 0-9 | `assumption` | 从多个条件中自动匹配已有的证明 |
| [0-10](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-10&lang=zh&mode=blocks) | `apply` | 已知 P、P → Q 和 Q → R，从目标 R 倒推 |
| 0-11 | `apply … at` | 把两条规则用在条件上，向前推理 |
| 0-12 至 0-13 | `use` | 求方程的自然数解，再解含参数的方程 |
| 0-14 至 0-15 | `obtain` | 证明有前驱的自然数非零，再证明自然数序关系的传递性 |
| 0-16 至 0-17 | `induction` | 证明递推数列的通项公式，再证明两个数列逐项相等 |
| 0-18 | `symm` | 交换等号两边，再引用条件 |
| 0-19 | `intros` | 由 a = b 和 b < c 证明 a < c |
| 0-20 | `have` | 把具体的数代入全称条件，给等式取名 |
| 0-21 | `constructor` | 由 P 和 P → Q 证明 P ∧ Q |
| 0-22 | `contradiction` | 证明 0 < n 和 n = 0 不能同时成立 |
| 0-23 | `decide` | 用余数判断整除 |
| 0-24 | `interval_cases` | 枚举严格上下界之间的自然数，核对平方的余数 |
| 0-25 | `unfold` | 展开偶数的定义，给出见证 |
| 0-26 | `simp` 局部化简 | 由 0 + n = 0 + m 证明 n = 0 + m |

[0-5 自动化简](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-5&lang=zh&mode=blocks) 对照手动改写，逐项说明 `Nat.add_zero`、`Nat.zero_add` 和 `eq_self`。标有 `@[simp]` 的定理会加入默认化简规则集。详见 [Lean 的化简器说明](https://lean-lang.org/doc/reference/latest/The-Simplifier/)。

## World 2–5 考前练习

每关先给出基本定义和记号，再说明要证明或计算的内容。下表的块数按一条从空白工作区验证过的路线统计。学生也可以选择其他证明。

| 世界 | 四关依次练习的内容 | 积木数 |
|---|---|---|
| [2 · 理想与商环](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-2-1&lang=zh&mode=blocks) | 整数环的理想、商域判据、求值同态、互素理想 | 21、25、20、25 |
| [3 · 同态与模](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-3-1&lang=zh&mode=blocks) | 整系数多项式的求值、模 8 的子模、正则模、Schur 引理 | 16、22、25、24 |
| [4 · 多项式与有限域](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-4-1&lang=zh&mode=blocks) | 二元域上的三次式、四元域、Eisenstein 判别法、有限域上的根分解 | 25、23、25、19 |
| [5 · 域扩张与自同构](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-5-1&lang=zh&mode=blocks) | 极小多项式、素数次扩张、实立方根、整系数多项式环的自同构 | 17、12、25、49 |

在「目标」中可以预览其他小问。完成排在前面的目标后，后续证明可以引用它的结论。给出生成元、余式系数和逆元时，输入框留给学生填写。需要确定个数或扩张次数时，请直接输入算出的自然数。

World 2–5 的部分条件和写法已有调整。首次打开新版时，会保留既有通关标记，另开空白证明区。若这台设备上保存了旧作，可在相应关卡的「改版前的证明记录」里只读查看。记录只存放在本机。

## 本地运行

使用 Node.js 24 或更新版本，在仓库根目录执行 `npm start`。首次运行会下载并校验 Lean Wasm 和基础库。后续运行复用本地缓存。课程和判题在本地运行，无需 Mathlib。可以用环境变量 `PORT` 指定端口。

[第一关](http://127.0.0.1:4185/?lang=zh) · [世界地图](http://127.0.0.1:4185/?map=1&lang=zh) · [直积环中的加法周期](http://127.0.0.1:4185/?level=ring-1-1&lang=zh&mode=blocks)

可以用积木、逐行代码或整块代码证明。需要帮助时点击「获取提示」。浏览器使用这款游戏专用的存档，保存所在关卡、草稿和通关记录。

## 用 `use` 给出见证

要证 `∃ x, P x`，在「给出」积木中填入你选择的对象 `w`，生成 `use w`。接下来仍要证明 `P w`。遇到 `∃ x y`，可以依次填两块。在 1-2 和 5-4 中，也可以把所需的两个整数放在同一块，用逗号分开。每个输入框都从空白开始。也可以在组合模式中用已有的函数和参数构造对象。游戏使用 Lean 核心库实现 `use`，保留最后的等式让学生验证。

## 选择定理或依据

在 `apply`、`exact`、`rw` 和 `have` 的选择器里，可以搜索中文名称、公式或 Lean 名。鼠标悬停或用上下键预览，点击条目或按回车选用，Esc 取消。触屏点选条目后按「选用」。定理说明列出使用条件、结论、理由和 Lean 写法。预览时不会改变已选定的条目。

## World 1 的引入方式

用「全部引入」执行一次 `intros`，可以引入当前目标开头的变量和前提。证明状态显示随后能直接引用的名字。只想引入一个，或者想自己指定名字时用 `intro`。对于 `z ≠ 0` 和 `¬ unit z`，用 `intro h` 引入反设。

[1-2 高斯整数成环](http://127.0.0.1:4185/?level=ring-1-2&lang=zh&mode=blocks) · [1-3 从素数范数到不可约元](http://127.0.0.1:4185/?level=ring-1-3&lang=zh&mode=blocks) · [1-4 分母为二的幂](http://127.0.0.1:4185/?level=ring-1-4&lang=zh&mode=blocks)

## 提示与操作指南

积木模式下，第一次点「获取提示」只显示当前目标的数学思路。展开卡片里的「操作指南」，会高亮对应的积木。点「定位」可以跳到该控件。展开和定位都不会添加积木。做完一步后，两层提示都会收起。

1-2 的指南会区分展开定义和填写坐标。1-3 会指出要改写哪条条件、选择哪个方向，或者只化简选中的范数。1-4 会标明当前填写哪个分数的分子或指数。你自己命名的条件可以直接在后面的指南里找到。

「引入」对应 `intro`。看到 ∀ 时，引入一个任意的变量。看到 → 时，可以给箭头左边的条件取名并把它加入假设。两种情况下都先选名字，再点积木。证明状态会显示新变量的类型或新假设的内容。

## 1-1 的区间枚举

选好周期后，说明为什么更小的正整数步数都不行。用一块 `intros` 引入步数及其上下界，也可以用三块 `intro` 逐个命名。「区间枚举」始终在工具箱中。没有可用变量时会显示所缺的条件。上下界齐全后，可以选择相应的自然数变量。选定一个变量，Lean 为每种可能的取值分别生成目标。逐个算出结果，再用 `decide` 核对。也可通过整除和不等式证明最小性。

## 简单和困难模式

两种难度都能打开定理浮窗，自选假设、定理和改写方向，也能独立选择「作用于」的位置。切换难度保留已放下的积木。难度和「组合积木」开关可以分别调整。

- [简单模式](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-8&lang=zh&mode=blocks&difficulty=easy) 在「恰好是」「应用定理」「改写」浮窗中提供「查看匹配」。点击后，Lean 会标记当前可用项，同时保留其他选择。「化简」有多个位置时，可以在积木下方检查哪些位置能化简。查看匹配不会提交证明。
- [困难模式](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-0-8&lang=zh&mode=blocks&difficulty=hard) 保留同样的选择框和定理说明，由你自己判断用哪条规则。匹配标记和「只显示适用规则」在这个模式下停用。

## 积木名称和作用位置

内置策略的积木名称来自 Lean4Bricks 的 `ui/tactic-labels.js`。各关的操作指南引用同一份名称表。比如 `simp` 始终叫「化简」，`decide` 叫「核对计算」，`use` 叫「给出」。每关仍可设置不同的输入栏、可用定理和局部化简范围。

「恰好是」对应 `exact`。例如，目标是 P，已有 h2 : P，就在浮窗里选择 h2。选好后积木显示「恰好是 h2」，下方的 Lean 代码是 `exact h2`。要自行写出列表以外的证明时，才用「输入 Lean 表达式…」。

「给出」旁显示要填的数学类型和变量名。例如「自然数 k」只说明类型，k 是否为正要另行证明。一个「数对 x」是一个环元素，按 `(a,b)` 输入。「两个整数」是先后两个整数，可以用逗号一起填写，也可以分两步填写。框架通过 `ui/witness-types.js` 生成类型栏，分子、指数等用途在题目和操作指南里说明。

「化简」的「作用于」可以选目标，也可以选当前分支里的假设，例如选 h1 就是 `simp at h1`。只想化简一部分时，在证明状态中点带下划线的式子，再点「化简」。可选子式由各关指定。

## 高斯整数、子环和局部化简

- `a + b ⅈ` 表示整数数对 `(a,b)` 对应的复数。两个代码编辑器都支持输入 `\ii` 后按 Tab 得到 `ⅈ`。
- 1-2 和 1-4 都可在「应用定理」里选择四种子环判据。本课要求子环含原环的 1。选定后逐项证明相应条件。
- 1-3 中，点选证明状态里带下划线的范数，再点「化简」，可以只计算那一处。再点一次已选位置可取消选择，或在「作用于」中切换到整个目标或一条假设。
- 「建立中间结论」允许给定理取一个本地名字。用 `assumption` 自动寻找匹配的局部假设，用 `exact` 自己选择要引用的证明。点击「获取提示」可以逐层查看思路、操作和替代路线。

## 把定理应用到假设

「应用定理」积木可以分别选择定理和作用位置。选目标时从结论倒推前提。选局部假设时，用定理作用于假设，将得到的结论保留在同一个名字下。

在 1-2 中，ℤ[ⅈ] 是实部和虚部都是整数的复数构成的集合。用「展开定义」把 z ∈ ℤ[ⅈ] 写成「存在整数 r、s，使 z = r + sⅈ」。这时 `use` 表示给出满足等式的两个整数。若两边都已写成坐标，游戏会显示要核对的数对。常数的坐标用 `decide` 计算，含有任意整数的差和积可以用 `simp` 按复数运算公式化简。

验证运算封闭时，也可以从坐标公式正向推理。例如用 `have hd := coordSub a b c d` 得到差的坐标等式，接着用 `apply mem_of_coords at hd` 把它转为差属于 ℤ[ⅈ] 的证明，最后用 `assumption`。同一份证明可以混用两种方法。

在 1-3 中，若 `hp : prime (N a * N b)`，选择「素数的乘积分解」，把「作用于」设为 `hp`。执行 `apply primeFactors at hp` 后，目标仍然是 `unit a ∨ unit b`，而 `hp` 变成 `N a = 1 ∨ N b = 1`。若仍需要原条件，可以使用 `have h := primeFactors hp`。

游戏支持 [Mathlib.Tactic.ApplyAt](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/ApplyAt.html) 的常用单前提写法。游戏直接用 Lean 核心的 `replace hp := primeFactors hp` 实现这一步。这里 `primeFactors` 是本关证明的定理。若有多个显式参数，先填入前面的参数，再选择假设。

## 分支与取名

在「按排中律分类」中选择或输入命题，例如选择 n = 0，再填条件名称。两个分支分别得到等式和它的否定。已有“或”命题时，可以在「拆分假设」中选择它，为两个分支取名。已有存在性条件时，在「提取见证」中选择条件，再给对象和证明分别取名。后续条件列表和操作指南会使用当前的名称。

## 开发与验证

- `npm test` 检查课程、积木、提示和存档。
- 初次运行积木试玩测试前，执行 `npm ci --prefix editor-build` 安装测试依赖。运行 `npm run test:play`，会从空白存档逐关完成六个世界，每一步都由 Lean Wasm 判题。见[入门和 World 1 记录](design/world-one-playtest.md)以及[World 2–5 逐关记录](design/worlds-2-5-playtest.md)。
- `npm run test:wasm` 使用游戏的 Lean 内核验证 46 个关卡及对应替代证明。
- `npm run reference` 从课程定义生成[定理表](design/ring-reference.md)。
- `npm run build` 生成可独立部署的静态网站 `dist/`。部署时保留 `_headers` 里的跨源隔离设置。

部分代数结构通过坐标、代表元和题设刻画。各关的课本定理以已证引理或显式前提提供，Lean 检查从这些前提到结论的证明。

## 发布

推送到 `main` 后，GitHub Actions 运行课程测试、界面测试、Lean 证明验证以及 六个世界的试玩。全部通过后，只将 `dist/` 发布到 GitHub Pages。首次打开时，站点可能自动刷新一次以完成 Lean Wasm 所需的跨源隔离。

## 和 Lean4Bricks 同步开发

数学题面、定理、关卡提示、数对和坐标输入、世界地图都在 `course/` 中。通用积木、判题和编辑器的共享文件由 `engine-lock.json` 记录版本和摘要。游戏保留这些文件的本地副本，因此单独检出也能构建。

1. 在同级目录 `lean4bricks` 修改通用功能，运行测试并提交。
2. 在本仓库运行 `npm run engine:sync`，从框架当前提交同步清单内的文件。新增共享文件需先核对用途并加入清单。同步前会检查本地文件是否修改过。
3. 更新课程，运行 `npm test` 和 `npm run test:wasm`，确认后在本仓库提交。构建和测试都会检查共享文件摘要。

## 来源

本项目包含 Lean4Bricks 的编辑器、判题器及环论课程所用的适配代码，可独立构建。保留 [GPL 许可](LICENSE)、[Lean Wasm 来源和许可](runtime/NOTICE.md)及[编辑器许可](ui/vendor/EDITOR-LICENSES.txt)。编辑器构建说明见 [editor-build](editor-build/README.md)。
