# Ring Theory

[进入游戏](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh) · [世界地图](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&map=1) · [高斯整数成环](https://ai4mathproject.github.io/bricks_ringtheory/?level=ring-1-2&lang=zh&mode=blocks)

用 Lean4Bricks 练习环论证明。游戏从 1-1 开始，World 1–5 各四关，共 20 题，涵盖环与整环、理想与商环、同态与模、多项式与有限域、域扩张与自同构。

World 0 的五个基础练习暂时隐藏，原存档保留。将 `course/ring/graph.js` 中的 `showIntro` 设为 `true` 可恢复入口和地图节点。

## 本地运行

使用 Node.js 24 或更新版本，在仓库根目录执行 `npm start`。首次运行会下载并校验 Lean Wasm 和基础库。后续运行复用本地缓存。课程和判题在本地运行，无需 Mathlib。可以用环境变量 `PORT` 指定端口。

[第一关](http://127.0.0.1:4185/?lang=zh) · [世界地图](http://127.0.0.1:4185/?map=1&lang=zh) · [直积环中的加法周期](http://127.0.0.1:4185/?level=ring-1-1&lang=zh&mode=blocks)

可以用积木、逐行代码或整块代码证明。需要帮助时点击「获取提示」。浏览器使用这款游戏专用的存档，保存所在关卡、草稿和通关记录。

## 用 `use` 给出见证

要证 `∃ x, P x`，在「给出」积木中填入你选择的对象 `w`，生成 `use w`。接下来仍要证明 `P w`。遇到 `∃ x y`，可以依次填两块。在 1-2 中，还可以把实部和虚部放在同一块，用逗号分开。每个输入框都从空白开始。也可以在组合模式中用已有的函数和参数构造对象。游戏使用 Lean 核心库实现 `use`，保留最后的等式让学生验证。

## 选择定理或依据

在 `apply`、`exact`、`rw` 和 `have` 的选择器里，可以搜索中文名称、公式或 Lean 名。鼠标悬停或用上下键预览，点击条目或按回车选用，Esc 取消。触屏点选条目后按「选用」。1-2 的定理说明列出已知、结论和 Lean 写法，解题提示仍由学生主动打开。

## World 1 的引入方式

用「全部引入」执行一次 `intros`，可以引入当前目标开头的变量和前提。证明状态显示随后能直接引用的名字。只想引入一个，或者想自己指定名字时用 `intro`。对于 `z ≠ 0` 和 `¬ unit z`，用 `intro h` 引入反设。

[1-2 高斯整数成环](http://127.0.0.1:4185/?level=ring-1-2&lang=zh&mode=blocks) · [1-3 从素数范数到不可约元](http://127.0.0.1:4185/?level=ring-1-3&lang=zh&mode=blocks) · [1-4 分母为二的幂](http://127.0.0.1:4185/?level=ring-1-4&lang=zh&mode=blocks)

## World 1 的提示与操作指南

积木模式下，第一次点「获取提示」只显示当前目标的数学思路。展开卡片里的「操作指南」，会高亮对应的积木。点「定位」可以跳到该控件。展开和定位都不会添加积木。做完一步后，两层提示都会收起。

1-2 的指南会区分展开集合定义和填写坐标。1-3 会指出要改写哪条条件、选择哪个方向，或者只化简选中的范数。1-4 会标明当前填写哪个分数的分子或指数。你自己命名的条件可以直接在后面的指南里找到。

「引入」对应 `intro`。看到 ∀ 时，引入一个任意的变量。看到 → 时，可以给箭头左边的条件取名并把它加入假设。两种情况下都先选名字，再点积木。证明状态会显示新变量的类型或新假设的内容。

## 1-1 的区间枚举

选好周期后，说明为什么更小的正整数步数都不行。用一块 `intros` 引入步数及其上下界，也可以用三块 `intro` 逐个命名。「区间枚举」始终在工具箱中。没有可用变量时会显示所缺的条件。上下界齐全后，可以选择相应的自然数变量。选定一个变量，Lean 为每种可能的取值分别生成目标。逐个算出结果，再用 `decide` 核对。也可通过整除和不等式证明最小性。

## 高斯整数、子环和局部化简

- `a + b ⅈ` 表示整数数对 `(a,b)` 对应的复数。两个代码编辑器都支持输入 `\ii` 后按 Tab 得到 `ⅈ`。
- 1-2 和 1-4 都可在「应用定理」里选择四种子环判据。本课要求子环含原环的 1。选定后逐项证明相应条件。
- 1-3 中，点选证明状态里带下划线的范数，再点「化简」，可以只计算那一处。再点一次已选位置可取消选择，或在「作用于」中切换到整个目标或一条假设。
- 「建立中间结论」允许给定理取一个本地名字。用 `assumption` 自动寻找匹配的局部假设，用 `exact` 自己指定依据。点击「获取提示」可以逐层查看思路、操作和替代路线。

## 把定理应用到假设

World 1 的「应用定理」积木可以分别选择定理和作用位置。选目标时从结论倒推前提。选局部假设时，用定理作用于假设，将得到的结论保留在同一个名字下。

在 1-2 中，ℤ[ⅈ] 是实部和虚部都是整数的复数构成的集合。用「展开集合定义」把 z ∈ ℤ[ⅈ] 写成「存在整数 r、s，使 z = r + sⅈ」。这时 `use` 表示给出满足等式的两个整数。若两边都已写成坐标，游戏会显示要核对的数对。常数的坐标用 `decide` 计算，含有任意整数的差和积可以用 `simp` 按复数运算公式化简。

验证运算封闭时，也可以从坐标公式正向推理。例如用 `have hd := coordSub a b c d` 得到差的坐标等式，接着用 `apply mem_of_coords at hd` 把它转为差属于 ℤ[ⅈ] 的证明，最后用 `assumption`。同一份证明可以混用两种方法。

在 1-3 中，若 `hp : prime (N a * N b)`，选择「素数的乘积分解」，把「作用于」设为 `hp`。执行 `apply primeFactors at hp` 后，目标仍然是 `unit a ∨ unit b`，而 `hp` 变成 `N a = 1 ∨ N b = 1`。若仍需要原条件，可以使用 `have h := primeFactors hp`。

游戏支持 [Mathlib.Tactic.ApplyAt](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/ApplyAt.html) 的常用单前提写法。游戏直接用 Lean 核心的 `replace hp := primeFactors hp` 实现这一步。这里 `primeFactors` 是本关证明的定理。若有多个显式参数，先填入前面的参数，再选择假设。

## 开发与验证

- `npm test` 检查课程、积木、提示和存档。
- 初次运行积木试玩测试前，执行 `npm ci --prefix editor-build` 安装测试依赖。运行 `npm run test:play`，会从空白存档逐关完成 World 1，每一步都由 Lean Wasm 判题。见[逐关试玩记录与设计清单](design/world-one-playtest.md)。
- `npm run test:wasm` 使用游戏的 Lean 内核验证 20 个公开关卡、5 个已隐藏练习及对应替代证明。
- `npm run reference` 从课程定义生成[定理表](design/ring-reference.md)。
- `npm run build` 生成可独立部署的静态网站 `dist/`。部署时保留 `_headers` 里的跨源隔离设置。

部分代数结构通过坐标、代表元和题设刻画。各关的课本定理以已证引理或显式前提提供，Lean 检查从这些前提到结论的证明。

## 发布

推送到 `main` 后，GitHub Actions 运行课程测试、界面测试、Lean 证明验证和 World 1 试玩。全部通过后，只将 `dist/` 发布到 GitHub Pages。首次打开时，站点可能自动刷新一次以完成 Lean Wasm 所需的跨源隔离。

## 和 Lean4Bricks 同步开发

数学题面、定理、关卡提示、数对和坐标输入、世界地图都在 `course/` 中。通用积木、判题和编辑器的共享文件由 `engine-lock.json` 记录版本和摘要。游戏保留这些文件的本地副本，因此单独检出也能构建。

1. 在同级目录 `lean4bricks` 修改通用功能，运行测试并提交。
2. 在本仓库运行 `npm run engine:sync`，从框架当前提交同步清单内的文件。新增共享文件需先核对用途并加入清单。同步前会检查本地文件是否修改过。
3. 更新课程，运行 `npm test` 和 `npm run test:wasm`，确认后在本仓库提交。构建和测试都会检查共享文件摘要。

## 来源

本项目包含 Lean4Bricks 的编辑器、判题器及环论课程所用的适配代码，可独立构建。保留 [GPL 许可](LICENSE)、[Lean Wasm 来源和许可](runtime/NOTICE.md)及[编辑器许可](ui/vendor/EDITOR-LICENSES.txt)。编辑器构建说明见 [editor-build](editor-build/README.md)。
