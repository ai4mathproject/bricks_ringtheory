# Ring Theory

用 Lean4Bricks 练习环论证明。World 0「ITP introduction」用五关介绍基础策略。World 1–5 各四关，涵盖环与整环、理想与商环、同态与模、多项式与有限域、域扩张与自同构。

## 本地运行

使用 Node.js 24 或更新版本，在仓库根目录执行 `npm start`。首次运行会下载并校验 Lean Wasm 和基础库。后续运行复用本地缓存。课程和判题在本地运行，无需 Mathlib。可以用环境变量 `PORT` 指定端口。

[第一关](http://127.0.0.1:4185/?lang=zh) · [世界地图](http://127.0.0.1:4185/?map=1&lang=zh) · [直积环中的加法周期](http://127.0.0.1:4185/?level=ring-1-1&lang=zh&mode=blocks)

可以用积木、逐行代码或整块代码证明。需要帮助时点击「获取提示」。浏览器使用这款游戏专用的存档，保存所在关卡、草稿和通关记录。

## 用 `use` 给出见证

要证 `∃ x, P x`，在「给出」积木中填入你选择的对象 `w`，生成 `use w`。接下来仍要证明 `P w`。遇到 `∃ x y`，依次填两块，每个输入框都从空白开始。也可以在组合模式中用已有的函数和参数构造对象。游戏使用 Lean 核心库实现单个见证的 `use`，没有引入 Mathlib。

## World 1 的引入方式

用「全部引入」执行一次 `intros`，可以引入当前目标开头的变量和前提。证明状态显示随后能直接引用的名字。只想引入一个，或者想自己指定名字时用 `intro`。对于 `z ≠ 0` 和 `¬ unit z`，用 `intro h` 引入反设。

[1-2 高斯整数成环](http://127.0.0.1:4185/?level=ring-1-2&lang=zh&mode=blocks) · [1-3 从素数范数到不可约元](http://127.0.0.1:4185/?level=ring-1-3&lang=zh&mode=blocks) · [1-4 分母为二的幂](http://127.0.0.1:4185/?level=ring-1-4&lang=zh&mode=blocks)

## 1-1 的区间枚举

选好周期后，说明为什么更小的正整数步数都不行。用一块 `intros` 引入步数及其上下界，也可以用三块 `intro` 逐个命名。「区间枚举」始终在工具箱中。没有可用变量时会显示所缺的条件。上下界齐全后，可以选择相应的自然数变量。选定一个变量，Lean 为每种可能的取值分别生成目标。逐个算出结果，再用 `decide` 核对。也可通过整除和不等式证明最小性。

## 开发与验证

- `npm test` 检查课程、积木、提示和存档。
- 初次运行积木试玩测试前，执行 `npm ci --prefix editor-build` 安装测试依赖。运行 `npm run test:play`，会从空白存档逐关完成 World 1，每一步都由 Lean Wasm 判题。见[逐关试玩记录与设计清单](design/world-one-playtest.md)。
- `npm run test:wasm` 使用游戏的 Lean 内核验证 25 关及替代证明。
- `npm run reference` 从课程定义生成[定理表](design/ring-reference.md)。
- `npm run build` 生成可独立部署的静态网站 `dist/`。部署时保留 `_headers` 里的跨源隔离设置。

部分代数结构通过坐标、代表元和题设刻画。各关的课本定理以已证引理或显式前提提供，Lean 检查从这些前提到结论的证明。

## 和 Lean4Bricks 同步开发

数学题面、定理、关卡提示、数对和坐标输入、世界地图都在 `course/` 中。通用积木、判题和编辑器的共享文件由 `engine-lock.json` 记录版本和摘要。游戏保留这些文件的本地副本，因此单独检出也能构建。

1. 在同级目录 `lean4bricks` 修改通用功能，运行测试并提交。
2. 在本仓库运行 `npm run engine:sync`，从框架当前提交同步清单内的文件。新增共享文件需先核对用途并加入清单。同步前会检查本地文件是否修改过。
3. 更新课程，运行 `npm test` 和 `npm run test:wasm`，确认后在本仓库提交。构建和测试都会检查共享文件摘要。

## 来源

本项目包含 Lean4Bricks 的编辑器、判题器及环论课程所用的适配代码，可独立构建。保留 [GPL 许可](LICENSE)、[Lean Wasm 来源和许可](runtime/NOTICE.md)及[编辑器许可](ui/vendor/EDITOR-LICENSES.txt)。编辑器构建说明见 [editor-build](editor-build/README.md)。
