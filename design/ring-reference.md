# Ring Theory 逐关复习表

共 46 关，收录 199 张定理卡。同一条定理在不同关使用时分别列出，点击关卡名即可进入游戏。

表中“课本前提”和“坐标运算前提”是关卡使用的已知条件。“已证引理”在本关的 Lean 环境中给出了证明。标有关卡号的结论来自前面的数学题，当前关按已知定理引用。逻辑规则和常用运算可直接来自 Lean 基础库。

各题只采用所需的代数结构和性质。Lean 核验给定条件下的证明。若同名规则出现在不同关，请按当前关的适用条件使用。

## 0 · ITP introduction

### [0-1　rfl · 等式的自反性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-1)

**目标**　⊢ 右边是要证明的命题。Nat 表示自然数集 ℕ，包含 0。

等式的自反性是指对任意 x，都有 x = x。

> 设 n ∈ ℕ。证明 n + 1 = n + 1。

### [0-2　自然数加法的计算](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-2)

**按定义计算**　等式两边的表达式按定义化为同一个数时，等式成立。

自然数加法满足 x + 0 = x 和 x + (y + 1) = (x + y) + 1。

> 证明 2 + 2 = 4。

### [0-3　rw · 等量代换](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-3)

**等式改写**　h : a = b 表示 h 是等式 a = b 的证明。

若 x = y，则表达式中出现的 x 可以用 y 代替。

> 设 a, b ∈ ℕ。已知 a = b，证明 a + 1 = b + 1。

### [0-4　等式的反向改写](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-4)

**改写方向**　若 h : x = y，正向改写将 x 替换为 y，反向改写将 y 替换为 x。

记号 ← h 表示反向使用等式 h。

> 设 a, b, c ∈ ℕ。已知 a = b 且 c = b，证明 a + 1 = c + 1。

### [0-5　simp · 加法中的零元](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-5)

**自动化简**　simp 是 Lean 中自动证明的基本工具。用 rw 时，你自己选等式和方向。用 simp 时，Lean 会在已注册的化简规则里自动寻找匹配项，从里向外反复改写。下面的箭头表示化简方向。

**1 · 右边加零 (Nat.add_zero)**　n + 0  →  n。先看括号。一个自然数加上 0，仍是原来的数。

**2 · 左边加零 (Nat.zero_add)**　0 + n  →  n。括号化简后，左边只剩 0 + n。把 0 加到 n 上，结果仍然是 n。

**3 · 自己等于自己 (eq_self)**　(n = n)  →  True。等号两边已经相同。这个等式化成真命题 True，证明自动完成。

把定理标上 @[simp] 就能将它注册为默认化简规则。能用 rw 的等式不一定已注册。化简后若还剩目标，就接着证明。

> 设 n ∈ ℕ。证明 0 + (n + 0) = n。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 右边加零 `Nat.add_zero` | n + 0 | n | 先看括号。一个自然数加上 0，仍是原来的数。 | Lean 基础库 |
| 左边加零 `Nat.zero_add` | 0 + n | n | 括号化简后，左边只剩 0 + n。把 0 加到 n 上，结果仍然是 n。 | Lean 基础库 |
| 自己等于自己 `eq_self` | n = n | True | 等号两边已经相同。这个等式化成真命题 True，证明自动完成。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Nat.add_zero : ∀ n : Nat, n + 0 = n
Nat.zero_add : ∀ n : Nat, 0 + n = n
eq_self : ∀ n : Nat, (n = n) = True
```

</details>

### [0-6　化简假设中的等式](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-6)

**作用位置**　目标是要证明的结论，假设是已经知道的条件。两处都能化简。

对任意 x ∈ ℕ，都有 0 + x = x。

> 设 n, m ∈ ℕ。已知 0 + n = m，证明 n + 1 = m + 1。

### [0-7　intro · 加法左消去律](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-7)

**全称量词与蕴含**　∀ b : Nat 表示“对任意自然数 b”。P → Q 表示“若 P 成立，则 Q 成立”。

全称命题中的变量可以任取。证明蕴含命题时，可以暂时假设其前提成立。

> 设 n, a ∈ ℕ。证明对任意 b ∈ ℕ，若 n + a = n + b，则 a = b。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 先加再减 `undoAdd` | n, x ∈ ℕ | (n + x) − n = x | 加上 n 再减去 n，得到原来的数。反向使用时，可以把 x 写成 (n + x) − n。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
undoAdd : ∀ n x : Nat, n + x - n = x
```

</details>

### [0-8　exact · 引用已知命题的证明](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-8)

**命题与证明**　P : Prop 声明 P 是一个命题。声明一个命题并不能证明它。

在 h : P 中，冒号左边是证明的名字，右边是它证明的命题。

> 设 P、Q 为命题。已知 h1 : Q 和 h2 : P，证明 P。

### [0-9　assumption · 含多个前提的蕴含命题](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-9)

**连续的蕴含**　P → Q → P 表示 P → (Q → P)，其中两个前提依次是 P 和 Q。

命题成立时，增加一个假设不影响原结论。

> 设 P、Q 为命题。证明 P → Q → P。

### [0-10　apply · 从结论倒推](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-10)

**充分条件**　P → Q 表示 P 是 Q 的充分条件。已知 P → Q 时，证明 P 即可得到 Q。

由 P → Q 一般不能推出逆命题 Q → P。

> 设 P、Q、R 为命题。已知 P、P → Q 和 Q → R，证明 R。

### [0-11　蕴含的传递性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-11)

**正向推理**　由 P 和 P → Q 可以推出 Q。

要证明 P → R，可以先在假设 P 成立的条件下证明 R。

> 设 P、Q、R 为命题。已知 P → Q 和 Q → R，证明 P → R。

### [0-12　use · 求方程的解](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-12)

**存在与见证**　∃ n : Nat 表示“存在一个自然数 n”。使方程成立的解就是这个存在命题的见证。

Lean 用 * 表示乘法，2 * n 即 2n。

> 求方程 2n = 6 的一个自然数解。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-13　解含参数的方程](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-13)

**依赖输入的见证**　∀ n, ∃ k 表示 n 可以任意给定，接着由你选择 k。不同的 n 可以对应不同的 k。

n 是给定的参数，k 是未知数。

> 对任意 n ∈ ℕ，求方程 2k = 2n + 2 的一个自然数解 k。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-14　obtain · 有前驱的自然数非零](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-14)

**存在性假设**　若已知 ∃ k, A(k)，可以取一个满足 A(k) 的 k。

若 n = k + 1，则称 k 为 n 的前驱。

> 设 n ∈ ℕ。已知存在 k ∈ ℕ 使 n = k + 1，证明 n ≠ 0。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-15　自然数序关系的传递性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-15)

**自然数的大小关系**　对 x, y ∈ ℕ，x ≤ y 当且仅当存在 m ∈ ℕ 使 x + m = y。

加法结合律给出 (x + a) + b = x + (a + b)。

> 设 x, y, z ∈ ℕ。已知存在 m, n ∈ ℕ，使 x + m = y 且 y + n = z。证明存在 t ∈ ℕ，使 x + t = z。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 加法结合律 `Nat.add_assoc` | x, a, b ∈ ℕ | x + a + b = x + (a + b) | 加法结合律给出 (x + a) + b = x + (a + b)。 | Lean 基础库 |
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Nat.add_assoc : ∀ x a b : Nat, x + a + b = x + (a + b)
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-16　induction · 证明递推数列的通项公式](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-16)

**数学归纳法**　先证明 n = 0 时的结论，再假设结论对 n = k 成立，证明它对 n = k + 1 也成立。这个临时假设叫作归纳假设，记为 ih。

数列的下标从 0 开始。Lean 把第 n 项 f(n) 写作 f n，把下一项 f(n + 1) 写作 f (n + 1)。

> 数列 f 由初值 f(0) = 0 和递推式 f(k + 1) = f(k) + 1 定义。证明对任意 n ∈ ℕ，都有 f(n) = n。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-17　证明两个数列逐项相等](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-17)

**归纳假设**　要证明两个数列逐项相等，归纳假设 ih 就是它们的第 k 项相等，即 f(k) = g(k)。

两个数列的下标都从 0 开始，共同初值可以是任意自然数。

> 设数列 f 和 g 满足 f(0) = g(0)，且对任意 k ∈ ℕ，
>
> f(k + 1) = f(k) + 2，g(k + 1) = g(k) + 2。
>
> 证明对任意 n ∈ ℕ，都有 f(n) = g(n)。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-18　symm · 等式的对称性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-18)

**对称性**　对任意 x 和 y，若 x = y，则 y = x。

等式的对称性允许交换等号两边的表达式。

> 设 a, b ∈ ℕ。已知 a = b，证明 b = a。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-19　intros · 不等式中的等量代换](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-19)

**连续引入**　∀ 后面的字母是任意给定的变量。连续几个箭头依次列出前提，最后才是结论。

a = b → b < c → a < c 表示在 a = b 和 b < c 两个前提下证明 a < c。

> 设 a, b, c ∈ ℕ。若 a = b 且 b < c，证明 a < c。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-20　have · 由函数的定义求值](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-20)

**全称命题的特例**　若对任意 k ∈ ℕ 都有 A(k)，则对每个给定的 m ∈ ℕ，都有 A(m)。

Lean 把函数值 f(k) 写作 f k。

> 设 f : ℕ → ℕ。已知对任意 k ∈ ℕ，都有 f(k) = k + 1。证明 f(2) + f(2) = 6。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-21　constructor · 证明合取命题](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-21)

**合取**　P ∧ Q 读作“P 且 Q”，表示两个命题同时成立。

证明 P ∧ Q 需要分别证明 P 和 Q。

> 设 P、Q 为命题。已知 P 和 P → Q，证明 P ∧ Q。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-22　contradiction · 正数不等于零](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-22)

**矛盾**　False 表示不可能成立的命题。要证明这些条件不能同时成立，可以从中找出矛盾。

对任意自然数 n，不等式 n < n 都不成立。

> 证明不存在同时满足 0 < n 和 n = 0 的自然数 n。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-23　decide · 用余数判断整除](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-23)

**余数与整除**　设 a, b ∈ ℕ 且 b > 0。a % b 表示 a 除以 b 的余数。b 整除 a 当且仅当 a % b = 0。

若 a = bq + r 且 0 ≤ r < b，则 a % b = r。

> 证明 3 不能整除 7，即 7 % 3 ≠ 0。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-24　interval_cases · 平方除以 3 的余数](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-24)

**严格上下界**　0 < j 且 j < 3 表示 j 严格介于 0 和 3 之间。两个端点都不包括。

Lean 把 j² 写作 j * j，把 j² 除以 3 的余数写作 (j * j) % 3。

> 设 j ∈ ℕ 且 0 < j < 3。证明 j² 除以 3 的余数为 1。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-25　unfold · 偶数的定义](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-25)

**偶数**　若存在 k ∈ ℕ 使 n = k + k，则称自然数 n 为偶数。

Lean 中的 Even n 表示“n 是偶数”。

> 证明 4 是偶数。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

### [0-26　simp · 等式的局部化简](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-0-26)

**局部化简**　可以只化简等式中的一个子式，保留其余部分的形式。

对任意自然数 x，都有 0 + x = x。

> 设 n, m ∈ ℕ。已知 0 + n = 0 + m，证明 n = 0 + m。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 等式的对称性 `Eq.symm` | x = y | y = x | 等式的左右两边可以交换。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
Eq.symm : ∀ {x y : Nat}, x = y → y = x
```

</details>

## 1 · 环与整环

### [1-1　直积环中的加法周期](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-1-1)

**直积环 R**　R = ℤ × (ℤ/6ℤ)。元素是数对 (a,b)，第一项是整数，第二项用 0 到 5 表示。零元是 (0,0)。

**加法倍数 n • x**　把 n 个 x 相加。例如 3 • x = x + x + x。

**加法周期**　x 的加法周期是使 k • x = (0,0) 的最小正整数 k。

**整除 a ∣ b**　存在整数 t 使 b = a·t。

从 (0,0) 出发，每一步都加同一个数对。例如每步加 (1,4)，走两步就到 (2,2)，因为 4+4 除以 6 余 2。第一项照常相加，只有第二项取余。

> ① 能否找到同一个正整数 n，让所有元素都在第 n 步回到零？请证明你的判断。
>
> ② 求 (0,2) 的加法周期。给出一个正整数 k，证明第 k 步回到零，且对每个满足 0 < j < k 的整数 j，第 j 步都没有回到零。
>
> ③ 如果 3 • x = 3 • y，能消去 3 吗？自己构造两个不同的元素 x、y，验证它们的三倍相等。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 回到零与整除等价 `zero_iff_dvd` | j ∈ ℕ | j • (0,2) = (0,0) ↔ 6 ∣ 2j | 第一坐标始终为零。第二坐标按模 6 相加，等于零恰好说明整数 2j 是 6 的倍数。 | 已证引理 |
| 用不等式排除提前返回 `belowModulus` | k ∈ ℕ, 2k ≤ 6 | ∀ j ∈ ℕ, 0 < j < k → j • (0,2) ≠ (0,0) | 对每个 0 < j < k，都有 0 < 2j < 2k ≤ 6。严格位于 0 与 6 之间的整数不是 6 的倍数。 | 已证引理 |
| 正整数不为零 `positive` | 0 < n | n ≠ 0 | 若 n 等于零，0 < n 会变成 0 < 0。 | 已证引理 |
| 分别证明两项 `And.intro` | 有 P 的证明和 Q 的证明 | P ∧ Q | 合取 P ∧ Q 要求 P 和 Q 同时成立。两个条件都要验证。 | Lean 基础库 |
| 比较数对的第一坐标 `firstCoord` | n • (1,0) = (0,0) | n = 0 | 第一坐标在 ℤ 中计算。把 1 相加 n 次得到 n。 | 已证引理 |
| 数对的倍数为零 `pair_zero` | n ∈ ℕ, a ∈ ℤ, b ∈ ℤ/6ℤ | n • (a,b) = (0,0) ↔ n = 0 ∨ (a = 0 ∧ n • b = 0) | 按坐标比较。若 n 不是零，整数等式 na = 0 迫使 a 为零，还要检查第二坐标在模 6 意义下为零。这是本关登记的化简规则。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
zero_iff_dvd : ∀ j : Nat, j • ((0,2) : R) = (0,0) ↔ 6 ∣ j*2
belowModulus : k*2 ≤ 6 → ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0)
positive : ∀ {n : Nat}, 0 < n → n ≠ 0
And.intro : P → Q → P ∧ Q
firstCoord : ∀ n : Nat, n • ((1,0) : R) = (0,0) → n = 0
pair_zero : ∀ (n : Nat) (a : Int) (b : Fin 6), n • ((a,b) : R) = (0,0) ↔ (n = 0 ∨ a = 0 ∧ n • b = 0)
```

</details>

### [1-2　高斯整数成环](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-1-2)

**高斯整数集**　ℤ[ⅈ] = {a + bⅈ | a,b ∈ ℤ} ⊆ ℂ。它由实部和虚部都是整数的复数组成，ⅈ² = −1。

**集合归属**　z ∈ ℤ[ⅈ] ⇔ 存在整数 r、s，使 z = r + sⅈ。数对 (r,s) 依次给出实部和虚部。

**子环判据（任选一条）**　① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。

**两种子环约定**　本课要求子环含有原环的 1。若不要求同一单位元，则只需非空且对差、积封闭。

例如 2 − 3ⅈ ∈ ℤ[ⅈ]，因为 2 和 −3 都是整数。相反，½ + ⅈ ∉ ℤ[ⅈ]，因为实部 ½ 不是整数。

> 证明高斯整数集 ℤ[ⅈ] 是复数环 ℂ 的子环。任选一种子环判据，逐项验证。
>
> 本课要求子环与 ℂ 共用乘法单位元。这里的 1 是复数环中的 1，对任意复数 z 都有 1·z = z·1 = z。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 子环判据 · 含 0、1，对减法和乘法封闭 `subringTest` | S ⊆ ℂ，0、1 ∈ S。对任意 x、y ∈ S，x − y 和 xy 都属于 S。 | S 是 ℂ 的含幺子环，与 ℂ 共用单位元 1。 | 分别检查两个常数和两种运算。减法封闭也保证能取相反数和做加法。 | 已证引理 |
| 子环判据 · 含 1，对减法和乘法封闭 `subringSubMul` | S ⊆ ℂ，1 ∈ S。对任意 x、y ∈ S，x − y 和 xy 都属于 S。 | S 是 ℂ 的含幺子环，与 ℂ 共用单位元 1。 | 只需单独检查 1。由 1 − 1 = 0 可知集合也含 0。 | 已证引理 |
| 子环判据 · 含 1，对加法、取负和乘法封闭 `subringAddNegMul` | S ⊆ ℂ，1 ∈ S。对任意 x、y ∈ S，x + y、−x 和 xy 都属于 S。 | S 是 ℂ 的含幺子环，与 ℂ 共用单位元 1。 | 把减法拆成取相反数和加法，因为 x − y = x + (−y)。 | 已证引理 |
| 子环判据 · 含 1 的加法子群对乘法封闭 `subringAddGroup` | S ⊆ ℂ，S 是 (ℂ,+) 的子群，1 ∈ S，且任意 x、y ∈ S 都满足 xy ∈ S。 | S 是 ℂ 的含幺子环，与 ℂ 共用单位元 1。 | 加法子群的三个条件是含 0、加法封闭、取相反数封闭。 | 已证引理 |
| 复数加法公式 `coordAdd` | z = a + bⅈ，w = c + dⅈ，其中 a、b、c、d 都是整数。 | z + w = (a + c) + (b + d)ⅈ。 | 实部与实部相加，虚部与虚部相加。 | 坐标运算前提 |
| 复数的相反数 `coordNeg` | z = a + bⅈ，其中 a,b ∈ ℤ。 | −z = (−a) + (−b)ⅈ。 | 取相反数时，实部和虚部同时变号。 | 坐标运算前提 |
| 复数减法公式 `coordSub` | z = a + bⅈ，w = c + dⅈ，其中 a、b、c、d 都是整数。 | z − w = (a − c) + (b − d)ⅈ。 | 两个坐标都按被减数减去减数的顺序计算。 | 坐标运算前提 |
| 复数乘法公式 `coordMul` | z = a + bⅈ，w = c + dⅈ，其中 a、b、c、d 都是整数。 | zw = (ac − bd) + (ad + bc)ⅈ。 | 乘开后用 ⅈ² = −1 合并同类项。因此两个虚部的乘积对实部的贡献是 −bd。 | 坐标运算前提 |
| 高斯整数的坐标判定 `mem_of_coords` | a,b ∈ ℤ，且 z = a + bⅈ。 | z ∈ ℤ[ⅈ]。 | ℤ[ⅈ] 是所有能写成 a + bⅈ（a,b ∈ ℤ）的复数构成的集合。这个等式给出了定义所需的两个整数。 | 已证引理 |
| 整数加法交换律 `Int.add_comm` | a,b ∈ ℤ。 | a + b = b + a。 | 交换两个整数的次序，和不变。 | Lean 基础库 |
| 整数乘法交换律 `Int.mul_comm` | a,b ∈ ℤ。 | a × b = b × a。 | 交换两个整数的次序，积不变。 | Lean 基础库 |
| 等式的对称性 `Eq.symm` | x 和 y 是同一类型的对象，且 x = y。 | y = x。 | 相等关系可以交换左右两边。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
subringTest : (0 ∈ ℤ[ⅈ]) → (1 ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) - (c + d ⅈ) ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) * (c + d ⅈ) ∈ ℤ[ⅈ]) → subring ℤ[ⅈ]
subringSubMul : (1 ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) - (c + d ⅈ) ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) * (c + d ⅈ) ∈ ℤ[ⅈ]) → subring ℤ[ⅈ]
subringAddNegMul : (1 ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) + (c + d ⅈ) ∈ ℤ[ⅈ]) → (∀ (a b : ℤ), -(a + b ⅈ) ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) * (c + d ⅈ) ∈ ℤ[ⅈ]) → subring ℤ[ⅈ]
subringAddGroup : (0 ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) + (c + d ⅈ) ∈ ℤ[ⅈ]) → (∀ (a b : ℤ), -(a + b ⅈ) ∈ ℤ[ⅈ]) → (1 ∈ ℤ[ⅈ]) → (∀ (a b c d : ℤ), (a + b ⅈ) * (c + d ⅈ) ∈ ℤ[ⅈ]) → subring ℤ[ⅈ]
coordAdd : ∀ a b c d, (a + b ⅈ) + (c + d ⅈ) = (a+c) + (b+d) ⅈ
coordNeg : ∀ a b, -(a + b ⅈ) = (-a) + (-b) ⅈ
coordSub : ∀ a b c d, (a + b ⅈ) - (c + d ⅈ) = (a-c) + (b-d) ⅈ
coordMul : ∀ a b c d, (a + b ⅈ) * (c + d ⅈ) = (a*c-b*d) + (a*d+b*c) ⅈ
mem_of_coords : ∀ {z : C} {a b : ℤ}, z = a + b ⅈ → z ∈ ℤ[ⅈ]
Int.add_comm : ∀ a b : Int, a+b = b+a
Int.mul_comm : ∀ a b : Int, a*b = b*a
Eq.symm : x = y → y = x
```

</details>

### [1-3　从素数范数到不可约元](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-1-3)

**高斯范数**　在 ℤ[ⅈ] 中，若 z = m + n ⅈ 对应数对 (m,n)，则 N z = m²+n²。prime (N z) 表示这个自然数是素数。

**单位**　unit z 表示 z 可逆，即有高斯整数 w 使 zw = 1。

**不可约元**　z 非零且不可逆，并且每次写成 z = ab 时，至少有一个因子可逆。

比较 N(2+ⅈ) = 5 和 N(2) = 4。虽然 2 是整数中的素数，在 ℤ[ⅈ] 中却有 2 = (1+ⅈ)(1−ⅈ)。这一关考察范数是素数时，分解受到什么限制。

> 已知高斯整数 z = m + n ⅈ 的范数 m²+n² 是素数。证明 z 在 ℤ[ⅈ] 中不可约。
>
> ① 证明 z ≠ 0。　② 证明 z 不可逆。
>
> ③ 任取一个分解 z = ab，证明 a、b 中至少有一个可逆。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 乘积的范数 `normMul` | x,y ∈ ℤ[ⅈ] | N(xy) = N(x)N(y) | 展开 (ac − bd)² + (ad + bc)²，交叉项相消，得到 (a² + b²)(c² + d²)。 | 课本前提 |
| 可逆与范数为 1 等价 `normUnit` | z ∈ ℤ[ⅈ] | z 可逆 ↔ N(z) = 1 | 可逆时，元素和逆元的范数相乘为 1。反过来，z 和共轭的乘积等于 N(z)，所以 N(z) = 1 时共轭就是逆元。 | 课本前提 |
| 0 不是素数 `zero_not_prime` | 自然数的素数定义 | ¬prime 0 | 素数按定义大于 1，因此不可能等于 0。 | 已证引理 |
| 1 不是素数 `one_not_prime` | 自然数的素数定义 | ¬prime 1 | 素数必须严格大于 1。自然数 1 只有一个正因子。 | 已证引理 |
| 素数的乘积分解 `primeFactors` | m,n ∈ ℕ, prime (m · n) | m = 1 ∨ n = 1 | 若两个自然数的乘积是素数，则两个因子都为正。素数的正因子只有 1 和它本身。 | 已证引理 |
| 证明左边 `Or.inl` | P | P ∨ Q | 已知左边成立就能证明“或”命题。 | Lean 基础库 |
| 证明右边 `Or.inr` | Q | P ∨ Q | 已知右边成立就能证明“或”命题。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
normMul : ∀ a b, N (a*b) = N a * N b
normUnit : ∀ a, unit a ↔ N a = 1
zero_not_prime : ¬prime 0
one_not_prime : ¬prime 1
primeFactors : ∀ {m n : Nat}, prime (m*n) → m = 1 ∨ n = 1
Or.inl : P → P ∨ Q
Or.inr : Q → P ∨ Q
```

</details>

### [1-4　分母为二的幂](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-1-4)

**分母和指数**　D m k 表示 m/2ᵏ，其中 m 是整数，k 是非负整数。Z a 表示把整数 a 看作有理数。

**子环判据（任选一条）**　① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。

**可逆元**　在交换环中，若存在 y 使 xy = 1，就称 x 可逆。

**自然嵌入**　把分式域中的 x/y 送到 ℚ 中的商。只要求 x、y ∈ S 且 y ≠ 0。

**两种子环约定**　本课要求子环含有原环的 1。若不要求同一单位元，则只需非空且对差、积封闭。

例如 3/4 写成 D 3 2。3 在 S 中可逆，要求 1/3 本身属于 S。要让 1/3 出现在分式域的像中，只需要把它写成两个 S 中元素的商。

> 设 S = {m/2ᵏ | m ∈ ℤ，k ∈ ℕ}。
>
> ① 证明 S 是 ℚ 的子环。任选一种子环判据，按需要写出分子和分母指数。
>
> ② 判断 3 在 S 中是否可逆，说明理由。
>
> ③ 将 S 的分式域自然嵌入 ℚ。任取整数 a、b 且 b ≠ 0，说明能否找到 x、y ∈ S，使 y ≠ 0 且 a/b = x/y。由此描述像。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 子环 · 0、1、差、积 `subringTest` | S 含 0、1，对减法和乘法封闭 | S 是 ℚ 的含幺子环 | 由减法得到相反数，再用减去相反数得到加法。其余环运算律从 ℚ 继承。 | 已证引理 |
| 子环 · 1、差、积 `subringSubMul` | 1 ∈ S，S 对减法和乘法封闭 | S 是 ℚ 的含幺子环 | 由 1 − 1 = 0 得到零元，减法封闭还保证可以取负和相加。 | 已证引理 |
| 子环 · 1、和、相反数、积 `subringAddNegMul` | 1 ∈ S，S 对加法、取负、乘法封闭 | S 是 ℚ 的含幺子环 | 由 x − y = x + (−y) 可知 S 对减法封闭，再用 1 − 1 得到 0。 | 已证引理 |
| 子环 · 加法子群、1、积 `subringAddGroup` | S 是 ℚ 的加法子群，含 1 且对乘法封闭 | S 是 ℚ 的含幺子环 | 加法子群要求含 0、对加法及取负封闭。同时核对乘法和单位元。 | 已证引理 |
| 零的表示 `zeroD` | 2⁰ = 1 | 0 = D 0 0 | 2⁰ = 1，所以 0/2⁰ = 0。 | 课本前提 |
| 分数等于 1 的判据 `oneD` | m ∈ ℤ, k ∈ ℕ | 1 = D m k ↔ m = 2ᵏ | 分母 2ᵏ 非零，分子与分母相等恰好给出 1。 | 课本前提 |
| 通分相加 `sumD` | a,b ∈ ℤ, k,l ∈ ℕ | D a k + D b l = D (a·2ˡ + b·2ᵏ) (k+l) | 通分到 2ᵏ⁺ˡ。两个分子分别乘以另一个分数的分母，再相加。 | 课本前提 |
| 分数取负 `negD` | m ∈ ℤ, k ∈ ℕ | −D m k = D (−m) k | 分母不变，只将分子换成它的相反数。 | 课本前提 |
| 通分相减 `diff` | a,b ∈ ℤ, k,l ∈ ℕ | D a k − D b l = D (a·2ˡ − b·2ᵏ) (k+l) | 通分到 2ᵏ⁺ˡ，再将两个分子按原顺序相减。 | 课本前提 |
| 分数相乘 `prodD` | a,b ∈ ℤ, k,l ∈ ℕ | D a k · D b l = D (a·b) (k+l) | 分子相乘。分母相乘后利用同底数幂的乘法法则把指数相加。 | 课本前提 |
| 消去分母 `clearDen` | m ∈ ℤ, k ∈ ℕ | 3·D m k = 1 ↔ 3m = 2ᵏ | 等式两边同乘非零数 2ᵏ，得到整数等式。 | 课本前提 |
| 3 不整除 2 的幂 `coprime` | m ∈ ℤ, k ∈ ℕ | 3m ≠ 2ᵏ | 2 模 3 等于 −1。任意非负整数次幂模 3 都是 1 或 −1，不能为零。 | 课本前提 |
| 分母为 1 `integer` | m ∈ ℤ | D m 0 = Z m | 2 的零次幂为 1，整数除以 1 不变。 | 课本前提 |
| 有理数的整数商表示 `rational` | q ∈ ℚ | ∃ a,b ∈ ℤ, b ≠ 0 ∧ q = a/b | 有理数按定义是两个整数的比，分母不能为零。 | 课本前提 |
| 零属于 S `zeroMem` | 0 = D 0 0 | 0 ∈ S | 0 = 0/2⁰，给出了整数分子和自然数指数。 | 已证引理 |
| 通过包含所有整数证明覆盖 `viaIntegers` | ℤ ⊆ S, a,b ∈ ℤ, b ≠ 0 | ∃ x,y ∈ S, y ≠ 0 ∧ a/b = x/y | 分别为 a 和 b 取在 S 中的表示。与 b 相等的分母仍不为零。 | 已证引理 |
| 整数乘法交换律 `Int.mul_comm` | a,b ∈ ℤ | ab = ba | 交换分子因子的次序不改变乘积。 | Lean 基础库 |
| 指数加法交换律 `Nat.add_comm` | k,l ∈ ℕ | k + l = l + k | 交换两个指数不改变指数之和。 | Lean 基础库 |
| 分别证明两项 `And.intro` | 有 P 的证明和 Q 的证明 | P ∧ Q | 合取 P ∧ Q 要求 P 和 Q 同时成立。两个条件都要验证。 | Lean 基础库 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
subringTest : (∃ m k, 0 = D m k) → (∃ m k, 1 = D m k) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k - D b l = D m n) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k * D b l = D m n) → subring (dyadic D)
subringSubMul : (∃ m k, 1 = D m k) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k - D b l = D m n) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k * D b l = D m n) → subring (dyadic D)
subringAddNegMul : (∃ m k, 1 = D m k) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k + D b l = D m n) → (∀ (a : Int) (k : Nat), ∃ m n, -(D a k) = D m n) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k * D b l = D m n) → subring (dyadic D)
subringAddGroup : (∃ m k, 0 = D m k) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k + D b l = D m n) → (∀ (a : Int) (k : Nat), ∃ m n, -(D a k) = D m n) → (∃ m k, 1 = D m k) → (∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k * D b l = D m n) → subring (dyadic D)
zeroD : (0:Q) = D 0 0
oneD : ∀ m k, (1:Q) = D m k ↔ m = (2:Int)^k
sumD : ∀ a k b l, D a k + D b l = D (a*2^l+b*2^k) (k+l)
negD : ∀ a k, -(D a k) = D (-a) k
diff : ∀ a k b l, D a k - D b l = D (a*2^l-b*2^k) (k+l)
prodD : ∀ a k b l, D a k * D b l = D (a*b) (k+l)
clearDen : ∀ m k, 3 * D m k = 1 ↔ (3:Int)*m = 2^k
coprime : ∀ m k, ¬ (3:Int)*m = 2^(k:Nat)
integer : ∀ m, D m 0 = Z m
rational : ∀ q, ∃ a b, Z b ≠ 0 ∧ q = Z a / Z b
zeroMem : ∃ m k, 0 = D m k
viaIntegers : (∀ a, ∃ m k, Z a = D m k) → ∀ a b, Z b ≠ 0 → ∃ m k n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l
Int.mul_comm : ∀ a b : Int, a*b = b*a
Nat.add_comm : ∀ k l : Nat, k+l = l+k
And.intro : P → Q → P ∧ Q
```

</details>

## 2 · 理想与商环

### [2-1　整数环的素理想与极大理想](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-2-1)

**理想与真理想**　在交换环 R 中，理想 I 含 0，对减法封闭，且 a ∈ I、r ∈ R 时 ar ∈ I。若 I ≠ R，则称 I 为真理想。

**素理想**　真理想 I 为素理想，指 ab ∈ I 蕴含 a ∈ I 或 b ∈ I。

**极大理想**　真理想 I 为极大理想，指严格包含 I 的理想只有全环。

**不可约元**　在 ℤ 中，不可约元非零、不可逆，且其任一分解中至少有一个因子为单位。

nℤ = {nk | k ∈ ℤ}。ℤ 是主理想整环，即每个理想都由一个元素生成。PrimeIdeal、MaximalIdeal 分别表示素理想、极大理想，Prime n 表示 n 为素数，Irreducible n 表示 n 不可约。

> 设 n 为非负整数。分别证明下面两条充要条件。
>
> ① nℤ 是 ℤ 的素理想，当且仅当 n = 0 或 n 为素数。
>
> ② nℤ 是 ℤ 的极大理想，当且仅当 n 为素数。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 整环的零理想是素理想 `zeroPrime` | ℤ 是整环 | PrimeIdeal (0 ℤ) | ℤ 无零因子，所以 ab = 0 蕴含 a = 0 或 b = 0。 | 已证引理 |
| 非零素理想的极大性 `nonzeroMax` | k ≠ 0, PrimeIdeal (k ℤ) | MaximalIdeal (k ℤ) | 在主理想整环中，设非零素理想 (k) 包含于 (d)。写 k = dr，由素性得 d 或 r 在 (k) 中。前者使两个理想相等，后者由 k ≠ 0 消去 k 得 d 可逆。故不存在严格更大的真理想。 | 课本前提 |
| 极大理想是素理想 `maxPrime` | MaximalIdeal (k ℤ) | PrimeIdeal (k ℤ) | 在含幺交换环中，按极大理想取商得到域，因而得到整环。 | 课本前提 |
| 主理想的极大性与不可约元 `generator` | k ∈ ℕ | MaximalIdeal (k ℤ) ↔ Irreducible k | 在 ℤ 中，(k) ⊆ (d) 等价于 d 整除 k。对非零非单位 k，介于 (k) 与全环之间的真包含对应非平凡因子。另有 (0) ⊊ (2) ⊊ ℤ，而 (1) 等于全环。 | 课本前提 |
| 非负整数的不可约性与素性 `irreducible_iff` | n ∈ ℕ | Irreducible n ↔ Prime n | 对非负整数，非平凡因式分解与非平凡正因子等价。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
zeroPrime : PrimeIdeal (0 ℤ)
nonzeroMax : ∀ {k : Nat}, k ≠ 0 → PrimeIdeal (k ℤ) → MaximalIdeal (k ℤ)
maxPrime : ∀ {k : Nat}, MaximalIdeal (k ℤ) → PrimeIdeal (k ℤ)
generator : ∀ k, MaximalIdeal (k ℤ) ↔ Irreducible k
irreducible_iff : ∀ n, Irreducible n ↔ Prime n
```

</details>

### [2-2　极大理想与商域](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-2-2)

**极大理想**　I 是真理想，且任意严格包含 I 的理想都等于 R。

**商环**　在 R/I 中，a 与 b 的剩余类相等当且仅当 a − b ∈ I。

**域**　含幺交换环是域，当且仅当 1 ≠ 0 且每个非零元都可逆。

Maximal I 表示 I 极大，IsFieldQuotient I 表示 R/I 为域。I ⊊ J 表示 I 严格包含于 J。join I a 表示和理想 I + (a)，其中 (a) = {ab | b ∈ R}。

> 设 R 是含幺交换环，I 是 R 的理想。证明 I 是极大理想当且仅当商环 R/I 是域。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 极大理想的含一判据 `maxDef` | I 是 R 的理想 | Maximal I ↔ 1 ∉ I ∧ ∀ J ⊋ I, 1 ∈ J | 真理想 I 极大当且仅当每个严格包含 I 的理想都含 1。含 1 的理想等于全环。 | 已证引理 |
| 商环中非零元的逆元判据 `fieldDef` | I 是 R 的理想 | IsFieldQuotient I ↔ 1 ∉ I ∧ ∀ a ∉ I, ∃ b, 1 − ab ∈ I | 商环非平凡等价于 1 ∉ I。a 的剩余类非零等价于 a ∉ I，其逆元由 1 − ab ∈ I 刻画。 | 已证引理 |
| 添加理想外的元素 `adjoin` | a ∉ I | I ⊊ I + (a) | 理想 I + (a) 包含 I 和 a。若 a 不属于 I，这一包含严格。 | 课本前提 |
| 和理想的元素表示 `member` | a, x ∈ R | x ∈ I + (a) ↔ ∃ b ∈ R, x − ab ∈ I | x ∈ I + (a) 表示 x = i + ab，其中 i ∈ I。移项即得等价条件。 | 课本前提 |
| 严格包含与差集 `outside` | I ⊊ J | ∃ a, a ∈ J ∧ a ∉ I | 严格包含保证差集 J ∖ I 非空。 | 已证引理 |
| 理想吸收乘法 `absorb` | a ∈ J, b ∈ R | ab ∈ J | J 中的元素乘以任意环元素仍属于 J。 | 已证引理 |
| 由差与减数还原被减数 `restore` | I ⊊ J, x − y ∈ I, y ∈ J | x ∈ J | 由 I ⊆ J 有 x − y ∈ J。再在 J 内相加，得到 x = (x − y) + y ∈ J。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
maxDef : ∀ I : Ideal R, Maximal I ↔ 1 ∉ I ∧ ∀ J : Ideal R, I ⊊ J → 1 ∈ J
fieldDef : ∀ I : Ideal R, IsFieldQuotient I ↔ 1 ∉ I ∧ ∀ a : R, a ∉ I → ∃ b : R, 1 - a*b ∈ I
adjoin : ∀ {a : R}, a ∉ I → I ⊊ join I a
member : ∀ a x : R, x ∈ join I a ↔ ∃ b : R, x - a*b ∈ I
outside : ∀ {I J : Ideal R}, I ⊊ J → ∃ a, a ∈ J ∧ a ∉ I
absorb : ∀ {J : Ideal R} {a : R}, a ∈ J → ∀ b : R, a*b ∈ J
restore : ∀ {I J : Ideal R} {x y : R}, I ⊊ J → x-y ∈ I → y ∈ J → x ∈ J
```

</details>

### [2-3　多项式的求值同态](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-2-3)

**满环同态**　环同态保持加法、乘法与 1。满射要求每个 b ∈ F 都有原像。

**核与主理想**　ker φ = {p | φ(p) = 0}。主理想 (g) 由 g 的所有倍数组成，写作 principal g。

**包含关系**　若 (L) ⊆ J 且 J 是真理想，则写作 ProperOver isIdeal J L。这里的包含允许相等。

P 表示 F[X]，ev 表示 φ，C b 是常数多项式 b，L = X − a。Maximal L 与 FieldQuotient L 分别表示 (L) 极大与 F[X]/(L) 是域。

> 设 F 为域，a ∈ F，定义 φ : F[X] → F，φ(p) = p(a)。
>
> ① 证明 φ 是满环同态。
>
> ② 求 ker φ。
>
> ③ 证明 (X − a) 是极大理想。
>
> ④ 若 J 是包含 (X − a) 的真理想，证明 J = (X − a)。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 和的求值公式 `evalAdd` | p,q ∈ F[X] | (p+q)(a) = p(a) + q(a) | 代入 a 与多项式加法相容。 | 课本前提 |
| 积的求值公式 `evalMul` | p,q ∈ F[X] | (pq)(a) = p(a)q(a) | 代入 a 与多项式乘法相容。 | 课本前提 |
| 单位多项式的值 `evalOne` | a ∈ F | ev 1 = 1 | 常数多项式 1 在任意点的值为 1。 | 课本前提 |
| 常数多项式的值 `evalConst` | b ∈ F | ev (C b) = b | C b 是常数项为 b 的常数多项式。 | 课本前提 |
| 因式定理 `factor` | p ∈ F[X] | X − a ∣ p ↔ p(a) = 0 | p 除以 X − a 的余式是常数 p(a)，整除等价于余式为零。 | 课本前提 |
| 第一同构定理（引用已证同态） `byKernel` | RingHom ev, im ev = F, ker ev = (g) | FieldQuotient g | 把保加法、保乘法和保单位元合称 RingHom ev。再检查满射性和核，就能确定商环同构于 F。 | 已证引理 |
| 第一同构定理（逐条核对运算） `iso` | ev 是满环同态，ker ev = (g) | F[X]/(g) 同构于 F，故为域 | 满同态的定义域按核取商后同构于陪域。这里陪域 F 是域，同构保持域结构。 | 课本前提 |
| 极大理想与商域 `criterion` | g ∈ F[X] | Maximal g ↔ FieldQuotient g | 对 F[X] 的理想 (g)，极大性等价于商环是域。 | 2-2 的结论 |
| 极大理想的包含判据 `maxDef` | (g) 极大，(g) ⊆ J ⊊ F[X] | J = (g) | 若极大理想被一个真理想包含，则这两个理想相等。 | 课本前提 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
evalAdd : ∀ p q : P, ev (p + q) = ev p + ev q
evalMul : ∀ p q : P, ev (p * q) = ev p * ev q
evalOne : ev 1 = 1
evalConst : ∀ b : F, ev (C b) = b
factor : ∀ p : P, L ∣ p ↔ ev p = 0
byKernel : ∀ g : P, RingHom ev → (∀ b : F, ∃ p : P, ev p = b) → (∀ p : P, ev p = 0 ↔ g ∣ p) → FieldQuotient g
iso : ∀ g : P, (∀ p q : P, ev (p + q) = ev p + ev q) → (∀ p q : P, ev (p * q) = ev p * ev q) → ev 1 = 1 → (∀ b : F, ∃ p : P, ev p = b) → (∀ p : P, ev p = 0 ↔ g ∣ p) → FieldQuotient g
criterion : ∀ g : P, Maximal g ↔ FieldQuotient g
maxDef : ∀ {g : P}, Maximal g → ∀ {J : P → Prop}, ProperOver isIdeal J g → J = principal g
```

</details>

### [2-4　互素理想的积与交](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-2-4)

**理想的和**　I + J = {a + b | a ∈ I, b ∈ J}。I + J = R 称为 I 与 J 互素。

**理想的积**　IJ 是有限和 ∑ᵢ aᵢbᵢ 的全体，其中 aᵢ ∈ I，bᵢ ∈ J。空和为 0。

**理想的交**　x ∈ I ∩ J 当且仅当 x ∈ I 且 x ∈ J。

Lean 中 I ⋅ J 表示积理想，hSum 是 I + J = R 的逐元素表述。集合相等需要证明两个方向的包含关系。

> 设 R 是含幺交换环，I、J 是 R 的理想，且 I + J = R。证明 IJ = I ∩ J。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 有限和的包含判据 `productsSubset` | ∀ a ∈ I, ∀ b ∈ J, ab ∈ K | IJ ⊆ K | 理想 K 含 0 且对加法封闭。若每项乘积都属于 K，则空和属于 K，两个有限和的和也属于 K。由归纳法得到 IJ ⊆ K。 | 已证引理 |
| 交理想的定义 `memInter` | x ∈ R | x ∈ I ∩ J ↔ x ∈ I ∧ x ∈ J | 属于交理想须同时属于两个理想。 | 已证引理 |
| 理想吸收乘法 `absorb` | x ∈ K, y ∈ R | xy ∈ K | 若左因子已在 K 中，整个乘积也在 K 中。 | 已证引理 |
| 单项乘积属于积理想 `single` | a ∈ I, b ∈ J | ab ∈ IJ | 分别检查第一个因子属于 I、第二个因子属于 J。 | 已证引理 |
| 有限和相加 `sumProducts` | x, y ∈ IJ | x+y ∈ IJ | 两个有限和相加仍是有限和。 | 已证引理 |
| 乘法单位元 `mulOne` | x ∈ R | x · 1 = x | 乘以单位元不改变元素。 | 课本前提 |
| 乘法对加法的分配律 `dist` | x,a,b ∈ R | x(a+b) = xa+xb | 把和的乘积展开为两个乘积之和。 | 课本前提 |
| 乘法交换律 `comm` | a,b ∈ R | ab = ba | 交换环中的乘积可以交换因子。 | 课本前提 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
productsSubset : ∀ {I J K : Ideal R}, (∀ a b, a ∈ I → b ∈ J → a*b ∈ K) → ∀ x, x ∈ I ⋅ J → x ∈ K
memInter : ∀ I J : Ideal R, ∀ x : R, x ∈ I ∩ J ↔ x ∈ I ∧ x ∈ J
absorb : ∀ {K : Ideal R} {x : R}, x ∈ K → ∀ y : R, x*y ∈ K
single : ∀ {I J : Ideal R} {a b : R}, a ∈ I → b ∈ J → a*b ∈ I ⋅ J
sumProducts : ∀ {I J : Ideal R} {x y : R}, x ∈ I ⋅ J → y ∈ I ⋅ J → x+y ∈ I ⋅ J
mulOne : ∀ x : R, x * 1 = x
dist : ∀ x a b : R, x*(a+b) = x*a + x*b
comm : ∀ a b : R, a*b=b*a
```

</details>

## 3 · 同态与模

### [3-1　整数值求值同态的核](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-3-1)

**求值同态**　令 ev(p) = p(−2)，则 ev : ℤ[X] → ℤ 是环同态，I = ker ev。

**素理想与极大理想**　素理想对应商环为整环，极大理想对应商环为域。

**单位**　UnitZ z 表示存在整数 w 使 zw = 1。

P 表示 ℤ[X]，C z 表示常数多项式 z。QuotientIsoZ I 表示 ℤ[X]/I ≅ ℤ。DomainQuotient 与 FieldQuotient 分别表示商环为整环与域。

> 设 I = {p ∈ ℤ[X] | p(−2) = 0}。
>
> ① 证明 I 是素理想。
>
> ② 判断 I 是否为极大理想，并证明你的结论。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 常数多项式的值 `evalC` | z ∈ ℤ | ev (C z) = z | 常数多项式在 −2 处取值不变。 | 课本前提 |
| 环的第一同构定理 `firstIso` | 求值环同态是满射 | ℤ[X]/ker ev ≅ ℤ | 环同态的定义域按核取商同构于像。求值映射若满射，像就是 ℤ。 | 课本前提 |
| 整环性在同构下保持 `transfer` | ℤ[X]/J ≅ ℤ | DomainQuotient J | ℤ 无零因子且非平凡。同构把这两个性质传给商环。 | 课本前提 |
| 素理想与商整环 `primeTest` | J 是 ℤ[X] 的理想 | PrimeIdeal J ↔ DomainQuotient J | 商环中两个剩余类的积为零，等价于两个代表元的积属于 J。若 J 是真理想，商环非平凡。此时无零因子正好等价于 J 为素理想。 | 课本前提 |
| 极大理想与商域 `maxTest` | J 是 ℤ[X] 的理想 | Maximal J ↔ FieldQuotient J | 由 2-2，J 极大时商环的非零元都有逆元。反过来，商环为域时任何严格包含 J 的理想都含 1。 | 2-2 的结论 |
| 同构保持非零元的可逆性 `transferUnits` | ℤ[X]/J ≅ ℤ, FieldQuotient J | ∀ z ∈ ℤ, z ≠ 0 → UnitZ z | 若商环为域，且与 ℤ 同构，则每个非零整数都应可逆。 | 课本前提 |
| 非零非单位排除域 `notField` | ℤ[X]/J ≅ ℤ, ∃ z ∈ ℤ, z ≠ 0 ∧ ¬ UnitZ z | ¬ FieldQuotient J | 沿同构传递逆元。若 ℤ 中有一个非零元没有整数逆元，商环就不可能是域。 | 已证引理 |
| 整数的单位 `units` | z ∈ ℤ | UnitZ z ↔ z = 1 ∨ z = −1 | 若两个整数的乘积为 1，则两个因子的绝对值都等于 1。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
evalC : ∀ z : Int, ev (C z) = z
firstIso : (∀ z : Int, ∃ p : P, ev p = z) → QuotientIsoZ (ker ev)
transfer : ∀ {J}, QuotientIsoZ J → DomainQuotient J
primeTest : ∀ J, PrimeIdeal J ↔ DomainQuotient J
maxTest : ∀ J, Maximal J ↔ FieldQuotient J
transferUnits : ∀ J, QuotientIsoZ J → FieldQuotient J → ∀ z : Int, z ≠ 0 → UnitZ z
notField : ∀ J, QuotientIsoZ J → (∃ z : Int, z ≠ 0 ∧ ¬ UnitZ z) → ¬ FieldQuotient J
units : ∀ z : Int, UnitZ z ↔ z = 1 ∨ z = -1
```

</details>

### [3-2　ℤ/8ℤ 的子模与单性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-3-2)

**子模**　ℤ-模的子模就是加法子群。记 H d = {kd mod 8 | k ∈ ℤ}。

**单模**　非零模只有零子模与自身两个子模时称为单模。

M 表示子模的全体，size U 是 U 的阶。指标 d 取 8 的正因子。Fin 9 表示 0 至 8，↑i 是 i 的自然数值。

> 把 ℤ/8ℤ 看作 ℤ-模。
>
> ① 列出全部子模，并证明没有遗漏。
>
> ② 判断其中哪些是单模，并说明理由。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 循环群的子群分类 `classify` | U 是 ℤ/8ℤ 的子模 | ∃ d ∣ 8, U = H d | ℤ-子模就是加法子群。在 ℤ 中取子群的原像，它是包含 8ℤ 的子群 dℤ，因此 d 可取为 8 的正因子。再取模 8 的像即得到 H d。 | 课本前提 |
| 循环子模的阶 `order` | d ∣ 8 | \|H d\| = 8/d | d 的倍数模 8 后恰有 8/d 个不同的剩余类。 | 课本前提 |
| 有限循环整数模的单性 `simpleTest` | U 是 ℤ/8ℤ 的子模 | Simple U ↔ Prime (size U) | 阶为素数时没有非零真子群。阶为 1 是零模，合数阶时存在非零真子群。 | 课本前提 |
| 子模列举的完备性 `cover` | a,b,c,d 列尽正因子 | ∀ U : M, U = H a ∨ U = H b ∨ U = H c ∨ U = H d | 由循环群分类，只需核对给出的指标是否恰好列出 8 的正因子。正因子都在 1 至 8 之间。 | 已证引理 |
| 由子模的阶确定生成元 `identify` | \|U\| 为素数，k 是使 8/d 为素数的唯一正因子 | U = H k | 若 U 是素数阶，将 U 写成 H d 后必有 8/d 为素数。若这样的 d 只有 k，就有 U = H k。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
classify : ∀ U : M, ∃ d : Nat, d ∣ 8 ∧ U = H d
order : ∀ d : Nat, d ∣ 8 → size (H d) = 8 / d
simpleTest : ∀ U : M, Simple U ↔ Prime (size U)
cover : ∀ {a b c d : Nat}, (∀ i : Fin 9, i.val ∣ 8 ↔ i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d) → ∀ U : M, U = H a ∨ U = H b ∨ U = H c ∨ U = H d
identify : ∀ {U : M} {k : Nat}, Prime (size U) → (∀ i : Fin 9, i.val ∣ 8 → Prime (8 / i.val) → i.val = k) → U = H k
```

</details>

### [3-3　正则模的单性](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-3-3)

**正则模**　R 对自身的标量乘法就是环乘法。此时子模恰为理想。

**单模**　单模是非零且没有非零真子模的模。

**主理想**　(a) = {ab | b ∈ R}，在 Lean 中写作 principal a。

SimpleRegular R 表示正则模是单模。IsField R 表示 R 为域，即 1 ≠ 0 且每个非零元可逆。

> 设 R 是满足 1 ≠ 0 的含幺交换环。证明 R 作为 R-模是单模，当且仅当 R 是域。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 正则模的单性判据 `submodules` | 1 ≠ 0 | 每个非零理想都含 R 的全部元素 | R 非零。它的子模正是理想，所以单性等价于每个含非零元的理想都等于 R。 | 已证引理 |
| 域的逆元判据 `fieldDef` | 含幺交换环 R | 1 ≠ 0 ∧ ∀ a ≠ 0, ∃ b, ab = 1 | 非平凡含幺交换环是域，当且仅当它的每个非零元素可逆。 | 已证引理 |
| 域中非零元可逆 `inverses` | IsField R | ∀ a ≠ 0, ∃ b, ab = 1 | 从域的定义中提取乘法逆元的存在性。 | 已证引理 |
| 主理想的元素表示 `memPrincipal` | a,x ∈ R | x ∈ (a) ↔ ∃ b, ab = x | 主理想 (a) 是所有 ab 的集合。特别地，1 ∈ (a) 表示 a 有乘法逆元。 | 课本前提 |
| 乘法单位律 `mulOne` | a ∈ R | a·1 = a | 任何元素乘以 1 都不变。 | 课本前提 |
| 含 1 的理想是全环 `whole` | 1 ∈ J | ∀ x ∈ R, x ∈ J | 由 x = 1·x 及理想的吸收性可得任意 x 都在 J 中。 | 课本前提 |
| 理想的吸收性 `absorb` | x ∈ J, y ∈ R | xy ∈ J | 理想对乘以任意环元素封闭。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
submodules : SimpleRegular R ↔ ∀ J : Ideal R, (∃ z, z ∈ J ∧ z ≠ 0) → ∀ x, x ∈ J
fieldDef : IsField R ↔ (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → ∃ b, a*b=1
inverses : IsField R → ∀ a : R, a ≠ 0 → ∃ b, a*b = 1
memPrincipal : ∀ a x : R, x ∈ principal a ↔ ∃ b : R, a*b=x
mulOne : ∀ a : R, a*1=a
whole : ∀ {J : Ideal R}, (1 : R) ∈ J → ∀ x, x ∈ J
absorb : ∀ {J : Ideal R} {x : R}, x ∈ J → ∀ y : R, x*y ∈ J
```

</details>

### [3-4　Schur 引理](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-3-4)

**模同态**　映射 f 保持加法与数乘，即 f(x + y) = f(x) + f(y)，f(rx) = rf(x)。

**单模**　单模非零，且子模只有零子模和全模。

**核与像**　ker f = {x ∈ M | f(x) = 0}，im f = {y ∈ N | ∃ x ∈ M, f(x) = y}。

f = 0 表示 f 为零映射，image f 表示像，IsIso f 表示 f 是模同构。单射与满射分别用逐元素命题表示。

> 设 R 是含幺环，M、N 是单 R-模。若 f : M → N 是模同态，证明 f 是零映射或模同构。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 核是子模 `kernelSub` | f 是从 M 到 N 的模同态 | ker f 是 M 的子模 | 模同态的核对加法、取负和数乘封闭，且含零元。 | 课本前提 |
| 像是子模 `rangeSub` | f 是从 M 到 N 的模同态 | im f 是 N 的子模 | 像含 f(0) = 0。两个像的差是原像之差的像，像的数乘也是原像数乘的像，所以它对减法与数乘封闭。 | 课本前提 |
| 定义域的单性 `simpleM` | M 是单模，U 是 M 的子模 | U = {0} ∨ U = M | M 的每个子模都是零子模或 M 本身。 | 课本前提 |
| 陪域的单性 `simpleN` | N 是单模，V 是 N 的子模 | V = {0} ∨ V = N | N 的每个子模都是零子模或 N 本身。 | 课本前提 |
| 零核推出单射 `inject` | ker f = {0} | f 为单射 | 若 f(x) = f(y)，则 x − y 在核中。核为零时 x = y。 | 课本前提 |
| 双射模同态是同构 `bijective` | f 为单射且满射 | IsIso f | 分别证明单射与满射。逆映射由双射性确定并保持模运算。 | 课本前提 |
| 零映射的逐点判据 `zeroByValues` | ∀ x, g(x) = 0 | g = 0 | 两个函数相等只需它们在每个输入上的值相等。 | 已证引理 |
| 像的定义 `memImage` | y ∈ N | y ∈ im g ↔ ∃ x, g(x) = y | 要说明 y 在像中，需要给出它的一个原像。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
kernelSub : SubmoduleM (ker f)
rangeSub : SubmoduleN (image f)
simpleM : ∀ {U : M → Prop}, SubmoduleM U → (∀ x, x ∈ U → x = 0) ∨ (∀ x, x ∈ U)
simpleN : ∀ {V : N → Prop}, SubmoduleN V → (∀ y, y ∈ V → y = 0) ∨ (∀ y, y ∈ V)
inject : (∀ x, x ∈ ker f → x = 0) → ∀ x y, f x = f y → x = y
bijective : (∀ x y, f x = f y → x = y) → (∀ y, y ∈ image f) → IsIso f
zeroByValues : ∀ {g : M → N}, (∀ x, g x = 0) → g = 0
memImage : ∀ (g : M → N) (y : N), y ∈ image g ↔ ∃ z, g z = y
```

</details>

## 4 · 多项式与有限域

### [4-1　二元域上的不可约三次多项式](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-4-1)

**二元域**　F₂ = {0,1}，加法与乘法都按模 2 计算。

**不可约性**　域上的非常数多项式若不能分解成两个非常数因子的乘积，就称为不可约。

三次式的首项系数只能是 1。Cubic 表示系数三元组 (a,b,c)，对应 X³ + aX² + bX + c。eval p t 是 p(t)，Irreducible p 表示 p 不可约。

> 求 F₂[X] 中所有不可约三次多项式。验证每个候选不可约，且证明没有遗漏。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 三次多项式的根判据 `rootTest` | p = X³ + aX² + bX + c | Irreducible p ↔ p(0) ≠ 0 ∧ p(1) ≠ 0 | 可约三次式一定有一次因子。F₂ 只有两个元素，排除这两个根即得不可约性。 | 课本前提 |
| 零点处的常数项检验 `atZero` | p = X³ + aX² + bX + c | p(0) ≠ 0 ↔ c = 1 | 代入 0 后只剩 c，F₂ 唯一的非零元是 1。 | 已证引理 |
| 常数项为 1 时在 1 处求值 `atOne` | p = X³ + aX² + bX + 1 | p(1) ≠ 0 ↔ a ≠ b | 1 + a + b + 1 = a + b。特征为 2，故 a + b 非零当且仅当 a 与 b 不同。 | 已证引理 |
| 按有序对检验完备性 `twoPairs` | a ≠ b，所有 i ≠ j 时 (i,j,1) ∈ {p,q} | (a,b,1) = p ∨ (a,b,1) = q | 先验证 a ≠ b，再对 F₂ 中所有不同的 i、j 检查三元组是否在所选列表中。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
rootTest : ∀ p : Cubic, Irreducible p ↔ eval p 0 ≠ 0 ∧ eval p 1 ≠ 0
atZero : ∀ a b c : F₂, eval (a,b,c) 0 ≠ 0 ↔ c = 1
atOne : ∀ a b : F₂, eval (a,b,1) 1 ≠ 0 ↔ a ≠ b
twoPairs : ∀ {a b : F₂} {p q : Cubic}, a ≠ b → (∀ i j : F₂, i ≠ j → (i,j,1) = p ∨ (i,j,1) = q) → (a,b,1) = p ∨ (a,b,1) = q
```

</details>

### [4-2　多项式商环中的逆元](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-4-2)

**多项式商环**　令 m = X² + X + 1，E = F₂[X]/(m)，u 为 X 的剩余类。E 中 m(u) = 0。

**标准余式**　每个剩余类恰有一个形如 a + bX 的代表元，a,b ∈ F₂。这个代表元为零或次数小于 2。

**乘法逆元**　若 xy = 1，则 y 为 x 的乘法逆元。

在 F₂ = {0,1} 中，1 + 1 = 0。eval m t 表示 m(t)，size 表示 E 的元素个数。输入剩余类时用 u 表示 X 的类。

> 设 I = (X² + X + 1) ⊆ F₂[X]。
>
> ① 证明商环 E = F₂[X]/I 是域，并求其元素个数。
>
> ② 求 E 中每个非零元的乘法逆元。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 二次式的根判据 `rootTest` | p = X² + aX + b | Irreducible p ↔ p(0) ≠ 0 ∧ p(1) ≠ 0 | 域上的二次式可约必有一次因子，反之有根就有一次因子。F₂ 中只需检查 0 和 1。 | 课本前提 |
| 不可约多项式与商域 `quotField` | m 在 F₂[X] 中不可约 | IsField E | 域上的多项式环是主理想整环。不可约多项式生成极大理想，按极大理想取商得到域。 | 课本前提 |
| 由余式次数计算元素个数 `countQ` | q = 2, deg m = 2 | \|E\| = 2² | 对 q 元域上的 d 次首一多项式，余式的 d 个系数各有 q 种选法，且不同余式的剩余类不同。本题 q = d = 2。 | 课本前提 |
| 次数小于二的标准余式 `normalForm` | x ∈ E | x ∈ {0,1,u,u+1} | 每个元素唯一写成 a + bu，a,b ∈ F₂。分别取两个系数的所有可能值。 | 已证引理 |
| 模多项式给出的关系 `reduceSquare` | u² + u + 1 = 0 | u² + u = 1 | m(u) = 0，所以 u² + u = −1。商环的特征是 2，因而 −1 = 1。 | 已证引理 |
| 左乘单位元 `oneMul` | x ∈ E | 1 · x = x | 左乘 1 保持元素不变。 | 已证引理 |
| 右乘单位元 `mulOne` | x ∈ E | x · 1 = x | 右乘 1 保持元素不变。 | 已证引理 |
| 乘法分配律 `dist` | x,y,z ∈ E | x(y+z)=xy+xz | 把左因子分别乘到和的两项上。 | 已证引理 |
| 乘法交换律 `commute` | x,y ∈ E | xy=yx | F₂[X] 是交换环，商环中仍可交换因子。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
rootTest : ∀ p : Quadratic, Irreducible p ↔ eval p 0 ≠ 0 ∧ eval p 1 ≠ 0
quotField : Irreducible m → IsField E
countQ : size = 2 ^ 2
normalForm : ∀ x : E, x = 0 ∨ x = 1 ∨ x = u ∨ x = u + 1
reduceSquare : u*u + u = 1
oneMul : ∀ x : E, 1*x=x
mulOne : ∀ x : E, x*1=x
dist : ∀ x y z : E, x*(y+z)=x*y+x*z
commute : ∀ x y : E, x*y=y*x
```

</details>

### [4-3　三次多项式与商域的代表元](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-4-3)

**Eisenstein 判别法**　对首一整系数多项式，若素数 ℓ 整除所有非首项系数，且 ℓ² 不整除常数项，则多项式在 ℚ 上不可约。

**商域的代表元**　记 E = ℚ[X]/(p)，π(f) = f + (p)。若两个多项式之差是 p 的倍数，它们在 E 中相等。

P 表示 ℚ[X]，C a 表示常数多项式 a。deg 表示次数。不可约多项式生成极大理想，故第一问完成后可知 E 是域。

> 设 p(X) = X³ − 2。
>
> ① 证明 p 在 ℚ[X] 中不可约。
>
> ② 证明商域 ℚ[X]/(p) 中任意元素均可表示为 a + bX + cX² 的剩余类，其中 a,b,c ∈ ℚ。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| Eisenstein 判别法与 Gauss 引理 `eisenstein` | Prime ℓ, ℓ ∤ 1, ℓ ∣ 0, ℓ ∣ 2, ℓ² ∤ 2 | Irreducible p | 本原整系数多项式若存在素数 ℓ 不整除首项系数、整除其他每个系数且 ℓ² 不整除常数项，则在 ℚ 上不可约。本题为首一式，两个零系数给出同一条件，整除 −2 与整除 2 等价。 | 课本前提 |
| 商映射的满射性 `representative` | z ∈ E | ∃ f ∈ ℚ[X], z = π(f) | 商环的每个元素按定义都是某个多项式的剩余类。 | 课本前提 |
| 多项式带余除法 `division` | f ∈ ℚ[X], deg p = 3 | f = qp + r, r = 0 ∨ deg r < 3 | 在域上的多项式环中，除以非零多项式 p 得到商 q 与余式 r。若 r ≠ 0，则 deg r < deg p。此处 deg p = 3。 | 课本前提 |
| 模多项式的倍数在商中为零 `reduceMod` | q,r ∈ ℚ[X] | π(qp+r) = π(r) | 两个多项式之差属于理想 (p)，它们的剩余类就相等。这里差为 qp。 | 课本前提 |
| 次数小于三的系数展开 `coeffs` | r = 0 ∨ deg r < 3 | ∃ a,b,c ∈ ℚ, r = a + bX + cX² | 次数小于三时，三次及以上各项系数全为零。零多项式也可取三个系数全为零。 | 课本前提 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
eisenstein : (∃ ℓ : Nat, Prime ℓ ∧ ¬ ℓ ∣ 1 ∧ ℓ ∣ 0 ∧ ℓ ∣ 2 ∧ ¬ ℓ*ℓ ∣ 2) → Irreducible p
representative : ∀ z : E, ∃ f : P, z = π f
division : ∀ f : P, ∃ q r : P, f = q*p + r ∧ (r = 0 ∨ deg r < 3)
reduceMod : ∀ q r : P, π (q*p+r) = π r
coeffs : ∀ r : P, (r = 0 ∨ deg r < 3) → ∃ a b c : ℚ, r = C a + C b * X + C c * (X * X)
```

</details>

### [4-4　有限域上的线性因子分解](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-4-4)

**根与首一性**　g(a) = 0 时称 a 为 g 的根。最高次项系数为 1 的多项式称为首一多项式。

**有限域的乘法群**　F 中非零元在乘法下构成群 Fˣ，其阶为 q − 1。

P 表示 F[X]，product 表示 ∏ₐ∈F (X − a)。Monic g 表示 g 首一，deg g 表示次数，ev g a 表示 g(a)。

> 设有限域 F 的阶为 q。证明在 F[X] 中有 X^q − X = ∏ₐ∈F (X − a)。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 首一多项式的根分解 `splitRoots` | g 首一，deg g = q，F 中每个元素都是 g 的根 | g = ∏ₐ∈F (X − a) | 若首一 q 次多项式在 F 的 q 个元素上都为零，则每个不同的一次因子 X − a 都整除它。因子两两互素，乘积仍整除它。两边同次且首一，故相等。 | 课本前提 |
| 有限域至少有两个元素 `cardMin` | q = \|F\| | 1 < q | 域中 0 ≠ 1，所以这两个元素已经互异。 | 课本前提 |
| 从大于 1 推出正性 `positive` | 1 < q | 0 < q | 由 0 < 1 和 1 < q 的传递性得到 0 < q。 | 已证引理 |
| 低次项不改变首一性 `monicDiff` | d > 1 | Monic (Xᵈ − X) | d > 1 时减去 X 不改变 Xᵈ 的最高次项系数 1。 | 课本前提 |
| 不同次数多项式之差的次数 `degreeDiff` | d > 1 | deg (Xᵈ − X) = d | 两项次数不同时，最高次项不能抵消，差的次数为较大者。 | 课本前提 |
| 差的求值 `evalSub` | g,h ∈ F[X], a ∈ F | (g − h)(a) = g(a) − h(a) | 求值是环同态，保持减法。 | 课本前提 |
| 幂的求值 `evalPow` | d ∈ ℕ, a ∈ F | (gᵈ)(a) = g(a)ᵈ | 求值保持乘法和单位元，因而保持自然数次幂。 | 课本前提 |
| 不定元的求值 `evalX` | a ∈ F | ev X a = a | 将 a 代入一次多项式 X，结果为 a。 | 课本前提 |
| 差为零的判据 `subZero` | a,b ∈ F | a − b = 0 ↔ a = b | 在加法群中，等式两边同加 b 可消去 −b。 | 课本前提 |
| 零的正整数次幂 `zeroPow` | 0 < d | 0ᵈ = 0 | 正指数保证乘积中至少有一个因子是 0。 | 课本前提 |
| 乘法群的 Lagrange 定理 `lagrange` | a ∈ F, a ≠ 0 | a^(q−1) = 1 | 非零元组成 q − 1 阶群。元素的阶整除群的阶，因此非零元的 q − 1 次幂为 1。零元不属于这个群。 | 课本前提 |
| 正整数幂递推 `powerStep` | q = \|F\| > 0 | a^q = a^(q−1) · a | 因 q > 0，q = (q − 1) + 1。按乘法幂的定义提取一个因子。 | 课本前提 |
| 左乘单位元 `oneMul` | a ∈ F | 1 · a = a | 左乘乘法单位元保持该元素不变。 | 课本前提 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
splitRoots : ∀ g : P, Monic g → deg g = q → (∀ a : F, ev g a = 0) → g = product
cardMin : 1 < q
positive : ∀ {q : Nat}, 1 < q → 0 < q
monicDiff : ∀ {d : Nat}, 1 < d → Monic (X^d - X)
degreeDiff : ∀ {d : Nat}, 1 < d → deg (X^d - X) = d
evalSub : ∀ (g h : P) (a : F), ev (g - h) a = ev g a - ev h a
evalPow : ∀ (g : P) (d : Nat) (a : F), ev (g^d) a = (ev g a)^d
evalX : ∀ a : F, ev X a = a
subZero : ∀ a b : F, a-b=0 ↔ a=b
zeroPow : ∀ {d : Nat}, 0 < d → (0 : F)^d = 0
lagrange : ∀ a : F, a ≠ 0 → a^(q-1) = 1
powerStep : ∀ a : F, a^q = a^(q-1)*a
oneMul : ∀ a : F, 1*a=a
```

</details>

## 5 · 域扩张与自同构

### [5-1　极小多项式与整除](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-5-1)

**代数元与极小多项式**　如果某个非零的 F 系数多项式在 u 处取零，则 u 在 F 上代数。其中次数最小的首一多项式称为 u 的极小多项式。

**多项式的整除**　m ∣ f 表示存在 q ∈ F[X] 使 f = m · q。

P 表示 F[X]。ev g 表示将 u 代入 g 得到的域元素 g(u)。g = 0 表示 g 是零多项式，ev g = 0 只表示 u 是它的一个根。

> 设 E 是域 F 的扩域，u ∈ E 在 F 上代数，m 是 u 在 F 上的极小多项式。给定 f ∈ F[X]，已知 f(u) = 0，证明 m 整除 f。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 域上多项式的带余除法 `division` | f,m ∈ F[X], m ≠ 0 | ∃ q,r ∈ F[X], f = mq + r, r ≠ 0 → deg r < deg m | 以非零多项式 m 除 f。反复消去最高次项，最后得到的余式或者是零，或者次数严格小于除式的次数。只在余式非零时比较次数。 | 课本前提 |
| 和的求值 `evalAdd` | x,y ∈ F[X] | (x + y)(u) = x(u) + y(u) | 将 u 代入和式，可以分别求值再相加。 | 课本前提 |
| 积的求值 `evalMul` | x,y ∈ F[X] | (xy)(u) = x(u)y(u) | 将 u 代入乘积，可以分别求值再相乘。 | 课本前提 |
| 零乘任意元素 `zeroMul` | x ∈ E | 0 · x = 0 | 这里的 0 是求值所在的扩域 E 的零元。 | 课本前提 |
| 域中左加零 `zeroAdd` | x ∈ E | 0 + x = x | 求值后，扩域中的零元加任何元素都得到该元素。 | 课本前提 |
| 多项式右加零 `addZero` | g ∈ F[X] | g + 0 = g | 多项式每个系数加 0 都不变。 | 课本前提 |
| 极小多项式的次数下界 `minimal` | g ∈ F[X], g ≠ 0, g(u) = 0 | deg m ≤ deg g | 极小多项式在所有以 u 为根的非零多项式中次数最小。首一条件用于规范化，不要求比较对象 g 首一。 | 课本前提 |
| 小于等于排除反向的严格不等式 `noSmaller` | a ≤ b | ¬ (b < a) | 若 b 不小于 a，同时又有 b < a，传递性将给出 a < a。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
division : ∀ f m : P, m ≠ 0 → ∃ q r : P, f = m*q+r ∧ (r ≠ 0 → deg r < deg m)
evalAdd : ∀ x y : P, ev (x+y) = ev x + ev y
evalMul : ∀ x y : P, ev (x*y) = ev x * ev y
zeroMul : ∀ x : E, 0*x = 0
zeroAdd : ∀ x : E, 0+x = x
addZero : ∀ g : P, g+0 = g
minimal : ∀ g : P, g ≠ 0 → ev g = 0 → deg m ≤ deg g
noSmaller : ∀ {a b : Nat}, a ≤ b → ¬ b < a
```

</details>

### [5-2　素数次扩张的生成元](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-5-2)

**扩张次数**　若 K ⊆ L，记 [L:K] 为 L 作为 K 上向量空间的维数。

**单扩域 F(u)**　F(u) 是 E 中包含 F 和 u 的最小子域。若 F(u) = E，就称 u 是这个扩张的生成元。

gen u 表示 F(u)。d L K 表示 [L:K]，第一个位置填扩域，第二个位置填底域。Prime 表示自然数是素数。

> 设 F ⊆ E，[E:F] = p，且 p 是素数。任取 u ∈ E 且 u ∉ F，证明 E = F(u)。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 有限扩张的塔式公式 `tower` | x ∈ E, F ⊆ F(x) ⊆ E, [E:F] < ∞ | [E:F] = [E:F(x)] · [F(x):F] | 若 F ⊆ L ⊆ E 且 [E:F] 有限，取 E 在 L 上的一组基与 L 在 F 上的一组基。两组基向量的两两乘积构成 E 在 F 上的一组基。本题取 L = F(x)。 | 课本前提 |
| 素数的两因子分解 `factors` | a,b ∈ ℕ, Prime (a · b) | a = 1 ∨ b = 1 | 若 ab 是素数，正因子 a 只能为 1 或 ab。后一种情况下消去正因子 a 就得到 b = 1。 | 已证引理 |
| 次数为一的扩张等于中间域 `topOne` | x ∈ E, [E:F(x)] = 1 | E = F(x) | 若 E 在 F(x) 上是一维的，非零元素 1 就是一组基。E 的每个元素都是 1 的 F(x) 倍，因而属于 F(x)。 | 课本前提 |
| 次数为一的中间域等于底域 `baseOne` | [F(x):F] = 1 | F(x) = F | 把一维扩张的结论用于 F ⊆ F(x)。若次数为一，每个元素都是 1 的 F 倍。 | 课本前提 |
| 生成域包含生成元 `generator` | x 在 F 的扩域中 | x ∈ F(x) | 按定义，F(x) 是同时包含 F 和元素 x 的最小子域。 | 课本前提 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
tower : ∀ {x : Elem}, x ∈ E → d E F = d E (gen x) * d (gen x) F
factors : ∀ {a b : Nat}, Prime (a*b) → a = 1 ∨ b = 1
topOne : ∀ {x : Elem}, x ∈ E → d E (gen x) = 1 → E = gen x
baseOne : ∀ {x : Elem}, d (gen x) F = 1 → gen x = F
generator : ∀ x : Elem, x ∈ gen x
```

</details>

### [5-3　实立方根生成的两个扩张](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-5-3)

**单扩域与幂基**　若 α 的极小多项式次数为 n，则 1, α, …, αⁿ⁻¹ 构成 ℚ(α) 在 ℚ 上的一组基。任何元素都可唯一地写成这些幂的有理线性组合。

**坐标与有理数**　在幂基中，coeff x 记 x 展开式中 α 的有理系数。C r 表示把有理数 r 看作 E 中的元素。x 属于 ℚ 就是说存在 r ∈ ℚ 满足 x = C r。

d K 表示 [K:ℚ]，gen x 表示 ℚ(x)，A 表示 E 中元素的类型。ev p α 表示 p(α)，Prime n 表示 n 是素数。α*α 就是 α²。

> 令 α = ∛2，E = ℚ(α)，p(X) = X³ − 2。
>
> ① 求 [ℚ(α):ℚ]，并验证这个次数是素数。
>
> ② 求 [ℚ(α + α²):ℚ]。先判断 α + α² 是否生成 E，并用这个判断说明你的答案。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| X³ − 2 在 ℚ 上不可约 `cubic` | p = X³ − 2 | p 在 ℚ 上不可约 | 取素数 2。它不整除首项系数 1，整除两个零系数与 −2，而 4 不整除 −2。由 Eisenstein 判别法得结论。 | 4-3 的结论 |
| 不可约多项式的根生成的扩张 `degreeRoot` | E = ℚ(α), Irreducible p, p(α) = 0 | [E:ℚ] = deg p | 若 α 是首一不可约多项式 p 的根，则 p 是其极小多项式。次数小于 deg p 的幂构成 ℚ(α) 的一组 ℚ 基，所以扩张次数是 deg p。 | 课本前提 |
| 多项式 X³ − 2 的次数 `cubicDegree` | p = X³ − 2 | deg p = 3 | 最高次非零项是 X³，系数为 1。 | 课本前提 |
| 素数次扩张中的生成元 `primeExtension` | x ∈ E, Prime ([E:ℚ]), x ∉ ℚ | E = ℚ(x) | 取底域 ℚ。由塔式公式，中间域 ℚ(x) 只能是 ℚ 或 E。若 x 不属于 ℚ，就只剩下后一种可能。这里 A 是 E 中元素的类型。 | 5-2 的结论 |
| 相等元素的坐标相同 `takeCoeff` | x = y | coeff x = coeff y | 对等式两边取同一个坐标。这里选幂基 (1, α, α²) 中 α 的系数。 | 已证引理 |
| 和的坐标逐项相加 `coordSum` | x,y ∈ E | coeff (x+y) = coeff x + coeff y | 在固定的基下，相加时同一个基向量的两个系数相加。 | 课本前提 |
| 基向量在自身方向的系数 `coordA` | 幂基 (1, α, α²) | coeff α = 1 | α = 0·1 + 1·α + 0·α²。 | 课本前提 |
| α² 在 α 方向的系数 `coordSquare` | 幂基 (1, α, α²) | coeff (α·α) = 0 | α² = 0·1 + 0·α + 1·α²。 | 课本前提 |
| 有理数在 α 方向的系数 `coordRat` | r ∈ ℚ | coeff (C r) = 0 | 将有理数 r 视为 E 中的元素，r = r·1 + 0·α + 0·α²。 | 课本前提 |
| 有理数右加零 `addZero` | x ∈ ℚ | x + 0 = x | 有理数在加法下以 0 为单位元。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
cubic : Irreducible p
degreeRoot : Irreducible p → ev p α = 0 → d E = deg p
cubicDegree : deg p = 3
primeExtension : ∀ {x : A}, Prime (d E) → (¬ ∃ r : ℚ, x = C r) → E = gen x
takeCoeff : ∀ {x y : A}, x = y → coeff x = coeff y
coordSum : ∀ x y : A, coeff (x+y) = coeff x + coeff y
coordA : coeff α = 1
coordSquare : coeff (α*α) = 0
coordRat : ∀ r : ℚ, coeff (C r) = 0
addZero : ∀ x : ℚ, x + 0 = x
```

</details>

### [5-4　整系数多项式环的自同构](https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=ring-5-4)

**环自同构**　环到自身的同态称为环自同态。双射的环自同态称为环自同构，所有自同构在映射复合下构成群。

**复合与双侧逆**　g ∘ f 先作用 f，再作用 g。若 g ∘ f 和 f ∘ g 都是恒等映射 id，则 g 是 f 的逆。

**矩阵群与同构**　M 由所有 T(a,b) 组成，其中 a = ±1，b ∈ ℤ，运算是通常的矩阵乘法。两个群之间保持乘法的双射称为群同构。

P 表示 ℤ[X]，C z 表示常数多项式 z。Aut σ、Endo σ 分别表示 σ 是环自同构、环自同态。S a b 与 T a b 分别表示代入与矩阵。MatrixIso Aut S 表示题中指定的对应是群同构。

> 记 S(a,b) 为代入 f(X) ↦ f(aX + b)，记 T(a,b) 为两行分别为 (a,0)、(b,1) 的矩阵。
>
> ① 证明 ℤ[X] 的每个环自同构 σ 固定所有整数。
>
> ② 证明 σ(X) = aX + b，其中 a = ±1，b ∈ ℤ，并说明 σ = S(a,b)。
>
> ③ 计算 S(c,d) ∘ S(a,b)，与 T(c,d)T(a,b) 比较。再求出 a = ±1 时 S(a,b) 的双侧逆。
>
> ④ 证明 a = ±1 时 S(a,b) 都是自同构。
>
> ⑤ 证明 S(a,b) ↦ T(a,b) 给出自同构群与矩阵群 M 的同构。

| 定理 | 条件 | 结论 | 理由 | 来源 |
|---|---|---|---|---|
| 整数嵌入保持加一 `constStep` | z ∈ ℤ | C(z + 1) = C(z) + C(1) | 常数多项式按常数项相加，负整数也满足这个递推等式。 | 课本前提 |
| 加法消去律 `addCancel` | x + z = y + z | x = y | 等式两边同减去 z。 | 课本前提 |
| 由加法和 1 确定整数上的取值 `onInts` | σ(x + y) = σ(x) + σ(y), σ(1) = 1 | ∀ z ∈ ℤ, σ(z) = z | 在 ℤ[X] 中，若加法映射固定 1，则固定 n 与固定 n + 1 等价。向前用保加法，向后用加法消去律。从 1 出发就能得到全部正、负整数与 0。 | 已证引理 |
| 环自同构保持加法 `mapAdd` | σ ∈ Aut(ℤ[X]) | σ(x + y) = σ(x) + σ(y) | 环自同构首先是环同态，因而保持每一对元素的和。 | 课本前提 |
| 环自同构固定单位元 `mapOne` | σ ∈ Aut(ℤ[X]) | σ(1) = 1 | 由乘法相容，σ(1) 乘像中的任何元素都不改变它。又因 σ 满射，σ(1) 就是全环的单位元。 | 课本前提 |
| 互逆代入的次数乘积 `degreeProduct` | σ 是自同构，所有自同构都固定整数 | ∃ d ∈ ℕ, deg(σ(X)) · d = 1 | σ 与逆映射都固定整数，故它们在多项式上的作用是把 X 替换为各自的像。两个像都非常数，否则复合不可能得到 X。整环上非常数多项式复合的次数相乘。取 d 为逆映射下 X 的像的次数。 | 课本前提 |
| 自然数乘积为一 `factorOne` | a,b ∈ ℕ, a · b = 1 | a = 1 | 两个自然数乘积为 1 时，每个因子都是 1。 | 已证引理 |
| 一次整系数多项式的形式 `linear` | p ∈ ℤ[X], deg p = 1 | ∃ a,b ∈ ℤ, p = aX + b | 次数为一时，只有一次项和常数项可能非零。两个系数都是整数。 | 课本前提 |
| 比较逆代入后的一次项 `inverseSlope` | σ 可逆，逆映射固定整数，σ(X) = aX + b | ∃ c ∈ ℤ, a · c = 1 | 对 σ(X) = aX + b 施加 σ⁻¹。逆映射固定 a 和 b，得到 X = aσ⁻¹(X) + b。若 c 是 σ⁻¹(X) 的一次项系数，比较 X 的系数可得 ac = 1。 | 课本前提 |
| 整数环的单位 `intUnit` | a ∈ ℤ, ∃ c ∈ ℤ, ac = 1 | a = 1 ∨ a = −1 | 若 a 有整数逆元，则它的绝对值是 1 的正因子，所以只能为 1。 | 已证引理 |
| 由系数和 X 的像确定同态 `determined` | σ 是固定整数的自同构，σ(X) = aX + b | ∀ f, σ(f) = f(aX + b) | 逐项看多项式。固定系数并保持乘法就确定了每个单项式的像，保持加法又确定了它们的和。 | 课本前提 |
| 在 X 上检验两次代入 `compTest` | S(c,d)(aX + b) = iX + j | S(c,d) ∘ S(a,b) = S(i,j) | 两边作为代入同态都固定整数，故只须比较 X 的像。先做右边的 S(a,b)，再由 S(c,d) 替换所得多项式中的 X。 | 课本前提 |
| 一次多项式的代入 `subLinear` | a,b,c,d ∈ ℤ | S(c,d)(aX + b) = a(cX + d) + b | 只替换多项式中的 X，保留原来的整数系数。 | 课本前提 |
| 分配律与合并常数项 `expand` | a,b,c,d ∈ ℤ | a(cX + d) + b = acX + (ad + b) | 先乘开括号，再分别收集一次项和常数项。 | 课本前提 |
| 正负一的平方 `signSquare` | a = 1 ∨ a = −1 | a² = 1 | 两个可能值的平方都等于 1。 | 已证引理 |
| 整数与相反数相加 `addNeg` | x ∈ ℤ | x + (−x) = 0 | 一个整数与其相反数之和为零。 | 已证引理 |
| 平方为一时的乘法与相反数 `cancelShift` | a,b ∈ ℤ, a² = 1 | a·(−(ab)) + b = 0 | 乘法结合律给出 a·(−(ab)) = −((aa)b)。用 aa = 1 后就得到 −b。 | 已证引理 |
| 把 X 代为自身 `identity` | 1·X + 0 = X | S(1,0) = id | 1·X + 0 = X，每个多项式都保持不变。 | 课本前提 |
| 整数乘法交换律 `mulComm` | a,b ∈ ℤ | ab = ba | 整数相乘可以交换两个因子的次序。 | 已证引理 |
| 三角矩阵的乘法 `matrixProduct` | a,b,c,d ∈ ℤ | T(a,b)T(c,d) = T(ac,bc + d) | 把左矩阵的两行分别与右矩阵的第一列相乘，得到 ac 和 bc + d。第二列还是 (0,1)。本关将矩阵乘法和整数乘法交换律登记为化简规则。 | 已证引理 |
| 多项式代入保持环运算 `endo` | a,b ∈ ℤ | S(a,b) 是环自同态 | 将同一多项式代入 X，保持和、积和 1。代入式有整数系数，所以像仍在 ℤ[X]。 | 课本前提 |
| 有双侧逆的环自同态是自同构 `inverseTest` | Endo f, ∃ g = S(c,d), f ∘ g = g ∘ f = id | Aut f | 左逆保证单射，右逆保证满射。双射的环自同态就是自同构。这里从代入中寻找逆映射。 | 课本前提 |
| 由 X 的像唯一确定两个系数 `unique` | S(a,b) = S(c,d) | a = c ∧ b = d | 在 X 上比较两个相等的代入映射，得到 aX + b = cX + d。多项式相等要求对应系数相等。 | 课本前提 |
| 从唯一表示与乘法相容得到群同构 `buildIso` | 自同构的分类、代入的可逆性、系数唯一、复合与乘法相容 | Aut(ℤ[X]) ≅ M | 每个自同构可写成指定的代入，系数唯一使选出的矩阵良定义。每个允许的矩阵都对应自同构，反向代入给出逆映射。最后核对复合的系数和矩阵乘积一致，就得到保持群运算的双射。 | 已证引理 |

<details>
<summary>查看本关的 Lean 公式</summary>

```lean
constStep : ∀ z : Int, C (z+1) = C z + C 1
addCancel : ∀ x y z : P, x+z = y+z → x = y
onInts : ∀ {σ : P → P}, (∀ x y : P, σ (x+y) = σ x + σ y) → σ (C 1) = C 1 → ∀ z : Int, σ (C z) = C z
mapAdd : ∀ {σ : P → P}, Aut σ → ∀ x y : P, σ (x+y) = σ x + σ y
mapOne : ∀ {σ : P → P}, Aut σ → σ (C 1) = C 1
degreeProduct : ∀ {σ : P → P}, Aut σ → (∀ (σ : P → P) (hs : Aut σ) (z : Int), σ (C z) = C z) → ∃ d : Nat, deg (σ X) * d = 1
factorOne : ∀ {a b : Nat}, a*b = 1 → a = 1
linear : ∀ {p : P}, deg p = 1 → ∃ a b : Int, p = C a * X + C b
inverseSlope : ∀ {σ : P → P} {a b : Int}, Aut σ → (∀ (σ : P → P) (hs : Aut σ) (z : Int), σ (C z) = C z) → σ X = C a * X + C b → ∃ c : Int, a*c = 1
intUnit : ∀ {a : Int}, (∃ c : Int, a*c = 1) → a = 1 ∨ a = -1
determined : ∀ {σ : P → P} {a b : Int}, Aut σ → (∀ (σ : P → P) (hs : Aut σ) (z : Int), σ (C z) = C z) → σ X = C a * X + C b → σ = S a b
compTest : ∀ {a b c d i j : Int}, S c d (C a * X + C b) = C i * X + C j → S c d ∘ S a b = S i j
subLinear : ∀ a b c d : Int, S c d (C a * X + C b) = C a * (C c * X + C d) + C b
expand : ∀ a b c d : Int, C a * (C c * X + C d) + C b = C (a*c) * X + C (a*d+b)
signSquare : ∀ {a : Int}, (a = 1 ∨ a = -1) → a*a = 1
addNeg : ∀ x : Int, x + -x = 0
cancelShift : ∀ {a : Int} (b : Int), a*a = 1 → a * -(a*b) + b = 0
identity : S 1 0 = id
mulComm : ∀ a b : Int, a*b = b*a
matrixProduct : ∀ a b c d : Int, T a b * T c d = T (a*c) (b*c+d)
endo : ∀ a b : Int, Endo (S a b)
inverseTest : ∀ {f : P → P}, Endo f → (∃ c d : Int, f ∘ S c d = id ∧ S c d ∘ f = id) → Aut f
unique : ∀ a b c d : Int, S a b = S c d → a = c ∧ b = d
buildIso : (∀ (σ : P → P) (hs : Aut σ), ∃ a b : Int, (a = 1 ∨ a = -1) ∧ σ = S a b) → (∀ (a b : Int) (ha : a = 1 ∨ a = -1), Aut (S a b)) → (∀ a b c d : Int, S a b = S c d → a = c ∧ b = d) → (∀ a b c d : Int, S c d ∘ S a b = S (a*c) (a*d+b)) → MatrixIso Aut S
```

</details>
