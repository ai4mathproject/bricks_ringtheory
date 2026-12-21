// Match a hypothesis by type, independently of its local name.
export const conditions = {
  "0-3": {
    "R → Prop": "判断元素是否属于理想 I",
    "I s": "s∈I",
    "I t": "t∈I"
  },
  "0-4": {
    "Q ∧ (P ∨ ¬P)": "Q 成立，且 P 或 ¬P 成立",
    "¬P": "P 不成立",
    "P": "P 成立",
    "Q": "Q 成立"
  },
  "0-5": {
    "I (S k)": "归纳假设：前 k 项之和属于 I",
    "∀ (k : Nat), I (t k)": "各项都属于 I",
    "∀ k, I (t k)": "各项都属于 I"
  },
  "1-1": {
    "0 < n": "n 是正整数",
    "0 < 0": "零小于零，不可能成立",
    "0 = 0": "等式两边已相同",
    "n < n": "一个数不可能小于自身",
    "∀ (x : R), 0 • x = (0,0)": "任意元素的零倍都是零",
    "n • (1, 0) = (0, 0)": "将 (1,0) 代入全称假设得到的等式",
    "n = 0": "比较第一项，得到 n 等于零",
    "∀ (x : R), n • x = (0,0)": "每个元素加 n 次都得到零",
    "∀ x : R, n • x = (0,0)": "每个元素加 n 次都得到零",
    "∀ x, n • x = (0,0)": "每个元素加 n 次都得到零"
  },
  "1-2": {
    "∃ a b, x = g a b": "x 是高斯整数",
    "∃ a b, y = g a b": "y 是高斯整数",
    "x = g a b": "x = a+bi",
    "y = g c d": "y = c+di"
  },
  "1-3": {
    "z = 0": "z = 0",
    "unit z": "z 可逆",
    "z = a * b": "z = ab",
    "prime (N a * N b)": "N(a)·N(b) 是素数",
    "N a = 1": "N(a) = 1",
    "N b = 1": "N(b) = 1",
    "prime (N z)": "N(z) 是素数"
  },
  "1-4": {
    "dy D x": "x∈S",
    "dy D y": "y∈S",
    "x = D a k": "x = a/2ᵏ",
    "y = D b l": "y = b/2ˡ",
    "3 * x = 1": "3x = 1",
    "x = D m k": "x = m/2ᵏ",
    "3 * D m k = 1": "3·(m/2ᵏ) = 1",
    "D b 0 ≠ 0": "整数 b 不为零",
    "q = D a 0 / D b 0": "q = a/b"
  },
  "2-1": {
    "Max n ↔ prime n": "nℤ 极大当且仅当 n 为素数",
    "PI n": "nℤ 是素理想",
    "n = 0": "n = 0",
    "¬n = 0": "n ≠ 0",
    "n = 0 ∨ prime n": "n 是 0 或素数",
    "prime n": "n 是素数"
  },
  "2-2": {
    "maximal": "I 是极大理想",
    "proper": "I 是真理想",
    "∀ (J : R → Prop), larger J → J 1": "严格包含 I 的理想都含 1",
    "¬I a": "a∉I",
    "fieldQ": "R/I 是域",
    "∀ (a : R), ¬I a → ∃ b, I (1 - a * b)": "若 a∉I，就能取 b 使 1−ab∈I",
    "larger J": "J 严格包含 I",
    "J a": "a∈J",
    "I (1 - a * b)": "1−ab∈I"
  },
  "2-3": {
    "∀ (b : F), ∃ p, ev p = b": "求值映射是满射",
    "∀ (p : P), ev p = 0 ↔ dvd L p": "p(a)=0 当且仅当 x−a 整除 p",
    "fieldQ L": "按 (x−a) 取商得到域",
    "maximal L": "(x−a) 是极大理想"
  },
  "2-4": {
    "IJ x": "x∈IJ",
    "s n = x": "前 n 项和为 x",
    "s 0 = 0": "空和为 0",
    "∀ (k : Nat), s (k + 1) = s k + u k * v k": "s(k+1) = s(k)+u(k)v(k)",
    "∀ (k : Nat), I (u k)": "每个 u(k) 都属于 I",
    "∀ (k : Nat), J (v k)": "每个 v(k) 都属于 J",
    "I (s k) ∧ J (s k)": "归纳假设：s(k)∈I∩J",
    "I x ∧ J x": "x∈I∩J",
    "I a": "a∈I",
    "J b": "b∈J",
    "a + b = 1": "a+b = 1",
    "∃ a b, I a ∧ J b ∧ a + b = 1": "可以选 a∈I、b∈J，使 a+b=1"
  },
  "3-1": {
    "iso fun p => ev p = 0": "ℤ[x]/I 与 ℤ 同构",
    "maximal fun p => ev p = 0": "I 是极大理想",
    "field fun p => ev p = 0": "ℤ[x]/I 是域",
    "2 ≠ 0": "2 ≠ 0",
    "2 * m = 1": "2m = 1",
    "¬(2 = 1 ∨ 2 = -1)": "2 既不是 1 也不是 −1"
  },
  "3-2": {
    "d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8": "d 是 1、2、4、8 之一",
    "U = H d": "U 由 d 的剩余类生成",
    "d = 1": "d=1",
    "d = 2": "d=2",
    "d = 4": "d=4",
    "d = 8": "d=8"
  },
  "3-3": {
    "simple": "R 是单模",
    "a ≠ 0": "a ≠ 0",
    "fieldR": "R 是域",
    "ideal I": "I 是理想",
    "I a": "a∈I",
    "a * b = 1": "ab = 1"
  },
  "3-4": {
    "f = fun x => 0": "f 为零映射",
    "¬f = fun x => 0": "f 不为零映射",
    "∀ (x : M), K f x → x = 0": "核中只有 0",
    "∀ (x : M), K f x": "每个元素都在核里",
    "∀ (y : N), im f y → y = 0": "像中只有 0",
    "∀ (y : N), im f y": "每个目标元素都在像里"
  },
  "4-1": {
    "c = true ∧ (true ^^ a ^^ b ^^ c) = true": "0 和 1 都不是根",
    "c = true": "c = 1",
    "(true ^^ a ^^ b ^^ c) = true": "1+a+b+c 在模 2 下为 1",
    "a = false ∧ b = true ∨ a = true ∧ b = false": "a 和 b 一个为 0，另一个为 1",
    "a = false ∧ b = true": "a=0，b=1",
    "a = true ∧ b = false": "a=1，b=0",
    "a = false ∧ b = true ∧ c = true ∨ a = true ∧ b = false ∧ c = true": "(a,b,c) 为 (0,1,1) 或 (1,0,1)",
    "a = false ∧ b = true ∧ c = true": "(a,b,c) = (0,1,1)",
    "a = true ∧ b = false ∧ c = true": "(a,b,c) = (1,0,1)"
  },
  "4-2": {
    "x ≠ 0": "x ≠ 0",
    "x = 0": "x = 0",
    "x = 1 ∨ x = u ∨ x = v": "x 是 1、u、u+1 之一",
    "v = u + 1": "v 是 u+1 的简写"
  },
  "4-3": {
    "f = q * p + r": "f = qp+r",
    "small r": "r 为零或次数小于 3",
    "r = C a + C b * X + C c * (X * X)": "r = a+bx+cx²"
  },
  "4-4": {
    "a = 0": "a = 0",
    "¬a = 0": "a ≠ 0"
  },
  "5-1": {
    "f = m * q + r": "f = mq+r",
    "r = 0 ∨ deg r < deg m": "r 为零或次数小于 m 的次数",
    "ev r = 0": "r(u) = 0",
    "r = 0": "r = 0",
    "¬r = 0": "r ≠ 0",
    "deg r < deg m": "r 的次数小于 m 的次数",
    "ev m = 0": "m(u)=0",
    "ev f = 0": "f(u)=0"
  },
  "5-2": {
    "prime (rel L * d L)": "[E:F(u)]·[F(u):F] 是素数",
    "rel L = 1": "[E:F(u)] = 1",
    "d L = 1": "[F(u):F] = 1",
    "prime p": "p 是素数",
    "d E = p": "[E:F] = p",
    "¬mem u F": "u 不属于 F"
  },
  "5-3": {
    "d E = 3": "[ℚ(α):ℚ] = 3",
    "rational (a + a * a)": "α+α² 是有理数",
    "coeff (a + a * a) = 0": "α+α² 中 α 的系数为零",
    "1 + 0 = 0": "1+0 = 0"
  },
  "5-4": {
    "σ (C (Int.ofNat k)) = C (Int.ofNat k)": "归纳假设：σ(k)=k",
    "∀ (n : Nat), σ (C (Int.ofNat n)) = C (Int.ofNat n)": "σ 固定所有自然数",
    "∃ n, z = Int.ofNat n": "z 是非负整数",
    "∃ n, z = Int.negSucc n": "z 是负整数",
    "z = Int.ofNat n": "z = n",
    "z = Int.negSucc n": "z = −(n+1)",
    "∀ (z : Int), σ (C z) = C z": "σ 固定所有整数",
    "deg (σ X) * d = 1": "σ(x) 的次数与 d 的积是 1",
    "σ X = C a * X + C b": "σ(x) = ax+b",
    "a * c = 1": "ac = 1",
    "∀ (a b c d : Int), S c d ∘ S a b = S (a * c) (a * d + b)": "S(c,d) ∘ S(a,b) = S(ac,ad+b)",
    "a * a = 1": "a² = 1",
    "∀ (a b : Int), a * a = 1 → S a b ∘ S a (-(a * b)) = id ∧ S a (-(a * b)) ∘ S a b = id": "S(a,−ab) 是 S(a,b) 的双侧逆",
    "aut σ": "σ 是 ℤ[x] 的自同构"
  },
  "0-1": {
    "P": "条件 P 成立"
  },
  "0-2": {
    "a + b = 1": "a+b = 1"
  }
};

// Context declarations whose meaning depends on their role in one exercise.
// Lean may group adjacent names of the same type on one line.
export const declarations = {
  '0-5': {'S t':'S 是前缀和，t 是数列'},
  '1-2': {g:'把整数 a、b 组成复数 a+bi'},
  '1-3': {N:'高斯范数',unit:'判断元素能否求逆',z:'待证不可约的高斯整数'},
  '1-4': {D:'把 m、k 组成分数 m/2ᵏ'},
  '2-1': {'PI Max irreducible prime':'依次判断素理想、极大理想、不可约元、素数'},
  '2-2': {'proper maximal fieldQ':'依次表示 I 是真理想、I 极大、商环是域',larger:'严格包含 I 的理想',joinI:'将 a 加入 I 得到的理想 I+(a)'},
  '2-3': {ev:'在 a 处求值',L:'多项式 x−a',dvd:'多项式整除关系','maximal fieldQ':'主理想极大和对应商环为域',over:'包含指定主理想的真理想'},
  '2-4': {'I J IJ':'两个理想 I、J 及它们的积','s u v':'前缀和 s 及各项的两个因子 u、v'},
  '3-1': {ev:'在 −2 处求值','iso domain field prime maximal':'商环与 ℤ 同构、为整环、为域，以及理想为素或极大'},
  '3-2': {H:'由一个剩余类生成的子模',simple:'判断是否为单模',size:'子模中的元素个数',U:'任取的子模'},
  '3-3': {'simple fieldR':'分别表示正则模为单模、环为域',ideal:'判断子集是否为理想'},
  '3-4': {f:'从 M 到 N 的模同态',subM:'判断是否为 M 的子模',subN:'判断是否为 N 的子模',iso:'判断模同态是否为同构'},
  '4-1': {irr:'用三个系数判断三次式是否不可约'},
  '4-2': {'u v':'x 和 x+1 的剩余类','fieldQ irr':'分别表示商环是域、模多项式不可约',size:'商环中的元素个数'},
  '4-3': {'p X':'多项式 x³−2 和不定元 x',cl:'取剩余类',irr:'判断多项式是否不可约',small:'零多项式或次数小于 3','irr small':'分别判断不可约性与能否作余式'},
  '4-4': {pow:'取幂','p prod':'x^q−x 和所有线性因子的乘积',ev:'在域元素处求值',monic:'判断最高次项系数是否为 1',q:'有限域中的元素个数'},
  '5-1': {'m f':'极小多项式与已知在 u 处为零的多项式',ev:'在 u 处求值'},
  '5-2': {'F L E':'底域 F、中间域 F(u) 和扩域 E',mem:'判断元素是否属于某个域','d rel':'中间域对 F 的次数和 E 对中间域的次数'},
  '5-3': {'E L':'由 α 和 α+α² 分别生成的域',d:'对 ℚ 的扩张次数',a:'2 的实立方根',irr:'x³−2 在 ℚ 上不可约',rational:'判断是否为有理数',coeff:'幂基中 α 的系数',generated:'由给定元素生成的单扩域'},
  '5-4': {X:'不定元 x','aut ringMap':'判断是否为自同构、是否为环同态',S:'把 x 换成 ax+b',σ:'给定的自同构'},
};

export const bindingTypes = {
  R:'环中的元素', G:'高斯整数', C:'复数', Q:'有理数', P:'多项式', F:'域中的元素',
  E:'扩环中的元素', M:'模中的元素', Elem:'扩域中的元素', Field:'域',
  Nat:'自然数', Int:'整数', Bool:'二元域中的系数', Prop:'命题', Type:'类型',
  'R→Prop':'用成员条件表示的子集','(C→Prop)→Prop':'判断是否构成子环',
  '(Q→Prop)→Prop':'判断是否构成子环','P→Nat':'多项式的次数',
  'Int→P':'整数对应的常数多项式','F→P':'域元素对应的常数多项式',
  'Q→P':'有理数对应的常数多项式','Nat→Prop':'判断自然数是否为素数',
};
