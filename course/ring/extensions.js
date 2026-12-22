import {lesson,induction} from './lesson.js';

export const extensions = [
lesson('5-1','极小多项式','The minimal polynomial',
'设 u 是域 F 上的代数元，m 是它的极小多项式。任取 f∈F[x]，若 f(u)=0，证明 m 整除 f。',
'Let u be algebraic over F with minimal polynomial m. Prove that m divides every polynomial f over F satisfying f(u)=0.',
'如果余式非零，它的次数需要同时满足哪些条件？','What two degree inequalities would a nonzero remainder satisfy?',
'(P E : Type) [Add P] [Mul P] [OfNat P 0] [Add E] [Mul E] [OfNat E 0] (m f : P) (ev : P → E) (deg : P → Nat) (hm : ev m=0) (hf : ev f=0)',
`division : ∃ q r, f=m*q+r ∧ (r=0 ∨ deg r < deg m) # 多项式除法算法
evalAdd : ∀ a b, ev (a+b)=ev a+ev b # 求值保持加法
evalMul : ∀ a b, ev (a*b)=ev a*ev b # 求值保持乘法
zeroMul : ∀ x : E, 0*x=0 # 零吸收乘法
zeroAdd : ∀ x : E, 0+x=x # 左加法单位律
addZero : ∀ x : P, x+0=x # 右加法单位律
minimal : ∀ r, r≠0 → ev r=0 → deg m ≤ deg r # 非零零化多项式的次数不小于极小多项式的次数
incompatible : ∀ {a b : Nat}, a < b → b ≤ a → False # 严格小于排除反向不等式`,
'∃ q, f=m*q',
`obtain ⟨q,r,h,hr⟩ := division
use q
rw [h,evalAdd,evalMul,hm,zeroMul,zeroAdd] at hf
by_cases hz : r=0
rw [h,hz,addZero]
apply False.elim
obtain he | lt := hr
exact hz he
apply incompatible lt
exact minimal r hz hf`,'',{witnessType:'Polynomial'}),
lesson('5-2','素数次扩张','Prime degree extensions',
'设 E 是 F 的扩域，扩张次数 [E:F] 是素数。任取 E 中不属于 F 的元素 u，证明只把 u 加入 F 就能生成整个 E，即 F(u)=E。',
'Suppose E is an extension of F of prime degree. Prove that every element u of E outside F generates the whole extension, so E=F(u).',
'将 p 分成两个整数因子。哪一个因子不可能是 1？','Factor the prime using the tower law. Which factor cannot be one?',
'(Field Elem : Type) (F L E : Field) (mem : Elem → Field → Prop) (u : Elem) (d rel : Field → Nat) (p : Nat) (prime : Nat → Prop) (hp : prime p) (degree : d E=p) (outside : ¬ mem u F)',
`tower : d E = rel L * d L # 中间域 L 的塔式公式
factors : ∀ a b, prime (a*b) → a=1 ∨ b=1 # 素数乘积的因子
baseOne : d L=1 → L=F # 对底域次数为一即为底域
topOne : rel L=1 → E=L # 相对次数为一则扩张平凡
generator : mem u L # 生成域含其生成元`,
'E=L',
`rw [← degree,tower] at hp
obtain h | h := factors _ _ hp
apply topOne
exact h
apply False.elim
apply outside
rw [← baseOne h]
exact generator`),
lesson('5-3','两个扩张次数','Two extension degrees',
'取 α 为 2 的实立方根。分别求出 ℚ(α) 和 ℚ(α+α²) 在 ℚ 上的扩张次数，并说明理由。',
'Let α be the real cube root of 2. Determine and justify the degrees of ℚ(α) and ℚ(α+α²) over ℚ.',
'看 α+α² 在基 (1,α,α²) 下的第二个坐标。','Look at the coefficient of α in the power basis.',
'(Field Elem : Type) [Add Elem] [Mul Elem] (E L : Field) (d : Field → Nat) (a : Elem) (irr : Prop) (rational : Elem → Prop) (coeff : Elem → Int) (generated : Elem → Field)',
`cubic : irr # 4-3 中 x³−2 在有理数域上不可约
degreeRoot : irr → d E=3 # 不可约三次式的根生成三次扩张
coordSum : ∀ x y, coeff (x+y)=coeff x+coeff y # 基坐标对加法线性
coordA : coeff a=1 # 幂基中 α 的第二坐标
coordSquare : coeff (a*a)=0 # 幂基中 α² 的第二坐标
coordBase : ∀ x, rational x → coeff x=0 # 有理数只在常数项有非零坐标
primeExtension : ∀ x, d E=3 → ¬ rational x → E=generated x # 5-2 用于三次扩张 E 中的任意非有理元素
genL : L=generated (a+a*a) # 第二个单扩域的定义`,
'd E=3 ∧ d L=3',
`have he := degreeRoot cubic
apply And.intro
exact he
rw [genL]
apply Eq.trans _ he
apply congrArg d
apply Eq.symm
apply primeExtension
exact he
intro h
have hc := coordBase _ h
rw [coordSum,coordA,coordSquare] at hc
exact Int.one_ne_zero hc`),
lesson('5-4','整系数多项式环的自同构','Automorphisms of ℤ[x]',
'设 σ 是整数系数多项式环 ℤ[x] 的自同构。\n① 证明 σ 固定每个整数。\n② 证明 σ(x)=ax+b，其中 a=±1，b 是整数，并推出 σ(f)=f(ax+b)。\n③ 反过来，证明每个这样的代入 S(a,b) 都是自同构。\n④ 将 S(a,b) 对应到两行为 (a,0)、(b,1) 的矩阵。证明这给出了自同构群与这些矩阵在乘法下组成的群之间的同构。\n⑤ 写出 S(a,b) 的逆，并计算先做 S(a,b)、再做 S(c,d) 后得到的代入。',
'Let σ be an automorphism of ℤ[x].\n1. Prove that σ fixes every integer.\n2. Show σ(x)=ax+b with a=±1 and b an integer, and deduce σ(f)=f(ax+b).\n3. Prove each such substitution S(a,b) is an automorphism.\n4. Show that sending it to the matrix with rows (a,0) and (b,1) gives a group isomorphism under matrix multiplication.\n5. Find the inverse and compute S(c,d) ∘ S(a,b).',
'先对自然数归纳，再处理负数。用逆映射迫使次数为一。复合时要把后一个代入式代进前一个多项式。','Induct on natural constants, then use negatives. Compare degrees with the inverse. Check composition on x.',
'(P : Type) [Add P] [Mul P] [Neg P] (C : Int → P) (X : P) (aut ringMap : (P → P) → Prop) (S : Int → Int → P → P) (deg : P → Nat) (σ : P → P) (hs : aut σ)',
`fixZero : σ (C 0)=C 0 # 环同态保零
nextInt : ∀ n : Nat, C (Int.ofNat (n+1)) = C (Int.ofNat n)+C 1 # 自然数嵌入递推
fixOne : σ (C 1)=C 1 # 满射环同态保单位
mapAdd : ∀ x y, σ (x+y)=σ x+σ y # 同态保加法
mapNeg : ∀ x, σ (-x)= -σ x # 同态保负元
negInt : ∀ n : Nat, C (Int.negSucc n)= -C (Int.ofNat (n+1)) # 整数负后继的表示
signCases : ∀ z : Int, (∃ n, z=Int.ofNat n) ∨ (∃ n, z=Int.negSucc n) # 整数分类
degreeProduct : aut σ → (∀ z, σ (C z)=C z) → ∃ d, deg (σ X)*d=1 # 代入次数乘法用于 σ 与逆映射，复合在 X 上次数为一
factorOne : ∀ m n : Nat, m*n=1 → m=1 # 自然数乘积为一
linear : ∀ p, deg p=1 → ∃ a b, p=C a*X+C b # 一次多项式的系数表示
inverseSlope : ∀ a b, aut σ → (∀ z, σ (C z)=C z) → σ X=C a*X+C b → ∃ c : Int, a*c=1 # 将逆映射代入一次式，比较 x 的系数
integerUnits : ∀ a c : Int, a*c=1 → a*a=1 # 整数的可逆元恰为 ±1
determined : ∀ a b, (∀ z, σ (C z)=C z) → σ X=C a*X+C b → σ=S a b # 多项式环同态由系数与不定元的像决定
endo : ∀ a b, ringMap (S a b) # 多项式代入是环同态
inverseTest : ∀ f g, ringMap f → f ∘ g=id → g ∘ f=id → aut f # 有双侧逆的环同态为自同构
compTest : ∀ a b c d i j, S c d (C a*X+C b)=C i*X+C j → S c d ∘ S a b = S i j # 代入复合在不定元上的值决定整个映射
subLinear : ∀ a b c d, S c d (C a*X+C b)=C a*(C c*X+C d)+C b # 代入保持系数、加法、乘法
expand : ∀ a b c d, C a*(C c*X+C d)+C b=C (a*c)*X+C (a*d+b) # 分配律与合并常数项
identity : S 1 0=id # 代入 x 得恒等映射
cancelR : ∀ a b : Int, a*a=1 → a*(-(a*b))+b=0 # 分配律与相反数
cancelL : ∀ a b : Int, a*b + -(a*b)=0 # 相反数之和为零
unique : ∀ a b c d, S a b=S c d → a=c ∧ b=d # 比较作用于 x 后的两个系数
mulComm : ∀ a c : Int, a*c=c*a # 整数乘法交换律`,
'(∀ z, σ (C z)=C z) ∧ (∃ a b, a*a=1 ∧ σ X=C a*X+C b ∧ σ=S a b) ∧ (∀ a b, a*a=1 → aut (S a b)) ∧ ((∀ a b c d, S a b=S c d → a=c ∧ b=d) ∧ (∀ a b c d, S a b ∘ S c d=S (a*c) (b*c+d))) ∧ (∀ a b, a*a=1 → S a b ∘ S a (-(a*b))=id ∧ S a (-(a*b)) ∘ S a b=id) ∧ ∀ a b c d, S c d ∘ S a b=S (a*c) (a*d+b)',
`apply establish (∀ n : Nat, σ (C (Int.ofNat n))=C (Int.ofNat n))
intro n
induction n with k ih
exact fixZero
rw [nextInt,mapAdd,ih,fixOne]
intro natFix
apply establish (∀ z, σ (C z)=C z)
intro z
obtain h | h := signCases z
obtain ⟨n,hn⟩ := h
rw [hn,natFix]
obtain ⟨n,hn⟩ := h
rw [hn,negInt,mapNeg,natFix]
intro fixed
apply And.intro fixed
apply And.intro
obtain ⟨d,hd⟩ := degreeProduct hs fixed
obtain ⟨a,b,hx⟩ := linear _ (factorOne _ _ hd)
obtain ⟨c,hc⟩ := inverseSlope a b hs fixed hx
use a
use b
apply And.intro
exact integerUnits a c hc
apply And.intro
exact hx
exact determined a b fixed hx
apply establish (∀ a b c d, S c d ∘ S a b=S (a*c) (a*d+b))
intro a b c d
apply compTest
rw [subLinear,expand]
intro composeX
apply establish (∀ a b, a*a=1 → S a b ∘ S a (-(a*b))=id ∧ S a (-(a*b)) ∘ S a b=id)
intro a b ha
apply And.intro
rw [composeX,ha,cancelL,identity]
rw [composeX,ha,cancelR a b ha,identity]
intro inv
apply And.intro
intro a b ha
apply inverseTest _ (S a (-(a*b)))
exact endo a b
exact (inv a b ha).1
exact (inv a b ha).2
apply And.intro
apply And.intro unique
intro a b c d
rw [composeX,mulComm c a,mulComm c b]
exact ⟨inv,composeX⟩`,induction + `

theorem establish (A : Prop) {B : Prop} (proof : A) (next : A → B) : B := next proof`,{witnessType:'Int'}),
];
