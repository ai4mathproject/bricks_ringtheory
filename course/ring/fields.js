import {lesson} from './lesson.js';

export const fields = [
lesson('4-1','二元域上的三次式','Cubics over the binary field',
'在只有 0 和 1 的域 ℤ₂ 上，三次多项式都可以写成 x³+ax²+bx+c。找出所有使它不可约的系数组合，并说明为什么没有遗漏。',
'Over the field with two elements, find all irreducible cubics x³+ax²+bx+c. Prove the list is complete. Lean encodes 0 and 1 as false and true.',
'常数项由 0 处的值确定。在 1 处代入时，哪些项相消？','Use the constant term first, then cancel equal terms at 1.',
'(irr : Bool → Bool → Bool → Prop) (a b c : Bool)',
`rootTest : ∀ i j k, irr i j k ↔ k = true ∧ xor (xor (xor true i) j) k = true # 二、三次多项式不可约当且仅当无根，异或为模二加法
cancel : ∀ i j, xor (xor (xor true i) j) true = xor i j # 模二加法中两个 1 抵消
xorOne : ∀ i j, xor i j = true ↔ (i=false ∧ j=true) ∨ (i=true ∧ j=false) # 两位相加为一的真值表`,
'irr a b c ↔ (a=false ∧ b=true ∧ c=true) ∨ (a=true ∧ b=false ∧ c=true)',
`rw [rootTest]
apply Iff.intro
intro h
obtain ⟨hc,hv⟩ := h
rw [hc,cancel,xorOne] at hv
obtain p | q := hv
apply Or.inl
exact ⟨p.1,p.2,hc⟩
apply Or.inr
exact ⟨q.1,q.2,hc⟩
intro h
obtain p | q := h
rw [p.1,p.2.1,p.2.2]
decide
rw [q.1,q.2.1,q.2.2]
decide`),
lesson('4-2','四元域中的逆元','Inverses in the four-element field',
'在二元域 ℤ₂ 上，把多项式按 x²+x+1 取余。\n① 证明商环 ℤ₂[x]/(x²+x+1) 是域，并求出它的元素个数。\n② 列出所有非零元，分别求出乘法逆元，并验证乘积为 1。',
'Work over the field with two elements. Prove that the quotient by x²+x+1 is a field and count its elements. List the nonzero elements and find and verify each inverse.',
'将 u(u+1) 展开，再用模多项式给出的关系。','Expand u(u+1) and reduce using the modulus.',
'(E : Type) [Add E] [Mul E] [OfNat E 0] [OfNat E 1] (u v : E) (fieldQ irr : Prop) (size : Nat) (hv : v=u+1)',
`noRoots : (0*0+0+1)%2 ≠ 0 → (1*1+1+1)%2 ≠ 0 → irr # 二次式无根则不可约
quotField : irr → fieldQ # 域上按不可约多项式取商得到域
countQ : size = 2^2 # q 元域上按 d 次首一式取商有 qᵈ 个余式
normalForm : ∀ x : E, x=0 ∨ x=1 ∨ x=u ∨ x=v # 次数低于二的余式，系数各有两种
modulus : u*u+u = 1 # 模多项式在商中为零且特征为二
oneMul : ∀ x : E, 1*x=x # 左单位律
mulOne : ∀ x : E, x*1=x # 右单位律
dist : ∀ x y z : E, x*(y+z)=x*y+x*z # 分配律
comm : ∀ x y : E, x*y=y*x # 交换律`,
'fieldQ ∧ size = 4 ∧ (∀ x : E, x ≠ 0 → x=1 ∨ x=u ∨ x=v) ∧ ∃ i j k : E, 1*i=1 ∧ u*j=1 ∧ v*k=1',
`apply And.intro
apply quotField
apply noRoots
decide
decide
apply And.intro
rw [countQ]
apply And.intro
intro x hx
obtain h | rest := normalForm x
exact False.elim (hx h)
exact rest
apply Exists.intro (1:E)
apply Exists.intro v
apply Exists.intro u
apply And.intro
exact oneMul 1
apply And.intro
rw [hv,dist,mulOne,modulus]
rw [comm v u,hv,dist,mulOne,modulus]`),
lesson('4-3','三次商域','A cubic quotient',
'证明 x³−2 在 ℚ[x] 中不可约。再证明每个有理系数多项式按 x³−2 取余后，都能写成 a+bx+cx²，其中 a、b、c 是有理数。',
'Prove that x³−2 is irreducible over ℚ. Show that each element of ℚ[x]/(x³−2) has a representative a+bx+cx² with rational coefficients.',
'先选素数 2。余式的次数严格小于 3，零多项式也允许。','Choose prime 2. The remainder has degree below three or is zero.',
'(P Q E : Type) [Add P] [Mul P] (p X : P) (C : Q → P) (cl : P → E) (irr : P → Prop) (small : P → Prop)',
`eisenstein : ∀ l : Nat, primeNat l → ¬ l ∣ 1 → l ∣ 0 → l ∣ 2 → ¬ l*l ∣ 2 → irr p # 对本题整系数首一多项式使用 Eisenstein 判别法和 Gauss 引理
primeTwo : primeNat 2 # 2 为素数
division : ∀ f, ∃ q r, f=q*p+r ∧ small r # 多项式带余除法，small 包含零余式
reduceMod : ∀ q r, cl (q*p+r) = cl r # 商映射消去模多项式的倍数
coeffs : ∀ r, small r → ∃ a b c, r=C a+C b*X+C c*(X*X) # 低于三次的多项式按系数展开`,
'irr p ∧ ∀ f, ∃ a b c, cl f = cl (C a+C b*X+C c*(X*X))',
`apply And.intro
apply eisenstein 2
exact primeTwo
decide
decide
decide
decide
intro f
obtain ⟨q,r,h,hr⟩ := division f
obtain ⟨a,b,c,hc⟩ := coeffs r hr
apply Exists.intro a
apply Exists.intro b
apply Exists.intro c
rw [h,reduceMod,hc]`,
'def primeNat (n : Nat) := 1 < n ∧ ∀ d, d ∣ n → d=1 ∨ d=n'),
lesson('4-4','有限域上的根','Roots over a finite field',
'设有限域 F 有 q 个元素。把每个元素 a 对应的因子 x−a 各乘一次，证明所得多项式恰好等于 x^q−x。',
'Let F be a finite field of size q. Prove that the product of x−a over all a in F is the polynomial x^q−x.',
'先按 a=0 分类。非零元在乘法群中，群的阶是 q−1。','Separate zero. For a nonzero element use the group of order q−1.',
'(F P : Type) [Mul F] [OfNat F 0] [OfNat F 1] (q : Nat) (pow : F → Nat → F) (p prod : P) (ev : P → F → F) (monic : P → Prop) (deg : P → Nat)',
`splitRoots : ∀ g, monic g → deg g = q → (∀ a, ev g a = 0) → g=prod # 首一 q 次多项式若有 q 个互异根，即为相应线性因子之积
leading : monic p # q 大于一，最高次项系数为一
degree : deg p = q # 两项次数不同取较大次数
root : ∀ a, ev p a = 0 ↔ pow a q = a # 求值保持幂与差
zeroPow : pow 0 q = 0 # 零的正整数次幂为零
lagrange : ∀ a, a ≠ 0 → pow a (q-1)=1 # 有限乘法群的 Lagrange 定理
powerStep : ∀ a, pow a q = pow a (q-1)*a # 正整数幂递推
oneMul : ∀ a : F, 1*a=a # 左单位律`,
'p=prod',
`apply splitRoots
exact leading
exact degree
intro a
apply (root a).mpr
by_cases h : a=0
rw [h]
exact zeroPow
rw [powerStep,lagrange a h,oneMul]`),
];
