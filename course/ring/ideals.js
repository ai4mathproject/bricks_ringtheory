import {lesson,induction} from './lesson.js';

export const ideals = [
lesson('2-1','整数环的理想','Ideals of the integers',
'设 n 是非负整数，nℤ 是所有 n 的整数倍组成的理想。分别找出哪些 n 使 nℤ 成为素理想，哪些使它成为极大理想。两种判断都要证明充分性和必要性。',
'For nonnegative n, classify the prime ideals and maximal ideals nℤ in ℤ. Prove both directions of each criterion, including the cases n=0 and n=1.',
'非零素理想在 PID 中极大。整数的单位只有 ±1。','In a PID nonzero prime ideals are maximal. Use the generator criterion.',
'(PI Max irreducible prime : Nat → Prop) (n : Nat)',
`zeroPrime : PI 0 # 整环的零理想为素理想
nonzeroMax : ∀ {k}, k ≠ 0 → PI k → Max k # 主理想整环的非零素理想极大
maxPrime : ∀ {k}, Max k → PI k # 含一交换环中极大理想为素理想
generator : ∀ k, Max k ↔ irreducible k # 非域 PID 的主理想极大当且仅当生成元不可约
integerIrred : ∀ k, irreducible k ↔ prime k # 非负整数在整数环不可约当且仅当为自然数素数`,
'(PI n ↔ n = 0 ∨ prime n) ∧ (Max n ↔ prime n)',
`have criterion : Max n ↔ prime n := (generator n).trans (integerIrred n)
apply And.intro
apply Iff.intro
intro h
by_cases hz : n = 0
apply Or.inl
exact hz
apply Or.inr
apply criterion.mp
apply nonzeroMax hz
exact h
intro h
obtain hz | hp := h
rw [hz]
exact zeroPrime
apply maxPrime
exact criterion.mpr hp
exact criterion`),
lesson('2-2','极大理想与商域','Maximal ideals and fields',
'设 I 是含单位元的交换环 R 的理想。证明 I 是极大理想当且仅当 R/I 是域。两个方向都要证明。',
'Let I be an ideal of a commutative ring R with identity. Prove in both directions that I is maximal if and only if R/I is a field.',
'正向考察 I+(a)。反向从 J 中取 I 外的元素 a，再用它在商中的逆元。','Use I+(a) forward. In reverse lift an inverse of an element outside I.',
'(R : Type) [Mul R] [Sub R] [OfNat R 1] (I : R → Prop) (proper maximal fieldQ : Prop) (larger : (R → Prop) → Prop) (joinI : R → R → Prop)',
`maxDef : maximal ↔ proper ∧ ∀ J, larger J → J 1 # 极大理想的定义与含一判据
fieldDef : fieldQ ↔ proper ∧ ∀ a, ¬ I a → ∃ b, I (1-a*b) # 商环的非平凡性和非零元可逆的代表元形式
adjoin : ∀ {a}, ¬ I a → larger (joinI a) # 添加理想外的元素后严格增大
member : ∀ a x, joinI a x ↔ ∃ b, I (x-a*b) # 和理想 I+(a) 的元素表示
outside : ∀ {J}, larger J → ∃ a, J a ∧ ¬ I a # 严格包含给出差集元素
absorb : ∀ {J a} (b : R), larger J → J a → J (a*b) # 理想的吸收性
restore : ∀ {J x y}, larger J → I (x-y) → J y → J x # 包含关系及理想的加法封闭`,
'maximal ↔ fieldQ',
`apply Iff.intro
intro hm
obtain ⟨hp,top⟩ := maxDef.mp hm
apply fieldDef.mpr
apply And.intro
exact hp
intro a ha
apply (member a 1).mp
apply top
exact adjoin ha
intro hf
obtain ⟨hp,inv⟩ := fieldDef.mp hf
apply maxDef.mpr
apply And.intro
exact hp
intro J hj
obtain ⟨a,ha,hi⟩ := outside hj
obtain ⟨b,hb⟩ := inv a hi
apply restore hj hb
exact absorb b hj ha`),
lesson('2-3','求值映射','Evaluation at a point',
'固定域 F 中的元素 a，把 F[x] 中每个多项式 f 送到 f(a)。\n① 证明这个映射是满的环同态，并求出它的核。\n② 证明由 x−a 生成的理想是极大理想，并说明为什么包含它的真理想只能等于它。',
'For a in a field F, evaluate f in F[x] at a. Prove this is a surjective ring homomorphism and find its kernel. Show (x−a) is maximal and every proper ideal containing it equals it.',
'满射选常数多项式。余式定理确定核，再用第一同构定理。','Choose a constant preimage. Use the remainder theorem and the first isomorphism theorem.',
'(P F : Type) [Add P] [Mul P] [OfNat P 1] [Add F] [Mul F] [OfNat F 1] [OfNat F 0] (ev : P → F) (C : F → P) (L : P) (dvd : P → P → Prop) (maximal fieldQ : P → Prop) (over : P → (P → Prop) → Prop)',
`evalAdd : ∀ p q, ev (p+q) = ev p + ev q # 代入保持和
evalMul : ∀ p q, ev (p*q) = ev p * ev q # 代入保持积
evalOne : ev 1 = 1 # 常数一求值
evalConst : ∀ b, ev (C b) = b # 常数多项式求值
factor : ∀ p, dvd L p ↔ ev p = 0 # 因式定理
iso : ∀ g, (∀ p q, ev (p+q) = ev p + ev q) → (∀ p q, ev (p*q) = ev p * ev q) → ev 1 = 1 → (∀ b, ∃ p, ev p = b) → (∀ p, ev p = 0 ↔ dvd g p) → fieldQ g # 满同态到域时，按核取商由第一同构定理得到域
criterion : ∀ g, maximal g ↔ fieldQ g # 2-2 商域判据
maxDef : ∀ g, maximal g → ∀ J, over g J → J = dvd g # 极大理想没有更大的真理想`,
'((∀ p q, ev (p+q) = ev p + ev q) ∧ (∀ p q, ev (p*q) = ev p * ev q) ∧ ev 1 = 1 ∧ (∀ b, ∃ p, ev p = b)) ∧ (∀ p, ev p = 0 ↔ dvd L p) ∧ maximal L ∧ ∀ J, over L J → J = dvd L',
`have surj : ∀ b, ∃ p, ev p = b := fun b => ⟨C b,evalConst b⟩
have ker : ∀ p, ev p = 0 ↔ dvd L p := fun p => (factor p).symm
have hf := iso L evalAdd evalMul evalOne surj ker
have hm := (criterion L).mpr hf
apply And.intro
exact ⟨evalAdd,evalMul,evalOne,surj⟩
apply And.intro
exact ker
apply And.intro
exact hm
apply maxDef
exact hm`),
lesson('2-4','互素理想的积与交','Comaximal ideals',
'在含单位元的交换环 R 中，理想 I、J 满足 I+J=R。证明 IJ=I∩J。也就是说，既要证明每个乘积的有限和同时属于两个理想，也要把交中的每个元素写成这样的和。',
'Let I and J be ideals of a commutative unital ring R with I+J=R. Prove IJ=I∩J in both directions, remembering that IJ consists of finite sums of products.',
'反向将 x 写成 x*a+x*b。第一项需要交换两个因子的顺序。','Write x as x*a+x*b. Commute the first product.',
'(R : Type) [Mul R] [Add R] [OfNat R 0] [OfNat R 1] (I J IJ : R → Prop) (decomp : ∃ a b, I a ∧ J b ∧ a+b=1)',
`finiteSum : ∀ x, IJ x → ∃ (s u v : Nat → R) (n : Nat), s n = x ∧ s 0 = 0 ∧ (∀ k, s (k+1) = s k + u k * v k) ∧ (∀ k, I (u k)) ∧ (∀ k, J (v k)) # 用零补齐的有限和表示
zeroBoth : I 0 ∧ J 0 # 两理想都含零
addBoth : ∀ {x y}, (I x ∧ J x) → (I y ∧ J y) → (I (x+y) ∧ J (x+y)) # 交理想对加法封闭
absorbI : ∀ {x y}, I x → I (x*y) # I 的吸收性
absorbJ : ∀ {x y}, J y → J (x*y) # J 的吸收性
mulMem : ∀ {x y}, I x → J y → IJ (x*y) # 单个乘积属于积理想
addIJ : ∀ {x y}, IJ x → IJ y → IJ (x+y) # 积理想加法封闭
mulOne : ∀ x : R, x*1=x # 右单位律
dist : ∀ x a b : R, x*(a+b)=x*a+x*b # 分配律
comm : ∀ a b : R, a*b=b*a # 乘法交换律`,
'∀ x, IJ x ↔ I x ∧ J x',
`intro x
apply Iff.intro
intro hx
obtain ⟨s,u,v,n,hx,h0,hs,hu,hv⟩ := finiteSum x hx
rw [← hx]
clear hx
induction n with k ih
rw [h0]
exact zeroBoth
rw [hs]
apply addBoth
exact ih
apply And.intro
exact absorbI (hu k)
exact absorbJ (hv k)
intro h
obtain ⟨a,b,ha,hb,hab⟩ := decomp
rw [← mulOne x,← hab,dist,comm x a]
apply addIJ
apply mulMem
exact ha
exact h.2
apply mulMem
exact h.1
exact hb`,induction),
];
