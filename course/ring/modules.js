import {lesson} from './lesson.js';

export const modules = [
lesson('3-1','整数值与素理想','Evaluation into the integers',
'在整数系数多项式环 ℤ[x] 中，令 I 为所有满足 f(−2)=0 的多项式组成的集合。证明 I 是素理想，再判断它是不是极大理想并说明理由。',
'Let I consist of all polynomials f in ℤ[x] with f(−2)=0. Prove I is a prime ideal. Is it maximal? Justify your answer.',
'比较整数环与域。先用常数多项式说明求值满射。','Prove surjectivity using constants. Is the target a field?',
'(P : Type) (ev : P → Int) (C : Int → P) (iso domain field prime maximal : (P → Prop) → Prop)',
`evalC : ∀ n, ev (C n) = n # 常数多项式在 −2 处取值不变
firstIso : (∀ n, ∃ p, ev p = n) → iso (fun p => ev p = 0) # 求值环同态满射时按核取商同构于整数环
transfer : ∀ {I}, iso I → domain I # 整数环为整环，同构保持整环性
unitTransfer : ∀ {I}, iso I → field I → ∀ n : Int, n ≠ 0 → ∃ m : Int, n*m=1 # 若商环是域，同构将逆元送到整数环
primeTest : ∀ I, prime I ↔ domain I # 商整环判据
maxTest : ∀ I, maximal I ↔ field I # 商域判据
intUnit : ∀ n m : Int, n*m=1 → n=1 ∨ n= -1 # 整数的可逆元只有 ±1`,
'prime (fun p => ev p = 0) ∧ ¬ maximal (fun p => ev p = 0)',
`have hi := firstIso (fun n => ⟨C n,evalC n⟩)
apply And.intro
apply (primeTest _).mpr
apply transfer
exact hi
intro hm
have hf := (maxTest _).mp hm
have hn : (2:Int) ≠ 0 := by decide
obtain ⟨m,h⟩ := unitTransfer hi hf 2 hn
have bad : ¬ ((2:Int)=1 ∨ (2:Int)= -1) := by decide
apply bad
exact intUnit 2 m h`),
lesson('3-2','八阶循环模','The cyclic module of order eight',
'把 ℤ/8ℤ 看作 ℤ 上的模。列出它的所有子模，说明没有遗漏，再逐一判断哪些是单模并给出理由。',
'View ℤ/8ℤ as a module over ℤ. List all submodules, show your list is complete and justify which ones are simple.',
'循环模的子模对应正因子。注意零模不是单模。','Use positive divisors. The zero module is not simple.',
'(M : Type) (H : Nat → M) (simple : M → Prop) (size : M → Nat)',
`cyclic : ∀ U, ∃ d, (d=1 ∨ d=2 ∨ d=4 ∨ d=8) ∧ U = H d # 循环群子群分类，8 的正因子为 1、2、4、8
order : ∀ d, d ∣ 8 → size (H d) = 8/d # 因子 d 所生成子群的阶
simpleTest : ∀ U, simple U ↔ primeSize (size U) # 有限循环整数模为单模当且仅当阶是素数
small : ∀ n, n ∣ 8 → (primeSize n ↔ n = 2) # 8 的素因子只有 2`,
'(∀ U, U = H 8 ∨ U = H 4 ∨ U = H 2 ∨ U = H 1) ∧ ¬ simple (H 8) ∧ simple (H 4) ∧ ¬ simple (H 2) ∧ ¬ simple (H 1)',
`apply And.intro
intro U
obtain ⟨d,hd,h⟩ := cyclic U
rw [h]
obtain h1 | h2 | h4 | h8 := hd
apply Or.inr
apply Or.inr
apply Or.inr
rw [h1]
exact Or.inr (Or.inr (Or.inl (congrArg H h2)))
exact Or.inr (Or.inl (congrArg H h4))
exact Or.inl (congrArg H h8)
apply And.intro
rw [simpleTest,order 8 (by decide),small (8/8) (by decide)]
decide
apply And.intro
rw [simpleTest,order 4 (by decide),small (8/4) (by decide)]
apply And.intro
rw [simpleTest,order 2 (by decide),small (8/2) (by decide)]
decide
rw [simpleTest,order 1 (by decide),small (8/1) (by decide)]
decide`,
'def primeSize (n : Nat) := 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n'),
lesson('3-3','环作为自身的模','The regular module',
'设 R 是交换环且 1≠0。把 R 自身看作 R 上的模，证明这个模是单模当且仅当 R 是域。',
'Let R be a commutative ring with 1≠0. Prove that R as a module over itself is simple if and only if R is a field.',
'正向让 1 属于非零主理想。反向用逆元把任意元素送入非零理想。','Get 1 in a nonzero principal ideal. Conversely use inverses to recover 1.',
'(R : Type) [Mul R] [OfNat R 0] [OfNat R 1] (ideal : (R → Prop) → Prop) (simple fieldR : Prop)',
`submodules : simple ↔ ∀ I, ideal I → ∀ a, I a → a ≠ 0 → ∀ x, I x # 正则模的子模恰为理想，非零子模必须为全模
principal : ∀ a, ideal (fun x => ∃ b, a*b=x) # 主理想由生成元的倍数构成
fieldDef : fieldR ↔ ∀ a : R, a ≠ 0 → ∃ b, a*b=1 # 域的逆元判据
mulOne : ∀ a : R, a*1=a # 右单位律
absorb : ∀ {I a}, ideal I → I a → ∀ b, I (a*b) # 理想吸收环乘法
top : ∀ {I}, ideal I → I 1 → ∀ x, I x # 含一理想为全环`,
'simple ↔ fieldR',
`apply Iff.intro
intro hs
apply fieldDef.mpr
intro a ha
apply submodules.mp hs _ (principal a) a _ ha 1
exact ⟨1,mulOne a⟩
intro hf
apply submodules.mpr
intro I hi a h ha
obtain ⟨b,hb⟩ := fieldDef.mp hf a ha
apply top hi
rw [← hb]
exact absorb hi h b`),
lesson('3-4','Schur 引理','Schur’s lemma',
'设 R 是含单位元的环，M 和 N 是两个单 R-模。给定模同态 f 从 M 到 N，证明它要么把每个元素送到零，要么是同构。',
'Let M and N be simple modules over a unital ring R. Prove that any module homomorphism f from M to N is either zero or an isomorphism.',
'定义域的单性控制核，陪域的单性控制像。','Use simplicity of the source for the kernel and of the target for the image.',
'(M N : Type) [OfNat M 0] [OfNat N 0] (f : M → N) (subM : (M → Prop) → Prop) (subN : (N → Prop) → Prop) (iso : (M → N) → Prop)',
`kerSub : subM (K f) # 模同态的核是子模
imSub : subN (im f) # 模同态的像是子模
source : ∀ U, subM U → (∀ x, U x → x=0) ∨ (∀ x, U x) # 定义域的单性
target : ∀ V, subN V → (∀ y, V y → y=0) ∨ (∀ y, V y) # 陪域的单性
inject : (∀ x, K f x → x=0) → ∀ x y, f x=f y → x=y # 零核则单
bijective : (∀ x y, f x=f y → x=y) → (∀ y, im f y) → iso f # 双射模同态是同构`,
'f = (fun _ => 0) ∨ iso f',
`by_cases h : f = (fun _ => 0)
apply Or.inl
exact h
apply Or.inr
apply bijective
apply inject
obtain trivialK | fullK := source _ kerSub
exact trivialK
apply False.elim
apply h
apply funext
intro x
exact fullK x
obtain zeroIm | fullIm := target _ imSub
apply False.elim
apply h
apply funext
intro x
apply zeroIm
exact ⟨x,rfl⟩
exact fullIm`,
`def K {M N : Type} [OfNat N 0] (f : M → N) (x : M) := f x = 0
def im {M N : Type} (f : M → N) (y : N) := ∃ x, f x = y`),
];
