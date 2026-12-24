import {regular} from './problems/3-3.js';
import {cyclicEight} from './problems/3-2.js';
import {integerEvaluation} from './problems/3-1.js';
import {lesson} from './lesson.js';

export const modules = [
integerEvaluation,
cyclicEight,
regular,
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
