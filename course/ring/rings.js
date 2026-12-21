import {lesson} from './lesson.js';
import {productLesson} from './product.js';
import {norm} from './prime-norm.js';
import {gaussian} from './gaussian.js';

export const rings = [
productLesson, gaussian,
norm,
lesson('1-4','分母为二的幂','Dyadic fractions',
'设 S 由所有 m/2ᵏ 组成，其中 m 是整数，k 是非负整数。\n① 证明 S 是 ℚ 的子环。3 在 S 中有逆元吗？\n② 把 S 的分式域自然地嵌入 ℚ，说明哪些有理数能写成 x/y，其中 x、y 都在 S 中且 y≠0。',
'Let S consist of m/2ᵏ with m an integer and k a nonnegative integer. Prove S is a subring of ℚ and decide whether 3 is invertible in S. Describe the image of the fraction field under its natural embedding into ℚ.',
'差可通分到 2^(k+l)。逆元会使 3 整除 2 的幂。最后使用 k=0。','Use denominator 2^(k+l), then use ordinary integers as dyadics.',
'(Q : Type) [Sub Q] [Mul Q] [Div Q] [OfNat Q 0] [OfNat Q 1] [OfNat Q 3] (D : Int → Nat → Q) (subring : (Q → Prop) → Prop)',
`test : ∀ {T : Q → Prop}, T 1 → (∀ x y, T x → T y → T (x-y)) → (∀ x y, T x → T y → T (x*y)) → subring T # 含一且对差、积封闭的子环判据
oneD : (1:Q) = D 1 0 # 整数可取分母一
diff : ∀ a k b l, D a k - D b l = D (a*2^l-b*2^k) (k+l) # 通分公式
prodD : ∀ a k b l, D a k * D b l = D (a*b) (k+l) # 分数乘法
clearDen : ∀ m k, 3 * D m k = 1 → (3:Int)*m = 2^k # 分母非零可交叉相乘
coprime : ∀ k : Nat, ¬ ∃ m : Int, 3*m = 2^k # 素数 3 不整除 2 的幂
rational : ∀ q, ∃ a b, D b 0 ≠ 0 ∧ q = D a 0 / D b 0 # 有理数是两个整数之比`,
'subring (dy D) ∧ (∀ x, dy D x → 3*x = 1 → False) ∧ ∀ q : Q, ∃ x y, dy D x ∧ dy D y ∧ y ≠ 0 ∧ q = x/y',
`apply And.intro
apply test
exact ⟨1,0,oneD⟩
intro x y hx hy
obtain ⟨a,k,ha⟩ := hx
obtain ⟨b,l,hb⟩ := hy
rw [ha,hb]
exact ⟨a*2^l-b*2^k,k+l,diff a k b l⟩
intro x y hx hy
obtain ⟨a,k,ha⟩ := hx
obtain ⟨b,l,hb⟩ := hy
rw [ha,hb]
exact ⟨a*b,k+l,prodD a k b l⟩
apply And.intro
intro x hx h
obtain ⟨m,k,hm⟩ := hx
rw [hm] at h
apply coprime k
use m
exact clearDen m k h
intro q
obtain ⟨a,b,hb,h⟩ := rational q
use (D a 0)
use (D b 0)
exact ⟨⟨a,0,rfl⟩,⟨b,0,rfl⟩,hb,h⟩`,
'def dy {Q : Type} (D : Int → Nat → Q) (x : Q) := ∃ a k, x = D a k'),
];
