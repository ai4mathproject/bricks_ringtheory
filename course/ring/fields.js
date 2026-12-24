import {cubicQuotient} from './problems/4-3.js';
import {fourElements} from './problems/4-2.js';
import {binaryCubics} from './problems/4-1.js';
import {lesson} from './lesson.js';

export const fields = [
binaryCubics,
fourElements,
cubicQuotient,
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
