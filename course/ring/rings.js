import {lesson} from './lesson.js';
import {productLesson} from './product.js';

const gaussDefinitions = `def subring {C : Type} [Sub C] [Mul C] [OfNat C 0] [OfNat C 1] (S : C → Prop) : Prop :=
  S 0 ∧ S 1 ∧ (∀ x y, S x → S y → S (x-y)) ∧ (∀ x y, S x → S y → S (x*y))

theorem subringTest {C : Type} [Sub C] [Mul C] [OfNat C 0] [OfNat C 1] {S : C → Prop}
    (zero : S 0) (one : S 1)
    (sub : ∀ x y, S x → S y → S (x-y))
    (mul : ∀ x y, S x → S y → S (x*y)) : subring S :=
  ⟨zero, one, sub, mul⟩`;

const gaussian = lesson('1-2','高斯整数成环','Gaussian integers',
'设 ℤ[i] = {a+bi | a,b∈ℤ}。证明它在复数加法与乘法下构成环。对 0、1、两个高斯整数的差与积，分别写出实部和虚部的整数表达式，并证明表示正确。',
'Prove that the Gaussian integers a+bi with a,b integers form a ring under complex addition and multiplication. Check 0, 1, differences and products.',
'想一想，复数环里哪些运算律可以直接继承？需要另行验证哪些封闭性？','The imaginary part comes from two cross terms. Supply both coordinates.',
'(C : Type) [Sub C] [Mul C] [OfNat C 0] [OfNat C 1] (g : Int → Int → C)',
`coordZero : (0:C) = g 0 0 # 零的坐标
coordOne : (1:C) = g 1 0 # 单位元的坐标
coordSub : ∀ a b c d, g a b - g c d = g (a-c) (b-d) # 复数减法
coordMul : ∀ a b c d, g a b * g c d = g (a*c-b*d) (a*d+b*c) # 复数乘法与 i² = −1`,
'subring (fun x => ∃ a b, x = g a b)',
`apply subringTest
apply Exists.intro 0
apply Exists.intro 0
exact coordZero
apply Exists.intro 1
apply Exists.intro 0
exact coordOne
intro x y hx hy
obtain ⟨a,b,ha⟩ := hx
obtain ⟨c,d,hc⟩ := hy
rw [ha,hc]
apply Exists.intro (a-c)
apply Exists.intro (b-d)
exact coordSub a b c d
intro x y hx hy
obtain ⟨a,b,ha⟩ := hx
obtain ⟨c,d,hc⟩ := hy
rw [ha,hc]
apply Exists.intro (a*c-b*d)
apply Exists.intro (a*d+b*c)
exact coordMul a b c d`,gaussDefinitions,{
  rfl:[''],constructor:[''],symm:[''],apply:['And.intro'],rw:['coordSub','coordMul'],
  intro:['x','y','hx','hy'],have:['fact := hx'],
});

gaussian.ruleLabels = {subringTest:'按子环判据分四项','And.intro':'分别证明两项'};
gaussian.priorTheorems.unshift({
  name:'subringTest',description:'子环判别法。依次验证含零、含一、减法封闭和乘法封闭。',
  declaration:'subringTest {S : C → Prop} : S 0 → S 1 → (∀ x y, S x → S y → S (x-y)) → (∀ x y, S x → S y → S (x*y)) → subring S',
  signature:'subringTest · 含零、含一、差和积封闭',
});
gaussian.blocks.find(b=>b.code==='apply {arg}').args=
  gaussian.blocks.find(b=>b.code==='apply {arg}').args.filter(a=>!a.startsWith('Exists.intro '));
gaussian.blocks.push({
  id:'ring-gaussian-coordinate',code:'apply Exists.intro {arg}',argumentKind:'witness',coordinate:true,
  label:'给出',labels:{zh:'给出',en:'Supply'},args:[],
});
for (const text of Object.values(gaussian.courseText)) {
  text.hints=text.hints.filter(h=>!h.text.startsWith('apply Exists.intro '));
}
gaussian.hints=gaussian.courseText.zh.hints;
gaussian.stepHelp=(state,lang)=>{
  if(!state.target.startsWith('∃') || /^∃ a b, x [*-] y/u.test(state.target)) return null;
  const real=/^∃ a/u.test(state.target);
  if (/^∃ .*?, [01] =/u.test(state.target))
    return {reason:lang==='zh'?'把这个常数写成 a+bi，分清实部和虚部。':'Write the constant as a+bi and identify its two coordinates.'};
  if (state.target.includes(' - g '))
    return {reason:lang==='zh'?'减法按坐标进行。检查减号是否也作用在虚部上。':'Subtract the coordinates separately, including the imaginary parts.'};
  return {reason:lang==='zh'
    ? (real?'先求实部。将 i² 换成 −1 后，哪些项不含 i？':'求虚部，也就是 i 的系数。检查符号是否正确。')
    : (real?'After replacing i² by −1, collect the terms without i.':'Collect the coefficient of i and check its sign.')};
};
gaussian.definitionsEn=[
  {id:'gauss',label:'Gaussian integers',signature:'ℤ[i] = {a+bi | a,b ∈ ℤ}',description:'Both coordinates must be integers.'},
  {id:'g',label:'Coordinates',signature:'g a b = a+bi',description:'The first argument is the real part, the second the imaginary part.'},
  {id:'subring',label:'Subring criterion',signature:'subring S means S contains zero and one and is closed under differences and products.',description:'S x means x belongs to S.',source:'def subring'},
];
gaussian.tacticSamples={apply:'apply subringTest',have:'have hx := h',rw:'rw [e]'};
gaussian.fixtures.valid.push(gaussian.fixtures.valid[0]
  .replace('apply subringTest','constructor')
  .replace('exact coordZero','exact coordZero\nconstructor')
  .replace('exact coordOne','exact coordOne\nconstructor')
  .replace('exact coordSub a b c d','rw [coordSub]')
  .replace('exact coordMul a b c d','rw [coordMul]'));
gaussian.definitionsEn=gaussian.definitionsEn.map(d=>({...d,origin:gaussian.id,signature:d.id+' : '+d.signature}));
gaussian.conclusion=gaussian.courseText.zh.conclusion='加法和乘法的结合律等性质来自复数环。真正需要检查的是运算后实部和虚部仍是整数。乘法中 i² = −1，所以实部是 ac−bd，虚部是 ad+bc。';

export const rings = [
productLesson, gaussian,
lesson('1-3','素数范数','Prime norm',
'设 z=a+bi 是高斯整数，且 a²+b² 是素数。证明 z 不可约。特别地，要解释为什么每次将 z 分解成两个高斯整数的乘积，至少有一个因子可逆。',
'Let z=a+bi be a Gaussian integer with a²+b² prime. Show that z is nonzero and not a unit, and that every factorization of z has a unit factor.',
'将分解代入素数范数条件。用 obtain 拆分素数乘积的两种可能。','Rewrite the norm of a product, then split the alternatives.',
'(G : Type) [Mul G] [OfNat G 0] (N : G → Nat) (unit : G → Prop) (prime : Nat → Prop) (z : G) (hp : prime (N z))',
`normZero : N 0 = 0 # 零元范数为零
normMul : ∀ a b, N (a*b) = N a * N b # 高斯范数乘法公式
normUnit : ∀ a, unit a ↔ N a = 1 # 单位元判据
notZero : ∀ {p}, prime p → p ≠ 0 # 素数不为零
notOne : ∀ {p}, prime p → p ≠ 1 # 素数不为一
primeFactors : ∀ {m n}, prime (m*n) → m = 1 ∨ n = 1 # 自然数素数的乘积分解`,
'z ≠ 0 ∧ ¬ unit z ∧ ∀ a b, z = a*b → unit a ∨ unit b',
`apply And.intro
intro h
apply notZero hp
rw [h,normZero]
apply And.intro
intro hu
apply notOne hp
exact (normUnit z).mp hu
intro a b h
rw [h,normMul] at hp
obtain ha | hb := primeFactors hp
apply Or.inl
exact (normUnit a).mpr ha
apply Or.inr
exact (normUnit b).mpr hb`),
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
apply Exists.intro m
exact clearDen m k h
intro q
obtain ⟨a,b,hb,h⟩ := rational q
apply Exists.intro (D a 0)
apply Exists.intro (D b 0)
exact ⟨⟨a,0,rfl⟩,⟨b,0,rfl⟩,hb,h⟩`,
'def dy {Q : Type} (D : Int → Nat → Q) (x : Q) := ∃ a k, x = D a k'),
];
