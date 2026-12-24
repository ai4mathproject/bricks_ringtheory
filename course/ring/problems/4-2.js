import {exercise,def,fact,move,either,splitOptions} from './studio.js';

const prelude=`abbrev F₂ := Fin 2
abbrev Quadratic := F₂ × F₂
def m : Quadratic := (1, 1)
def eval (f : Quadratic) (t : F₂) : F₂ := t*t + f.1*t + f.2
structure E where
  a : F₂
  b : F₂
deriving DecidableEq

instance : OfNat E 0 := ⟨⟨0,0⟩⟩
instance : OfNat E 1 := ⟨⟨1,0⟩⟩
instance : Add E := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Mul E := ⟨fun x y => ⟨x.a*y.a + x.b*y.b, x.a*y.b + x.b*y.a + x.b*y.b⟩⟩
def u : E := ⟨0,1⟩
def IsField (A : Type) [OfNat A 0] [OfNat A 1] [Mul A] : Prop :=
  (1 : A) ≠ 0 ∧ ∀ x : A, x ≠ 0 → ∃ y, x*y=1

theorem reduceSquare : u*u + u = 1 := by decide
theorem normalForm (x : E) : x=0 ∨ x=1 ∨ x=u ∨ x=u+1 := by
  obtain ⟨a,b⟩ := x
  exact (show ∀ a b : F₂, (E.mk a b = 0 ∨ E.mk a b = 1 ∨ E.mk a b = u ∨ E.mk a b = u+1) by decide) a b
theorem oneMul (x : E) : 1*x=x := by
  obtain ⟨a,b⟩ := x
  exact (show ∀ a b : F₂, 1 * E.mk a b = E.mk a b by decide) a b
theorem mulOne (x : E) : x*1=x := by
  obtain ⟨a,b⟩ := x
  exact (show ∀ a b : F₂, E.mk a b * 1 = E.mk a b by decide) a b
theorem commute (x y : E) : x*y=y*x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  exact (show ∀ a b c d : F₂, E.mk a b * E.mk c d = E.mk c d * E.mk a b by decide) a b c d

theorem dist (x y z : E) : x*(y+z)=x*y+x*z := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  exact (show ∀ a b c d e f : F₂,
    E.mk a b * (E.mk c d + E.mk e f) = E.mk a b * E.mk c d + E.mk a b * E.mk e f by decide) a b c d e f`;
const book=[
  fact('rootTest','∀ p : Quadratic, Irreducible p ↔ eval p 0 ≠ 0 ∧ eval p 1 ≠ 0',
    '二次式的根判据','Roots of a quadratic',
    '域上的二次式可约必有一次因子，反之有根就有一次因子。F₂ 中只需检查 0 和 1。',
    'A quadratic over a field is reducible iff it has a root. F₂ contains just zero and one.',
    'p = X² + aX + b','Irreducible p ↔ p(0) ≠ 0 ∧ p(1) ≠ 0'),
  fact('quotField','Irreducible m → IsField E','不可约多项式与商域','Quotient by an irreducible polynomial',
    '域上的多项式环是主理想整环。不可约多项式生成极大理想，按极大理想取商得到域。',
    'An irreducible polynomial over a field generates a maximal ideal, so the quotient is a field.',
    ['m 在 F₂[X] 中不可约','m irreducible over F₂'],'IsField E'),
  fact('countQ','size = 2 ^ 2','由余式次数计算元素个数','Counting remainders',
    '对 q 元域上的 d 次首一多项式，余式的 d 个系数各有 q 种选法，且不同余式的剩余类不同。本题 q = d = 2。',
    'The d coefficients of a remainder modulo a monic polynomial of degree d each have q choices, and remainders are unique.',
    'q = 2, deg m = 2','|E| = 2²'),
  fact('normalForm','∀ x : E, x = 0 ∨ x = 1 ∨ x = u ∨ x = u + 1',
    '次数小于二的标准余式','Canonical remainders',
    '每个元素唯一写成 a + bu，a,b ∈ F₂。分别取两个系数的所有可能值。','Each representative a + bu has two binary coefficients. Enumerate their values.',
    'x ∈ E','x ∈ {0,1,u,u+1}',{proved:true}),
  fact('reduceSquare','u*u + u = 1','模多项式给出的关系','Reduction modulo m',
    'm(u) = 0，所以 u² + u = −1。商环的特征是 2，因而 −1 = 1。','The class u satisfies m(u) = 0, and −1 equals 1 in characteristic two.',
    'u² + u + 1 = 0','u² + u = 1',{proved:true}),
  fact('oneMul','∀ x : E, 1*x=x','左乘单位元','Left identity','左乘 1 保持元素不变。','Multiplication on the left by one preserves x.','x ∈ E','1 · x = x',{proved:true}),
  fact('mulOne','∀ x : E, x*1=x','右乘单位元','Right identity','右乘 1 保持元素不变。','Multiplication on the right by one preserves x.','x ∈ E','x · 1 = x',{proved:true}),
  fact('dist','∀ x y z : E, x*(y+z)=x*y+x*z','乘法分配律','Distributivity','把左因子分别乘到和的两项上。','Multiply each summand by the common left factor.','x,y,z ∈ E','x(y+z)=xy+xz',{proved:true}),
  fact('commute','∀ x y : E, x*y=y*x','乘法交换律','Commutativity','F₂[X] 是交换环，商环中仍可交换因子。','The quotient inherits commutativity from the polynomial ring.','x,y ∈ E','xy=yx',{proved:true}),
];
const goals=[
  ['field','① 商域','IsField E'],['size','① 元素个数','∃ n : Nat, size = n'],
  ['nonzero','② 列举非零元','∀ (x : E) (hx : x ≠ 0), x = 1 ∨ x = u ∨ x = u + 1'],
  ['one','② 1 的逆元','∃ i : E, 1 * i = 1'],['root','② u 的逆元','∃ j : E, u * j = 1'],['sum','② u + 1 的逆元','∃ k : E, (u + 1) * k = 1'],
];
const proof=['apply quotField','rw [rootTest]','constructor','decide','decide','use 4','rw [countQ]',
  'intros','have hc := normalForm x','rcases hc with hz | rest','contradiction','assumption',
  'use 1','decide','use (u+1)','rw [dist]','rw [mulOne]','rw [reduceSquare]',
  'use u','rw [commute]','rw [dist]','rw [mulOne]','rw [reduceSquare]'].join('\n');
function read(s){
  const {key:k,find,has,like,vars}=s;
  if(k==='IsFieldE')return move('① 商域','证明商环 E 是域。','在域上的多项式环中，按哪类多项式取商可以得到域？','Which property of the modulus gives a quotient field?','apply quotField');
  if(k==='Irreduciblem')return move('① 不可约性','证明 X² + X + 1 在 F₂ 上不可约。','二次式可约当且仅当它在系数域中有根。','A quadratic is reducible precisely when it has a root in the base field.','rw [rootTest]');
  if(k.startsWith('eval')){
    if(k.includes('∧'))return move('① 无根','证明 0 和 1 都不是 m 的根。','两个可能值要分别代入。','Check the two possible inputs separately.','constructor');
    const x=k.endsWith('0≠0')?'0':'1';
    return move('① 代入 '+x,'验证 m('+x+') ≠ 0。','将 '+x+' 代入 X² + X + 1，按模 2 计算。','Evaluate the polynomial modulo 2.','decide');
  }
  if(k.startsWith('∃')&&k.includes('size'))return move('① 元素个数','求商环 E 的元素个数。','每个标准余式有常数项和一次项。每个系数有几种选法？','Each canonical remainder has two coefficients. How many choices are there for each?','use');
  if(k.startsWith('size='))return /^size=\d+$/u.test(k)&&k!=='size=4'?
    move('① 元素个数','检验所填的元素个数。','分别考虑常数项与一次项，再用乘法原理计数。','Count the two independent coefficients.','undo'):
    move('① 余式计数','验证余式个数。','由模多项式次数和系数域的阶确定余式总数。','Relate the count to the field size and the degree.','rw [countQ]');
  if(k.startsWith('∀')||k.includes('→'))return move('② 列举非零元','证明给出的非零元列表完整。','先任取一个非零元素。','Fix a nonzero element.','intros');
  if(k.includes('∨')){
    const x=vars('E')[0]||'x',list=like(/=0∨/u);
    if(has(k))return move('② 非零情形','证明剩余三个可能值中有一个成立。','排除零后的条件与目标相同。','The remaining alternatives match the goal.','assumption');
    if(list)return move('② 区分零与非零','证明 '+x+' 属于非零元列表。','把“等于 0”这项与其余三项分开。','Separate the zero case from the remaining three alternatives.','rcases '+list+' with hz | rest');
    if(has(x+'=0'))return move('② 排除零','在 '+x+' = 0 的分支中验证结论。','这个等式和哪条已知条件矛盾？','Which hypothesis excludes zero?','contradiction');
    return move('② 标准余式','确定任意非零元 '+x+' 的所有可能值。','把余式分类定理应用于 '+x+'。','Specialize the list of canonical remainders to the chosen element.','have '+s.fresh('hc')+' := normalForm '+x);
  }
  if(k.startsWith('∃')){
    const x=k.includes('(u+1)*')?'u + 1':k.includes('u*')?'u':'1';
    return move('② '+x+' 的逆元','求 '+x+' 的乘法逆元。',x==='1'?'求满足 1·i = 1 的 i。':'由 m(u) = 0 得 u² + u = 1。将左边因式分解，哪一个因子与所给元素互逆？',
      x==='1'?'Which element multiplied by 1 gives 1?':'Factor u² + u and compare its factors with the given element.','use');
  }
  if(k==='1*1=1')return move('② 验证单位元','核对 1 的逆元。','左乘 1 不改变元素。','Check the identity product.','decide');
  if(k==='(u+1)*u=1')return move('② 交换因子','验证 (u + 1) 的逆元。','把积写成上一项验证过的次序。','Exchange the factors to recover the earlier product.','rw [commute]');
  if(k==='u*(u+1)=1')return move('② 展开乘积','验证 u(u + 1) = 1。','用分配律将乘积展开，才能直接比较模多项式给出的关系。','Distribute over the sum.','rw [dist]');
  if(k==='u*u+u*1=1')return move('② 单位律','化简展开式中的 u · 1。','这个乘积中哪个因子是单位元？','Which factor is the identity?','rw [mulOne]');
  if(k==='u*u+u=1')return move('② 模多项式','证明 u² + u = 1。','在商环中 m(u) = 0，且 −1 = 1。','The defining polynomial vanishes at u and −1 equals 1.','rw [reduceSquare]');
  if(k.endsWith('=1')) {
    if(/^(0|1|u|\(u\+1\))\*(0|1|u|\(u\+1\))=1$/u.test(k))return move('② 核对逆元','检查所填元素的乘积。','代入后若乘积不等于 1，需重新选择。零元不可能是逆元。','The product must be one. Zero cannot be an inverse.','undo');
    return move('② 计算乘积','验证所选元素的乘积等于 1。','这是一条具体的有限域等式，可以直接计算。','Evaluate this concrete product in the quotient.','decide');
  }
}
export const fourElements=exercise({
  id:'4-2',title:['多项式商环中的逆元','Construct a field and find inverses'],
  defs:[
    def('多项式商环','Polynomial quotient','令 m = X² + X + 1，E = F₂[X]/(m)，u 为 X 的剩余类。E 中 m(u) = 0。','Set m = X² + X + 1 and E = F₂[X]/(m). Write u for the residue class of X.'),
    def('标准余式','Canonical remainders','每个剩余类恰有一个形如 a + bX 的代表元，a,b ∈ F₂。这个代表元为零或次数小于 2。','Each class has a unique representative a + bX with binary coefficients.'),
    def('乘法逆元','Multiplicative inverse','若 xy = 1，则 y 为 x 的乘法逆元。','An inverse of x is an element y satisfying xy = 1.'),
  ],
  note:'在 F₂ = {0,1} 中，1 + 1 = 0。eval m t 表示 m(t)，size 表示 E 的元素个数。输入剩余类时用 u 表示 X 的类。',
  task:['设 I = (X² + X + 1) ⊆ F₂[X]。\n① 证明商环 E = F₂[X]/I 是域，并求其元素个数。\n② 求 E 中每个非零元的乘法逆元。',
    'In F₂[X] let I = (X² + X + 1). Prove that E = F₂[X]/I is a field, determine its cardinality and find every nonzero inverse.'],
  conclusion:['E 的四个元素是 0、1、u、u + 1。1 自逆，由 u(u + 1) = u² + u = 1，u 与 u + 1 互逆。',
    'The four elements are 0, 1, u and u + 1. The unit 1 is its own inverse, and u and u + 1 are mutual inverses.'],
  setup:'(Irreducible : Quadratic → Prop)',vars:'(size : Nat)',goals,book,proof,prelude,
  alternatives:[proof.split('use 1\n')[0]+'use 1\ndecide\nuse (1+u)\ndecide\nuse u\ndecide'],
  tools:['decide','contradiction'],witness:{numericAnswer:true},use:({name})=>name==='n'?'Nat':'FieldElement',names:['x','hx','hz'],heads:['Irreducible','IsField'],
  apply:['quotField'],exact:['normalForm','reduceSquare','oneMul','mulOne'],have:['normalForm'],
  rw:['rootTest','countQ','dist','oneMul','mulOne','reduceSquare','commute'],
  rcases:f=>splitOptions(f,(source,t)=>t.includes('=0∨')&&either(source,'hz rest')),
  explain:(n,t)=>n==='size'?'商环 E 的元素个数':t==='E'?'商环 E 中的元素':t.includes('∨')?'标准余式的分类':t.endsWith('=0')?'该元素为零':t.endsWith('≠0')?'商环中的非零元素':null,read,
});
