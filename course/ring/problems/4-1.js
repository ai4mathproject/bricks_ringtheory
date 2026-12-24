import {exercise,def,fact,move,unpack,splitOptions} from './studio.js';

const prelude=`abbrev F₂ := Fin 2
abbrev Cubic := F₂ × F₂ × F₂
def eval (p : Cubic) (x : F₂) : F₂ :=
  let (a,b,c) := p
  x*x*x + a*(x*x) + b*x + c

theorem atZero : ∀ a b c : F₂, eval (a,b,c) 0 ≠ 0 ↔ c = 1 := by decide
theorem atOne : ∀ a b : F₂, eval (a,b,1) 1 ≠ 0 ↔ a ≠ b := by decide
theorem twoPairs {a b : F₂} {p q : Cubic} (h : a ≠ b)
    (check : ∀ i j : F₂, i ≠ j → (i,j,1) = p ∨ (i,j,1) = q) :
    (a,b,1) = p ∨ (a,b,1) = q := check a b h`;
const rootTest='∀ p : Cubic, Irreducible p ↔ eval p 0 ≠ 0 ∧ eval p 1 ≠ 0';
const book=[
  fact('rootTest',rootTest,'三次多项式的根判据','Root criterion for cubics',
    '可约三次式一定有一次因子。F₂ 只有两个元素，排除这两个根即得不可约性。','A reducible cubic has a linear factor. It suffices to exclude the two elements of F₂.',
    'p = X³ + aX² + bX + c','Irreducible p ↔ p(0) ≠ 0 ∧ p(1) ≠ 0'),
  fact('atZero','∀ a b c : F₂, eval (a,b,c) 0 ≠ 0 ↔ c = 1','零点处的常数项检验','Constant term at zero',
    '代入 0 后只剩 c，F₂ 唯一的非零元是 1。','Evaluation at zero leaves the constant term. The sole nonzero element is 1.',
    'p = X³ + aX² + bX + c','p(0) ≠ 0 ↔ c = 1',{proved:true}),
  fact('atOne','∀ a b : F₂, eval (a,b,1) 1 ≠ 0 ↔ a ≠ b','常数项为 1 时在 1 处求值','Evaluation at one for constant term one',
    '1 + a + b + 1 = a + b。特征为 2，故 a + b 非零当且仅当 a 与 b 不同。',
    'The two ones cancel in characteristic two. The other coefficients sum to a nonzero element exactly when different.',
    'p = X³ + aX² + bX + 1','p(1) ≠ 0 ↔ a ≠ b',{proved:true}),
  fact('twoPairs','∀ {a b : F₂} {p q : Cubic}, a ≠ b → (∀ i j : F₂, i ≠ j → (i,j,1) = p ∨ (i,j,1) = q) → (a,b,1) = p ∨ (a,b,1) = q',
    '按有序对检验完备性','Exhaust a finite set of ordered pairs',
    '先验证 a ≠ b，再对 F₂ 中所有不同的 i、j 检查三元组是否在所选列表中。','Prove the coefficients differ, then check the proposed list for every pair of distinct coefficients.',
    ['a ≠ b，所有 i ≠ j 时 (i,j,1) ∈ {p,q}','a ≠ b and all distinct pairs are covered'],'(a,b,1) = p ∨ (a,b,1) = q',{proved:true}),
];
const statement='∃ p q : Cubic, Irreducible p ∧ Irreducible q ∧ p ≠ q ∧ ∀ (r : Cubic) (h : Irreducible r), r = p ∨ r = q';
const proof=[
  'use (0,1,1)','use (1,0,1)','constructor','rw [rootTest]','constructor','decide','decide',
  'constructor','rw [rootTest]','constructor','decide','decide','constructor','decide','intros',
  'rcases r with ⟨a, b, c⟩','rw [rootTest] at h','rcases h with ⟨hz, ho⟩','rw [atZero] at hz','rw [hz] at ho','rw [atOne] at ho',
  'rw [hz]','apply twoPairs','assumption','decide',
].join('\n');
function read(s) {
  const {key:k,like,match,has}=s;
  if(!(k.startsWith('∃')||k.includes('Irreducible')||k.includes('eval')||k.includes('≠')||k.includes('∨')))return null;
  const triples=[...k.matchAll(/Irreducible\(([01]),([01]),([01])\)/gu)].map(m=>m.slice(1).join(''));
  if(k.startsWith('∃') || k.startsWith('Irreducible') && k.includes('∧')) {
    if(new Set(triples).size<triples.length)return move('① 候选重复','需要两个不同的系数三元组。','同一三元组表示同一个多项式。检查两个非常数系数的顺序。','Two different polynomials need different coefficient triples.','undo');
    if(triples.some(t=>t.endsWith('0')))return move('① 常数项','检验所选多项式是否有根。','常数项为零时，0 就是一个根。','A zero constant term gives a root at zero.','undo');
    if(triples.some(t=>t[0]===t[1]))return move('① 在 1 处取值','检验所选多项式是否有根。','将 1 代入所选三次式，按模 2 加法计算。结果是否为 0？','Evaluate the proposed cubic at 1 modulo 2.','undo');
  }
  if(k.startsWith('∃'))return move('① 选择系数','给出'+(triples.length?'另一个':'一个')+'不可约三次多项式的系数三元组。',
    triples.length?'保留非零常数项，继续检查哪些不同的系数能使 1 也不是根。':'先算 p(0) 与 p(1)。这两个值都必须非零，F₂ 中的非零元只有 1。',
    'Evaluate at 0 and 1. Which coefficients make both values nonzero?','use');
  if(k.startsWith('Irreducible')) {
    if(k.includes('∧'))return move('② 逐一验证','验证所选多项式的不可约性，并证明列表完整。','先把一个候选的不可约性单独列为目标。','Separate the irreducibility of one candidate.','constructor');
    return move('② 不可约性','证明该三次多项式不可约。','若三次式可约，必有一次因子，因而有根。','A reducible cubic has a linear factor. Which roots must be excluded?','rw [rootTest]');
  }
  if(k.startsWith('eval')) {
    if(k.includes('∧'))return move('② 排除根','验证 0 与 1 都不是根。','分别核对两个代入值。','Check the two values separately.','constructor');
    const x=k.endsWith('0≠0')?'0':'1';
    return move('② 代入 '+x,'证明多项式在 '+x+' 处取非零值。','在 F₂ 中按模 2 计算各项的和。','Compute the sum modulo 2.','decide');
  }
  if(k.includes('∧'))return move('③ 去重与完备性','说明两个多项式不同，并证明没有遗漏。','先验证两个三元组不同。','Separate distinctness from completeness.','constructor');
  if(k.startsWith('∀')||k.includes('→')) {
    if(k.includes('Irreducible')) return move('③ 任意不可约三次式','证明每个不可约三次式都等于所选多项式之一。','任取不可约三次式 r，考虑它的三个系数。','Fix arbitrary coefficients for an irreducible cubic.','intros');
    return move('③ 核对有序对','核对所有不同的二元域系数对。','i 和 j 各有两个可能值。若 i ≠ j，所得三元组是否均在列表中？','Check all possible pairs of distinct binary coefficients.','decide');
  }
  if(!k.includes('∨'))return has(k)?move('③ 系数不同','核对两个系数不相等。','比较已有的两个代入条件。','Find the corresponding hypothesis.','assumption'):
    move('② 不同的多项式','验证两个系数三元组不同。','只要有一个系数不同，三元组就不同。','Compare their coefficients.','decide');
  const r=s.vars('Cubic')[0];
  if(r)return move('③ 读出系数','把任意不可约三次式写成系数三元组。','依次记下二次项、一次项、常数项的系数。','Name the three coefficients of the arbitrary cubic.','rcases '+r+' with ⟨a, b, c⟩');
  const h=like(/^Irreducible/u),both=like(/^eval.*∧/u),hz=like(/^eval.*0≠0$/u),ho=like(/^eval.*1≠0$/u);
  const [hc,eq]=match(/^(\w+)=1$/u);
  const goal='证明给定三元组属于所选的两个候选之一。';
  if(h)return move('③ 根判据',goal,'把不可约性假设转化为两条无根条件。','Translate the irreducibility hypothesis into the two root tests.','rw [rootTest] at '+h);
  if(both)return move('③ 拆分条件',goal,'常数项与其余系数分别受哪个代入值限制？','Separate the two evaluations.','rcases '+both+' with ⟨hz, ho⟩');
  if(hz)return move('③ 常数项',goal,'在 0 处求值只剩常数项。F₂ 中非零等价于等于 1。','The value at zero is the constant term.','rw [atZero] at '+hz);
  if(hc && ho && eq && !s.facts.get(ho).replace(/\s+/gu,'').includes(',1)'))return move('③ 代入常数项',goal,'将常数项的值代入在 1 处求值所得的条件。','Substitute the known constant into the second evaluation.','rw ['+hc+'] at '+ho);
  if(ho)return move('③ 二次项与一次项',goal,'两个 1 在特征 2 中相加得 0。剩下的两个系数满足什么关系？','Cancel the two ones and compare the remaining coefficients.','rw [atOne] at '+ho);
  if(hc && k.includes(','+eq[1]+')'))return move('③ 代入目标',goal,'把已经确定的常数项代入目标中的三元组。','Substitute the constant coefficient into the goal.','rw ['+hc+']');
  return move('③ 完备性',goal,'常数项已经确定，剩下两个不等的系数。只需核对有限个有序对。','Check that every pair of distinct coefficients is covered.','apply twoPairs');
}
export const binaryCubics=exercise({
  id:'4-1',title:['二元域上的不可约三次多项式','Irreducible cubics over F₂'],
  defs:[
    def('二元域','The binary field','F₂ = {0,1}，加法与乘法都按模 2 计算。','In F₂ all operations are modulo two.'),
    def('不可约性','Irreducibility','域上的非常数多项式若不能分解成两个非常数因子的乘积，就称为不可约。','A nonconstant polynomial is irreducible when it has no factorization into nonconstant polynomials.'),
  ],
  note:'三次式的首项系数只能是 1。Cubic 表示系数三元组 (a,b,c)，对应 X³ + aX² + bX + c。eval p t 是 p(t)，Irreducible p 表示 p 不可约。',
  task:['求 F₂[X] 中所有不可约三次多项式。验证每个候选不可约，且证明没有遗漏。',
    'Determine all irreducible cubics over F₂. Write each cubic as its coefficient triple (a,b,c) in X³ + aX² + bX + c. Prove irreducibility and completeness.'],
  setup:'(Irreducible : Cubic → Prop)',goals:[['cubics','① 选择系数',statement]],statement,book,prelude,proof,
  alternatives:[proof.replace('use (0,1,1)\nuse (1,0,1)','use (1,0,1)\nuse (0,1,1)')],
  use:'Triple',witness:{binaryTriple:true},rw:['rootTest','atZero','atOne'],apply:['twoPairs'],exact:['atZero','atOne'],
  names:['a','b','c','h','hz','ho'],tools:['decide'],heads:['Irreducible'],rcases:f=>splitOptions(f,(src,t)=>t==='Cubic'?unpack(src,'a b c'):t.startsWith('eval')&&t.includes('∧')&&unpack(src,'hz ho')),
  explain:(n,t)=>t==='Cubic'?'任意三次式的系数三元组':t==='F₂'?'二元域中的系数':t.startsWith('Irreducible')?'该三次式不可约':
    t.startsWith('eval')?(t.includes('∧')?'0 与 1 均不是根':t.endsWith('0≠0')?'0 不是根':'1 不是根'):t.endsWith('=1')?'常数项为 1':t.includes('≠')?'二次项与一次项的系数不同':null,
  conclusion:['常数项必须为 1，其余两个系数必须不同。恰有 X³ + X + 1 和 X³ + X² + 1 两个不可约三次式。',
    'The constant is 1 and the other two coefficients differ. The two polynomials are X³ + X + 1 and X³ + X² + 1.'],read,
});
