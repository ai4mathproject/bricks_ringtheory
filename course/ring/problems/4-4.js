import {exercise,def,fact,move,testCase} from './studio.js';

const prelude=`theorem positive {q : Nat} (h : 1 < q) : 0 < q := Nat.lt_trans Nat.zero_lt_one h`;
const book=[
  fact('splitRoots','∀ g : P, Monic g → deg g = q → (∀ a : F, ev g a = 0) → g = product',
    '首一多项式的根分解','Factorization by distinct roots',
    '若首一 q 次多项式在 F 的 q 个元素上都为零，则每个不同的一次因子 X − a 都整除它。因子两两互素，乘积仍整除它。两边同次且首一，故相等。',
    'Each distinct linear factor divides the polynomial. Their product divides it too, and equality follows from degree and monicity.',
    ['g 首一，deg g = q，F 中每个元素都是 g 的根','g monic of degree q, vanishing on F'],'g = ∏ₐ∈F (X − a)'),
  fact('cardMin','1 < q','有限域至少有两个元素','A field has at least two elements','域中 0 ≠ 1，所以这两个元素已经互异。','Zero and one are distinct in a field.','q = |F|','1 < q'),
  fact('positive','∀ {q : Nat}, 1 < q → 0 < q','从大于 1 推出正性','Positivity from a strict lower bound','由 0 < 1 和 1 < q 的传递性得到 0 < q。','Transitivity gives 0 < q.','1 < q','0 < q',{proved:true}),
  fact('monicDiff','∀ {d : Nat}, 1 < d → Monic (X^d - X)','低次项不改变首一性','Leading coefficient of a difference','d > 1 时减去 X 不改变 Xᵈ 的最高次项系数 1。','Subtracting X does not change the leading coefficient of Xᵈ for d > 1.','d > 1','Monic (Xᵈ − X)'),
  fact('degreeDiff','∀ {d : Nat}, 1 < d → deg (X^d - X) = d','不同次数多项式之差的次数','Degree of a difference','两项次数不同时，最高次项不能抵消，差的次数为较大者。','The higher degree term survives when the degrees differ.','d > 1','deg (Xᵈ − X) = d'),
  fact('evalSub','∀ (g h : P) (a : F), ev (g - h) a = ev g a - ev h a','差的求值','Evaluation of a difference','求值是环同态，保持减法。','Evaluation preserves subtraction.','g,h ∈ F[X], a ∈ F','(g − h)(a) = g(a) − h(a)'),
  fact('evalPow','∀ (g : P) (d : Nat) (a : F), ev (g^d) a = (ev g a)^d','幂的求值','Evaluation of a power','求值保持乘法和单位元，因而保持自然数次幂。','Evaluation preserves products and the identity, hence powers.','d ∈ ℕ, a ∈ F','(gᵈ)(a) = g(a)ᵈ'),
  fact('evalX','∀ a : F, ev X a = a','不定元的求值','Evaluation of the indeterminate','将 a 代入一次多项式 X，结果为 a。','The polynomial X evaluates to the input.','a ∈ F','ev X a = a'),
  fact('subZero','∀ a b : F, a-b=0 ↔ a=b','差为零的判据','Vanishing difference','在加法群中，等式两边同加 b 可消去 −b。','Add b on both sides of the equality.','a,b ∈ F','a − b = 0 ↔ a = b'),
  fact('zeroPow','∀ {d : Nat}, 0 < d → (0 : F)^d = 0','零的正整数次幂','Positive powers of zero','正指数保证乘积中至少有一个因子是 0。','A positive exponent includes at least one factor zero.','0 < d','0ᵈ = 0'),
  fact('lagrange','∀ a : F, a ≠ 0 → a^(q-1) = 1','乘法群的 Lagrange 定理','Lagrange’s theorem in the unit group',
    '非零元组成 q − 1 阶群。元素的阶整除群的阶，因此非零元的 q − 1 次幂为 1。零元不属于这个群。',
    'The order of a nonzero element divides the order q − 1 of the multiplicative group. Zero is excluded.',
    'a ∈ F, a ≠ 0','a^(q−1) = 1'),
  fact('powerStep','∀ a : F, a^q = a^(q-1)*a','正整数幂递推','Recursion for positive powers',
    '因 q > 0，q = (q − 1) + 1。按乘法幂的定义提取一个因子。','Since q > 0, remove one factor using q = (q − 1) + 1.','q = |F| > 0','a^q = a^(q−1) · a'),
  fact('oneMul','∀ a : F, 1*a=a','左乘单位元','Left identity','左乘乘法单位元保持该元素不变。','Multiplication on the left by 1 preserves the element.','a ∈ F','1 · a = a'),
];
const proof=['apply splitRoots','apply monicDiff','exact cardMin','apply degreeDiff','exact cardMin',
  'intros','rw [evalSub]','rw [evalPow]','rw [evalX]','rw [subZero]','by_cases h : a = 0',
  'rw [h]','apply zeroPow','apply positive','exact cardMin','rw [powerStep]','rw [lagrange]','rw [oneMul]','assumption'].join('\n');
const read=s=>{
  const {key:k,vars,has,find}=s;
  const a=vars('F')[0]||'a';
  if(k==='X^q-X=product')return move('根分解','证明 X^q − X 等于所有一次因子的乘积。',
    '两个多项式在有限域上取值相同不足以证明它们相等。可用首一性、次数和互异的根确定多项式。','Equality of values alone does not identify polynomials over a finite field. What do monicity, degree and distinct roots determine?','apply splitRoots');
  if(k.startsWith('Monic'))return move('① 首一性','证明最高次项系数为 1。','若 q > 1，减去 X 会改变 X^q 的最高次项吗？','For q > 1, does subtracting X change the leading coefficient?','apply monicDiff');
  if(k.startsWith('deg'))return move('② 次数','证明 deg(X^q − X) = q。','若两项次数不同，差的次数是多少？','What is the degree of a difference with unequal degrees?','apply degreeDiff');
  if(k==='1<q')return move('域的阶','证明有限域至少有两个元素。','域中 0 与 1 是两个不同的元素。','Zero and one are distinct in a field.','exact cardMin');
  if(k.startsWith('∀'))return move('③ 全部根','证明 F 中的每个元素都是 X^q − X 的根。','先任取一个域元素，计算在该点的多项式值。','Fix a field element and evaluate the polynomial.','intros');
  if(k.startsWith('ev(X^q-X)'))return move('③ 代入','验证多项式在 '+a+' 处取零。','先将差的求值写成两个求值之差。','Evaluate the difference term by term.','rw [evalSub]');
  if(k.includes('ev(X^q)'))return move('③ 幂的求值','计算 X^q 在 '+a+' 处的值。','求值保持乘法，因而保持自然数次幂。','Evaluation preserves powers.','rw [evalPow]');
  if(k.includes('evX'))return move('③ 不定元的值','计算 X 在 '+a+' 处的值。','不定元 X 的值就是代入的元素。','The indeterminate evaluates to the input.','rw [evalX]');
  if(k.includes('-'+a+'=0'))return move('③ 差为零','证明 '+a+'^q − '+a+' = 0。','将差为零转化为两个元素相等。','Express a vanishing difference as an equality.','rw [subZero]');
  if(k==='0^q=0')return move('③ 零元','证明 0 的 q 次幂为 0。','零的幂为零需要哪个指数条件？','Which condition on the exponent is needed for a power of zero?','apply zeroPow');
  if(k==='0<q')return move('③ 正指数','证明 q 为正整数。','已知 q 大于 1，可以用不等式的传递性。','Derive positivity from q > 1.','apply positive');
  if(k===a+'^q='+a){
    if(has(a+'=0'))return move('③ 零元','在 '+a+' = 0 时验证等式。','把零元的值代入幂等式。','Substitute zero into the equation.','rw ['+find(a+'=0')+']');
    if(has('¬'+a+'=0')||has(a+'≠0'))return move('③ 非零元','在非零条件下证明 '+a+'^q = '+a+'。','乘法群的阶为 q − 1。把 q 次幂写成 q − 1 次幂与原元素的乘积。','The multiplicative group has order q − 1. Separate one factor from the power.','rw [powerStep]');
    return move('③ 按零元分类','证明任意域元素满足 '+a+'^q = '+a+'。','乘法群的结论不能用于零元，应先区分哪两种情况？','Zero is not in the multiplicative group. Which cases are needed?','by_cases h : '+a+' = 0');
  }
  if(k.includes('^(q-1)'))return move('③ 乘法群','计算非零元的 q − 1 次幂。','该元素的阶整除乘法群的阶。用 Lagrange 定理，并核对非零前提。','The order of the element divides the order of the group. Check the nonzero hypothesis.','rw [lagrange]');
  if(k.startsWith('1*'))return move('③ 单位律','验证左乘 1 不改变元素。','使用乘法单位元的性质。','Recall the left identity.','rw [oneMul]');
  if(k.endsWith('≠0'))return move('③ 非零前提','核对元素属于乘法群的条件。','非零分支中已经排除了等于 0 的情形。','This is the assumption of the nonzero case.','assumption');
};
export const finiteRoots=exercise({
  id:'4-4',title:['有限域上的线性因子分解','Factorization over a finite field'],
  task:['设有限域 F 的阶为 q。证明在 F[X] 中有 X^q − X = ∏ₐ∈F (X − a)。',
    'For a finite field F with q elements, prove X^q − X = ∏ₐ∈F (X − a) in F[X].'],
  defs:[
    def('根与首一性','Roots and monicity','g(a) = 0 时称 a 为 g 的根。最高次项系数为 1 的多项式称为首一多项式。','A root satisfies g(a) = 0. A monic polynomial has leading coefficient 1.'),
    def('有限域的乘法群','Multiplicative group','F 中非零元在乘法下构成群 Fˣ，其阶为 q − 1。','The nonzero elements of F form a group of order q − 1.'),
  ],
  note:'P 表示 F[X]，product 表示 ∏ₐ∈F (X − a)。Monic g 表示 g 首一，deg g 表示次数，ev g a 表示 g(a)。',
  conclusion:['0 及每个非零元素都满足 a^q = a。X^q − X 首一、次数为 q，故这 q 个互异的根给出了全部线性因子。','All q distinct field elements are roots. Monicity and degree determine the polynomial.'],
  setup:'(F P : Type) [Mul F] [OfNat F 0] [OfNat F 1] [Sub F] [Pow F Nat] [Sub P] [Pow P Nat] (ev : P → F → F) (Monic : P → Prop) (deg : P → Nat)',
  vars:'(q : Nat) (X product : P)',goals:[['factorization','根分解','X ^ q - X = product']],statement:'X ^ q - X = product',
  alternatives:[proof.replace('intros','intro t').replace('h : a = 0','hz : t = 0').replace('rw [h]','rw [hz]')],
  book,proof,names:['a','h'],prelude,tools:['contradiction'],apply:['splitRoots','monicDiff','degreeDiff','zeroPow','positive'],exact:['cardMin','oneMul'],
  rw:['evalSub','evalPow','evalX','subZero','powerStep','lagrange','oneMul'],
  by_cases:f=>[...f].filter(([,type])=>type==='F').flatMap(([a])=>[testCase(a+' = 0'),testCase(a+' = 1')]),
  explain:(n,t)=>n==='q'?'域 F 的阶':n==='X product'?'不定元与所有一次因子的乘积':t.endsWith('=0')?(t.startsWith('¬')?'非零元，可在乘法群中计算':'所取元素是域的零元'):null,read,
});
