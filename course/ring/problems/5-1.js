import {exercise,def,fact,move,unpack,testCase,splitOptions} from './studio.js';

const prelude=`theorem noSmaller {a b : Nat} (le : a ≤ b) : ¬ b < a := Nat.not_lt_of_ge le`;
const book=[
  fact('division','∀ f m : P, m ≠ 0 → ∃ q r : P, f = m*q+r ∧ (r ≠ 0 → deg r < deg m)',
    '域上多项式的带余除法','Polynomial division over a field',
    '以非零多项式 m 除 f。反复消去最高次项，最后得到的余式或者是零，或者次数严格小于除式的次数。只在余式非零时比较次数。',
    'Cancel leading terms using the nonzero divisor m. A nonzero remainder has degree strictly smaller than the divisor.',
    'f,m ∈ F[X], m ≠ 0','∃ q,r ∈ F[X], f = mq + r, r ≠ 0 → deg r < deg m'),
  fact('evalAdd','∀ x y : P, ev (x+y) = ev x + ev y','和的求值','Evaluation of a sum',
    '将 u 代入和式，可以分别求值再相加。','Evaluation at u preserves addition.','x,y ∈ F[X]','(x + y)(u) = x(u) + y(u)'),
  fact('evalMul','∀ x y : P, ev (x*y) = ev x * ev y','积的求值','Evaluation of a product',
    '将 u 代入乘积，可以分别求值再相乘。','Evaluation at u preserves multiplication.','x,y ∈ F[X]','(xy)(u) = x(u)y(u)'),
  fact('zeroMul','∀ x : E, 0*x = 0','零乘任意元素','Multiplication by zero',
    '这里的 0 是求值所在的扩域 E 的零元。','This zero is in the field of evaluation.','x ∈ E','0 · x = 0'),
  fact('zeroAdd','∀ x : E, 0+x = x','域中左加零','Left additive identity in E',
    '求值后，扩域中的零元加任何元素都得到该元素。','Zero in the extension field is the additive identity.','x ∈ E','0 + x = x'),
  fact('addZero','∀ g : P, g+0 = g','多项式右加零','Adding the zero polynomial',
    '多项式每个系数加 0 都不变。','Each coefficient is unchanged by adding zero.','g ∈ F[X]','g + 0 = g'),
  fact('minimal','∀ g : P, g ≠ 0 → ev g = 0 → deg m ≤ deg g',
    '极小多项式的次数下界','Minimality of the degree',
    '极小多项式在所有以 u 为根的非零多项式中次数最小。首一条件用于规范化，不要求比较对象 g 首一。',
    'The minimal polynomial has least degree among all nonzero polynomials vanishing at u. The other polynomial need not be monic.',
    'g ∈ F[X], g ≠ 0, g(u) = 0','deg m ≤ deg g'),
  fact('noSmaller','∀ {a b : Nat}, a ≤ b → ¬ b < a','小于等于排除反向的严格不等式','A lower bound rules out a smaller value',
    '若 b 不小于 a，同时又有 b < a，传递性将给出 a < a。','Transitivity would otherwise give a < a.','a ≤ b','¬ (b < a)',{proved:true}),
];
const proof=['have hd := division f m hm0','obtain ⟨q, r, he, hr⟩ := hd','use q','rw [he] at hf','rw [evalAdd] at hf',
  'rw [evalMul] at hf','rw [hm] at hf','rw [zeroMul] at hf','rw [zeroAdd] at hf','by_cases hz : r = 0',
  'rw [he]','rw [hz]','rw [addZero]','have lt := hr hz','have le := minimal r hz hf','apply noSmaller at le','contradiction'].join('\n');
function read(s) {
  const {key:k,find,like,match,fresh}=s;
  const [equation,parts]=match(/^f=m\*([\p{L}\p{N}_']+)\+([\p{L}\p{N}_']+)$/u);
  const [,q,r]=parts||[];
  if(k.startsWith('∃')) {
    if(equation)return move('选取商','给出一个多项式，使 f 是 m 和它的乘积。','比较带余除法的等式与整除的定义。若余式为零，哪个多项式正是所需的因子？','Compare the division equation with divisibility. If the remainder vanishes, which factor is needed?','use');
    const div=like(/^∃.*f=m\*/u);
    if(div)return move('读出除法结果','确定商、余式、除法等式和余式的次数限制。','商和余式是两个多项式。保留等式和非零余式的次数上界。','Name both polynomials and keep the equation and degree bound.','obtain ⟨q, r, he, hr⟩ := '+div);
    return move('整除','证明 m 整除 f。','用 m 除 f，先得到商和余式。带余除法需要除式满足什么条件？','Divide f by m. Which hypothesis about the divisor is needed?','have '+fresh('hd')+' := division f m hm0');
  }
  if(!k.includes('=m*'))return null;
  if(!q||!k.endsWith('=m*'+q))return move('核对商','核对所选因子是否能给出整除等式。','从带余除法的等式中辨认商。若还没有除法等式，先做带余除法。','Identify the quotient in the division equation. If necessary, start with polynomial division.','undo');
  const zero=find(r+'=0'),nz=find('¬'+r+'=0')||find(r+'≠0');
  if(zero){
    if(k.startsWith('f='))return move('余式为零','在余式为零的条件下证明 f = m · '+q+'。','用带余除法等式替换目标左边的 f。','Replace f by its quotient and remainder expression.','rw ['+equation+']');
    if(k.includes('+'+r+'='))return move('代入零余式','消去余式 '+r+'。','本分支已知余式为零。','Substitute the equality from this case.','rw ['+zero+']');
    return move('商的等式','验证右加零多项式不改变乘积。','零多项式是加法单位元。','The zero polynomial is an additive identity.','rw [addZero]');
  }
  const rem=find('ev'+r+'=0');
  if(!rem){
    const next=[
      ['evf=0',equation,'在 u 处求值','要判断余式在 u 处的值，把除法等式代入已知条件 f(u) = 0。','Substitute the division equation into f(u) = 0.'],
      ['ev(m*'+q+'+'+r+')=0','evalAdd','和的求值','先将一个和的值写成两个值的和。','Evaluate the sum term by term.'],
      ['ev(m*'+q+')+ev'+r+'=0','evalMul','积的求值','将乘积的值写成两个值的积。','Evaluate the product factor by factor.'],
      ['evm*ev'+q+'+ev'+r+'=0','hm','极小多项式的根','u 是 m 的根，因此 m(u) 是多少？','What is m(u), given that u is a root of m?'],
      ['0*ev'+q+'+ev'+r+'=0','zeroMul','乘积为零','一个因子为零时，乘积是多少？','What is the product with a zero factor?'],
      ['0+ev'+r+'=0','zeroAdd','余式的值','加上零元不改变元素。保留下来的等式说明谁也以 u 为根？','Adding zero changes nothing. Which polynomial also vanishes at u?'],
    ].find(([type])=>find(type));
    if(next) return move(next[2],'证明 f = m · '+q+'，即余式 '+r+' 为零。',next[3],next[4],'rw ['+next[1]+'] at '+find(next[0]));
  }
  if(!nz)return move('余式是否为零','已知 '+r+'(u) = 0，证明 f = m · '+q+'。','极小性只能用在非零多项式上。按余式是否为零分两种情况。','Minimality concerns nonzero polynomials. Separate the two cases for the remainder.','by_cases hz : '+r+' = 0');
  const upper=find('deg'+r+'<degm'), lower=find('degm≤deg'+r);
  if(!upper)return move('非零余式的上界','在余式非零的条件下完成证明。','带余除法给出了一个带前提的次数上界。现在该前提成立。','Apply the conditional degree bound to the nonzero remainder.','have '+fresh('lt')+' := '+find(r+'≠0→deg'+r+'<degm')+' '+nz);
  if(lower)return move('比较次数','核对余式次数的上下界能否同时成立。','把次数下界改写为对严格反向不等式的否定。','Express the lower bound as the negation of the reverse strict inequality.','apply noSmaller at '+lower);
  if(find('¬deg'+r+'<degm'))return move('排除非零余式','在非零余式分支中完成证明。','同一个严格不等式及其否定已经同时出现。','The strict inequality and its negation are both available.','contradiction');
  return move('非零余式的下界','在余式非零的条件下完成证明。','余式非零，又以 u 为根。它的次数与 m 的次数有什么关系？','The remainder is nonzero and vanishes at u. Compare its degree with that of m.','have '+fresh('le')+' := minimal '+r+' '+nz+' '+rem);
}
export const minimalPolynomial=exercise({
  id:'5-1',title:['极小多项式与整除','Divisibility by the minimal polynomial'],
  task:['设 E 是域 F 的扩域，u ∈ E 在 F 上代数，m 是 u 在 F 上的极小多项式。给定 f ∈ F[X]，已知 f(u) = 0，证明 m 整除 f。',
    'Let u in an extension E be algebraic over F with minimal polynomial m. If f ∈ F[X] satisfies f(u) = 0, prove that m divides f.'],
  defs:[
    def('代数元与极小多项式','Algebraic element and minimal polynomial','如果某个非零的 F 系数多项式在 u 处取零，则 u 在 F 上代数。其中次数最小的首一多项式称为 u 的极小多项式。','An algebraic element is a root of a nonzero polynomial over F. Its minimal polynomial is the monic polynomial of least degree vanishing at it.'),
    def('多项式的整除','Polynomial divisibility','m ∣ f 表示存在 q ∈ F[X] 使 f = m · q。','The assertion m ∣ f means f = m · q for some polynomial q over F.'),
  ],
  note:'P 表示 F[X]。ev g 表示将 u 代入 g 得到的域元素 g(u)。g = 0 表示 g 是零多项式，ev g = 0 只表示 u 是它的一个根。',
  setup:'(P E : Type) [Add P] [Mul P] [OfNat P 0] [Add E] [Mul E] [OfNat E 0] (ev : P → E) (deg : P → Nat)',
  vars:'(m f : P) (hm0 : m ≠ 0) (hm : ev m = 0) (hf : ev f = 0)',
  goals:[['divides','整除','∃ q : P, f = m*q']],statement:'∃ q : P, f = m*q',
  alternatives:[proof.replace('q, r, he, hr','v, w, de, dr').replace('use q','use v').replaceAll('[he]','[de]').replaceAll('hz','hw').replace('r = 0','w = 0').replace('hr hw','dr hw').replace('minimal r','minimal w')],
  prelude,book,proof,use:'Polynomial',names:['q','r'],tools:['contradiction','exfalso'],apply:['noSmaller','minimal'],have:['division','minimal','noSmaller'],
  exact:['zeroMul','zeroAdd','addZero'],rw:['evalAdd','evalMul','zeroMul','zeroAdd','addZero'],
  obtain:f=>splitOptions(f,(src,t)=>t.startsWith('∃')&&unpack(src,'q r he hr')),
  by_cases:f=>[...f].filter(([,type])=>type==='P').map(([n])=>testCase(n+' = 0','hz')),
  explain:(n,t)=>t==='P'?(n==='m f'?'极小多项式 m 和给定多项式 f':'F 系数多项式'):t.startsWith('∃')?'带余除法给出商、余式和次数限制':
    t.includes('→')?'余式非零时，它的次数小于除式的次数':t.includes('≠0')?'极小多项式非零':t==='evm=0'?'u 是极小多项式 m 的根':t==='evf=0'?'u 是给定多项式 f 的根':
    t.startsWith('ev(m*')&&t.includes('+')&&!t.includes('+ev')?'带余除法等式右边在 u 处的值为零':t.startsWith('ev(m*')?'乘积的值与余式的值相加为零':
    t.startsWith('evm*')?'m(u) 与商的值相乘，再加上余式的值，结果为零':t.startsWith('0*')?'乘积中有一个因子为 0':t.startsWith('0+')?'零加余式的值等于零':
    t.startsWith('ev')?'u 也是余式的根':
    t.includes('=m*')?'带余除法等式':t.includes('≤')?'极小性给出的次数下界':t.includes('<')?(t.startsWith('¬')?'排除次数更小的情形':'带余除法给出的次数上界'):t.includes('=0')?(t.startsWith('¬')?'多项式非零':'多项式为零'):null,
  conclusion:['在 u 处求值，得到 r(u) = 0。若 r 非零，带余除法给出 deg r < deg m，极小性却给出 deg m ≤ deg r。因此余式为零，m ∣ f。','The remainder vanishes at u. If nonzero it would have degree both below and at least that of m, so it is zero.'],read,
});
