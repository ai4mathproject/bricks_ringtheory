import {exercise,def,fact,move} from './studio.js';

const prelude=`def RingHom {P F : Type} [Add P] [Mul P] [OfNat P 1] [Add F] [Mul F] [OfNat F 1]
    (ev : P → F) : Prop :=
  (∀ p q, ev (p + q) = ev p + ev q) ∧ (∀ p q, ev (p * q) = ev p * ev q) ∧ ev 1 = 1

def principal {P : Type} [Dvd P] (g : P) (p : P) := g ∣ p
def ProperOver {P : Type} [Dvd P] [OfNat P 1] (isIdeal : (P → Prop) → Prop)
    (J : P → Prop) (g : P) := isIdeal J ∧ ¬ J 1 ∧ ∀ p, g ∣ p → J p

theorem fourParts {A B K M T : Prop} (first : A ∧ B) (second : K)
    (third : A → B → K → M) (fourth : M → T) : (A ∧ B) ∧ K ∧ M ∧ T :=
  let hm := third first.1 first.2 second
  ⟨first,second,hm,fourth hm⟩`;
const add='∀ p q : P, ev (p + q) = ev p + ev q';
const mul='∀ p q : P, ev (p * q) = ev p * ev q';
const one='ev 1 = 1';
const onto='∀ b : F, ∃ p : P, ev p = b';
const ker='∀ p : P, ev p = 0 ↔ L ∣ p';
const maximal='Maximal L';
const over='∀ (J : P → Prop) (hj : ProperOver isIdeal J L), J = principal L';
const byKernel='∀ g : P, RingHom ev → ('+onto+') → (∀ p : P, ev p = 0 ↔ g ∣ p) → FieldQuotient g';
const book=[
  fact('evalAdd',add,'和的求值公式','Evaluation of a sum','代入 a 与多项式加法相容。','Evaluation at a preserves sums.','p,q ∈ F[X]','(p+q)(a) = p(a) + q(a)'),
  fact('evalMul',mul,'积的求值公式','Evaluation of a product','代入 a 与多项式乘法相容。','Evaluation at a preserves products.','p,q ∈ F[X]','(pq)(a) = p(a)q(a)'),
  fact('evalOne',one,'单位多项式的值','Evaluation of one','常数多项式 1 在任意点的值为 1。','The polynomial 1 has value 1 at every point.','a ∈ F','ev 1 = 1'),
  fact('evalConst','∀ b : F, ev (C b) = b','常数多项式的值','Evaluation of a constant','C b 是常数项为 b 的常数多项式。','C b denotes the constant polynomial with value b.','b ∈ F','ev (C b) = b'),
  fact('factor','∀ p : P, L ∣ p ↔ ev p = 0','因式定理','Factor theorem','p 除以 X − a 的余式是常数 p(a)，整除等价于余式为零。',
    'The remainder upon division by X − a is p(a).','p ∈ F[X]','X − a ∣ p ↔ p(a) = 0'),
  fact('byKernel',byKernel,'第一同构定理（引用已证同态）','First isomorphism theorem with a homomorphism proof',
    '把保加法、保乘法和保单位元合称 RingHom ev。再检查满射性和核，就能确定商环同构于 F。','A homomorphism proof bundles the three operation laws. Check surjectivity and the kernel to identify the quotient with F.',
    'RingHom ev, im ev = F, ker ev = (g)','FieldQuotient g',{proved:true}),
  fact('iso','∀ g : P, ('+add+') → ('+mul+') → '+one+' → ('+onto+') → (∀ p : P, ev p = 0 ↔ g ∣ p) → FieldQuotient g',
    '第一同构定理（逐条核对运算）','First isomorphism theorem with separate operation laws',
    '满同态的定义域按核取商后同构于陪域。这里陪域 F 是域，同构保持域结构。',
    'The quotient by the kernel of a surjective homomorphism is isomorphic to its codomain, here a field.',
    ['ev 是满环同态，ker ev = (g)','ev is a surjective ring homomorphism, ker ev = (g)'],['F[X]/(g) 同构于 F，故为域','F[X]/(g) is isomorphic to F, hence a field']),
  fact('criterion','∀ g : P, Maximal g ↔ FieldQuotient g','极大理想与商域','Maximal ideal criterion',
    '对 F[X] 的理想 (g)，极大性等价于商环是域。','An ideal is maximal exactly when its quotient is a field.',
    'g ∈ F[X]','Maximal g ↔ FieldQuotient g',{origin:'2-2'}),
  fact('maxDef','∀ {g : P}, Maximal g → ∀ {J : P → Prop}, ProperOver isIdeal J g → J = principal g',
    '极大理想的包含判据','Containment of a maximal ideal',
    '若极大理想被一个真理想包含，则这两个理想相等。','A proper ideal containing a maximal ideal equals it.',
    ['(g) 极大，(g) ⊆ J ⊊ F[X]','(g) maximal, (g) ⊆ J ⊊ F[X]'],'J = (g)'),
];
const mapOnto='RingHom ev ∧ ('+onto+')';
const proof=[
  'constructor','constructor','exact evalAdd','constructor','exact evalMul','exact evalOne',
  'intros','use (C b)','rw [evalConst]',
  'intros','rw [factor]',
  'rw [criterion]','apply byKernel','exact hom','exact surj','exact ker',
  'intros','apply maxDef','assumption','assumption',
].join('\n');
function read(s){
  const {key:k,name,has,vars}=s;
  const third=name?.startsWith('maximality') || s.facts.has('surj');
  const show=(label,text,zh,en,cmd)=>move(label,text,zh,en,cmd);
  const targetAdd=/ev\(\w+\+\w+\)/.test(k), targetMul=/ev\(\w+\*\w+\)/.test(k);
  if(k.startsWith('RingHomev∧')) return show('① 满同态','证明求值映射是满的环同态。','满同态需要分别验证同态性质和满射性。','Separate the homomorphism property and surjectivity.','constructor');
  if(k==='RingHomev' && third) return show('③ 同态','核对求值映射的同态性质。','第一问中已经同时证明了三条运算性质，哪条条件记录了这一结论？','The first part supplies the homomorphism proof.','exact hom');
  if(k==='RingHomev') return show('① 同态性质','验证加法、乘法和单位元的像。','把加法相容性与其余两项条件分开。','Separate additivity from the remaining properties.','constructor');
  if(k.includes('∧') && targetMul) return show('① 乘法与单位元','证明映射保持乘法与单位元。','两条性质需要各自的证明。','Check the two properties separately.','constructor');
  if(targetAdd||targetMul||k==='ev1=1'){
    const which=targetAdd?'加法':targetMul?'乘法':'单位元';
    return show((third?'③ ':'① ')+which,'证明求值保持'+which+'。','考虑'+which+'对应的求值公式。代入相同的 a 后，两边结果相同。','Recall the evaluation formula for this operation.',
      'exact '+(targetAdd?'evalAdd':targetMul?'evalMul':'evalOne'));
  }
  if(k.startsWith('∀') && k.includes('∃')) return third?
    show('③ 满射性','验证同构定理所需的满射性。','第一问已经证明了每个 b ∈ F 都有原像。','The first part established surjectivity.','exact surj'):
    show('① 满射性','证明每个域元素都有多项式原像。','任取 b ∈ F，需构造一个满足 p(a) = b 的多项式。','Fix any b in F and seek a preimage.','intros');
  if(k.startsWith('∃'))return show('① 构造原像','求在 a 处取指定值的多项式。','哪类多项式的值与求值点无关？记 C 表示常数多项式嵌入。','Which polynomials take the same value at every point? C denotes the constant embedding.','use');
  if(/^ev\(C(\w+)\)=\1$/u.test(k)) return show('① 验证原像','核对所选常数多项式的值。','代入 a 后，常数项保持不变。','Evaluate the constant polynomial.','rw [evalConst]');
  if(k.startsWith('∀')&&k.includes('∣'))return third?
    show('③ 核的条件','核对商掉的理想是否恰为核。','第二问中得到的等价命题正是核的刻画。','The second part identifies this kernel.','exact ker'):
    show('② 核','证明核中的多项式恰好是 L 的倍数。','先任取一个多项式，逐个比较两种归属条件。','Consider an arbitrary polynomial and compare the two membership tests.','intros');
  if(k.includes('∣')&&k.includes('↔'))return show('② 因式定理','证明在 a 处取零等价于被 X − a 整除。','p 除以 X − a 的余式是多少？','What is the remainder modulo X − a?','rw [factor]');
  if(k==='MaximalL')return has(k)?show('④ 引用极大性','证明 (X − a) 极大。','第三问已得极大性。','The previous part proves maximality.','assumption'):
    show('③ 极大性','证明主理想 (X − a) 极大。','按这个理想取商。若商环是域，能得到什么结论？','Which property of a quotient characterizes maximality?','rw [criterion]');
  if(k==='FieldQuotientL')return show('③ 商域','证明 F[X]/(X − a) 是域。','先前已得到满同态及其核。用哪条定理能将这个商环与 F 联系起来？','Which theorem identifies the quotient by the kernel with the image?','apply byKernel');
  if(k.includes('ProperOver')){
    if(k.startsWith('∀')||k.includes('→'))return show('④ 任意真理想','证明包含 (X − a) 的真理想只能等于它。','任取满足包含关系的真理想 J。','Fix a proper ideal containing (X − a).','intros');
    return show('④ 核对包含','核对 J 的条件。','J 的真性和包含关系均已假设。','The hypothesis includes properness and containment.','assumption');
  }
  if(k.includes('=principalL'))return show('④ 理想相等','证明 J = (X − a)。','极大理想不可能严格包含于另一个真理想。','A maximal ideal admits no strictly larger proper ideal.','apply maxDef');
  if(k.startsWith('ev') && vars('F').length)return show('① 验证原像','核对选择的多项式。','代入 a 后，所选多项式能对任意 b 取到指定值吗？','Does the chosen polynomial evaluate to the prescribed value for every b?','undo');
}
export const evaluation=exercise({
  id:'2-3',title:['多项式的求值同态','Polynomial evaluation'],
  task:['设 F 为域，a ∈ F，定义 φ : F[X] → F，φ(p) = p(a)。\n① 证明 φ 是满环同态。\n② 求 ker φ。\n③ 证明 (X − a) 是极大理想。\n④ 若 J 是包含 (X − a) 的真理想，证明 J = (X − a)。',
    'Fix a in a field F and let φ(p) = p(a) on F[X].\n① Prove φ is a surjective ring homomorphism.\n② Determine its kernel.\n③ Prove (X − a) maximal.\n④ Prove every proper ideal containing (X − a) equals it.'],
  defs:[
    def('满环同态','Surjective ring homomorphism','环同态保持加法、乘法与 1。满射要求每个 b ∈ F 都有原像。','A unital ring homomorphism preserves addition, multiplication and 1. Every element of the target must have a preimage.'),
    def('核与主理想','Kernel and principal ideal','ker φ = {p | φ(p) = 0}。主理想 (g) 由 g 的所有倍数组成，写作 principal g。','The kernel consists of polynomials mapping to zero. The ideal (g) consists of the multiples of g.'),
    def('包含关系','Containment','若 (L) ⊆ J 且 J 是真理想，则写作 ProperOver isIdeal J L。这里的包含允许相等。','ProperOver isIdeal J L denotes a proper ideal J containing (L).'),
  ],
  note:'P 表示 F[X]，ev 表示 φ，C b 是常数多项式 b，L = X − a。Maximal L 与 FieldQuotient L 分别表示 (L) 极大与 F[X]/(L) 是域。',
  conclusion:['由因式定理，ker φ = (X − a)。常数多项式保证满射，故商环同构于 F，理想极大。','The factor theorem identifies the kernel. Surjectivity yields F[X]/(X − a) ≅ F, giving maximality.'],
  alternatives:[proof.replace('apply byKernel\nexact hom','apply iso\nexact evalAdd\nexact evalMul\nexact evalOne')],
  setup:'(P F : Type) [Add P] [Mul P] [OfNat P 1] [Dvd P] [Add F] [Mul F] [OfNat F 1] [OfNat F 0] (ev : P → F) (C : F → P) (Maximal FieldQuotient : P → Prop) (isIdeal : (P → Prop) → Prop)',
  vars:'(L : P)',book,prelude,proof,statement:'('+mapOnto+') ∧ ('+ker+') ∧ '+maximal+' ∧ ('+over+')',
  goals:[['hom','① 满同态',mapOnto],['kernel','② 核',ker],['maximality','③ 极大性',maximal,['hom : RingHom ev','surj : '+onto,'ker : '+ker]],['over','④ 任意真理想',over,['hm : Maximal L']]],
  opening:'have byKernel : '+byKernel+' := fun g h => iso g h.1 h.2.1 h.2.2\n  refine fourParts ?hom ?kernel (fun hom surj ker => ?maximality) (fun hm => ?over)',
  apply:['byKernel','iso','maxDef','evalAdd','evalMul','evalOne'],exact:['evalAdd','evalMul','evalOne','evalConst','factor'],
  rw:['evalAdd','evalMul','evalOne','evalConst','factor','criterion'],have:['iso','criterion','evalConst','factor'],use:'Polynomial',
  heads:['Maximal','FieldQuotient','ProperOver','RingHom'],
  explain:(name,t)=>{
    if(t==='RingHomev')return '① 求值是环同态';
    if(name==='L')return '一次多项式 X − a';
    if(t==='P→Prop')return '多项式集合';
    if(t.startsWith('ProperOver'))return 'J 是包含 (X − a) 的真理想';
    if(t==='MaximalL')return '③ (X − a) 为极大理想';
    if(t.includes('∃'))return '① 每个 b ∈ F 都有原像';
    if(t.includes('∣'))return '② 核等于 (X − a)';
  },read,
});
