import {exercise,def,fact,move,unpack,either,testCase,splitOptions} from './studio.js';
import {idealLaws,ringSetup} from './ideal-laws.js';
const prelude=idealLaws+'\n'+`def SimpleRegular (R : Type) [Add R] [Mul R] [Sub R] [OfNat R 0] :=
  ∀ (J : Ideal R) (hn : ∃ z, z ∈ J ∧ z ≠ 0) (x : R), x ∈ J
def IsField (R : Type) [Mul R] [OfNat R 0] [OfNat R 1] :=
  (1 : R) ≠ 0 ∧ ∀ (a : R) (ha : a ≠ 0), ∃ b, a*b = 1
theorem submodules : SimpleRegular R ↔
    ∀ (J : Ideal R) (hn : ∃ z, z ∈ J ∧ z ≠ 0) (x : R), x ∈ J := Iff.rfl
theorem fieldDef : IsField R ↔
    (1 : R) ≠ 0 ∧ ∀ (a : R) (ha : a ≠ 0), ∃ b, a*b = 1 := Iff.rfl
theorem inverses (hf : IsField R) : ∀ (a : R) (ha : a ≠ 0), ∃ b, a*b = 1 := hf.2`;
const simple='SimpleRegular R';
const field='IsField R';
const book=[
  fact('submodules','SimpleRegular R ↔ ∀ J : Ideal R, (∃ z, z ∈ J ∧ z ≠ 0) → ∀ x, x ∈ J',
    '正则模的单性判据','Simplicity of the regular module',
    'R 非零。它的子模正是理想，所以单性等价于每个含非零元的理想都等于 R。',
    'The module is nonzero. Its submodules are ideals, so each ideal containing a nonzero element must be R.',
    '1 ≠ 0',['每个非零理想都含 R 的全部元素','Every nonzero ideal contains all of R'],{proved:true}),
  fact('fieldDef','IsField R ↔ (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → ∃ b, a*b=1',
    '域的逆元判据','Field criterion',
    '非平凡含幺交换环是域，当且仅当它的每个非零元素可逆。','Every nonzero element must have a multiplicative inverse.',
    ['含幺交换环 R','Commutative ring with identity R'],'1 ≠ 0 ∧ ∀ a ≠ 0, ∃ b, ab = 1',{proved:true}),
  fact('inverses','IsField R → ∀ a : R, a ≠ 0 → ∃ b, a*b = 1',
    '域中非零元可逆','Every nonzero field element is invertible',
    '从域的定义中提取乘法逆元的存在性。','Extract the inverse property from the field assumption.',
    'IsField R','∀ a ≠ 0, ∃ b, ab = 1',{proved:true}),
  fact('memPrincipal','∀ a x : R, x ∈ principal a ↔ ∃ b : R, a*b=x',
    '主理想的元素表示','Membership in a principal ideal',
    '主理想 (a) 是所有 ab 的集合。特别地，1 ∈ (a) 表示 a 有乘法逆元。','The principal ideal (a) consists of the multiples of a.',
    'a,x ∈ R','x ∈ (a) ↔ ∃ b, ab = x'),
  fact('mulOne','∀ a : R, a*1=a','乘法单位律','Right identity','任何元素乘以 1 都不变。','Multiplying by 1 preserves each element.','a ∈ R','a·1 = a'),
  fact('whole','∀ {J : Ideal R}, (1 : R) ∈ J → ∀ x, x ∈ J',
    '含 1 的理想是全环','An ideal containing one is the whole ring','由 x = 1·x 及理想的吸收性可得任意 x 都在 J 中。','Write x = 1·x and invoke absorption.','1 ∈ J','∀ x ∈ R, x ∈ J'),
  fact('absorb','∀ {J : Ideal R} {x : R}, x ∈ J → ∀ y : R, x*y ∈ J',
    '理想的吸收性','Ideal absorption','理想对乘以任意环元素封闭。','Multiplication by a ring element preserves ideal membership.','x ∈ J, y ∈ R','xy ∈ J',{proved:true}),
];
const proof=[
  'intro hs','rw [submodules] at hs','rw [fieldDef]','constructor','assumption','intros',
  'rw [← memPrincipal]','apply hs','use a','constructor','rw [memPrincipal]','use 1','rw [mulOne]','assumption',
  'intro hf','apply inverses at hf','rw [submodules]','intros',
  'obtain ⟨a, ha, hz⟩ := hn','have hu := hf a hz','obtain ⟨b, hb⟩ := hu','apply whole','rw [← hb]','apply absorb','assumption',
].join('\n');
function read(s){
  const {key:k,find,has,like,match,fresh}=s;
  const fwd=!!s.name?.startsWith('toField')||k==='SimpleRegularR→IsFieldR'||has('SimpleRegularR')||!!like(/^∀.*IdealR/u);
  const show=(text,zh,en,cmd,label)=>move(label||(fwd?'① 单模 ⇒ 域':'② 域 ⇒ 单模'),text,zh,en,cmd);
  if(k==='SimpleRegularR→IsFieldR')return show('假设正则模是单模，证明 R 是域。','先把单性写成关于理想的条件。','Assume simplicity of the regular module.','intro hs');
  if(k==='IsFieldR→SimpleRegularR')return show('假设 R 是域，证明正则模是单模。','域中每个非零元都满足什么性质？','What property holds for every nonzero element in a field?','intro hf');
  if(has('SimpleRegularR'))return show('证明 R 是域。','正则模的子模就是理想。单性对非零理想有什么限制？','What does simplicity imply for each nonzero ideal?','rw [submodules] at '+find('SimpleRegularR'));
  if(has('IsFieldR'))return show('证明 R 的正则模是单模。','把域的条件转化为每个非零元都有乘法逆元。','Extract the inverse property of a field.','apply inverses at '+find('IsFieldR'));
  const both=like(/^(?:\(1:R\)|1)≠0∧/u);
  if(both)return show('证明 R 的正则模是单模。','从合取条件中单独取出非零元可逆的性质。','Separate the inverse property from nontriviality.','rcases '+both+' with ⟨hne, inv⟩');
  if(k==='IsFieldR')return show('证明 R 为域。','使用含幺交换环成为域的逆元判据。','Which conditions make a commutative ring a field?','rw [fieldDef]');
  if(k==='SimpleRegularR')return show('证明正则模的单性。','等价地，需要证明每个非零理想是全环。','Express simplicity in terms of nonzero ideals.','rw [submodules]');
  if(k.startsWith('∀')||k.includes('→')&&!k.startsWith('1≠0∧'))return show(fwd?'证明每个非零元都有乘法逆元。':'证明每个非零理想都等于全环。',
    fwd?'先任取一个非零元素。':'任取一个含非零元的理想和一个环元素。','Introduce the arbitrary objects and their hypotheses.','intros');
  if(k.startsWith('∃')) {
    if(k.includes('∈principal'))return show('证明主理想含有非零元。','生成元非零。它是否属于自己生成的理想？','Can a generator witness nontriviality of its principal ideal?','use','① 非零主理想');
    if(k.endsWith('=1'))return show('证明存在乘法逆元。','存在 b 满足 ab = 1 等价于 1 属于哪个主理想？','Which principal ideal contains 1 exactly when a has an inverse?','rw [← memPrincipal]','① 逆元');
    return show('把生成元表示为自身的倍数。','哪个因子乘以任意环元素都不改变该元素？','Which factor leaves every element unchanged?','use','① 生成元');
  }
  if(k.startsWith('1≠0∧'))return show('核对非平凡性和非零元可逆。','把已给出的 1 ≠ 0 与尚待证明的逆元条件分开。','Separate nontriviality from the inverse condition.','constructor');
  if(k.includes('∧'))return show('证明所选元素在主理想中且非零。','这两个条件中，哪一个已经给出？','Which condition is already known?','constructor');
  if(has(k))return show('核对 '+s.target+'。','已有假设正好给出了这条条件。','This is one of the hypotheses.','assumption','引用 '+find(k));
  if(k.includes('∈principal')) {
    if(k.startsWith('1∈'))return show('证明 1 属于这个主理想。','单性保证非零理想是全环。应用这个性质时还需要证明理想非零。','Apply simplicity to the principal ideal. It remains to show it is nonzero.','apply '+like(/^∀.*IdealR/u),'① 理想含 1');
    return show('证明生成元属于它生成的主理想。','由主理想的定义，需要把生成元写成自身的倍数。','Restate membership as an equation for a multiple.','rw [memPrincipal]','① 生成元归属');
  }
  if(k.includes('=')&&k.includes('*'))return k.includes('*1=')?show('核对乘法等式。','利用乘法单位律。','Recall the multiplicative identity.','rw [mulOne]'):show('检验乘法等式。','这个因子是否对任意非零元都成立？','Does the chosen factor work for every nonzero element?','undo');
  if(k.includes('∈')){
    const hn=like(/^∃.*∈.*∧.*≠0/u);
    if(hn)return show('证明任意给定的环元素属于该理想。','理想非零保证存在一个非零元。取出它及两条性质。','Extract the nonzero element and both hypotheses.','obtain ⟨a, ha, hz⟩ := '+hn);
    const inv=like(/^∀.*∃.*=1/u);
    const exists=like(/^∃.*\*.*=1$/u);
    if(exists)return show('证明任意给定的环元素属于该理想。','取出乘法逆元及乘积等于 1 的等式。','Extract the inverse and its equation.','obtain ⟨b, hb⟩ := '+exists);
    const [hb,eq]=match(/^(\w+)\*(\w+)=1$/u);
    if(k.startsWith('1∈')&&hb)return show('证明该理想含 1。','用逆元等式把 1 写成两个因子的乘积。','Substitute the product of the element and its inverse for 1.','rw [← '+hb+']','② 理想含 1');
    if(k.includes('*'))return show('证明乘积属于该理想。','左因子已经属于理想。理想对乘以任意环元素封闭。','The left factor lies in the ideal. Recall absorption.','apply absorb','② 吸收性');
    if(eq)return show('证明任意给定的环元素属于该理想。','若先证明 1 属于理想，吸收性就保证所有元素都属于理想。','Reduction to membership of 1 is sufficient.','apply whole');
    const x=s.vars('R').find(x=>has(x+'≠0'));
    if(x && inv)return show('证明任意给定的环元素属于该理想。','对选出的非零元应用域的逆元条件。','Specialize the inverse property to the nonzero element.','have '+fresh('hu')+' := '+inv+' '+x+' '+find(x+'≠0'));
  }
}
export const regular=exercise({
  id:'3-3',title:['正则模的单性','Simplicity of the regular module'],
  task:['设 R 是满足 1 ≠ 0 的含幺交换环。证明 R 作为 R-模是单模，当且仅当 R 是域。',
    'Let R be a commutative ring with 1 ≠ 0. Prove that R as a module over itself is simple iff R is a field.'],
  defs:[
    def('正则模','Regular module','R 对自身的标量乘法就是环乘法。此时子模恰为理想。','Scalars act by multiplication, so submodules are ideals.'),
    def('单模','Simple module','单模是非零且没有非零真子模的模。','A simple module is nonzero with no nonzero proper submodule.'),
    def('主理想','Principal ideal','(a) = {ab | b ∈ R}，在 Lean 中写作 principal a。','The multiples ab form the principal ideal (a), written principal a.'),
  ],
  note:'SimpleRegular R 表示正则模是单模。IsField R 表示 R 为域，即 1 ≠ 0 且每个非零元可逆。',
  setup:ringSetup+' (principal : R → Ideal R)',vars:'(nontrivial : (1 : R) ≠ 0)',book,proof,prelude,
  statement:simple+' ↔ '+field,goals:[['toField','① 单模 ⇒ 域',simple+' → '+field],['toSimple','② 域 ⇒ 单模',field+' → '+simple]],
  alternatives:[proof.replace('constructor\nassumption\nintros','constructor\nexact nontrivial\nintros').replace('obtain ⟨a, ha, hz⟩ := hn\nhave hu := hf a hz','obtain ⟨y, hy, neq⟩ := hn\nhave hu := hf y neq')],
  use:'RingElement',names:['hs','hf','ha','a','x','J'],heads:['SimpleRegular','IsField'],
  rw:['submodules','fieldDef','memPrincipal','mulOne'],apply:['inverses','whole','absorb'],exact:['mulOne'],have:['absorb'],
  obtain:f=>splitOptions(f,(src,t)=>t.startsWith('∃')&&unpack(src,t.includes('∧')?'a ha hz':'b hb')),
  rcases:f=>splitOptions(f,(src,t)=>t.includes('≠0∧')&&unpack(src,'hne inv')),
  explain:(n,t)=>t==='IdealR'?'环 R 的理想':t.startsWith('Simple')?'正则模是单模':t.startsWith('IsField')?'R 是域':
    t.startsWith('∀')&&t.includes('IdealR')?'非零理想等于全环':t.startsWith('∀')?'非零元可逆':t==='1≠0'?'环 R 非平凡':
    t.startsWith('∃')&&t.includes('∈')?'理想中存在一个非零元素':t.startsWith('∃')&&t.includes('*')?'这个非零元素有乘法逆元':
    t.endsWith('≠0')?'给定的环元素非零':t.endsWith('=1')&&t.includes('*')?'两个元素互为乘法逆元':
    t.includes('∈')?'选出的元素属于给定理想':null,
  conclusion:['非零元生成的主理想若等于全环，生成元就可逆。反之，域的非零理想包含一个可逆元，因而含 1。',
    'If every nonzero principal ideal is the whole ring, its generator is invertible. Conversely every nonzero ideal of a field contains a unit and hence 1.'],read,
});
