import {exercise,def,fact,move,unpack,splitOptions} from './studio.js';
import {idealLaws,ringSetup} from './ideal-laws.js';

const prelude=idealLaws+`
class SubAdd (R : Type) [Sub R] [Add R] : Prop where
  law : ∀ x y : R, x-y+y=x

def Strict (I J : Ideal R) := (∀ x, x ∈ I → x ∈ J) ∧ ∃ a, a ∈ J ∧ a ∉ I
local infix:50 " ⊊ " => Strict
def Maximal (I : Ideal R) := 1 ∉ I ∧ ∀ (J : Ideal R) (hj : I ⊊ J), 1 ∈ J
def IsFieldQuotient (I : Ideal R) := 1 ∉ I ∧ ∀ (a : R) (ha : a ∉ I), ∃ b : R, 1 - a*b ∈ I
theorem maxDef (I : Ideal R) : Maximal I ↔ 1 ∉ I ∧ ∀ (J : Ideal R) (hj : I ⊊ J), 1 ∈ J := Iff.rfl
theorem fieldDef (I : Ideal R) : IsFieldQuotient I ↔ 1 ∉ I ∧ ∀ (a : R) (ha : a ∉ I), ∃ b : R, 1 - a*b ∈ I := Iff.rfl
theorem outside {I J : Ideal R} (h : I ⊊ J) : ∃ a, a ∈ J ∧ a ∉ I := h.2
theorem restore [SubAdd R] {I J : Ideal R} {x y : R} (hj : I ⊊ J)
    (h : x-y ∈ I) (hy : y ∈ J) : x ∈ J := by
  have he : x-y+y ∈ J := J.add (hj.1 _ h) hy
  rw [SubAdd.law] at he
  exact he`;

const iffMax='∀ I : Ideal R, Maximal I ↔ 1 ∉ I ∧ ∀ J : Ideal R, I ⊊ J → 1 ∈ J';
const iffField='∀ I : Ideal R, IsFieldQuotient I ↔ 1 ∉ I ∧ ∀ a : R, a ∉ I → ∃ b : R, 1 - a*b ∈ I';
const book=[
  fact('maxDef',iffMax,'极大理想的含一判据','Maximality by containment of 1',
    '真理想 I 极大当且仅当每个严格包含 I 的理想都含 1。含 1 的理想等于全环。','A proper ideal is maximal exactly when every strictly larger ideal contains 1.',
    ['I 是 R 的理想','I is an ideal of R'],'Maximal I ↔ 1 ∉ I ∧ ∀ J ⊋ I, 1 ∈ J',{proved:true}),
  fact('fieldDef',iffField,'商环中非零元的逆元判据','Field criterion in representatives',
    '商环非平凡等价于 1 ∉ I。a 的剩余类非零等价于 a ∉ I，其逆元由 1 − ab ∈ I 刻画。',
    'Nontriviality means 1 ∉ I. A nonzero class of a has inverse represented by b if 1 − ab ∈ I.',
    ['I 是 R 的理想','I is an ideal of R'],'IsFieldQuotient I ↔ 1 ∉ I ∧ ∀ a ∉ I, ∃ b, 1 − ab ∈ I',{proved:true}),
  fact('adjoin','∀ {a : R}, a ∉ I → I ⊊ join I a','添加理想外的元素','Adjoining an element outside I',
    '理想 I + (a) 包含 I 和 a。若 a 不属于 I，这一包含严格。','I + (a) contains I and a, so the inclusion is strict when a is outside I.',
    'a ∉ I','I ⊊ I + (a)'),
  fact('member','∀ a x : R, x ∈ join I a ↔ ∃ b : R, x - a*b ∈ I','和理想的元素表示','Membership in I + (a)',
    'x ∈ I + (a) 表示 x = i + ab，其中 i ∈ I。移项即得等价条件。','Write x = i + ab with i in I and rearrange.',
    'a, x ∈ R','x ∈ I + (a) ↔ ∃ b ∈ R, x − ab ∈ I'),
  fact('outside','∀ {I J : Ideal R}, I ⊊ J → ∃ a, a ∈ J ∧ a ∉ I','严格包含与差集','Strict inclusion gives a witness',
    '严格包含保证差集 J ∖ I 非空。','Strict inclusion means J contains an element outside I.','I ⊊ J','∃ a, a ∈ J ∧ a ∉ I',{proved:true}),
  fact('absorb','∀ {J : Ideal R} {a : R}, a ∈ J → ∀ b : R, a*b ∈ J','理想吸收乘法','Absorption by an ideal',
    'J 中的元素乘以任意环元素仍属于 J。','An ideal absorbs products by arbitrary ring elements.','a ∈ J, b ∈ R','ab ∈ J',{proved:true}),
  fact('restore','∀ {I J : Ideal R} {x y : R}, I ⊊ J → x-y ∈ I → y ∈ J → x ∈ J',
    '由差与减数还原被减数','Recover membership from a difference',
    '由 I ⊆ J 有 x − y ∈ J。再在 J 内相加，得到 x = (x − y) + y ∈ J。','Both summands in x = (x − y) + y belong to J.',
    'I ⊊ J, x − y ∈ I, y ∈ J','x ∈ J',{proved:true}),
];
const proof=[
  'intro hm','rw [maxDef] at hm','rcases hm with ⟨hp, top⟩','rw [fieldDef]','constructor',
  'assumption','intros','rw [← member]','apply top','apply adjoin','assumption',
  'intro hf','rw [fieldDef] at hf','rcases hf with ⟨hp, inv⟩','rw [maxDef]','constructor',
  'assumption','intros','have hx := outside hj','obtain ⟨a, ha, hi⟩ := hx',
  'have hu := inv a hi','obtain ⟨b, hb⟩ := hu','have prod := absorb ha b',
  'have one := restore hj hb prod','assumption',
].join('\n');
const field='IsFieldQuotient I',max='Maximal I';
function read(s) {
  const {key,find,like,match,vars,fresh,has}=s;
  const forward=s.name?.startsWith('toField')||key==='MaximalI→IsFieldQuotientI'||!!find('MaximalI')||!!like(/^∀.*⊊/u)||!!like(/^1∉I∧.*⊊/u);
  const show=(text,zh,en,cmd,label)=>move(label||(forward?'① 极大理想 ⇒ 域':'② 域 ⇒ 极大理想'),text,zh,en,cmd);
  if(key==='MaximalI→IsFieldQuotientI') return show('假设 I 极大，证明商环 R/I 是域。','极大理想的定义提供了哪两条性质？','Which two properties follow from maximality?','intro hm');
  if(key==='IsFieldQuotientI→MaximalI') return show('假设 R/I 为域，证明 I 极大。','商域的非平凡性和可逆性各对应什么条件？','What do nontriviality and invertibility say about representatives?','intro hf');
  const hm=find('MaximalI'),hf=find('IsFieldQuotientI');
  if(hm && !find(key)) return show('由 I 极大证明商环为域。','把极大性写成 I 为真理想且每个严格包含它的理想均含 1。','Express maximality via properness and the unit criterion.','rw [maxDef] at '+hm);
  if(hf && !find(key)) return show('由商环为域证明 I 极大。','将非零剩余类有逆元的条件写成代表元满足的关系。','Express nonzero classes and inverses using representatives.','rw [fieldDef] at '+hf);
  const both=like(/^1∉I∧/u);
  if(both) return show('证明'+(forward?' R/I 是域。':' I 极大。'),'已知条件是合取命题。将真理想条件与另一条性质分别列出。','Separate properness from the other property in the conjunction.',
    'rcases '+both+' with ⟨hp, '+(forward?'top':'inv')+'⟩');
  if(key==='IsFieldQuotientI') return show('证明 R/I 是域。','用代表元表示商环非平凡与非零元可逆这两个要求。','Translate both parts of the field criterion to R.','rw [fieldDef]');
  if(key==='MaximalI') return show('证明 I 是极大理想。','真理想之外还需验证每个更大的理想都含 1。','In addition to properness, test whether a larger ideal contains 1.','rw [maxDef]');
  if(key.startsWith('1∉I∧')) return show('分别验证 I 为真理想与'+(forward?'非零剩余类可逆。':'严格包含 I 的理想含 1。'),'两个条件都必须成立。先单独核对 1 ∉ I。','Prove each condition, starting with properness.','constructor');
  if(key==='1∉I') return show('证明 I 是真理想。','1 ∉ I 已在拆出的条件中。','Find the hypothesis stating 1 ∉ I.','assumption',forward?'① 非平凡性':'② 真理想');
  if(key.startsWith('∀')||key.includes('→')) return show(forward?'证明任意非零剩余类可逆。':'证明每个严格包含 I 的理想都含 1。',
    forward?'任取 a ∉ I。要找的逆元由哪个等式刻画？':'任取理想 J 严格包含 I。需要证明 1 ∈ J。','Consider an arbitrary element or ideal satisfying the premise.','intros');
  if(find(key)) return show(forward?'证明 '+key.split('∉')[0]+' 不属于 I。':'证明较大的理想含有单位元 1。',
    '已有条件 '+find(key)+' 与当前目标一致。','A hypothesis now states exactly the required membership.','assumption');
  if(key.startsWith('∃')) return show('找出逆元的代表元 b，使 1 − ab ∈ I。','把 1 − ab ∈ I 改写成 1 属于 I + (a) 的条件。注意这里使用的是和理想判据的反向。',
    'The existence statement says that 1 belongs to I + (a). Read the membership test backwards.','rw [← member]');
  if(key.includes('∈join')) return show('证明 1 属于和理想。','极大性可以用于严格包含 I 的理想。哪条条件能把目标转化为严格包含？',
    'Which consequence of maximality reduces this to strict inclusion?','apply '+like(/^∀.*⊊/u));
  if(key.includes('⊊join')) return show('证明和理想严格包含 I。','和理想含有新加入的元素，而这个元素不属于 I。','The adjoined element lies outside I.','apply adjoin');
  const [hj,m]=match(/^I⊊(.+)$/u);
  if(!hj) return null;
  const J=m[1], diff=like(/^∃.*∧.*∉I/u), hu=like(/^∃.*1-/u);
  const a=vars('R').find(x=>has(x+'∈'+J) && has(x+'∉I'));
  const hi=a&&find(a+'∉I'),ha=a&&find(a+'∈'+J);
  const [hb,d]=match(/^1-(.+)\*(.+)∈I$/u);
  const b=d?.[2],prod=b && find(d[1]+'*'+b+'∈'+J);
  const goal='证明 1 ∈ '+J+'。';
  if(prod && hb) return show(goal,'1 − '+a+'·'+b+' 属于 I，因而也属于 '+J+'。把它与 '+a+'·'+b+' 相加，结果是什么？','Add the difference and the product in the larger ideal.','have '+fresh('one')+' := restore '+hj+' '+hb+' '+prod);
  if(hb) return show(goal,a+' 属于较大的理想，'+b+' 属于环。理想的哪条性质能保证它们的乘积仍在理想中？','Which ideal property puts the product in the larger ideal?','have '+fresh('prod')+' := absorb '+ha+' '+b);
  if(hu) return show(goal,'取出逆元的代表元和它满足的条件。','Extract the inverse representative and its equation.','obtain ⟨b, hb⟩ := '+hu);
  if(hi) return show(goal,a+' ∉ I，因此其剩余类非零。把可逆性条件用于这个元素。','The class of this element is nonzero. Specialize the inverse property.','have '+fresh('hu')+' := '+like(/^∀.*∉I.*∃/u)+' '+a+' '+hi);
  if(diff) return show(goal,'从差集中选一个元素，同时记录它属于 '+J+' 且不属于 I。','Extract an element of the difference and its two properties.','obtain ⟨a, ha, hi⟩ := '+diff);
  return show(goal,'严格包含说明 '+J+' ∖ I 非空。先把这个存在命题作为中间结论。','Strict inclusion supplies an element outside I. Record the existence statement.','have '+fresh('hx')+' := outside '+hj);
}
export const quotientField=exercise({
  id:'2-2',title:['极大理想与商域','Maximal ideals and quotient fields'],
  task:['设 R 是含幺交换环，I 是 R 的理想。证明 I 是极大理想当且仅当商环 R/I 是域。',
    'Let I be an ideal of a commutative ring R with identity. Prove that I is maximal if and only if R/I is a field.'],
  defs:[
    def('极大理想','Maximal ideal','I 是真理想，且任意严格包含 I 的理想都等于 R。','A maximal ideal is proper and every strictly larger ideal is R.'),
    def('商环','Quotient ring','在 R/I 中，a 与 b 的剩余类相等当且仅当 a − b ∈ I。','In R/I the classes of a and b agree iff a − b ∈ I.'),
    def('域','Field','含幺交换环是域，当且仅当 1 ≠ 0 且每个非零元都可逆。','A commutative ring with identity is a field iff it is nontrivial and each nonzero element is invertible.'),
  ],
  note:'Maximal I 表示 I 极大，IsFieldQuotient I 表示 R/I 为域。I ⊊ J 表示 I 严格包含于 J。join I a 表示和理想 I + (a)，其中 (a) = {ab | b ∈ R}。',
  conclusion:['正向由 I + (a) = R 得到 1 − ab ∈ I。反向取 a ∈ J ∖ I，利用 1 = (1 − ab) + ab 证明 1 ∈ J。','Adjoin a to obtain an inverse in one direction. In the other, add 1 − ab and ab in the larger ideal.'],
  alternatives:[[
    'intro h','rw [maxDef] at h','rcases h with ⟨proper, whole⟩','rw [fieldDef]','constructor',
    'exact proper','intros','rw [← member]','apply whole','apply adjoin','exact ha',
    'intro domain','rw [fieldDef] at domain','rcases domain with ⟨proper, inverse⟩','rw [maxDef]','constructor',
    'exact proper','intros','have outsideJ := outside hj','obtain ⟨x, hx, hi⟩ := outsideJ',
    'have existsY := inverse x hi','obtain ⟨y, hy⟩ := existsY','have xy := absorb hx y',
    'have memberOne := restore hj hy xy','exact memberOne',
  ].join('\n')],
  setup:ringSetup+' [SubAdd R] (join : Ideal R → R → Ideal R)',vars:'(I : Ideal R)',
  goals:[['toField','① 极大理想 ⇒ 域',max+' → '+field],['toMax','② 域 ⇒ 极大理想',field+' → '+max]],
  statement:max+' ↔ '+field,prelude,book,proof,names:['hm','hf','hp','a','ha','J','hj'],
  rw:['maxDef','fieldDef','member'],apply:['adjoin','outside','absorb','restore'],exact:['absorb'],have:['outside','absorb','restore'],
  heads:['Maximal','IsFieldQuotient'],
  rcases:f=>splitOptions(f,(name,t)=>t.startsWith('1∉I∧') && unpack(name,t.includes('⊊')?'hp top':'hp inv')),
  obtain:f=>splitOptions(f,(name,t)=>t.startsWith('∃') && unpack(name,t.includes('∧')?'a ha hi':'b hb')),
  explain:(name,t)=>{
    if(t==='IdealR')return '环 R 的理想';
    if(t==='MaximalI') return 'I 是极大理想';
    if(t==='IsFieldQuotientI')return '商环 R/I 是域';
    if(t==='1∉I')return 'I 是真理想';
    if(t.startsWith('1∉I∧'))return t.includes('⊊')?'极大性的两个条件':'商环为域的两个条件';
    if(t.includes('⊊'))return t.includes('∀')?'严格包含 I 的理想都含 1':t.split('⊊')[1]+' 严格包含 I';
    if(t.startsWith('∀'))return '每个非零剩余类都有逆元';
    if(t.startsWith('∃'))return t.includes('∧')?'差集非空':'逆元的代表元存在';
    if(t.includes('∧'))return '商环非平凡，且非零元可逆';
    if(t.includes('∉'))return '该元素不属于理想 I';
    if(t.startsWith('1-')&&t.endsWith('∈I'))return '两个剩余类相乘等于商环中的 1';
    if(t.startsWith('1∈'))return '较大的理想含有单位元';
    if(t.includes('*')&&t.includes('∈'))return '由吸收性，乘积仍在较大的理想中';
    if(t.includes('∈'))return '从较大的理想中选出的元素';
  },read,
});
