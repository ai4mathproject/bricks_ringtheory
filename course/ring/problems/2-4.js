import {exercise,def,fact,move,unpack,either,testCase,splitOptions} from './studio.js';
import {idealLaws,ringSetup} from './ideal-laws.js';
const prelude=idealLaws+'\n'+`instance : Inter (Ideal R) where
  inter I J :=
    { carrier := fun x => x ∈ I ∧ x ∈ J
      zero := ⟨I.zero, J.zero⟩
      add := fun h k => ⟨I.add h.1 k.1,J.add h.2 k.2⟩
      sub := fun h k => ⟨I.sub h.1 k.1,J.sub h.2 k.2⟩
      mul := fun h y => ⟨I.mul h.1 y,J.mul h.2 y⟩ }

theorem memInter (I J : Ideal R) (x : R) : x ∈ I ∩ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

-- Finite sums, including the empty sum, a single product, and concatenation.
inductive Products (I J : Ideal R) : R → Prop
  | zero : Products I J 0
  | single {a b} (ha : a ∈ I) (hb : b ∈ J) : Products I J (a*b)
  | sum {x y} (hx : Products I J x) (hy : Products I J y) : Products I J (x+y)

instance : Membership R (R → Prop) := ⟨fun S x => S x⟩
local infix:70 " ⋅ " => Products

theorem single {I J : Ideal R} {a b} (ha : a ∈ I) (hb : b ∈ J) :
    a*b ∈ I ⋅ J := Products.single ha hb
theorem sumProducts {I J : Ideal R} {x y} (hx : x ∈ I ⋅ J) (hy : y ∈ I ⋅ J) :
    x+y ∈ I ⋅ J := Products.sum hx hy
theorem productsSubset {I J K : Ideal R}
    (each : ∀ (a b : R) (ha : a ∈ I) (hb : b ∈ J), a*b ∈ K) :
    ∀ (x : R), x ∈ I ⋅ J → x ∈ K := by
  intro x hx
  change Products I J x at hx
  induction hx with
  | zero => exact K.zero
  | single ha hb => exact each _ _ ha hb
  | sum _ _ h k => exact K.add h k`;
const book=[
  fact('productsSubset','∀ {I J K : Ideal R}, (∀ a b, a ∈ I → b ∈ J → a*b ∈ K) → ∀ x, x ∈ I ⋅ J → x ∈ K',
    '有限和的包含判据','Containment of a product ideal',
    '理想 K 含 0 且对加法封闭。若每项乘积都属于 K，则空和属于 K，两个有限和的和也属于 K。由归纳法得到 IJ ⊆ K。',
    'K contains zero and is closed under addition. Induction on finite sums reduces the inclusion to individual products.',
    '∀ a ∈ I, ∀ b ∈ J, ab ∈ K','IJ ⊆ K',{proved:true}),
  fact('memInter','∀ I J : Ideal R, ∀ x : R, x ∈ I ∩ J ↔ x ∈ I ∧ x ∈ J',
    '交理想的定义','Intersection membership','属于交理想须同时属于两个理想。','Membership in the intersection is membership in both ideals.',
    'x ∈ R','x ∈ I ∩ J ↔ x ∈ I ∧ x ∈ J',{proved:true}),
  fact('absorb','∀ {K : Ideal R} {x : R}, x ∈ K → ∀ y : R, x*y ∈ K',
    '理想吸收乘法','Absorption by an ideal','若左因子已在 K 中，整个乘积也在 K 中。','An ideal absorbs products with arbitrary ring elements.',
    'x ∈ K, y ∈ R','xy ∈ K',{proved:true}),
  fact('single','∀ {I J : Ideal R} {a b : R}, a ∈ I → b ∈ J → a*b ∈ I ⋅ J',
    '单项乘积属于积理想','A single product in IJ','分别检查第一个因子属于 I、第二个因子属于 J。','Check the first factor in I and the second in J.',
    'a ∈ I, b ∈ J','ab ∈ IJ',{proved:true}),
  fact('sumProducts','∀ {I J : Ideal R} {x y : R}, x ∈ I ⋅ J → y ∈ I ⋅ J → x+y ∈ I ⋅ J',
    '有限和相加','Add two finite sums','两个有限和相加仍是有限和。','Concatenating two finite sums gives a finite sum.',
    'x, y ∈ IJ','x+y ∈ IJ',{proved:true}),
  fact('mulOne','∀ x : R, x * 1 = x','乘法单位元','Right identity','乘以单位元不改变元素。','Multiplication by one preserves the element.','x ∈ R','x · 1 = x'),
  fact('dist','∀ x a b : R, x*(a+b) = x*a + x*b','乘法对加法的分配律','Distributivity','把和的乘积展开为两个乘积之和。','Expand a product with a sum.','x,a,b ∈ R','x(a+b) = xa+xb'),
  fact('comm','∀ a b : R, a*b=b*a','乘法交换律','Commutativity','交换环中的乘积可以交换因子。','Factors commute in R.','a,b ∈ R','ab = ba'),
];
const first='∀ (x : R) (hx : x ∈ I ⋅ J), x ∈ I ∩ J';
const second='∀ (x : R) (hx : x ∈ I ∩ J), x ∈ I ⋅ J';
const proof=[
  'apply productsSubset','intros','constructor','apply absorb','assumption',
  'rw [comm]','apply absorb','assumption',
  'intros','rw [memInter] at hx','rcases hx with ⟨hi, hj⟩','have unitSum := hSum 1',
  'obtain ⟨a, b, ha, hb, hab⟩ := unitSum','have h1 := mulOne x','rw [← h1]','rw [← hab]','rw [dist]',
  'apply sumProducts','rw [comm]','apply single','assumption','assumption','apply single','assumption','assumption',
].join('\n');
function read(s) {
  const {key:k,find,has,like,fresh}=s;
  const start='① 积包含于交',back='② 交包含于积';
  if(k.startsWith('∀')||k.includes('→')) {
    if(k.indexOf('⋅')!==-1 && k.indexOf('⋅')<k.indexOf('∩')) return move(start,'证明积理想的每个元素都属于交理想。',
      '交理想含 0，且对加法封闭。因此只需验证构成有限和的每一项都属于交理想。','The intersection is an ideal, so it contains every finite sum if it contains each product.','apply productsSubset');
    if(k.includes('⋅')) return move(back,'证明交理想中的任意元素都属于积理想。','任取交中的元素 x。要把它表示为若干个乘积之和。','Fix an element of the intersection and seek a sum of products.','intros');
    return move('① 单项乘积','证明任意 a ∈ I、b ∈ J 都满足 ab ∈ I ∩ J。','先明确这两个因子分别属于哪个理想。','Which ideal contains each factor?','intros');
  }
  if(k.includes('∈I∩J'))return move('① 交理想','证明乘积同时属于 I 和 J。','把交理想的归属条件写成两个命题的合取。','Express intersection membership as a conjunction.','constructor');
  if(k.includes('∧'))return move('① 两个归属','证明乘积分别属于两个理想。','分别验证两个归属关系。','Check both membership statements.','constructor');
  if(find(k)) return move((s.vars('R').length>2?'② ':'① ')+s.target,'证明 '+s.target+'。','找出与这个目标相同的已知条件。','Which local fact matches the goal?','assumption');
  if(!k.includes('⋅')) {
    const [product,ideal]=k.split('∈');
    if(!ideal || !product.includes('*'))return null;
    const [a,b]=product.split('*');
    return has(a+'∈'+ideal)
      ?move('① 属于 '+ideal,'证明 '+a+'·'+b+' ∈ '+ideal+'。','左因子已属于 '+ideal+'。理想对乘以任意环元素有什么性质？','The left factor lies in this ideal. Recall absorption.','apply absorb')
      :move('① 属于 '+ideal,'证明 '+a+'·'+b+' ∈ '+ideal+'。','在这个乘积中，属于 '+ideal+' 的因子在右边。交换律可以把它移到左边。','The known factor is on the right. Move it to the left by commutativity.','rw [comm]');
  }
  const x=k.split('∈')[0];
  if(x.includes('*(')) return move('② 分配律','证明环元素与一个和的乘积属于 IJ。','将括号展开，得到两个乘积的和。','Distribute to get two products.','rw [dist]');
  if(x.endsWith('*1')){
    const eq=like(/^[^∃∀]+=1$/u);
    if(eq) return move('② 单位元的分解','证明 '+x+' ∈ IJ。','把 1 换成来自 I 与 J 的两项之和。','Replace 1 by the sum of the two ideal elements.','rw [← '+eq+']');
  }
  if(x.includes('+')) return move('② 有限和','证明两个乘积的和属于 IJ。','若每个乘积都属于 IJ，利用加法封闭就足够了。','The product ideal is closed under sums.','apply sumProducts');
  if(x.includes('*')&&!x.endsWith('*1')){
    const [a,b]=x.split('*');
    const direct=has(a+'∈I') && has(b+'∈J');
    return direct?move('② 乘积 '+a+'·'+b,'证明 '+a+'·'+b+' 属于 IJ。','先后检查左因子属于 I、右因子属于 J。','Check the first factor in I and the second in J.','apply single'):
      move('② 调整因子顺序','证明 '+a+'·'+b+' 属于 IJ。','把来自 I 的因子放在左边，来自 J 的因子放在右边。','Orient the two factors to fit the product criterion.','rw [comm]');
  }
  const goal='证明 '+x+' ∈ IJ。';
  if(has(x+'∈I∩J'))return move(back,goal,'将交理想的条件改写为两个归属关系。','Expand the intersection in the hypothesis.','rw [memInter] at '+find(x+'∈I∩J'));
  const pair=find(x+'∈I∧'+x+'∈J');
  if(pair)return move(back,goal,'把这两个归属关系分别取名，后面将各使用一次。','Separate membership in I from membership in J.','rcases '+pair+' with ⟨hi, hj⟩');
  const sum=like(/^∃.*=1$/u);
  if(sum)return move('② 取出两个加数',goal,'已知存在来自两个理想的元素，和为 1。分别记录加数和它们满足的三个条件。','Extract the two summands of 1 and their properties.','obtain ⟨a, b, ha, hb, hab⟩ := '+sum);
  if(like(/^[^∃∀]+=1$/u)) {
    const eq=find(x+'*1='+x);
    return eq?move('② 引入单位元',goal,'将右单位律反向使用，在目标中引入因子 1。','Read the right identity backwards.','rw [← '+eq+']'):
      move('② 右单位律',goal,'把乘法单位律用于 '+x+'，得到一个含因子 1 的等式。','Specialize the right identity to the given element.','have '+fresh('h1')+' := mulOne '+x);
  }
  return move('② 利用互素性',goal,'由 I + J = R，哪个元素可以写成 a + b，并且乘以它不改变 '+x+'？','Which element in I + J leaves the given element unchanged under multiplication?','have '+fresh('unitSum')+' := hSum 1');
}
export const comaximal=exercise({
  id:'2-4',title:['互素理想的积与交','Products of comaximal ideals'],
  task:['设 R 是含幺交换环，I、J 是 R 的理想，且 I + J = R。证明 IJ = I ∩ J。',
    'Let I and J be ideals in a commutative ring R with identity. If I + J = R, prove IJ = I ∩ J.'],
  defs:[
    def('理想的和','Sum of ideals','I + J = {a + b | a ∈ I, b ∈ J}。I + J = R 称为 I 与 J 互素。','I + J consists of sums a + b with a in I and b in J. The ideals are comaximal if I + J = R.'),
    def('理想的积','Product of ideals','IJ 是有限和 ∑ᵢ aᵢbᵢ 的全体，其中 aᵢ ∈ I，bᵢ ∈ J。空和为 0。','IJ consists of finite sums of products with first factor in I and second in J, including the empty sum.'),
    def('理想的交','Intersection','x ∈ I ∩ J 当且仅当 x ∈ I 且 x ∈ J。','An element of I ∩ J belongs to both ideals.'),
  ],
  note:'Lean 中 I ⋅ J 表示积理想，hSum 是 I + J = R 的逐元素表述。集合相等需要证明两个方向的包含关系。',
  conclusion:['交理想对有限和封闭，且含每个乘积 ab。反向，取 a + b = 1，则对 x ∈ I ∩ J 有 x = ax + xb ∈ IJ。',
    'The intersection contains every product and is closed under finite sums. Conversely x = ax + xb when a + b = 1.'],
  setup:ringSetup,vars:'(I J : Ideal R) (hSum : ∀ x : R, ∃ a b, a ∈ I ∧ b ∈ J ∧ a+b=x)',
  goals:[['product','① 积包含于交',first],['intersection','② 交包含于积',second]],
  prelude,book,proof,alternatives:[proof.replace('intros\nconstructor','intros\nrw [memInter]\nconstructor').replace('rw [memInter] at hx\n','').replace('rcases hx with ⟨hi, hj⟩','rcases hx with ⟨hxI, hxJ⟩')],
  apply:['productsSubset','absorb','single','sumProducts'],rw:['memInter','comm','mulOne','dist'],have:['mulOne'],
  rcases:f=>splitOptions(f,(src,t)=>(t.includes('∈I∧')&&t.endsWith('∈J')||t.endsWith('∈I∩J'))&&unpack(src,'hi hj')),
  obtain:f=>splitOptions(f,(src,t)=>t.startsWith('∃')&&t.includes('∧')&&unpack(src,'a b ha hb hab')),
  explain:(name,t)=>{
    if(t==='IdealR')return '环 R 的理想';
    if(name==='hSum')return '任意环元素可写成 I 与 J 中元素之和';
    if(t.startsWith('∃'))return '单位元是来自两个理想的元素之和';
    if(t.includes('∩')||t.includes('∧'))return '该元素同时属于 I 和 J';
    if(t.endsWith('∈I'))return '属于理想 I';
    if(t.endsWith('∈J'))return '属于理想 J';
    if(t.includes('*1='))return '右乘单位元后，交理想中的元素不变';
    if(t.endsWith('=1'))return '两个加数之和为 1';
  },read,
});
