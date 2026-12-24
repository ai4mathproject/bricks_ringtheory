import {exercise,def,fact,move} from './studio.js';

const prelude=`def ker {P : Type} (ev : P → Int) (p : P) := ev p = 0
def UnitZ (z : Int) := ∃ w : Int, z*w=1

theorem units (z : Int) : UnitZ z ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨w,h⟩
    rcases Int.le_total 0 z with hn | hn
    · left
      exact Int.eq_one_of_mul_eq_one_right hn h
    · right
      have he : -z * -w = 1 := by rw [Int.neg_mul_neg,h]
      have hz := Int.eq_one_of_mul_eq_one_right (Int.neg_nonneg.mpr hn) he
      rw [← hz,Int.neg_neg]
  · rintro (h | h)
    · exact ⟨1, by rw [h,Int.one_mul]⟩
    · exact ⟨-1, by rw [h]; decide⟩

theorem obstruction {A : Prop} (toUnits : A → ∀ z : Int, z ≠ 0 → UnitZ z)
    (counter : ∃ z : Int, z ≠ 0 ∧ ¬UnitZ z) : ¬A := by
  intro h
  obtain ⟨z,hz,hu⟩ := counter
  exact hu (toUnits h z hz)

theorem chain {A B C D : Prop} (a : A) (b : A → B) (c : B → C) (d : B → D) :
    A ∧ B ∧ C ∧ D := ⟨a,b a,c (b a),d (b a)⟩`;
const onto='∀ z : Int, ∃ p : P, ev p = z';
const iso='QuotientIsoZ (ker ev)';
const prime='PrimeIdeal (ker ev)';
const maximal='Maximal (ker ev)';
const counter='∃ z : Int, z ≠ 0 ∧ ¬ UnitZ z';
const obstruct='∀ J, QuotientIsoZ J → ('+counter+') → ¬ FieldQuotient J';
const book=[
  fact('evalC','∀ z : Int, ev (C z) = z','常数多项式的值','Constant polynomials','常数多项式在 −2 处取值不变。','Evaluating a constant at −2 returns that constant.','z ∈ ℤ','ev (C z) = z'),
  fact('firstIso','('+onto+') → '+iso,'环的第一同构定理','First isomorphism theorem',
    '环同态的定义域按核取商同构于像。求值映射若满射，像就是 ℤ。','The quotient by the kernel is isomorphic to the image. A surjective map has image ℤ.',
    ['求值环同态是满射','Evaluation is surjective'],'ℤ[X]/ker ev ≅ ℤ'),
  fact('transfer','∀ {J}, QuotientIsoZ J → DomainQuotient J','整环性在同构下保持','Isomorphisms preserve domains',
    'ℤ 无零因子且非平凡。同构把这两个性质传给商环。','A ring isomorphic to ℤ is a nontrivial domain.','ℤ[X]/J ≅ ℤ','DomainQuotient J'),
  fact('primeTest','∀ J, PrimeIdeal J ↔ DomainQuotient J','素理想与商整环','Prime ideal criterion',
    '商环中两个剩余类的积为零，等价于两个代表元的积属于 J。若 J 是真理想，商环非平凡。此时无零因子正好等价于 J 为素理想。','An ideal is prime exactly when its quotient is a domain.',['J 是 ℤ[X] 的理想','J is an ideal of ℤ[X]'],'PrimeIdeal J ↔ DomainQuotient J'),
  fact('maxTest','∀ J, Maximal J ↔ FieldQuotient J','极大理想与商域','Maximal ideal criterion',
    '由 2-2，J 极大时商环的非零元都有逆元。反过来，商环为域时任何严格包含 J 的理想都含 1。','An ideal is maximal exactly when its quotient is a field.',['J 是 ℤ[X] 的理想','J is an ideal of ℤ[X]'],'Maximal J ↔ FieldQuotient J',{origin:'2-2'}),
  fact('transferUnits','∀ J, QuotientIsoZ J → FieldQuotient J → ∀ z : Int, z ≠ 0 → UnitZ z',
    '同构保持非零元的可逆性','Isomorphisms preserve invertibility',
    '若商环为域，且与 ℤ 同构，则每个非零整数都应可逆。','If the quotient were a field isomorphic to ℤ, every nonzero integer would be invertible.',
    'ℤ[X]/J ≅ ℤ, FieldQuotient J','∀ z ∈ ℤ, z ≠ 0 → UnitZ z'),
  fact('notField',obstruct,'非零非单位排除域','Obstruction to being a field',
    '沿同构传递逆元。若 ℤ 中有一个非零元没有整数逆元，商环就不可能是域。','An isomorphism transports inverses, so one nonzero nonunit in ℤ rules out a field.',
    'ℤ[X]/J ≅ ℤ, ∃ z ∈ ℤ, z ≠ 0 ∧ ¬ UnitZ z','¬ FieldQuotient J',{proved:true}),
  fact('units','∀ z : Int, UnitZ z ↔ z = 1 ∨ z = -1','整数的单位','Units in ℤ',
    '若两个整数的乘积为 1，则两个因子的绝对值都等于 1。','Two integers with product 1 both have absolute value 1.',
    'z ∈ ℤ','UnitZ z ↔ z = 1 ∨ z = −1',{proved:true}),
];
const proof=['intros','use (C z)','rw [evalC]','apply firstIso','assumption','rw [primeTest]','apply transfer','assumption',
  'rw [maxTest]','apply notField','assumption','use 2','constructor','decide','rw [units]','decide'].join('\n');
function read(s) {
  const {key:k,has,vars}=s;
  if(k.startsWith('∀') && has(k))return move('① 引用满射性','核对求值映射的满射性。','前面的存在命题已经给出了每个整数的原像。','The previous part supplied a preimage for each integer.','assumption');
  if(k.startsWith('∀'))return move('① 满射','证明每个整数都有原像。','先任取一个整数作为目标值。','Fix an arbitrary integer as the desired value.','intros');
  if(k.startsWith('∃')&&k.includes('ev'))return move('① 构造原像','给出在 −2 处取指定值的整系数多项式。','哪类多项式的函数值与自变量无关？用 C 表示常数多项式。','Which polynomials take the same value everywhere? C denotes the constant embedding.','use');
  if(k.startsWith('ev(C'))return move('① 验证原像','验证求值等式。','常数多项式的值就是其常数项。','Evaluate the chosen constant.','rw [evalC]');
  if(k.startsWith('ev'))return move('① 验证原像','检查多项式是否满足求值条件。','所选原像需要对任意给定的整数都成立。','Check that this polynomial works for every desired value.','undo');
  if(k.startsWith('QuotientIsoZ')) {
    if(has(k))return move(s.name?.startsWith('domain')?'① 引用同构':'② 引用同构','核对商环与 ℤ 的同构。','先前已经确定了这个商环。','Which previous conclusion identifies the quotient?','assumption');
    return move('① 商环','证明 ℤ[X]/I 与 ℤ 同构。','I 是求值映射的核。满同态按核取商后同构于什么环？','What does the first isomorphism theorem say about a surjective map?','apply firstIso');
  }
  if(k.startsWith('PrimeIdeal'))return move('① 素理想','证明 I 是素理想。','素理想的判据涉及商环的哪种性质？','What property of the quotient characterizes primality?','rw [primeTest]');
  if(k.startsWith('DomainQuotient'))return move('① 整环性','证明商环没有零因子且非平凡。','商环同构于 ℤ。整环性在同构下保持。','The quotient is isomorphic to a domain.','apply transfer');
  if(k.startsWith('¬Maximal'))return move('② 极大性','证明 I 不是极大理想。','把极大性转化为商环的域性质，注意保留否定。','Translate maximality into a field test, keeping the negation.','rw [maxTest]');
  if(k.startsWith('¬FieldQuotient'))return move('② 排除域','证明商环不是域。','若商环是域，ℤ 中每个非零元都必须可逆。只需构造一个反例。','If the quotient were a field, every nonzero integer would be invertible. Seek a counterexample.','apply notField');
  if(k.startsWith('∃'))return move('② 反例','找一个非零且不可逆的整数。','整数中哪些数能有整数逆元？另须排除 0。','Which integers are units? Exclude zero as well.','use');
  if(k.includes('∧')) {
    if(/^(?:0|1|-1|\(-1\))≠0/u.test(k))return move('② 反例','检查这个整数是否同时满足两项要求。','0 违反非零性，1 和 −1 都可逆。','Zero is excluded and both 1 and −1 are invertible.','undo');
    return move('② 验证反例','分别证明这个整数非零且不可逆。','两个条件必须同时满足。','Prove both conditions.','constructor');
  }
  if(k.endsWith('≠0'))return move('② 非零','验证所选整数非零。','比较该整数与 0。','Compare this integer with zero.','decide');
  if(k.includes('UnitZ'))return move('② 不可逆','证明所选整数没有整数逆元。','用整数单位的分类，把可逆性化为两个等式的析取。','Replace invertibility by the disjunction describing integer units.','rw [units]');
  if(k.includes('∨')&&k.includes('1'))return move('② 排除单位','验证两个等式都不成立。','现在只需核对具体整数。','Check both concrete equalities.','decide');
}
export const integerEvaluation=exercise({
  id:'3-1',title:['整数值求值同态的核','Kernel of evaluation into ℤ'],
  task:['设 I = {p ∈ ℤ[X] | p(−2) = 0}。\n① 证明 I 是素理想。\n② 判断 I 是否为极大理想，并证明你的结论。',
    'Let I consist of p in ℤ[X] with p(−2) = 0. Prove I is prime. Decide with proof whether it is maximal.'],
  defs:[
    def('求值同态','Evaluation homomorphism','令 ev(p) = p(−2)，则 ev : ℤ[X] → ℤ 是环同态，I = ker ev。','Evaluation at −2 is a ring homomorphism with kernel I.'),
    def('素理想与极大理想','Two ideal criteria','素理想对应商环为整环，极大理想对应商环为域。','Prime ideals give domain quotients. Maximal ideals give field quotients.'),
    def('单位','Unit','UnitZ z 表示存在整数 w 使 zw = 1。','UnitZ z means that an integer w satisfies zw = 1.'),
  ],
  note:'P 表示 ℤ[X]，C z 表示常数多项式 z。QuotientIsoZ I 表示 ℤ[X]/I ≅ ℤ。DomainQuotient 与 FieldQuotient 分别表示商环为整环与域。',
  conclusion:['ℤ[X]/I ≅ ℤ。整数环是整环，但存在非零非单位，所以 I 是素理想且不是极大理想。',
    'The quotient is isomorphic to ℤ, a domain with a nonzero nonunit. Hence I is prime and not maximal.'],
  setup:'(P : Type) (ev : P → Int) (C : Int → P) (QuotientIsoZ DomainQuotient FieldQuotient PrimeIdeal Maximal : (P → Prop) → Prop)',
  goals:[['onto','① 满射',onto],['iso','① 商环',iso,['surj : '+onto]],['domain','① 素理想',prime,['hi : '+iso]],['field','② 极大性','¬ '+maximal,['hi : '+iso]]],
  opening:'have notField : '+obstruct+' := fun J e => obstruction (transferUnits J e)\n  refine chain ?onto (fun surj => ?iso) (fun hi => ?domain) (fun hi => ?field)',
  book,prelude,proof,alternatives:[proof.replace('use 2','use (-3)').replace('intros','intro z')],
  rw:['evalC','primeTest','maxTest','units'],apply:['firstIso','transfer','notField'],exact:['evalC','firstIso','transfer'],tools:['decide','contradiction'],
  heads:['QuotientIsoZ','DomainQuotient','FieldQuotient','PrimeIdeal','Maximal','UnitZ'],
  use:({name})=>name==='p'?'Polynomial':'Int',
  explain:(n,t)=>t.includes('QuotientIsoZ')?'商环与整数环同构':t.includes('∃')?'求值映射是满射':null,read,
});
