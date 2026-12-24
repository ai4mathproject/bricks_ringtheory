import {exercise,def,fact,move,unpack,splitOptions} from './studio.js';

const prelude=`theorem intFromOne {P : Type} [Add P] {C : Int → P}
    (step : ∀ z : Int, C (z+1) = C z + C 1)
    (cancel : ∀ x y z : P, x+z = y+z → x = y)
    {f : P → P} (add : ∀ x y, f (x+y) = f x+f y)
    (one : f (C 1) = C 1) (z : Int) : f (C z) = C z := by
  have next (n : Int) : f (C (n+1)) = C (n+1) ↔ f (C n) = C n := by
    rw [step,add,one]
    exact ⟨cancel _ _ _, fun h => congrArg (fun x => x + C 1) h⟩
  have all (n : Nat) : f (C n) = C n ∧ f (C (-(n : Int))) = C (-(n : Int)) := by
    induction n with
    | zero => exact ⟨(next 0).mp one, (next 0).mp one⟩
    | succ k ih =>
      refine ⟨(next k).mpr ih.1, (next (-((k+1 : Nat) : Int))).mp ?_⟩
      have sub : -((k+1 : Nat) : Int) + 1 = -(k : Int) := by
        rw [Int.natCast_add,Int.natCast_one,Int.neg_add,Int.add_assoc,Int.add_left_neg,Int.add_zero]
      rw [sub]
      exact ih.2
  cases z with
  | ofNat n => exact (all n).1
  | negSucc n => exact (all (n+1)).2

theorem factorOne {a b : Nat} (h : a*b = 1) : a = 1 :=
  Nat.eq_one_of_mul_eq_one_right h
theorem intUnit {a : Int} (hu : ∃ c : Int, a*c = 1) : a = 1 ∨ a = -1 := by
  obtain ⟨c,h⟩ := hu
  rcases Int.le_total 0 a with hn | hn
  · exact Or.inl (Int.eq_one_of_mul_eq_one_right hn h)
  · right
    have neg : -a * -c = 1 := by rw [Int.neg_mul_neg,h]
    have e := Int.eq_one_of_mul_eq_one_right (Int.neg_nonneg.mpr hn) neg
    rw [← e,Int.neg_neg]
theorem signSquare {a : Int} (h : a = 1 ∨ a = -1) : a*a = 1 := by
  rcases h with h | h
  · rw [h,Int.one_mul]
  · rw [h,Int.neg_mul_neg,Int.one_mul]
theorem addNeg (x : Int) : x + -x = 0 := Int.add_right_neg x
theorem cancelShift {a : Int} (b : Int) (ha : a*a = 1) : a * -(a*b) + b = 0 := by
  rw [Int.mul_neg,← Int.mul_assoc,ha,Int.one_mul,Int.add_left_neg]
theorem mulComm (a b : Int) : a*b=b*a := Int.mul_comm a b

structure Tri where
  slope : Int
  shift : Int
def T (a b : Int) := Tri.mk a b
instance : Mul Tri where
  mul A B := T (B.slope*A.slope) (B.slope*A.shift + B.shift)
theorem matrixProduct (a b c d : Int) : T a b * T c d = T (a*c) (b*c+d) := by
  rw [Int.mul_comm a c,Int.mul_comm b c]
  rfl
attribute [local simp] mulComm matrixProduct
def Allowed (A : Tri) : Prop := A.slope = 1 ∨ A.slope = -1
def sub {P : Type} (S : Int → Int → P → P) (A : Tri) := S A.slope A.shift

def MatrixIso {P : Type} (Aut : (P → P) → Prop) (S : Int → Int → P → P) :=
  ∃ ψ : (P → P) → Tri,
    (∀ f, Aut f → Allowed (ψ f) ∧ f = sub S (ψ f)) ∧
    (∀ A, Allowed A → Aut (sub S A) ∧ ψ (sub S A) = A) ∧
    ∀ f g, Aut f → Aut g → ψ (f ∘ g) = ψ f * ψ g

theorem productAllowed {A B : Tri} (h : Allowed A) (k : Allowed B) : Allowed (A*B) := by
  change B.slope*A.slope = 1 ∨ B.slope*A.slope = -1
  rcases h with h | h <;> rcases k with k | k <;> rw [k,h] <;> decide

theorem buildIso {P : Type} {Aut : (P → P) → Prop} {S : Int → Int → P → P}
    (classify : ∀ σ, Aut σ → ∃ a b, (a=1 ∨ a = -1) ∧ σ = S a b)
    (onto : ∀ a b, (a=1 ∨ a = -1) → Aut (S a b))
    (inj : ∀ a b c d, S a b = S c d → a=c ∧ b=d)
    (law : ∀ a b c d, S c d ∘ S a b = S (a*c) (a*d+b)) :
    MatrixIso Aut S := by
  have existsMat (f : P → P) : ∃ A : Tri, Aut f → Allowed A ∧ f = sub S A := by
    by_cases h : Aut f
    · obtain ⟨a,b,ha,hf⟩ := classify f h
      exact ⟨T a b, fun _ => ⟨ha,hf⟩⟩
    · exact ⟨T 1 0, fun k => False.elim (h k)⟩
  let ψ := fun f => Classical.choose (existsMat f)
  have back (f) : Aut f → Allowed (ψ f) ∧ f = sub S (ψ f) :=
    Classical.choose_spec (existsMat f)
  have unique (A B : Tri) (he : sub S A = sub S B) : A = B := by
    cases A with
    | mk a b =>
      cases B with
      | mk c d =>
        obtain ⟨h,k⟩ := inj a b c d he
        rw [h,k]
  have forth (A) (h : Allowed A) : Aut (sub S A) ∧ ψ (sub S A) = A := by
    have ha := onto A.slope A.shift h
    exact ⟨ha, unique _ _ (back (sub S A) ha).2.symm⟩
  refine ⟨ψ,back,forth,?_⟩
  intro f g hf hg
  have formula : f ∘ g = sub S (ψ f * ψ g) :=
    Eq.trans ((congrArg (fun x => x ∘ g) (back f hf).2).trans
      (congrArg (fun y => sub S (ψ f) ∘ y) (back g hg).2))
      (law (ψ g).slope (ψ g).shift (ψ f).slope (ψ f).shift)
  exact Eq.trans (congrArg ψ formula) (forth _ (productAllowed (back f hf).1 (back g hg).1)).2

theorem chainParts {F K U V : Prop} {P : Type} {S : Int → Int → P → P}
    (fixed : F) (classes : F → K)
    (product : ∀ a b c d, ∃ i j, S c d ∘ S a b = S i j ∧ T c d * T a b = T i j)
    (inverse : (∀ a b c d, S c d ∘ S a b = S (a*c) (a*d+b)) → U)
    {A : Prop} (autos : U → A)
    (iso : K → A → (∀ a b c d, S c d ∘ S a b = S (a*c) (a*d+b)) → V) :
    F ∧ K ∧ (∀ a b c d, ∃ i j, S c d ∘ S a b = S i j ∧ T c d * T a b = T i j) ∧ U ∧ A ∧ V := by
  have law : ∀ a b c d, S c d ∘ S a b = S (a*c) (a*d+b) := by
    intro a b c d
    obtain ⟨i,j,h,k⟩ := product a b c d
    have he := congrArg (sub S) k
    exact h.trans he.symm
  have hu := inverse law
  have ha := autos hu
  exact ⟨fixed,classes fixed,product,hu,ha,iso (classes fixed) ha law⟩`;
const fixed='∀ (σ : P → P) (hs : Aut σ) (z : Int), σ (C z) = C z';
const classified='∀ (σ : P → P) (hs : Aut σ), ∃ a b : Int, (a = 1 ∨ a = -1) ∧ σ = S a b';
const composed='∀ a b c d : Int, ∃ i j : Int, S c d ∘ S a b = S i j ∧ T c d * T a b = T i j';
const law='∀ a b c d : Int, S c d ∘ S a b = S (a*c) (a*d+b)';
const inverted='∀ (a b : Int) (ha : a = 1 ∨ a = -1), ∃ c d : Int, S a b ∘ S c d = id ∧ S c d ∘ S a b = id';
const autos='∀ (a b : Int) (ha : a = 1 ∨ a = -1), Aut (S a b)';
const unique='∀ a b c d : Int, S a b = S c d → a = c ∧ b = d';
const onInts='∀ {σ : P → P}, (∀ x y : P, σ (x+y) = σ x + σ y) → σ (C 1) = C 1 → ∀ z : Int, σ (C z) = C z';
const goals=[
  ['integer','① 固定整数',fixed],
  ['linearMap','② 自同构分类',classified,['fixed : '+fixed]],
  ['product','③a 复合代入',composed],
  ['invert','③b 双侧逆',inverted,['compose : '+law]],
  ['automorphism','④ 代入是自同构',autos,['inverse : '+inverted]],
  ['isomorphism','⑤ 矩阵群同构','MatrixIso Aut S',['classes : '+classified,'auto : '+autos,'compose : '+law]],
];
const opening='have onInts : '+onInts+' := fun add one => intFromOne constStep addCancel add one\n  refine chainParts ?integer (fun fixed => ?linearMap) ?product (fun compose => ?invert) (fun inverse => ?automorphism) (fun classes auto compose => ?isomorphism)';
const proof=[
  'intros','apply onInts','apply mapAdd','assumption','apply mapOne','assumption',
  'intros','have hdiv := degreeProduct hs fixed','obtain ⟨d, hd⟩ := hdiv',
  'apply factorOne at hd','apply linear at hd','obtain ⟨a, b, hx⟩ := hd','have hu := inverseSlope hs fixed hx','apply intUnit at hu',
  'use a, b','constructor','assumption','have action := determined hs fixed hx','exact action',
  'intros','use (a*c), (a*d+b)','constructor','apply compTest','rw [subLinear]','rw [expand]','rfl',
  'intros','apply signSquare at ha','use a, (-(a*b))','constructor','rw [compose]','rw [ha]','rw [addNeg]','exact identity',
  'rw [compose]','rw [ha]','rw [cancelShift]','exact identity','assumption',
  'intros','apply inverseTest','apply endo','apply inverse','assumption',
  'apply buildIso','exact classes','exact auto','exact unique','exact compose',
].join('\n');
const book=[
  fact('constStep','∀ z : Int, C (z+1) = C z + C 1','整数嵌入保持加一','Adding one to a constant',
    '常数多项式按常数项相加，负整数也满足这个递推等式。','Constant polynomials add by their constant terms, including negative integers.','z ∈ ℤ','C(z + 1) = C(z) + C(1)'),
  fact('addCancel','∀ x y z : P, x+z = y+z → x = y','加法消去律','Additive cancellation',
    '等式两边同减去 z。','Subtract z from both sides.','x + z = y + z','x = y'),
  fact('onInts',onInts,'由加法和 1 确定整数上的取值','An additive map fixing one fixes the integers',
    '在 ℤ[X] 中，若加法映射固定 1，则固定 n 与固定 n + 1 等价。向前用保加法，向后用加法消去律。从 1 出发就能得到全部正、负整数与 0。',
    'For an additive map fixing 1, fixing n is equivalent to fixing n + 1 by addition and cancellation. Step in both directions from 1.',
    'σ(x + y) = σ(x) + σ(y), σ(1) = 1','∀ z ∈ ℤ, σ(z) = z',{proved:true}),
  fact('mapAdd','∀ {σ : P → P}, Aut σ → ∀ x y : P, σ (x+y) = σ x + σ y',
    '环自同构保持加法','Automorphisms preserve addition',
    '环自同构首先是环同态，因而保持每一对元素的和。','A ring automorphism is a ring homomorphism and preserves sums.','σ ∈ Aut(ℤ[X])','σ(x + y) = σ(x) + σ(y)'),
  fact('mapOne','∀ {σ : P → P}, Aut σ → σ (C 1) = C 1',
    '环自同构固定单位元','Automorphisms fix the identity',
    '由乘法相容，σ(1) 乘像中的任何元素都不改变它。又因 σ 满射，σ(1) 就是全环的单位元。',
    'The element σ(1) acts as identity on the image, which is the entire ring by surjectivity.','σ ∈ Aut(ℤ[X])','σ(1) = 1'),
  fact('degreeProduct','∀ {σ : P → P}, Aut σ → ('+fixed+') → ∃ d : Nat, deg (σ X) * d = 1',
    '互逆代入的次数乘积','Degree of a composition with the inverse',
    'σ 与逆映射都固定整数，故它们在多项式上的作用是把 X 替换为各自的像。两个像都非常数，否则复合不可能得到 X。整环上非常数多项式复合的次数相乘。取 d 为逆映射下 X 的像的次数。',
    'Both maps fix coefficients. Neither image of X is constant, since their composite sends X to X. Degrees of nonconstant polynomials multiply over a domain. Let d be the degree of the inverse image of X.',
    ['σ 是自同构，所有自同构都固定整数','σ and its inverse fix integers'],'∃ d ∈ ℕ, deg(σ(X)) · d = 1'),
  fact('factorOne','∀ {a b : Nat}, a*b = 1 → a = 1',
    '自然数乘积为一','Natural factors of one','两个自然数乘积为 1 时，每个因子都是 1。','Both factors must be one.','a,b ∈ ℕ, a · b = 1','a = 1',{proved:true}),
  fact('linear','∀ {p : P}, deg p = 1 → ∃ a b : Int, p = C a * X + C b',
    '一次整系数多项式的形式','Linear integer polynomials',
    '次数为一时，只有一次项和常数项可能非零。两个系数都是整数。','Only linear and constant coefficients can be nonzero. They are both integers.',
    'p ∈ ℤ[X], deg p = 1','∃ a,b ∈ ℤ, p = aX + b'),
  fact('inverseSlope','∀ {σ : P → P} {a b : Int}, Aut σ → ('+fixed+') → σ X = C a * X + C b → ∃ c : Int, a*c = 1',
    '比较逆代入后的一次项','Linear coefficient after inverse substitution',
    '对 σ(X) = aX + b 施加 σ⁻¹。逆映射固定 a 和 b，得到 X = aσ⁻¹(X) + b。若 c 是 σ⁻¹(X) 的一次项系数，比较 X 的系数可得 ac = 1。',
    'Act with the inverse on σ(X) = aX + b. The result is X = aσ⁻¹(X) + b. Compare the coefficient of X, denoting that coefficient of σ⁻¹(X) by c.',
    ['σ 可逆，逆映射固定整数，σ(X) = aX + b','σ invertible, inverse fixes integers, σ(X) = aX + b'],'∃ c ∈ ℤ, a · c = 1'),
  fact('intUnit','∀ {a : Int}, (∃ c : Int, a*c = 1) → a = 1 ∨ a = -1','整数环的单位','Units in ℤ',
    '若 a 有整数逆元，则它的绝对值是 1 的正因子，所以只能为 1。','The absolute value of an integer unit is a positive divisor of 1.',
    'a ∈ ℤ, ∃ c ∈ ℤ, ac = 1','a = 1 ∨ a = −1',{proved:true}),
  fact('determined','∀ {σ : P → P} {a b : Int}, Aut σ → ('+fixed+') → σ X = C a * X + C b → σ = S a b',
    '由系数和 X 的像确定同态','Coefficients and the image of X determine a map',
    '逐项看多项式。固定系数并保持乘法就确定了每个单项式的像，保持加法又确定了它们的和。',
    'Fixing coefficients and preserving products determines each monomial image. Addition then determines the whole polynomial.',
    ['σ 是固定整数的自同构，σ(X) = aX + b','σ is an automorphism fixing integers, σ(X) = aX + b'],'∀ f, σ(f) = f(aX + b)'),
  fact('compTest','∀ {a b c d i j : Int}, S c d (C a * X + C b) = C i * X + C j → S c d ∘ S a b = S i j',
    '在 X 上检验两次代入','Check two substitutions at X',
    '两边作为代入同态都固定整数，故只须比较 X 的像。先做右边的 S(a,b)，再由 S(c,d) 替换所得多项式中的 X。',
    'Both maps fix all integers. Compare their images of X, starting with S(a,b) on the right.',
    'S(c,d)(aX + b) = iX + j','S(c,d) ∘ S(a,b) = S(i,j)'),
  fact('subLinear','∀ a b c d : Int, S c d (C a * X + C b) = C a * (C c * X + C d) + C b',
    '一次多项式的代入','Substituting into a linear polynomial',
    '只替换多项式中的 X，保留原来的整数系数。','Replace X, leaving the integer coefficients fixed.',
    'a,b,c,d ∈ ℤ','S(c,d)(aX + b) = a(cX + d) + b'),
  fact('expand','∀ a b c d : Int, C a * (C c * X + C d) + C b = C (a*c) * X + C (a*d+b)',
    '分配律与合并常数项','Distribute and collect constants',
    '先乘开括号，再分别收集一次项和常数项。','Distribute the factor and collect the constant terms.',
    'a,b,c,d ∈ ℤ','a(cX + d) + b = acX + (ad + b)'),
  fact('signSquare','∀ {a : Int}, (a = 1 ∨ a = -1) → a*a = 1',
    '正负一的平方','Squaring either sign','两个可能值的平方都等于 1。','Both possible values square to 1.','a = 1 ∨ a = −1','a² = 1',{proved:true}),
  fact('addNeg','∀ x : Int, x + -x = 0','整数与相反数相加','Additive inverse in ℤ',
    '一个整数与其相反数之和为零。','An integer cancels its additive inverse.','x ∈ ℤ','x + (−x) = 0',{proved:true}),
  fact('cancelShift','∀ {a : Int} (b : Int), a*a = 1 → a * -(a*b) + b = 0',
    '平方为一时的乘法与相反数','Cancellation using a square equal to one',
    '乘法结合律给出 a·(−(ab)) = −((aa)b)。用 aa = 1 后就得到 −b。','By associativity a·(−(ab)) = −((aa)b). Substituting aa = 1 gives −b.',
    'a,b ∈ ℤ, a² = 1','a·(−(ab)) + b = 0',{proved:true}),
  fact('identity','S 1 0 = id','把 X 代为自身','Substitution by X itself',
    '1·X + 0 = X，每个多项式都保持不变。','The input 1·X + 0 is just X, so every polynomial is unchanged.',
    '1·X + 0 = X','S(1,0) = id'),
  fact('mulComm','∀ a b : Int, a*b = b*a','整数乘法交换律','Integer multiplication commutes',
    '整数相乘可以交换两个因子的次序。','The order of integer factors can be interchanged.','a,b ∈ ℤ','ab = ba',{proved:true}),
  fact('matrixProduct','∀ a b c d : Int, T a b * T c d = T (a*c) (b*c+d)',
    '三角矩阵的乘法','Multiplying triangular matrices',
    '把左矩阵的两行分别与右矩阵的第一列相乘，得到 ac 和 bc + d。第二列还是 (0,1)。本关将矩阵乘法和整数乘法交换律登记为化简规则。',
    'Multiply each row on the left by the first column on the right. The second column remains (0,1). This formula and commutativity of integer products are simplification rules.',
    'a,b,c,d ∈ ℤ','T(a,b)T(c,d) = T(ac,bc + d)',{proved:true}),
  fact('endo','∀ a b : Int, Endo (S a b)','多项式代入保持环运算','Substitution is a ring endomorphism',
    '将同一多项式代入 X，保持和、积和 1。代入式有整数系数，所以像仍在 ℤ[X]。','Substitution by an integer polynomial preserves sums, products, and 1, and maps ℤ[X] to itself.',
    'a,b ∈ ℤ',['S(a,b) 是环自同态','S(a,b) is an endomorphism']),
  fact('inverseTest','∀ {f : P → P}, Endo f → (∃ c d : Int, f ∘ S c d = id ∧ S c d ∘ f = id) → Aut f',
    '有双侧逆的环自同态是自同构','An endomorphism with a two-sided inverse is an automorphism',
    '左逆保证单射，右逆保证满射。双射的环自同态就是自同构。这里从代入中寻找逆映射。','A left inverse gives injectivity and a right inverse gives surjectivity. Here the inverse is sought among substitutions.',
    'Endo f, ∃ g = S(c,d), f ∘ g = g ∘ f = id','Aut f'),
  fact('unique',unique,'由 X 的像唯一确定两个系数','Uniqueness of the two coefficients',
    '在 X 上比较两个相等的代入映射，得到 aX + b = cX + d。多项式相等要求对应系数相等。','Equal maps give aX + b = cX + d on X. Compare the coefficients.',
    'S(a,b) = S(c,d)','a = c ∧ b = d'),
  fact('buildIso','('+classified+') → ('+autos+') → ('+unique+') → ('+law+') → MatrixIso Aut S',
    '从唯一表示与乘法相容得到群同构','Group isomorphism by unique representation and multiplication',
    '每个自同构可写成指定的代入，系数唯一使选出的矩阵良定义。每个允许的矩阵都对应自同构，反向代入给出逆映射。最后核对复合的系数和矩阵乘积一致，就得到保持群运算的双射。',
    'Classification and uniqueness define the matrix of a map. Conversely every allowed matrix gives an automorphism. The product law makes these inverse correspondences homomorphisms.',
    ['自同构的分类、代入的可逆性、系数唯一、复合与乘法相容','Classification, invertibility, uniqueness and compatibility with multiplication'],
    'Aut(ℤ[X]) ≅ M',{proved:true}),
];
function read(s) {
  const {key:k,like,match,has,find,vars,fresh}=s;
  const first=(label,...args)=>move('① '+label,...args);
  const second=(label,...args)=>move('② '+label,...args);
  const product=(label,...args)=>move('③a '+label,...args);
  const inv=(label,...args)=>move('③b '+label,...args);
  const endo=(label,...args)=>move('④ '+label,...args);
  const iso=(label,...args)=>move('⑤ '+label,...args);
  // Later parts reuse earlier propositions. The local proofs distinguish
  // "prove the classification" from "use the classification for bijectivity".
  if(k==='MatrixIsoAutS')return iso('矩阵群同构','证明将 S(a,b) 对应到 T(a,b) 给出群同构。',
    '先检查每个自同构能否唯一对应一个矩阵、每个矩阵能否对应回一个自同构，再检查乘法。','Check existence, surjectivity, uniqueness, and compatibility with multiplication.','apply buildIso');
  if(s.facts.has('classes')&&k.startsWith('∀')){
    if(k.includes('∃'))return iso('表示存在','证明每个自同构都能用允许的系数表示。','哪一问已经对所有自同构给出了分类？','Find the earlier classification for every automorphism.','exact classes');
    if(k.includes('Aut('))return iso('满射','证明 M 中每个矩阵的代入都是自同构。','对于允许的矩阵 T(a,b)，④ 已经给出了原像 S(a,b)。','Part 4 supplies a preimage for every allowed matrix.','exact auto');
    if(k.includes('∘'))return iso('运算相容','证明映射复合与矩阵乘法给出相同的两个系数。','③a 同时算出了复合和矩阵乘积。先做右侧代入，对应的矩阵在右侧。','Recall the common coefficient formula from part 3a. Matrix order matches composition.','exact compose');
    if(k.includes('∧'))return iso('唯一性','若两个代入映射相同，证明两个系数分别相等。','将两个映射作用在 X 上，再比较多项式的系数。','Evaluate the two maps at X and compare both polynomial coefficients.','exact unique');
  }
  if(k.startsWith('∀')&&k.includes('Aut')&&k.includes('Cz'))return first('固定整数','证明每个自同构都固定每个整数。','任取一个自同构 σ 和一个整数 z。整数在多项式环中对应常数多项式。','Fix an automorphism and an integer, viewed as a constant polynomial.','intros');
  if(k.startsWith('∀')&&k.includes('Aut')&&k.includes('∃'))return second('自同构分类','证明每个自同构都是一次代入，且一次项系数为正负一。','先任取一个自同构。① 给出的结论对它和它的逆都成立。','Fix an automorphism. The result of part 1 applies to it and its inverse.','intros');
  if(k.startsWith('∀')&&k.includes('∘')&&k.includes('∧T'))return product('复合代入','计算复合代入与矩阵乘积的两个系数。','先取任意四个整数。这一步并不要求一次项系数可逆。','Take four arbitrary integers. Invertibility is not needed for composition.','intros');
  if(k.startsWith('∀')&&k.includes('=id'))return inv('双侧逆','对一次项系数为正负一的代入，求出双侧逆。','先固定一次项系数和常数项，保留一次项系数的限制。','Fix both coefficients and the sign condition.','intros');
  if(k.startsWith('∀')&&k.includes('Aut(S'))return endo('代入是自同构','证明每个满足条件的代入都是自同构。','任取一对系数，保留一次项系数为正负一的条件。','Fix two coefficients satisfying the sign condition.','intros');

  const σ=vars('P→P')[0]||'σ';
  if(k===σ+'(C1)=C1')return first('固定 1','证明 '+σ+' 固定常数多项式 1。','满射的环同态将乘法单位元映到乘法单位元。','A surjective ring map preserves the multiplicative identity.','apply mapOne');
  if(k.startsWith(σ+'(C'))return first('常数多项式','证明 '+σ+' 不改变给定的常数多项式。','整数由 1 反复相加和取负产生。要确定所有整数的像，先核对加法和 1。','Integers are generated by 1 under addition and negation. Check addition and the value at 1.','apply onInts');
  if(k.startsWith('∀')&&k.includes('x+y'))return first('保加法','证明 '+σ+' 保持加法。','自同构具有环同态的所有运算性质。','An automorphism preserves every ring operation.','apply mapAdd');
  if(k==='Aut'+σ)return first('自同构条件','核对 '+σ+' 是环自同构。','这是本问中对映射的假设。','This is the assumption on the map.','assumption');

  if(k.startsWith('∃')&&k.includes('∨')&&k.includes('=S')){
    const [hx,x]=match(/^[\p{L}\p{N}_']+X=C([\p{L}\p{N}_']+)\*X\+C([\p{L}\p{N}_']+)$/u);
    const hs=find('Aut'+σ);
    if(hx){
      const unit=like(/^∃.*\*.*=1$/u);
      if(unit)return second('整数单位','确定一次项系数的取值。','能乘一个整数得到 1 的整数只有哪两个？','Which integers can multiply another integer to give 1?','apply intUnit at '+unit);
      if(has(x[1]+'=1∨'+x[1]+'=-1'))return second('填写系数',/^∃\w+,/u.test(k)?'给出代入的常数项。':'给出代入的一次项系数和常数项。','从 '+hx+' 的一次式读出两个系数，注意它们的次序。','Read both coefficients from the linear expression in '+hx+'.','use');
      return second('比较一次项','证明一次项系数为整数单位。','把逆自同构作用于 '+hx+'。它也固定整数。比较两边 X 的系数可得到什么等式？','Act with the inverse, which also fixes integers. Compare coefficients of X.','have '+fresh('hu')+' := inverseSlope '+hs+' fixed '+hx);
    }
    const lin=like(/^∃.*X=C.*\*X/u),one=like(/^deg\(.*X\)=1$/u),factor=like(/^deg\(.*X\)\*.*=1$/u),degree=like(/^∃.*deg\(/u);
    if(lin)return second('取出两个系数','取出一次项系数、常数项及对应等式。','分别为两个整数和这个一次式的等式取名。','Name the two integers and the equation for the image of X.','obtain ⟨a, b, hx⟩ := '+lin);
    if(one)return second('一次式','确定 '+σ+'(X) 的一次项和常数项。','一个次数恰为一的整系数多项式有哪些可能非零的项？','Which terms can occur in a degree-one polynomial?','apply linear at '+one);
    if(factor)return second('次数为一','确定 '+σ+'(X) 的次数。','两个自然数的乘积是 1。第一个因子是多少？','If two natural numbers multiply to 1, what is their first factor?','apply factorOne at '+factor);
    if(degree)return second('逆映射的次数','取出次数及乘积等式。','保留逆映射下 X 的像的次数，和它与原次数相乘所得的等式。','Name the degree for the inverse and keep the product equation.','obtain ⟨d, hd⟩ := '+degree);
    return second('互逆代入','找出 '+σ+' 对 X 的作用。','把 '+σ+' 与它的逆复合。两者都固定系数。X 的次数为 1，代入时多项式次数如何变化？','Compose the automorphism with its inverse. Both fix the coefficients. Recall how degrees change under composition.','have '+fresh('hdiv')+' := degreeProduct '+hs+' fixed');
  }
  if(k.includes('∨')&&k.includes('∧')&&k.includes('=S')){
    const [,x]=match(/^[\p{L}\p{N}_']+X=C([\p{L}\p{N}_']+)\*X\+C([\p{L}\p{N}_']+)$/u);
    if(x&&!k.endsWith('=S'+x[1]+x[2]))return second('核对系数','核对两个系数的顺序。','检查一次项和常数项分别对应哪个整数。','Check the order of the two coefficients.','undo');
    return second('验证表示','分别证明符号条件和代入映射的等式。','把系数的限制与整个映射的等式分开验证。','Check the sign and the equality of maps separately.','constructor');
  }
  if(k.includes('=1∨')&&k.endsWith('=-1'))return s.facts.has('inverse')?
    endo('符号条件','核对一次项系数是正负一。','本问已经给出该条件。','The sign condition is assumed here.','assumption'):
    second('符号条件','核对一次项系数为正负一。','系数是整数单位时已经证明了这一点。','Recall the conclusion about the integer unit.','assumption');
  if(k.startsWith(σ+'=S')){
    if(find(k))return second('确定映射','证明 '+σ+' 是所写的代入映射。','刚得到的映射等式与目标一致。','The newly proved equality is precisely the goal.','exact '+find(k));
    const hx=like(/X=C.*\*X\+C/u);
    return second('由 X 确定映射','从 X 的像确定任意多项式的像。','自同构保持加法、乘法并固定所有整数，因而对每个单项式的作用都已确定。','The action on every monomial follows from fixed coefficients and the image of X.','have '+fresh('action')+' := determined '+find('Aut'+σ)+' fixed '+hx);
  }
  if(k.startsWith('∃')&&k.includes('∧T'))return product('求系数','求复合代入与矩阵乘积共有的两个系数。','先把 X 变为 aX + b，再将其中的 X 替换为 cX + d。展开后分别读出一次项系数和常数项。','First form aX + b, then replace its X by cX + d. Collect the two coefficients.','use');
  if(k.includes('∧T')&&k.includes('∘')){
    if(/S\((a\*c|c\*a)\)\((a\*d|d\*a)\+b\)/u.test(k))return product('分别验证','证明复合代入与矩阵乘积分别取得这两个系数。','先验证代入映射相等，再核对矩阵乘积。','Prove equality of substitutions, then equality of matrices.','constructor');
    return product('核对顺序','检查两个系数和复合次序。','右边的 S(a,b) 先作用于 X。将左边的代入用于所得一次式，只替换 X。','Start with the substitution on the right and then substitute into its result.','undo');
  }
  if(k.startsWith('S')&&k.includes('∘')&&k.includes('=S'))return product('比较 X 的像','证明两个代入映射相等。','两边都固定整数，因此只需比较它们在 X 上的取值。','Both substitutions fix integers, so compare their images of X.','apply compTest');
  if(k.startsWith('S')&&k.includes('(C')&&k.includes('=C'))return product('计算代入','计算 S(c,d) 对 aX + b 的作用。','保留整数 a 和 b，将 X 换为 cX + d。','Keep a and b fixed and replace X by cX + d.','rw [subLinear]');
  if(k.startsWith('C(a*c)')&&k.includes('=C'))return product('比较整数系数','比较两边的一次项系数与常数项。','左右两边只差整数乘法的顺序。用交换律统一各个乘积的次序。','Match the two forms by commutativity of the integer products.','simp');
  if(k.startsWith('C')&&k.includes('=C'))return product('合并同类项','核对一次多项式等式。','用分配律展开，合并常数项。','Distribute and collect the terms of each degree.','rw [expand]');
  if(k.startsWith('T')&&k.endsWith('=T(c*a)(d*a+b)'))return product('按行乘列','核对矩阵乘积的第一列。','按通常的矩阵乘法，依次取左矩阵的两行与右矩阵的第一列相乘。','Multiply the two rows of the left matrix by the first column on the right.','rw [matrixProduct]');
  if(k.startsWith('T')&&k.includes('=T')&&!k.endsWith('=T(a*c)(a*d+b)'))return product('比较矩阵','核对矩阵乘积的两个自由系数。','展开矩阵乘法后，整数相乘可以交换因子。','Expand the matrix product and commute integer factors.','simp');
  if(k.startsWith('T')&&k.includes('=T'))return product('矩阵乘积','核对 T(c,d)T(a,b) 的第一列。','按行乘列。矩阵的两个自由系数按这个乘法定义，整数乘法可交换。','Multiply rows by columns. The two entries are computed by the matrix product definition.','rfl');

  if(k.startsWith('∃')&&k.includes('=id')){
    if(s.facts.has('inverse'))return endo('双侧逆存在','证明这个代入具有双侧逆。','③b 已经为每个满足符号条件的代入构造了逆映射。','Part 3b constructs the inverse for every allowed sign.','apply inverse');
    const sign=like(/=1∨.*=-1/u);
    if(sign)return inv('确定逆的系数','求代入映射的双侧逆。','先把一次项系数为正负一转换成关于其平方的等式。','Express the sign condition as an equality for the square.','apply signSquare at '+sign);
    return inv('选择逆代入','求出一个代入，使两个次序的复合都恒等。','恒等代入的一次项系数为 1，常数项为 0。解 ac = 1 和 ad + b = 0，可利用 a² = 1。','For the identity, solve ac = 1 and ad + b = 0 using a² = 1.','use');
  }
  if(k.includes('∧')&&k.includes('=id')){
    if(!k.includes('Sa(-(a*b))'))return inv('核对逆代入','检查复合后的两个系数。','将所选系数代回复合公式，检查一次项是否为 1、常数项是否为 0。','Check that the composite has coefficients 1 and 0.','undo');
    return inv('双侧复合','验证两个次序的复合都等于恒等映射。','分别验证左逆和右逆条件。','Check the two orders of composition independently.','constructor');
  }
  if(k.includes('∘')&&k.endsWith('=id')){
    const left=k.startsWith('Sab∘');
    return inv(left?'验证右逆':'验证左逆',left?'证明先做所选逆代入，再做 S(a,b)，得到恒等映射。':'证明先做 S(a,b)，再做所选逆代入，得到恒等映射。','利用 ③a 的复合公式，先确定一次项系数和常数项。','Substitute into the composition formula proved in part 3a.','rw [compose]');
  }
  if(k.startsWith('S(a*a)'))return inv('一次项','核对复合的一次项系数。','符号条件已经给出了 a² 的值。','Substitute the known square of the slope.','rw ['+find('a*a=1')+']');
  if(k.startsWith('S1(a*b+'))return inv('右逆的常数项','证明常数项相消。','整数与其相反数之和为零。','An integer added to its negative vanishes.','rw [addNeg]');
  if(k.startsWith('S1(a*-'))return inv('左逆的常数项','证明另一个次序下的常数项也为零。','将 a·(−(ab)) 写作 −((aa)b)，再利用 aa = 1。','Regroup a·(−(ab)) as −((aa)b) and recall that aa = 1.','rw [cancelShift]');
  if(k==='S10=id')return inv('恒等映射','证明代入 1·X + 0 后多项式不变。','用 X 本身替换 X，不会改变任何多项式。','Substituting X for itself leaves every polynomial unchanged.','exact identity');
  if(k==='a*a=1')return inv('平方条件','核对消去常数项所需的前提。','这个平方等式在选择逆代入之前就已经得到了。','The square was established before choosing the inverse.','assumption');
  if(k.startsWith('Aut(S'))return endo('自同构判据','证明 S(a,b) 是环自同构。','分开核对它是环自同态和它具有双侧逆。','Check that the map is an endomorphism with a two-sided inverse.','apply inverseTest');
  if(k.startsWith('Endo(S'))return endo('环自同态','证明代入保持加法、乘法与 1。','任意整系数多项式的代入都保持这些环运算。','Substitution into polynomials preserves the ring operations.','apply endo');
}
function explain(n,t){
  if(n==='fixed')return '① 每个自同构都固定整数';
  if(n==='classes')return '② 每个自同构都是允许的一次代入';
  if(n==='compose')return '③a 复合代入与矩阵乘积的系数相同';
  if(n==='inverse')return '③b 每个允许的代入都有双侧逆';
  if(n==='auto')return '④ 每个允许的代入都是自同构';
  if(t==='P')return '多项式环的不定元';
  if(t==='P→P')return '从 ℤ[X] 到自身的映射';
  if(t.startsWith('Aut'))return '所取映射是环自同构';
  if(t==='Int')return n==='z'?'任意整数':'整系数一次式中的系数';
  if(t==='Nat')return '逆映射下 X 的像的次数';
  if(t.includes('deg'))return t.includes('*')?'两个次数的乘积为 1':'X 的像是一次多项式';
  if(t.includes('X=C'))return 'X 的像的一次式表示';
  if(t.startsWith('∃'))return '一次项系数存在整数逆元';
  if(t.includes('∨'))return '一次项系数为 1 或 −1';
  if(t.includes('=S'))return '自同构由一次代入给出';
  if(t.includes('*')&&t.includes('=1'))return '一次项系数的平方为 1';
}
export const automorphisms=exercise({
  id:'5-4',title:['整系数多项式环的自同构','Automorphisms of ℤ[X]'],
  task:['记 S(a,b) 为代入 f(X) ↦ f(aX + b)，记 T(a,b) 为两行分别为 (a,0)、(b,1) 的矩阵。\n① 证明 ℤ[X] 的每个环自同构 σ 固定所有整数。\n② 证明 σ(X) = aX + b，其中 a = ±1，b ∈ ℤ，并说明 σ = S(a,b)。\n③ 计算 S(c,d) ∘ S(a,b)，与 T(c,d)T(a,b) 比较。再求出 a = ±1 时 S(a,b) 的双侧逆。\n④ 证明 a = ±1 时 S(a,b) 都是自同构。\n⑤ 证明 S(a,b) ↦ T(a,b) 给出自同构群与矩阵群 M 的同构。',
    'Let S(a,b) substitute aX + b for X, and let T(a,b) have rows (a,0), (b,1). Prove that every ring automorphism of ℤ[X] fixes integers and is S(a,b) for a = ±1. Compute S(c,d) ∘ S(a,b) and the corresponding matrix product. Find the inverse and prove every such substitution is an automorphism. Show that S(a,b) ↦ T(a,b) is a group isomorphism onto M.'],
  defs:[
    def('环自同构','Ring automorphism','环到自身的同态称为环自同态。双射的环自同态称为环自同构，所有自同构在映射复合下构成群。','A ring endomorphism is a homomorphism from a ring to itself. Its bijective endomorphisms form a group under composition.'),
    def('复合与双侧逆','Composition and inverse','g ∘ f 先作用 f，再作用 g。若 g ∘ f 和 f ∘ g 都是恒等映射 id，则 g 是 f 的逆。','The composite g ∘ f acts by f first. A two-sided inverse gives the identity in both orders.'),
    def('矩阵群与同构','The matrix group and isomorphism','M 由所有 T(a,b) 组成，其中 a = ±1，b ∈ ℤ，运算是通常的矩阵乘法。两个群之间保持乘法的双射称为群同构。','M consists of T(a,b) for a = ±1 and b ∈ ℤ, with ordinary matrix multiplication. An isomorphism is a bijection preserving multiplication.'),
  ],
  note:'P 表示 ℤ[X]，C z 表示常数多项式 z。Aut σ、Endo σ 分别表示 σ 是环自同构、环自同态。S a b 与 T a b 分别表示代入与矩阵。MatrixIso Aut S 表示题中指定的对应是群同构。',
  setup:'(P : Type) [Add P] [Mul P] (C : Int → P) (Aut Endo : (P → P) → Prop) (S : Int → Int → P → P) (deg : P → Nat)',
  vars:'(X : P)',prelude,book,proof,opening,goals,names:['σ','hs','z','a','b','c','d','ha'],heads:['Aut','Endo','MatrixIso'],
  alternatives:[proof.replace('⟨d, hd⟩','⟨n, hn⟩').replaceAll(' at hd',' at hn')
    .replace('⟨a, b, hx⟩ := hd','⟨m, k, eqX⟩ := hn').replaceAll('fixed hx','fixed eqX').replace('use a, b','use m\nuse k'),
    proof.replace('use (a*c), (a*d+b)','use (c*a), (d*a+b)').replace('rw [expand]\nrfl','rw [expand]\nsimp\nrw [matrixProduct]'),
    proof.replace('use (a*c), (a*d+b)','use (a*c), (d*a+b)').replace('rw [expand]\nrfl','rw [expand]\nsimp\nsimp')],
  use:({target})=>/^∃\s+\w+\s+\w+/u.test(target)?['Int','Int']:'Int',witness:{integerPair:true},
  apply:['onInts','mapAdd','mapOne','factorOne','linear','intUnit','determined','signSquare','compTest','endo','inverseTest','buildIso'],
  have:['degreeProduct','inverseSlope','determined','mulComm','cancelShift','signSquare'],
  simp:true,rw:['matrixProduct','constStep','subLinear','expand','addNeg','cancelShift','identity','mulComm'],
  exact:['mapAdd','mapOne','identity','unique','endo','expand'],
  obtain:f=>splitOptions(f,(src,t)=>t.startsWith('∃')&&unpack(src,t.includes('deg')?'d hd':t.includes('=C')?'a b hx':'c hc')),
  conclusion:['每个自同构唯一写成 S(a,b)，a = ±1。复合 S(c,d) ∘ S(a,b) = S(ac,ad + b)，与 T(c,d)T(a,b) 的两项一致。S(a,b) 的逆是 S(a,−ab)，这就给出了与 M 的群同构。','Each automorphism is a unique S(a,b) with a = ±1. Composition gives S(ac,ad + b) in the stated order and the inverse is S(a,−ab). The correspondence with M is an isomorphism.'],read,explain,
});
