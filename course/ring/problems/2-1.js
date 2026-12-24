import {exercise,def,fact,move,testCase,either,splitOptions} from './studio.js';

const prelude=`def multiples (n : Nat) (x : Int) : Prop := (n : Int) ∣ x
local notation:80 n:81 " ℤ" => multiples n
def Ideal (I : Int → Prop) := I 0 ∧ (∀ x y, I x → I y → I (x-y)) ∧ ∀ r x, I x → I (r*x)
def PrimeIdeal (I : Int → Prop) := Ideal I ∧ ¬ I 1 ∧ ∀ a b, I (a*b) → I a ∨ I b
def MaximalIdeal (I : Int → Prop) := Ideal I ∧ ¬ I 1 ∧ ∀ J, Ideal J → (∀ x, I x → J x) → ¬ J 1 → J = I
def Prime (n : Nat) := 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n
def Irreducible (n : Nat) := 1 < n ∧ ∀ a b, n = a*b → a=1 ∨ b=1
theorem zeroPrime : PrimeIdeal (0 ℤ) := by
  have mem : ∀ x : Int, (0 ℤ) x ↔ x = 0 := fun _ => Int.zero_dvd
  refine ⟨⟨(mem 0).mpr rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hx hy
    apply (mem _).mpr
    rw [(mem x).mp hx, (mem y).mp hy, Int.sub_self]
  · intro r x hx
    apply (mem _).mpr
    rw [(mem x).mp hx, Int.mul_zero]
  · intro h
    exact (by decide : (1 : Int) ≠ 0) ((mem _).mp h)
  · intro a b h
    exact (Int.mul_eq_zero.mp ((mem _).mp h)).imp (mem a).mpr (mem b).mpr

theorem irreducible_iff : ∀ n, Irreducible n ↔ Prime n := by
  intro n
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    rintro d ⟨b,hb⟩
    rcases h d b hb with hd | hb'
    · exact Or.inl hd
    · right
      rw [hb,hb',Nat.mul_one]
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    intro a b hab
    rcases h a ⟨b,hab⟩ with e | e
    · exact Or.inl e
    · right
      subst a
      exact Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hn) (by rw [← hab,Nat.mul_one])`;

const prime='PrimeIdeal (n ℤ)', maximal='MaximalIdeal (n ℤ)';
const book=[
  fact('zeroPrime','PrimeIdeal (0 ℤ)','整环的零理想是素理想','The zero ideal of a domain is prime',
    'ℤ 无零因子，所以 ab = 0 蕴含 a = 0 或 b = 0。','The zero product property holds in ℤ.',['ℤ 是整环','ℤ is an integral domain'],'PrimeIdeal (0 ℤ)',{proved:true}),
  fact('nonzeroMax','∀ {k : Nat}, k ≠ 0 → PrimeIdeal (k ℤ) → MaximalIdeal (k ℤ)',
    '非零素理想的极大性','Nonzero prime ideals in a PID',
    '在主理想整环中，设非零素理想 (k) 包含于 (d)。写 k = dr，由素性得 d 或 r 在 (k) 中。前者使两个理想相等，后者由 k ≠ 0 消去 k 得 d 可逆。故不存在严格更大的真理想。','In a PID, if (k) ⊆ (d), write k = dr. Primality puts d or r in (k). This gives equality of the ideals or, by cancellation, makes d a unit.',
    'k ≠ 0, PrimeIdeal (k ℤ)','MaximalIdeal (k ℤ)'),
  fact('maxPrime','∀ {k : Nat}, MaximalIdeal (k ℤ) → PrimeIdeal (k ℤ)',
    '极大理想是素理想','Maximal ideals are prime',
    '在含幺交换环中，按极大理想取商得到域，因而得到整环。','The quotient by a maximal ideal is a field and hence a domain.',
    'MaximalIdeal (k ℤ)','PrimeIdeal (k ℤ)'),
  fact('generator','∀ k, MaximalIdeal (k ℤ) ↔ Irreducible k',
    '主理想的极大性与不可约元','Maximal principal ideals and irreducibles',
    '在 ℤ 中，(k) ⊆ (d) 等价于 d 整除 k。对非零非单位 k，介于 (k) 与全环之间的真包含对应非平凡因子。另有 (0) ⊊ (2) ⊊ ℤ，而 (1) 等于全环。','In ℤ, (k) ⊆ (d) iff d divides k. For a nonzero nonunit k, strict intermediate ideals correspond to nontrivial factors. The ideals (0) and (1) are not maximal.',
    'k ∈ ℕ','MaximalIdeal (k ℤ) ↔ Irreducible k'),
  fact('irreducible_iff','∀ n, Irreducible n ↔ Prime n',
    '非负整数的不可约性与素性','Irreducibles and primes in ℤ',
    '对非负整数，非平凡因式分解与非平凡正因子等价。','A nontrivial factorization gives a nontrivial positive divisor, and conversely.',
    'n ∈ ℕ','Irreducible n ↔ Prime n',{proved:true}),
];

const proof=[
  'constructor','intro h','by_cases hz : n = 0','left','assumption','right',
  'rw [← irreducible_iff]','rw [← generator]','apply nonzeroMax','assumption','assumption',
  'intro h','rcases h with hz | hp','rw [hz]','exact zeroPrime','apply maxPrime',
  'rw [generator]','rw [irreducible_iff]','assumption',
  'rw [generator]','rw [irreducible_iff]',
].join('\n');
const alt=[
  'constructor','intro pi','by_cases zero : n = 0','left','exact zero','right',
  'have hm := nonzeroMax zero pi','rw [generator] at hm','rw [irreducible_iff] at hm','exact hm',
  'intro hp','rcases hp with z | p','rw [z]','exact zeroPrime','apply maxPrime',
  'rw [generator]','rw [irreducible_iff]','exact p','rw [← irreducible_iff]','rw [generator]',
].join('\n');
function read(s) {
  const {key:k,find,has}=s;
  const pi='PrimeIdeal(nℤ)',mx='MaximalIdeal(nℤ)',pr='Primen',irr='Irreduciblen',disj='n=0∨Primen';
  if(k===pi+'↔'+disj) return move('① 素理想','证明 nℤ 为素理想的充要条件。','一个等价命题需要证明哪两个方向？','Which two implications establish this equivalence?','constructor');
  if(k===irr+'↔'+pr) return move('② 生成元','证明整数 n 不可约当且仅当 n 是素数。','非负整数有非平凡因子，当且仅当它能写成两个大于 1 的整数之积。哪条等价定理表达了这一点？',
    'Which theorem relates a nontrivial divisor to a nontrivial factorization?','rw [irreducible_iff]');
  if(k===mx+'↔'+pr || k===mx+'↔'+irr)
    return move('② 极大理想','用生成元的性质刻画 nℤ 的极大性。','ℤ 是主理想整环。主理想极大当且仅当它的生成元满足什么条件？','Which property of the generator characterizes maximality in a PID?','rw [generator]');
  if(k===pi+'→'+disj) return move('① 必要性','假设 nℤ 为素理想，证明 n = 0 或 n 为素数。','要证明蕴含，先假设其中的哪个命题？','Start from primality of the ideal.','intro h');
  if(k.endsWith('→'+pi)) return move('① 充分性','由 n = 0 或 n 为素数推出 nℤ 为素理想。','前提是一个析取命题。','The premise is a disjunction.','intro h');
  if(k===disj) {
    if(has('n=0')) return move('① 零理想','证明 n = 0 或 n 为素数。','已知的等式对应析取的哪一项？','Which alternative follows from the equality?','left');
    if(has('¬n=0') || has('n≠0')) return move('① 非零理想','在 n ≠ 0 的条件下证明析取。','已排除 n = 0。要使析取成立，还需证明哪一项？','The first alternative is ruled out.','right');
    return move('① 必要性','证明 n = 0 或 n 为素数。','主理想整环中的非零素理想一定极大。要使用这条定理，先要区分 n 的哪两种情况？','What extra hypothesis does the theorem about nonzero prime ideals require?','by_cases hz : n = 0');
  }
  if(k==='n≠0'||k==='¬n=0') return move('① 非零条件','证明 n ≠ 0。','分类假设 ¬(n = 0) 就是 n ≠ 0。','The negative case states n ≠ 0.','assumption');
  if(find(k)) return move('① 引用条件','证明 '+(k===pr?'n 为素数':k===pi?'nℤ 为素理想':k==='n=0'?'n = 0':k===mx?'nℤ 为极大理想':'当前命题')+'。','比较目标与现有假设。','Which hypothesis is the current goal?','assumption');
  if(k===pr) {
    if(has(mx)) return move('① 生成元','证明 n 是素数。','将已知的极大性转化为生成元的不可约性。','Translate the maximality hypothesis into irreducibility.','rw [generator] at '+find(mx));
    if(has(irr)) return move('① 素数','证明 n 是素数。','非负整数不可约与素数有什么关系？','Relate integer irreducibility to primality.','rw [irreducible_iff] at '+find(irr));
    return move('① 素数','证明 n 是素数。','先把素性化为不可约性，再考虑生成元与主理想的关系。这里要反向使用等价定理。','Translate primality to irreducibility in the integers.','rw [← irreducible_iff]');
  }
  if(k===irr) return move('① 不可约性','证明 n 在 ℤ 中不可约。','对于主理想整环，生成元不可约等价于什么？','Relate irreducibility to the principal ideal.',has(pr)?'rw [irreducible_iff]':'rw [← generator]');
  if(k===mx) return has(pi)
    ?move('① 非零素理想','证明 nℤ 为极大理想。','ℤ 是主理想整环。当前已知这个理想非零且为素理想。','The ideal is nonzero and prime in a PID.','apply nonzeroMax')
    :move('① 素数生成的理想','证明 nℤ 为极大理想。','试将极大性改写为生成元的不可约性。','Express maximality via the generator.','rw [generator]');
  if(k===pi) {
    if(has(disj)) return move('① 充分性','证明 nℤ 为素理想。','条件中的两个可能性需要分别证明。','Consider the two alternatives separately.','rcases '+find(disj)+' with hz | hp');
    if(has('n=0')) return move('① 零理想','证明 nℤ 为素理想。','把这一分支中 n 的值代入。','Substitute the known value of n.','rw ['+find('n=0')+']');
    return move('① 素数生成的理想','证明 nℤ 为素理想。','从素数可得生成元不可约。它生成的理想具有哪种比素性更强的性质？','Which stronger property implies primality?','apply maxPrime');
  }
  if(k==='PrimeIdeal(0ℤ)') return move('① 零理想','证明零理想是素理想。','ℤ 没有零因子。','The integers form a domain.','exact zeroPrime');
}
export const integerIdeals=exercise({
  id:'2-1',title:['整数环的素理想与极大理想','Prime and maximal ideals in ℤ'],
  defs:[
    def('理想与真理想','Ideals and proper ideals','在交换环 R 中，理想 I 含 0，对减法封闭，且 a ∈ I、r ∈ R 时 ar ∈ I。若 I ≠ R，则称 I 为真理想。','An ideal of a commutative ring contains zero and is closed under subtraction and multiplication by any ring element. It is proper if it is not the whole ring.'),
    def('素理想','Prime ideal','真理想 I 为素理想，指 ab ∈ I 蕴含 a ∈ I 或 b ∈ I。','A proper ideal I is prime if ab ∈ I implies a ∈ I or b ∈ I.'),
    def('极大理想','Maximal ideal','真理想 I 为极大理想，指严格包含 I 的理想只有全环。','A maximal ideal is proper and has no strictly larger proper ideal.'),
    def('不可约元','Irreducible element','在 ℤ 中，不可约元非零、不可逆，且其任一分解中至少有一个因子为单位。','An irreducible integer is a nonzero nonunit with a unit factor in every factorization.'),
  ],
  note:'nℤ = {nk | k ∈ ℤ}。ℤ 是主理想整环，即每个理想都由一个元素生成。PrimeIdeal、MaximalIdeal 分别表示素理想、极大理想，Prime n 表示 n 为素数，Irreducible n 表示 n 不可约。',
  task:['设 n 为非负整数。分别证明下面两条充要条件。\n① nℤ 是 ℤ 的素理想，当且仅当 n = 0 或 n 为素数。\n② nℤ 是 ℤ 的极大理想，当且仅当 n 为素数。',
    'Let n be a nonnegative integer. Prove both equivalences.\n① nℤ is prime iff n = 0 or n is prime.\n② nℤ is maximal iff n is prime.'],
  conclusion:['0ℤ 是素理想但不是极大理想。1ℤ = ℤ，不是真理想。其余情形中，两种性质都等价于 n 是素数。',
    'The zero ideal is prime but not maximal. The unit ideal is not proper. For n > 1, both tests reduce to primality.'],
  vars:'(n : Nat)',prelude,book,proof,alternatives:[alt],names:['h','hp','hz','hm'],
  goals:[['primality','① 素理想',prime+' ↔ n = 0 ∨ Prime n'],['maximality','② 极大理想',maximal+' ↔ Prime n']],
  heads:['PrimeIdeal','MaximalIdeal','Prime','Irreducible'],
  apply:['nonzeroMax','maxPrime'],exact:['zeroPrime'],have:['nonzeroMax','maxPrime'],rw:['generator','irreducible_iff'],
  tools:['left','right','contradiction'],
  by_cases:()=>[testCase('n = 0','hz'),testCase('n = 1','hu'),testCase('Prime n','hp')],
  rcases:f=>splitOptions(f,(name,type)=>type==='n=0∨Primen' && either(name,'hz hp')),
  explain:(n,t)=>({'PrimeIdeal(nℤ)':'nℤ 是素理想','MaximalIdeal(nℤ)':'nℤ 是极大理想',
    'Irreduciblen':'n 在整数环中不可约','Primen':'n 是素数','n=0∨Primen':'n 为零或素数','¬n=0':'n 非零','n≠0':'n 非零','n=0':'n 等于零'}[t]),read,
});
