import {exercise,def,fact,move} from './studio.js';

const prelude=`abbrev Prime (n : Nat) := 1 < n ∧ ∀ i : Fin (n+1), i.val ∣ n → i.val = 1 ∨ i.val = n

theorem coverByDivisors {M : Type} {H : Nat → M}
    (classify : ∀ U, ∃ d, d ∣ 8 ∧ U = H d) {a b c d : Nat}
    (list : ∀ i : Fin 9, i.val ∣ 8 ↔ i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d) :
    ∀ U, U = H a ∨ U = H b ∨ U = H c ∨ U = H d := by
  intro U
  obtain ⟨m, hm, rfl⟩ := classify U
  let i : Fin 9 := ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩
  have h : m = a ∨ m = b ∨ m = c ∨ m = d := (list i).mp hm
  rcases h with h|h|h|h
  · exact Or.inl (congrArg H h)
  · exact Or.inr (Or.inl (congrArg H h))
  · exact Or.inr (Or.inr (Or.inl (congrArg H h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg H h)))

theorem identifyGenerator {M : Type} {H : Nat → M} {size : M → Nat}
    (classify : ∀ U, ∃ d, d ∣ 8 ∧ U = H d)
    (order : ∀ d : Nat, d ∣ 8 → size (H d) = 8 / d)
    {U : M} {k : Nat} (hp : Prime (size U))
    (onlyIndex : ∀ i : Fin 9, i.val ∣ 8 → Prime (8 / i.val) → i.val = k) : U = H k := by
  obtain ⟨m, hm, rfl⟩ := classify U
  rw [order m hm] at hp
  let i : Fin 9 := ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩
  exact congrArg H (onlyIndex i hm hp)`;
const classify='∀ U : M, ∃ d : Nat, d ∣ 8 ∧ U = H d';
const order='∀ d : Nat, d ∣ 8 → size (H d) = 8 / d';
const all='∀ U : M, U = H a ∨ U = H b ∨ U = H c ∨ U = H d';
const complete='∀ i : Fin 9, i.val ∣ 8 ↔ i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d';
const only='∀ i : Fin 9, i.val ∣ 8 → Prime (8 / i.val) → i.val = k';
const cover='∀ {a b c d : Nat}, ('+complete+') → '+all;
const identify='∀ {U : M} {k : Nat}, Prime (size U) → ('+only+') → U = H k';
const book=[
  fact('classify',classify,'循环群的子群分类','Subgroups of a cyclic group',
    'ℤ-子模就是加法子群。在 ℤ 中取子群的原像，它是包含 8ℤ 的子群 dℤ，因此 d 可取为 8 的正因子。再取模 8 的像即得到 H d。','The preimage in ℤ of an additive subgroup is a subgroup dℤ containing 8ℤ, so d can be chosen as a positive divisor of 8. Reducing again gives H d.',
    ['U 是 ℤ/8ℤ 的子模','U is a submodule of ℤ/8ℤ'],'∃ d ∣ 8, U = H d'),
  fact('order',order,'循环子模的阶','Order of a cyclic submodule',
    'd 的倍数模 8 后恰有 8/d 个不同的剩余类。','For a divisor d, its multiples give exactly 8/d residue classes.',
    'd ∣ 8','|H d| = 8/d'),
  fact('simpleTest','∀ U : M, Simple U ↔ Prime (size U)','有限循环整数模的单性','Simplicity of a finite cyclic ℤ-module',
    '阶为素数时没有非零真子群。阶为 1 是零模，合数阶时存在非零真子群。','Prime order excludes nonzero proper subgroups. Order one gives the zero module and composite order gives a proper nonzero subgroup.',
    ['U 是 ℤ/8ℤ 的子模','U is a submodule of ℤ/8ℤ'],'Simple U ↔ Prime (size U)'),
  fact('cover',cover,'子模列举的完备性','Completeness via divisors',
    '由循环群分类，只需核对给出的指标是否恰好列出 8 的正因子。正因子都在 1 至 8 之间。','By the subgroup theorem it suffices to check the list of positive divisors of 8.',
    ['a,b,c,d 列尽正因子','a,b,c,d list the divisors'],all,{proved:true}),
  fact('identify',identify,'由子模的阶确定生成元','Identify a generator by order',
    '若 U 是素数阶，将 U 写成 H d 后必有 8/d 为素数。若这样的 d 只有 k，就有 U = H k。',
    'Write U = H d. When the order of U is prime, its index satisfies the prime-order test. Verify uniqueness of the index.',
    ['|U| 为素数，k 是使 8/d 为素数的唯一正因子','|U| is prime and k is the only possible index'],'U = H k',{proved:true}),
];
const proof=['use 1','use 2','use 4','use 8','apply cover','decide',
  'use 4','constructor','decide','intros','constructor','intro hs','rw [simpleTest] at hs',
  'apply identify','assumption','decide','intro h','rw [h]','rw [simpleTest]','rw [order]','decide','decide'].join('\n');
function read(s){
  const {key:k,find,has}=s;
  if(k.includes('∨') && !k.includes('Fin')) {
    const ds=[...k.matchAll(/=H(\d+)/gu)].map(m=>Number(m[1]));
    if(new Set(ds).size!==ds.length || ds.some(d=>!d||8%d)) return move('① 核对指标','检查已填的指标。','指标必须整除 8。重复的指标只表示同一个子模，不能补足缺失的子模。','Each index must divide 8. A repeated index cannot represent an additional submodule.','undo');
  }
  if(k.startsWith('∃')&&k.includes('∨'))return move('① 列举子模','给出四个子模各自的生成元指标。',
    '按循环群的子群分类，指标是 8 的正因子。每次填写一个尚未列出的因子，顺序不限。','The indices are the positive divisors of 8. Enter one new divisor at a time in any order.','use');
  if(k.startsWith('∀')&&k.includes('∨')&&!k.includes('Fin')){
    return move('① 无遗漏','证明任意子模都在列表中。','把子模的列举问题转化为正因子的列举问题。','Reduce completeness to a check of the divisor list.','apply cover');
  }
  if(k.includes('Fin9'))return k.includes('∨')?
    move('① 核对因子','逐一核对 0 至 8 中哪些数整除 8。','检查所有正因子是否都在列表中，0 不整除 8。','Check the finite range, including that 0 does not divide 8.','decide'):
    move('② 唯一性','检查哪些因子 d 使 8/d 是素数。','把每个正因子对应的子模阶列出，检查素数阶是否只对应所选的指标。','Check the quotient 8/d for each divisor d.','decide');
  if(k.startsWith('∃'))return move('② 单子模','给出生成单子模的一个正因子。','有限循环整数模的阶为素数时才是单模。d 生成的子模有多少个元素？','The order of a simple finite cyclic module is prime. What is the order of H d?','use');
  if(k.includes('∧') && k.includes('Simple')){
    const n=Number(k.split('∣')[0]);
    if(Number.isInteger(n) && (n<=0 || 8%n || 8/n!==2))return move('② 检查阶','核对所选子模的阶。','先检验 d 是否为正因子，再检查 8/d 是否是素数。','Check the divisor and whether 8/d is prime.','undo');
    return move('② 判别','证明指标整除 8，并证明单性判据。','先核对指标条件，再验证充要性。','Check the index, then prove both directions.','constructor');
  }
  if(k.startsWith('∀'))return move('② 任意子模','对任意子模 U 判别其单性。','先任取 U。','Fix an arbitrary submodule U.','intros');
  if(k.includes('↔'))return move('② 充要性','证明 U 单当且仅当 U 等于所选子模。','分别证明唯一性和所选子模的单性。','Prove uniqueness and simplicity in the two directions.','constructor');
  if(k.startsWith('Simple')&&k.includes('→'))return move('② 必要性','假设 U 是单模，确定 U。','先把单性作为条件。','Assume U is simple.','intro hs');
  if(k.includes('→'))return move('② 充分性','假设 U 等于所选子模，证明 U 单。','先记下子模相等的条件。','Assume the equality of submodules.','intro h');
  if(k.includes('=H')){
    if(has('SimpleU'))return move('② 子模的阶','证明 U 等于指定子模。','把单性条件转化为阶的素性。','Translate simplicity to prime order.','rw [simpleTest] at '+find('SimpleU'));
    return move('② 确定指标','由子模的阶确定 U。','利用循环子群分类和阶公式，只需排除其他指标。','Combine the subgroup classification with its order formula.','apply identify');
  }
  if(k.startsWith('Simple')){
    if(k==='SimpleU') return move('② 代入生成元','证明 U 是单模。','哪个等式可以把 U 写成由一个明确指标生成的子模？','Replace U by the chosen cyclic submodule.','rw ['+s.like(/^U=H/u)+']');
    return move('② 单性判据','验证所选子模的单性。','检验它的阶是否为素数。','Check whether the order is prime.','rw [simpleTest]');
  }
  if(has(k))return move('② 素数阶','证明 U 的阶是素数。','这就是从单性条件得到的结论。','The transformed hypothesis supplies this property.','assumption');
  if(k.includes('size'))return move('② 阶公式','计算所选子模的阶。','对于 8 的正因子 d，应用循环子模的阶公式。','Relate the order of H d to its index.','rw [order]');
  if(k.includes('∣'))return move('② 整除条件','检验所选的数是否整除 8。','直接检验余数是否为 0。','Check that the remainder is zero.','decide');
  if(k.startsWith('Prime'))return move('② 验证素性','检验计算出的阶是否为素数。','这个数大于 1 吗？它有哪些正因子？','Is the computed number greater than 1, and what are its divisors?','decide');
}
export const cyclicEight=exercise({
  id:'3-2',title:['ℤ/8ℤ 的子模与单性','Submodules of ℤ/8ℤ'],
  defs:[
    def('子模','Submodule','ℤ-模的子模就是加法子群。记 H d = {kd mod 8 | k ∈ ℤ}。','Submodules over ℤ are additive subgroups. H d is generated by the residue class of d.'),
    def('单模','Simple module','非零模只有零子模与自身两个子模时称为单模。','A simple module is nonzero with no nonzero proper submodule.'),
  ],
  note:'M 表示子模的全体，size U 是 U 的阶。指标 d 取 8 的正因子。Fin 9 表示 0 至 8，↑i 是 i 的自然数值。',
  task:['把 ℤ/8ℤ 看作 ℤ-模。\n① 列出全部子模，并证明没有遗漏。\n② 判断其中哪些是单模，并说明理由。',
    'Regard ℤ/8ℤ as a ℤ-module. List every submodule with proof of completeness. Determine which are simple and justify your answer.'],
  setup:'(M : Type) (H : Nat → M) (Simple : M → Prop) (size : M → Nat)',
  goals:[['list','① 列举子模','∃ a b c d : Nat, '+all],['simple','② 单子模','∃ k : Nat, k ∣ 8 ∧ ∀ U : M, Simple U ↔ U = H k']],
  opening:'have cover : '+cover+' := coverByDivisors classify\n  have identify : '+identify+' := identifyGenerator classify order\n  refine ⟨?list, ?simple⟩',
  prelude,book,proof,alternatives:[proof.replace('use 1\nuse 2\nuse 4\nuse 8','use 8\nuse 4\nuse 2\nuse 1')],
  witness:{numericAnswer:true},use:'Nat',names:['U','hs','h'],tools:['decide'],rw:['order','simpleTest'],apply:['cover','identify'],exact:['classify','order'],have:['classify','order'],heads:['Simple','Prime'],
  explain:(name,t)=>t==='M'?'任意子模':t.startsWith('Prime')?'子模的阶是素数':t.startsWith('Simple')?'该子模为单模':t.includes('=H')?'子模由指定剩余类生成':null,
  conclusion:['全部子模为 H 1、H 2、H 4、H 8，阶依次为 8、4、2、1。只有 H 4 = {0,4} 为单模，H 8 是零模。',
    'H 1, H 2, H 4 and H 8 have orders 8, 4, 2 and 1. Only H 4 is simple. H 8 is zero.'],read,
});
