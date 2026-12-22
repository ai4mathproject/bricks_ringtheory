import {lesson} from './lesson.js';
import {prepare,move,firstName} from './world-one.js';

const primeDefinitions=`def GaussianInteger := Int × Int
local notation "ℤ[ⅈ]" => GaussianInteger
def ofPair (p : Int × Int) : ℤ[ⅈ] := p
local notation:64 a:66 " + " b:71 " ⅈ" => ofPair (a,b)
local instance : OfNat ℤ[ⅈ] 0 := ⟨0 + 0 ⅈ⟩
local instance : OfNat ℤ[ⅈ] 1 := ⟨1 + 0 ⅈ⟩
local instance : Mul ℤ[ⅈ] where
  mul z w :=
    let (a,b) := (z : Int × Int)
    let (c,d) := (w : Int × Int)
    (a*c-b*d) + (a*d+b*c) ⅈ
def N (z : ℤ[ⅈ]) : Nat :=
  let (m,n) := (z : Int × Int)
  m.natAbs^2 + n.natAbs^2

def unit (x : ℤ[ⅈ]) : Prop := ∃ y, x*y = 1
def prime (p : Nat) : Prop :=
  p ≠ 0 ∧ p ≠ 1 ∧ ∀ m n : Nat, p = m*n → m = 1 ∨ n = 1

theorem zero_not_prime : ¬prime 0 := fun h => h.1 rfl
theorem one_not_prime : ¬prime 1 := fun h => h.2.1 rfl
theorem primeFactors {m n : Nat} (h : prime (m*n)) : m = 1 ∨ n = 1 :=
  h.2.2 m n rfl`;

const norm=lesson('1-3','从素数范数到不可约元','Prime norm and irreducibility',
'已知高斯整数 z = m + n ⅈ 的范数 m²+n² 是素数。证明 z 在 ℤ[ⅈ] 中不可约。\n① 证明 z ≠ 0。　② 证明 z 不可逆。\n③ 任取一个分解 z = ab，证明 a、b 中至少有一个可逆。',
'Suppose the norm of the Gaussian integer z = m + n ⅈ is prime. Prove that z is nonzero, is not a unit and has a unit factor in every factorization z = ab.',
'设想 z 是零，范数会是多少？','What would the norm of zero be?',
'(z : ℤ[ⅈ]) (hp : prime (N z))',
`normMul : ∀ a b, N (a*b) = N a * N b # 乘积的范数等于范数的乘积
normUnit : ∀ a, unit a ↔ N a = 1 # 高斯整数可逆当且仅当它的范数为 1`,
'z ≠ 0 ∧ ¬ unit z ∧ ∀ a b (hab : z = a*b), unit a ∨ unit b',
`intro hz
rw [hz] at hp
conv at hp in (N 0) => simp
have h0 := zero_not_prime
contradiction
intro hu
rw [normUnit] at hu
rw [hu] at hp
have h1 := one_not_prime
contradiction
intros
rw [hab] at hp
rw [normMul] at hp
apply primeFactors at hp
rw [← normUnit] at hp
rw [← normUnit] at hp
assumption`,primeDefinitions,{
  intro:['a','b','hab'],exact:['hp'],apply:['Or.inl','Or.inr','zero_not_prime','one_not_prime'],simp:[''],assumption:[''],rfl:[''],symm:[''],
});
// These two computations are definitional equalities. Keep the reductions
// out of the book and the rewrite palette. The non-primality proofs are
// theorems, not automatic local assumptions in either branch.
norm.prelude+=`
@[local simp] private theorem computeZero : N 0 = 0 := rfl
@[local simp] private theorem computeOne : N 1 = 1 := rfl
attribute [local simp] zero_not_prime one_not_prime`;
norm.theoremHeader+='\n  refine ⟨?nonzero, ?nonunit, ?factors⟩';
norm.blocks=norm.blocks.filter(b=>!b.code.startsWith('conv '));
Object.assign(norm.blocks.find(b=>b.code==='simp'),{
  code:'simp at {arg}',label:'化简',labels:{zh:'化简',en:'Simplify'},
  argumentKind:'location',args:['⊢'],simpExpressions:['N 0','N 1'],
});
norm.blocks.find(b=>b.argumentKind==='have').bookFacts=['zero_not_prime','one_not_prime','primeFactors'];
norm.tacticNotes={apply:[
  '选「目标」时，apply 把结论拆成要证明的前提。选假设时，apply f at h 用 f h 的结论替换原来的 h，目标保持不变。',
  'At the goal, apply works backwards to the premises. At a hypothesis, apply f at h replaces h with the result of f h and leaves the goal unchanged.',
],have:[
  '先给新结论取一个名字，再选择当前假设或定理作为依据。没有参数的定理可以直接引用。',
  'Name a new fact and choose a local assumption or a book theorem. A theorem with no parameters needs no additional input.',
],contradiction:[
  '若条件中同时有 P 和 ¬P，contradiction 会结束这一分支。若否定只在定理栏中，先用 have 把它引入当前分支。',
  'Use contradiction when both P and its negation are in the local context. You can bring a book theorem into that context with have.',
],simp:[
  '点选证明状态中带下划线的式子，再点「化简」，只计算所选位置。也可在「作用于」中选择整个目标或假设。若化简发现假设不可能成立，当前分支就结束。',
  'Select an underlined expression, then Simplify to compute just that occurrence. You may also simplify a whole goal or assumption. A contradictory assumption closes the branch.',
]};
const explicitContradictions=norm.fixtures.valid[0];
const backwards=explicitContradictions.replace('apply primeFactors at hp\nrw [← normUnit] at hp\nrw [← normUnit] at hp\nassumption',
  'rw [normUnit]\nrw [normUnit]\napply primeFactors\nexact hp');
const withZero='have h0 := zero_not_prime\ncontradiction';
const withOne='have h1 := one_not_prime\ncontradiction';
norm.fixtures.valid.push(
  backwards,
  backwards.replace(withZero,'apply zero_not_prime\nassumption')
    .replace(withOne,'apply one_not_prime\nassumption')
    .replace('intros','intro a\nintro b\nintro hab')
    .replace('rw [hab] at hp\nrw [normMul] at hp','rw [hab,normMul] at hp')
    .replace('rw [normUnit]\nrw [normUnit]','rw [normUnit,normUnit]'),
  explicitContradictions.replace('conv at hp in (N 0) => simp\n','').replace(withZero,'simp at hp').replace(withOne,'simp at hp'),
  explicitContradictions.replace(withZero,'exact zero_not_prime hp').replace(withOne,'exact one_not_prime hp'),
);
norm.priorTheorems.push(...[
  ['zero_not_prime','¬prime 0','0 不是素数。'],
  ['one_not_prime','¬prime 1','1 不是素数。'],
  ['primeFactors','∀ {m n : Nat}, prime (m*n) → m = 1 ∨ n = 1','两个自然数的积是素数，则其中有一个等于 1。'],
].map(([name,type,description])=>({name,description,descriptionLang:'zh',signature:name+' : '+type,declaration:name+' : '+type})));

// Track the rewritten type rather than assuming that students used hz, hu or hab.
function read(goal,facts) {
  const type=name=>facts.get(name)?.replaceAll(' ','') ?? '';
  const find=pattern=>[...facts.keys()].find(n=>pattern.test(type(n)));
  const hp=type('hp');
  const zero='① 非零', one='② 非单位', factor='③ 任意分解';
  if(goal.startsWith('z ≠ 0 ∧')) return move('不可约','证明 z 非零、不可逆，且任意分解中有一个因子可逆。');
  if(goal==='z ≠ 0') return move(zero,'证明 z 不等于零。','先假设 z = 0，考虑范数。','Assume z is zero and consider its norm.','intro hz');
  if(/^¬\s*unit z$/u.test(goal)) return move(one,'证明 z 在高斯整数环中不可逆。','先假设 z 是单位，看看范数必须是多少。','Assume z is a unit. What would its norm be?','intro hu');
  if(goal==='False') {
    const isZero=!!find(/^z=0$/u) || hp==='prime0' || hp==='prime(N0)';
    const label=isZero?zero:one;
    const intro=find(/^z=0$/u);
    const unit=find(/^unitz$/u);
    const normOne=find(/^Nz=1$/u);
    if (hp==='False') return move(label,'局部条件 hp 已经给出矛盾。',
      '条件 hp 已经给出了当前要证的矛盾。','The hypothesis hp already proves False.','assumption');
    if (hp==='prime0'||hp==='prime1') {
      const n=hp.at(-1);
      const rule=n==='0'?'zero_not_prime':'one_not_prime';
      const negated=[...facts.keys()].find(name=>type(name)==='¬prime'+n);
      if (negated) return move(label,'条件 hp 和 '+negated+' 不能同时成立。',
        'hp 断言 '+n+' 是素数，'+negated+' 断言它不是素数。现在两条条件都已在当前分支，直接推出矛盾。',
        'hp and '+negated+' assert opposite propositions. Close the branch by contradiction.','contradiction');
      let i=1;
      while(facts.has('h'+i)) i++;
      const name='h'+i;
      const help=move(label,'从“'+n+' 是素数”这一结论推出矛盾。',
        '素数必须大于 1。hp 说 '+n+' 是素数。这与哪条已知事实矛盾？',
        'A prime is greater than one. Which fact contradicts hp, the claim that '+n+' is prime?',
        'have '+name+' := '+rule);
      help.nonprime={name,rule,n};
      return help;
    }
    if(hp==='prime(N0)') return move(zero,'判断零的范数能否是素数。','零对应数对 (0,0)。把两个坐标分别平方再相加，得到多少？',
        'Zero is the pair (0,0). What is the sum of the squares of these coordinates?','conv at hp in (N 0) => simp');
    if(intro) return move(zero,'从 z = 0 和范数是素数推出矛盾。','在素数条件里用零替换 z。','Substitute zero for z in hp.','rw ['+intro+'] at hp');
    if(unit) return move(one,'说明单位的范数不可能是素数。','把可逆性改写成范数条件。','Express invertibility as an equality of norms.','rw [normUnit] at '+unit);
    if(normOne) return move(one,'从范数等于 1 和范数是素数推出矛盾。','把范数的值代入素数条件。','Substitute the value of the norm in hp.','rw ['+normOne+'] at hp');
    return move(label,'证明这些条件不能同时成立。');
  }
  if(/^prime [01]$/u.test(goal)) return move(goal.endsWith('0')?zero:one,'这个目标正是反设导出的条件 hp。',
    '要从一个命题的否定推出矛盾，只差这个命题本身。它与已有条件 hp 相同。',
    'The premise needed for the contradiction already appears as hp.','assumption');
  if(firstName(goal)) return move(factor,'任取分解 z = ab，证明两个因子中至少有一个是单位。',
    '把两个因子和分解等式引入当前分支。','Introduce both factors and their factorization.','intros');
  if(goal.includes(' → ') && goal.includes(' ∨ ')) return move(factor,'假设左边的等式给出 z 的一个分解，证明一个因子可逆。',
    '给分解等式取名。','Name the factorization.','intro hab');
  if(goal.includes(' ∨ ')) {
    const eq=find(/^z=.+\*.+$/u);
    const [left,right]=goal.split(' ∨ ');
    const meaning=side=>side.startsWith('unit ')?side.slice(5)+' 可逆':side.replace(/^N (.+) = 1$/u,'$1 的范数为 1');
    const text=left.startsWith('unit ') && right.startsWith('unit ')
      ? '证明 '+left.slice(5)+' 和 '+right.slice(5)+' 中至少有一个可逆。'
      : '证明 '+meaning(left)+'，或 '+meaning(right)+'。';
    const known=[...facts].find(([,p])=>p===goal)?.[0];
    if(known) return move(factor,text,'现有条件 '+known+' 与目标相同。可以直接引用它。','A local fact now matches the goal.','assumption');
    if (eq && hp==='prime(Nz)') return move(factor,text,'用分解等式改写 z 的范数。','Substitute the factorization in hp.','rw ['+eq+'] at hp');
    if (hp.startsWith('prime(N(')) return move(factor,text,'乘积的范数能写成哪两个自然数的积？','Rewrite the norm of a product in hp.','rw [normMul] at hp');
    if(hp.includes('∨') && hp.includes('=1') && !goal.includes('N ')){
      return move(factor,text,'范数为 1 恰好对应可逆。看看 hp 的两种可能中，哪一边还写着范数？',
        'Which side of the disjunction still states that a norm is one?','rw [← normUnit] at hp');
    }
    if(hp.startsWith('prime(N') && hp.includes('*N') && !goal.includes('N ')){
      return move(factor,text,'已知两个自然数的乘积是素数，能推出哪一个关于因子的结论？',
        'What follows when a product of two natural numbers is prime?','apply primeFactors at hp');
    }
    if(goal.includes('unit ')) return move(factor,text,'把一个因子的可逆性改写成它的范数为 1。等价式可以用在目标上。','Rewrite a unit condition in the goal using the norm criterion.','rw [normUnit]');
    return move(factor,text,'利用素数在自然数中的分解性质。','Use the factorization property of primes.','apply primeFactors');
  }
  if(goal.startsWith('prime ')) return move(factor,'证明这两个范数的积是素数。','查找已经改写成这条命题的条件。','Look for this fact in the current context.','exact hp');
  if(/^unit /u.test(goal)) return move(factor,'证明 '+goal.slice(5)+' 可逆。','选择一边后必须证明该因子可逆。只有析取条件时，应当先保留两种可能。','A single factor need not be a unit. Keep both alternatives until a case is known.');
  if(/^N .+ = 1$/u.test(goal)) return move(factor,'证明指定因子的范数为 1。');
  return null;
}

const rewrites={normUnit:'可逆与范数为 1 等价',normMul:'乘积的范数'};
norm.propositionHeads=['prime','unit'];
function walkthrough(state,goal,facts,{say,standard,guide,label,tap}) {
  const cmd=state.example;
  if(state.nonprime) {
    const {name,rule,n}=state.nonprime;
    return guide('have',cmd,
      say('在「策略」里找到「建立中间结论」积木，在下方的「取名」框填一个新名字，例如 '+name+'。',
        'Find Establish a fact in Tactics. Enter a fresh name such as '+name+' in Name.'),
      say('点「依据」右边的选择框，选「'+label(rule)+'」。'+tap+'这条定理不用填参数。',
        'Open Fact and select “'+label(rule)+'”. '+tap+' No inputs are needed.'),
      say('点上方的「建立中间结论」积木。「证明状态」里会多出一条条件，说明 '+n+' 不是素数。',
        'Click Establish a fact. You should see a new fact saying '+n+' is not prime.'),
      say('也可以在「应用定理」旁选同一条定理，把「作用于」设为「目标」。先点「应用定理」，再点「自动匹配假设」。想直接化简时，在「作用于」里选整条 hp，再点「化简」。',
        'Alternatively apply the same theorem to Goal, then click Match assumption. Simplifying all of hp also works.'));
  }
  if(cmd==='conv at hp in (N 0) => simp') return guide('simp',cmd,
    say('在「证明状态」找到 hp 那一行，点带下划线的「N 0」。','In the proof state, click the underlined N 0 in hp.'),
    say('在「策略」里找到「化简」。确认「作用于」显示「hp · N 0」，再点「化简」积木。',
      'Under Simplify in Tactics, check that At reads “hp · N 0”, then click Simplify.'),
    say('看 hp 是否变成「prime 0」。如果选错了，再点一次带下划线的式子可以取消选择。',
      'Look for prime 0 in hp. Clicking an underlined expression again clears the selection.'));
  const action=standard(cmd);
  if(!action) return {op:'undo'};
  if(cmd==='intro hz' || cmd==='intro hu') {
    const zero=cmd==='intro hz';
    action.steps[1]=say('点一下「引入」积木。在「证明状态」确认多出了假设「'+(zero?'hz : z = 0':'hu : unit z')+'」。目标变成 False，接下来要找矛盾。',
      'Click Introduce. Check the new assumption '+(zero?'hz : z = 0':'hu : unit z')+'. The new goal False asks for a contradiction.');
  }
  if(cmd==='apply primeFactors at hp') {
    action.steps[2]=say('看 hp，新的条件是两个范数至少有一个等于 1。「现在要证」仍然是两个因子至少有一个可逆。',
      'The new hp states that at least one norm is one. The goal still asks for at least one unit.');
  }
  if(cmd==='rw [← normUnit] at hp') {
    action.steps[2]=facts.get('hp')?.includes('unit ')?
      say('上次已经改好了一边。这一次改另一边，看看 hp 是否与目标完全相同。','Rewrite the remaining side and check that hp matches the goal.'):
      say('这一步只改 ∨ 的一边。另一边仍有范数时，在下一步重复同样的操作。','Only one side of ∨ changes. Repeat for the other side if it still contains a norm.');
  }
  if(cmd==='assumption' && goal.startsWith('prime ')) {
    action.steps.push(say('也可以点「指定依据」旁的选择框，选 hp，再点「指定依据」积木。','Or select hp next to Specify proof and click that block.'));
  }
  return action;
}

prepare(norm,{
  walkthrough,
  setup:[],
  goals:[['nonzero','z ≠ 0'],['nonunit','¬unit z'],
    ['factors','∀ (a b : ℤ[ⅈ]), z = a * b → unit a ∨ unit b']],
  read,rewrites,rules:{zero_not_prime:'0 不是素数',one_not_prime:'1 不是素数',primeFactors:'素数的乘积分解','Or.inl':'证明左边','Or.inr':'证明右边'},
  explain(row){
    const [name,type]=row.split(' : ');
    if(type==='ℤ[ⅈ]') return name==='z'?'待证不可约的高斯整数':'任取的高斯整数因子';
    if(type==='False') return '矛盾已经成立';
    if(type==='prime (N z)') return 'z 的范数是素数';
    if(type==='prime (N 0)') return '零的范数是素数';
    if(type==='z = 0') return '假设 z 是零元';
    if(type==='unit z') return '假设 z 可逆';
    if(type==='N z = 1') return 'z 的范数为 1';
    if(type?.startsWith('z = ')) return '给定 z 的一个分解';
    if(type?.includes(' ∨ ')) {
      if(!type.includes('unit ')) return '两个因子中至少有一个的范数等于 1';
      if(!type.includes('N ')) return '两个因子中至少有一个可逆';
      return '一个因子可逆，或另一个因子的范数为 1';
    }
    if(type?.startsWith('prime (N (')) return '乘积的范数是素数';
    if(type?.startsWith('prime (N ')) return '两个因子的范数之积是素数';
    const number=/^(¬?)prime ([01])$/u.exec(type);
    return number?number[2]+(number[1]?' 不是':' 是')+'素数':'';
  },
  en:[
    ['Gaussian norm','N z is m²+n² for z = m + n ⅈ.','The norm is a nonnegative integer.'],
    ['Unit','A unit has a multiplicative inverse in the ring.','unit z means that z is invertible.'],
    ['Irreducible','A nonzero nonunit with a unit factor in every factorization.','Here the factors are Gaussian integers.'],
  ],
  conclusion:['范数是素数，排除了 0 和 1。若 z = ab，则 N(a)N(b) 是素数，所以至少一个范数为 1，相应的因子可逆。这就排除了两个非单位的乘积。','A prime norm excludes zero and units. A product of two natural numbers that is prime has a factor equal to one, giving a unit in every factorization.'],
});
// Preserve the already checked parts of the earlier case-by-case proof.
// A partial case split reopens at the choice of how to prove the disjunction.
norm.migrateDraft=source=>{
  if(!source.startsWith('apply And.intro')) {
    const renamed=source.replace(/\bnotPrimeZero\b/gu,'zero_not_prime').replace(/\bnotPrimeOne\b/gu,'one_not_prime');
    if(!renamed.includes('rw [normZero] at hp')) return renamed;
    return renamed.replace(/^rw \[normZero\] at hp$/gmu,'conv at hp in (N 0) => simp')
      .replace(/^(conv at hp in \(N 0\) => simp|rw \[\S+\] at hp)\ncontradiction$/gmu,'$1\nsimp at hp');
  }
  return source.split('\n').flatMap(line=>{
    if (/^apply (And\.intro|notZero hp|notOne hp|Or\.in[lr])$/u.test(line)) return [];
    if(line==='rw [h,normZero]') return ['rw [h] at hp','conv at hp in (N 0) => simp','simp at hp'];
    if(line==='exact (normUnit z).mp hu') return ['rw [normUnit] at hu','rw [hu] at hp','simp at hp'];
    if(line==='obtain ha | hb := primeFactors hp' || line==='exact (normUnit a).mpr ha') return [];
    if(line==='exact (normUnit b).mpr hb') return ['rw [normUnit]','rw [normUnit]','apply primeFactors','exact hp'];
    return [line];
  }).join('\n');
};
export {norm};
