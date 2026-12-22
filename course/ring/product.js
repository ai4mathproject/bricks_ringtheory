import {intervalCases} from '../../runtime/interval-cases.js';
import {lesson} from './lesson.js';
import {productHelp,productDefinitionsEn} from './product-guide.js';

// One Lean goal per question. The conjunction is assembled by the course,
// leaving the player to prove all three propositions independently.
const questions = [
  ['common', '∀ n : Nat, 0 < n → (∀ x : R, n • x = (0,0)) → False'],
  ['period', '∃ k : Nat, 0 < k ∧ k • ((0,2) : R) = (0,0) ∧ ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0)'],
  ['pair', '∃ x y : R, x ≠ y ∧ 3 • x = 3 • y'],
];
const statement = questions.map(([,target])=>'('+target+')').join(' ∧ ');

const prelude = `abbrev R := Int × Fin 6

local instance : SMul Nat R where
  smul n x := (n • x.1, n • x.2)

@[simp] theorem pair_zero (n : Nat) (a : Int) (b : Fin 6) :
    n • ((a,b) : R) = (0,0) ↔ (n = 0 ∨ a = 0 ∧ n • b = 0) := by
  change ((n : Int) * a, n • b) = (0,0) ↔ _
  constructor
  · intro h
    have he := congrArg Prod.fst h
    change (n : Int) * a = 0 at he
    rcases Int.mul_eq_zero.mp he with h0|ha
    · exact Or.inl (Int.ofNat_inj.mp h0)
    · exact Or.inr ⟨ha, congrArg Prod.snd h⟩
  · rintro (rfl|⟨rfl,h⟩)
    · apply Prod.ext
      · exact Int.zero_mul a
      · exact Fin.zero_mul b
    · rw [h,Int.mul_zero]

theorem zero_iff_dvd (j : Nat) :
    j • ((0,2) : R) = (0,0) ↔ 6 ∣ j*2 := by
  have mod : (j • (2 : Fin 6)).val = (j*2)%6 := by
    change (j%6 * 2)%6 = (j*2)%6
    rw [Nat.mod_mul_mod]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    rw [← mod]
    exact congrArg (fun p : R => p.2.val) h
  · intro h
    apply Prod.ext
    · exact Int.mul_zero _
    · apply Fin.ext
      exact mod.trans (Nat.mod_eq_zero_of_dvd h)

theorem belowModulus {k : Nat} (bound : k*2 ≤ 6) :
    ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0) := by
  intro j hj hjk h
  have hd := (zero_iff_dvd j).mp h
  have hlt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hjk (by decide : 0 < 2)) bound
  exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (Nat.mul_pos hj (by decide)) hd)

theorem firstCoord (n : Nat) (h : n • ((1,0) : R) = (0,0)) : n = 0 := by
  have h1 := congrArg Prod.fst h
  change (↑n : Int) * 1 = 0 at h1
  rw [Int.mul_one] at h1
  exact Int.ofNat_inj.mp h1

theorem positive {n : Nat} (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h`;

const firstPart = `intro n
intro hn
intro h`;
const cases = `intro j
intro hj
intro hjk
interval_cases j
decide
decide`;
const otherParts = `use 3
apply And.intro
decide
apply And.intro
rw [zero_iff_dvd]
decide
${cases}
use (0,0)
use (0,2)
apply And.intro
decide
decide`;

const proof = `${firstPart}
have h1 := h (1,0)
simp at h1
rw [h1] at hn
contradiction
${otherParts}`;

const backwardProof = `${firstPart}
apply positive hn
apply firstCoord
exact h (1,0)
${otherParts}`;

export const productLesson = lesson('1-1','直积环中的加法周期','Orders in a product',
'① 能否找到同一个正整数 n，让所有元素都在第 n 步回到零？请证明你的判断。\n② 求 (0,2) 的加法周期。给出一个正整数 k，证明第 k 步回到零，且对每个满足 0 < j < k 的整数 j，第 j 步都没有回到零。\n③ 如果 3 • x = 3 • y，能消去 3 吗？自己构造两个不同的元素 x、y，验证它们的三倍相等。',
'In ℤ × (ℤ/6ℤ), add the first coordinates as integers and reduce the second modulo 6. Write n • x for the sum of n copies of x.\n1. Can one positive n satisfy n • x = (0,0) for every x? Explain.\n2. Find the least positive k with k • (0,2) = (0,0). Justify both the return and its minimality.\n3. Find distinct x and y with 3 • x = 3 • y.',
'两个坐标的加法有什么不同？','How do the two coordinates differ under repeated addition?',
'', '', statement, proof, prelude, {
  apply:['positive hn','belowModulus'],
  exact:['positive hn'], rfl:[''], constructor:[''],
});

// Tactic implementation is separate from the algebra definitions in the reference.
productLesson.prelude = intervalCases+'\n\n'+productLesson.prelude;
// Name the assumptions at the binder so bare intros gives the same readable
// context as the individual intro bricks. The displayed propositions are unchanged.
productLesson.theoremHeader=productLesson.theoremHeader
  .replace('0 < n → (∀ x : R, n • x = (0,0)) → False','(hn : 0 < n) → (h : ∀ x : R, n • x = (0,0)) → False')
  .replace('0 < j → j < k →','(hj : 0 < j) → (hjk : j < k) →');
productLesson.theoremHeader += '\n  refine ⟨'+questions.map(([name])=>'?'+name).join(', ')+'⟩';
productLesson.simpleByDefault = true;
productLesson.ruleLabels = {
  'And.intro':'分别证明两项',
  belowModulus:'用不等式排除提前返回',zero_iff_dvd:'回到零与整除等价',
};
productLesson.stepHelp = productHelp;
// This lesson teaches the controls themselves. Never present a generated
// solution line in place of its walkthrough, including in old local snapshots.
const replacedHints=new Set();
const hintKey=hint=>JSON.stringify([hint.kind,hint.sourcePrefix ?? '',hint.text]);
for(const page of Object.values(productLesson.courseText)) {
  for(const hint of page.hints) replacedHints.add(hintKey(hint));
  page.hints=page.hints.filter(hint=>hint.kind!=='example');
}
productLesson.hints=productLesson.courseText.zh.hints;
productLesson.isLegacyHint=hint=>replacedHints.has(hintKey(hint));
productLesson.definitionsEn=productDefinitionsEn;
productLesson.initialGoals = questions.map(([name,target])=>({id:name,name,target,context:[]}));
// Keep previously saved proofs playable without suggesting the old closing term.
const periodChecks='apply And.intro\ndecide\napply And.intro\nrw [zero_iff_dvd]\ndecide';
productLesson.fixtures.valid.push(
  backwardProof, proof.replace('rw [h1] at hn\ncontradiction','exact positive hn h1'),
  proof.replace('rw [zero_iff_dvd]\n','').replace(cases,'apply belowModulus\ndecide'),
  proof.replace(periodChecks,'constructor\ndecide\nconstructor\nrfl'),
);
productLesson.fixtures.valid.push(proof.replace(firstPart,'intros').replace('intro j\nintro hj\nintro hjk','intros'));
const block = op => productLesson.blocks.find(b=>b.code.split(' ')[0]===op);
block('constructor').labels={zh:'拆分目标',en:'Split goal'};
Object.assign(block('interval_cases'),{
  label:'区间枚举', labels:{zh:'区间枚举',en:'Enumerate interval'}, argumentKind:'interval', args:[],
});
Object.assign(block('decide'),{label:'核对计算',labels:{zh:'核对计算',en:'Check computation'}});
productLesson.tacticSamples = {apply:'apply And.intro',have:'have h1 := h x',rw:'rw [e] at h',simp:'simp at h'};
productLesson.conclusion = productLesson.courseText.zh.conclusion =
  '第一项在整数中相加，非零整数加任意正整数次都不会变成零。第二项按模 6 相加，(0,2) 的第二项依次为 2、4、0，所以周期是 3。第三问正好用到了这个现象：3 • x = 3 • y 等价于 3 • (x−y) = 0。不同的元素也能有相同的三倍，因此这里不能消去 3。';
productLesson.courseText.en.conclusion =
  'A nonzero integer cannot return to zero by repeated addition. Modulo 6 the second coordinate of (0,2) runs through 2, 4, 0, so its order is 3. Equal triples mean that 3 • (x−y) = 0. The difference can be nonzero, so we cannot cancel 3.';
Object.assign(block('contradiction'), {
  label:'推出矛盾', labels:{zh:'推出矛盾',en:'Contradiction'},
});
Object.assign(block('simp'), {
  code:'simp at {arg}', label:'化简', labels:{zh:'化简',en:'Simplify'},
  argumentKind:'location',
  // Keep preset spellings for decoding saved stacks. The live menu comes from Lean.
  args:['⊢', ...block('simp').args.map(arg=>arg.replace(/^at /u,''))],
});
productLesson.tacticNotes = {
  interval_cases:[
    '选择已有严格上下界的自然数变量。若有 a < j 和 j < b，interval_cases j 会为区间内每个自然数各生成一个目标。每种情形都要单独证明。',
    'Select a natural number with strict bounds. Given a < j and j < b, interval_cases j creates one goal for each possible value. Prove each case separately.',
  ],
  rw:[
    '先选等式和改写方向，再在“作用于”中选目标或假设名。例如选 h1 和 hn，就用 h1 把 hn 中的 n 换成 0。',
    'Choose an equation and direction, then select the goal or a hypothesis. Choosing h1 and hn replaces n with 0 in hn.',
  ],
  contradiction:[
    '已有的条件不可能成立时，用 contradiction 结束当前分支。例如 0 < 0 不成立。先将 n = 0 代入 0 < n，让矛盾直接显现。',
    'Use contradiction once an impossible hypothesis is explicit. Substitute n = 0 in 0 < n to get 0 < 0 first.',
  ],
  have:[
    '先取名，再从「依据」选一条已有条件。若条件含有「对任意」，会出现「代入」框。填好后点「建立中间结论」，原条件仍会保留。',
    'Name the result and choose a fact. A universal statement opens input fields. Supply the arguments and click Establish a fact. The original fact is kept.',
  ],
  simp:[
    '选“目标”时，simp 化简当前要证的式子。选一条假设时，simp at 加上它的名字，只化简这一条，其他条件保持不变。',
    'Choose Goal for simp, or a named hypothesis for simp at that name. Only the selected expression changes.',
  ],
};
productLesson.priorTheorems.unshift(...[
  ['zero_iff_dvd','∀ j : Nat, j • ((0,2) : R) = (0,0) ↔ 6 ∣ j*2','第二项取模 6，回到零等价于 6 整除 2j。'],
  ['belowModulus','k*2 ≤ 6 → ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0)','只要 2k 不超过 6，较小的正步数 j 就满足 0 < 2j < 6，因而 2j 不是 6 的倍数。'],
  ['positive', '∀ {n : Nat}, 0 < n → n ≠ 0', '正整数不等于零。'],
].map(([name,type,description])=>({
  name, description, descriptionLang:'zh', signature:name+' : '+type, declaration:name+' : '+type,
})));

// Restore drafts that used a fixed period before the player could supply one.
const fixedChecks='apply And.intro\ndecide\napply And.intro\ndecide\ndecide';
const originalChecks='use 3\n'+periodChecks+'\n'+cases;
const oldBackward=backwardProof.replace(originalChecks,fixedChecks);
const previous=oldBackward.replace(firstPart,'apply And.intro\nintro n hn h')
  .replace('exact h (1,0)','exact h (1,0)\napply And.intro').split('\n');
const current=oldBackward.split('\n');
productLesson.draftUpdates=Object.fromEntries(previous.map((_,i)=>[
  previous.slice(0,i+1).join('\n'),
  current.slice(0,i===0 ? 0 : i<5 ? i+2 : i+1).join('\n').replace(fixedChecks,originalChecks),
]));
for(const valid of productLesson.fixtures.valid.slice(0,3)) {
  const old=valid.replace(originalChecks,fixedChecks).split('\n');
  for(let i=old.indexOf('apply And.intro')+5;i<=old.length;i++){
    const saved=old.slice(0,i).join('\n');
    productLesson.draftUpdates[saved]=saved.replace(fixedChecks,originalChecks);
  }
}

// Older stacks split all three conjuncts in one step. Preserve the student's
// chosen period, proof of positivity and subsequent work, including partial stacks.
productLesson.migrateDraft = source => source.replace(
  /^apply FirstReturn\.intro(?:\n(decide|simp|exact .+))?$/gmu,
  (_,positive) => positive ? 'apply And.intro\n'+positive+'\napply And.intro' : 'apply And.intro',
).replace(/^apply checkEarlier \[2,\s*4\]\ndecide\ndecide$/gmu,cases)
 .replace(/^apply excludeLast\ndecide\napply excludeLast\ndecide\nexact belowOne$/gmu,cases);
