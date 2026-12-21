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

abbrev remainders (k : Nat) : List (Fin 6) :=
  (List.range (k-1)).map (fun j => (j+1) • (2 : Fin 6))

theorem checkEarlier {k : Nat} (rs : List (Fin 6))
    (correct : rs = remainders k) (nonzero : 0 ∉ rs) :
    ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0) := by
  intro j hj hjk h
  apply nonzero
  rw [correct]
  apply List.mem_map.mpr
  refine ⟨j-1, List.mem_range.mpr ?_, ?_⟩
  · exact Nat.sub_lt_sub_right hj hjk
  · rw [Nat.sub_add_cancel hj]
    exact congrArg Prod.snd h

theorem excludeLast {x : R} {m : Nat} (last : m • x ≠ (0,0))
    (earlier : ∀ j : Nat, 0 < j → j < m → j • x ≠ (0,0)) :
    ∀ j : Nat, 0 < j → j < m+1 → j • x ≠ (0,0) := by
  intro j hj hjm
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with lt|eq
  · exact earlier j hj lt
  · exact eq.symm ▸ last

theorem belowOne {x : R} :
    ∀ j : Nat, 0 < j → j < 1 → j • x ≠ (0,0) := by
  intro j hj hj1
  exact False.elim (Nat.not_le_of_gt hj1 hj)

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
  have eq := congrArg Prod.fst h
  change (↑n : Int) * 1 = 0 at eq
  rw [Int.mul_one] at eq
  exact Int.ofNat_inj.mp eq

theorem positive {n : Nat} (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h`;

const firstPart = `intro n
intro hn
intro h`;
const otherParts = `apply Exists.intro 3
apply And.intro
decide
apply And.intro
rw [zero_iff_dvd]
decide
apply checkEarlier [2,4]
decide
decide
apply Exists.intro (0,0)
apply Exists.intro (0,2)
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
  apply:['positive hn','excludeLast','belowOne','belowModulus'],
  exact:['positive hn','belowOne'], intro:['j','hj','hjk','hz'], rfl:[''], constructor:[''],
});

productLesson.theoremHeader += '\n  refine ⟨'+questions.map(([name])=>'?'+name).join(', ')+'⟩';
productLesson.simpleByDefault = true;
productLesson.ruleLabels = {
  'And.intro':'分别证明两项',
  excludeLast:'先排除最后一个步数',belowOne:'没有小于 1 的正整数',
  belowModulus:'用不等式排除提前返回',zero_iff_dvd:'回到零与整除等价',
};
productLesson.stepHelp = productHelp;
productLesson.definitionsEn=productDefinitionsEn;
// Keep the same general toolbox across all three parts. Only the input
// widgets for witnesses and finite lists depend on the current target.
// Answer-bearing proof lines are for verification only, never for a hint card.
for (const text of Object.values(productLesson.courseText)) {
  text.hints=text.hints.filter(h=>!/^apply (?:Exists\.intro|checkEarlier) /u.test(h.text));
}
productLesson.hints=productLesson.courseText.zh.hints;
productLesson.initialGoals = questions.map(([name,target])=>({id:name,name,target,context:[]}));
// Keep previously saved proofs playable without suggesting the old closing term.
const periodChecks='apply And.intro\ndecide\napply And.intro\nrw [zero_iff_dvd]\ndecide';
const listChecks='apply checkEarlier [2,4]\ndecide\ndecide';
productLesson.fixtures.valid.push(
  backwardProof, proof.replace('rw [h1] at hn\ncontradiction','exact positive hn h1'),
  proof.replace('rw [zero_iff_dvd]\n','').replace(listChecks,'apply belowModulus\ndecide'),
  proof.replace(periodChecks,'constructor\ndecide\nconstructor\nrfl')
    .replace(listChecks,'apply excludeLast\ndecide\napply excludeLast\ndecide\nexact belowOne'),
);
const block = op => productLesson.blocks.find(b=>b.code.split(' ')[0]===op);
// Witnesses belong to the student's proof. Neither the palette nor the
// application matcher may take them from the reference proof.
const apply = block('apply');
apply.args=apply.args.filter(term=>!/^(?:Exists\.intro |checkEarlier )/u.test(term));
productLesson.blocks.splice(productLesson.blocks.indexOf(apply)+1,0,{
  id:'ring-product-witness', code:'apply Exists.intro {arg}', argumentKind:'witness',
  label:'给出', labels:{zh:'给出',en:'Supply'}, args:[],
},{
  id:'ring-product-earlier', code:'apply checkEarlier {arg}', argumentKind:'witness',
  label:'列出', labels:{zh:'列出',en:'List'}, args:[],
});
Object.assign(block('decide'),{label:'核对计算',labels:{zh:'核对计算',en:'Check computation'}});
productLesson.tacticSamples = {apply:'apply And.intro',have:'have hx := h x',rw:'rw [e] at h',simp:'simp at h'};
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
  rw:[
    '先选等式和改写方向，再在“作用于”中选目标或假设名。例如选 h1 和 hn，就用 h1 把 hn 中的 n 换成 0。',
    'Choose an equation and direction, then select the goal or a hypothesis. Choosing h1 and hn replaces n with 0 in hn.',
  ],
  contradiction:[
    '已有的条件不可能成立时，用 contradiction 结束当前分支。例如 0 < 0 不成立。先将 n = 0 代入 0 < n，让矛盾直接显现。',
    'Use contradiction once an impossible hypothesis is explicit. Substitute n = 0 in 0 < n to get 0 < 0 first.',
  ],
  have:[
    '给新结论取名。可以直接拖入“依据”，也可以把“依据”和“值”接入“代入”。用 + 增加参数，用 − 移除参数。',
    'Name a new fact. Insert a Fact directly or plug a Fact and a Value into Apply. Use + and − to change the number of inputs.',
  ],
  simp:[
    '选“目标”时，simp 化简当前要证的式子。选一条假设时，simp at 加上它的名字，只化简这一条，其他条件保持不变。',
    'Choose Goal for simp, or a named hypothesis for simp at that name. Only the selected expression changes.',
  ],
};
productLesson.priorTheorems.unshift(...[
  ['zero_iff_dvd','∀ j : Nat, j • ((0,2) : R) = (0,0) ↔ 6 ∣ j*2','第二项取模 6，回到零等价于 6 整除 2j。'],
  ['belowModulus','k*2 ≤ 6 → ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0)','只要 2k 不超过 6，较小的正步数 j 就满足 0 < 2j < 6，因而 2j 不是 6 的倍数。'],
  ['excludeLast','m • x ≠ (0,0) → (∀ j : Nat, 0 < j → j < m → j • x ≠ (0,0)) → ∀ j : Nat, 0 < j → j < m+1 → j • x ≠ (0,0)','把小于 m+1 的正整数分成 m 和比 m 更小的正整数。'],
  ['belowOne','∀ j : Nat, 0 < j → j < 1 → j • x ≠ (0,0)','没有严格介于 0 和 1 之间的整数。'],
  ['checkEarlier', 'rs = remainders k → 0 ∉ rs → ∀ j : Nat, 0 < j → j < k → j • ((0,2) : R) ≠ (0,0)', 'remainders k 依次列出第 1 到第 k−1 步的第二项。若其中没有 0，这些步数就都可以排除。'],
  ['positive', '∀ {n : Nat}, 0 < n → n ≠ 0', '正整数不等于零。'],
].map(([name,type,description])=>({
  name, description, descriptionLang:'zh', signature:name+' : '+type, declaration:name+' : '+type,
})));

// Restore drafts that used a fixed period before the player could supply one.
const fixedChecks='apply And.intro\ndecide\napply And.intro\ndecide\ndecide';
const originalChecks='apply Exists.intro 3\n'+periodChecks+'\n'+listChecks;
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
);
