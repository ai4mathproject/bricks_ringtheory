import {enableIntros} from '../../runtime/intros.js';
import {intervalCases} from '../../runtime/interval-cases.js';
import {practice} from './intro-practice.js';
import {tacticLabel} from '../../ui/tactic-labels.js';
import {buildWorld} from '../world.js';
import {useTactic} from '../../runtime/use.js';
import {worldGraph} from './graph.js';
import {induction} from './lesson.js';
import {withTacticBricks} from './tactics.js';
import {createWitnessEditor} from './witness-editor.js';
import {replaceExamples} from './walkthrough.js';
import {teach,explainSimp} from './intro-guide.js';

// A lesson may unlock one new tactic. Review levels keep the entire toolbox.
// None of the proof strings supply a value to a witness field.
const lessons=[
  {
    unlock:'rfl',title:['等号两边一样','Identical sides'],
    concept:['目标','⊢ 右边是要证明的命题。Nat 表示自然数，包含 0。','Goal','The statement after ⊢ is the goal. Nat includes zero.'],
    example:'例如 7 = 7，左右两边写的是同一个数。这叫等式的自反性。',
    task:['n 是任意自然数。证明 n + 1 等于它自己。','For any natural number n, show that n + 1 equals itself.'],
    vars:'(n : Nat)',goal:'n + 1 = n + 1',proof:'rfl',
  },{
    title:['算一算 2 + 2','Compute 2 + 2'],
    concept:['按定义计算','两个式子写法不同，算完也可能是同一个数。','Computation','Different expressions may compute to the same number.'],
    example:'例如 1 + 2 和 3 表示同一个自然数。',
    task:['证明 2 + 2 = 4。','Prove 2 + 2 = 4.'],goal:'2 + 2 = 4',proof:'rfl',
  },{
    unlock:'rw',title:['把相等的数换进去','Replace equals'],
    concept:['等式改写','h : a = b 表示有一条名叫 h 的等式。相等的数可以互相替换。','Rewriting','The name h refers to the equality a = b. Equal values can replace one another.'],
    example:'例如知道 x = 5，就能把 x + 2 中的 x 换成 5。',
    task:['已知 a = b。证明给两边各加 1，结果仍然相等。','Given a = b, prove that adding one preserves equality.'],
    vars:'(a b : Nat) (h : a = b)',goal:'a + 1 = b + 1',proof:'rw [h]',others:['rw [← h]'],
  },{
    title:['反过来用等式','Rewrite backwards'],
    concept:['方向','同一条等式可以从左往右用，也可以从右往左用。← 表示反向。','Direction','The arrow ← means using an equality from right to left.'],
    example:'若 c = b，把 b 换成 c 就是在反向使用这条等式。',
    task:['已知 a = b 和 c = b。试着从 a 走到 b，再从 b 走到 c，证明 a + 1 = c + 1。','Given a = b and c = b, prove a + 1 = c + 1 by going through b.'],
    vars:'(a b c : Nat) (h1 : a = b) (h2 : c = b)',goal:'a + 1 = c + 1',proof:'rw [h1]\nrw [← h2]',others:['rw [h2]\nrw [← h1]','rw [h1]\nrw [h2]'],
  },{
    unlock:'simp',title:['自动去掉多余的零','Simplify automatically'],
    concept:['自动化简','simp 是 Lean 中自动证明的基本工具。用 rw 时，你自己选等式和方向。用 simp 时，Lean 会在已注册的化简规则里自动寻找匹配项，从里向外反复改写。下面的箭头表示化简方向。','Automatic simplification','With rw you choose the equality and direction. With simp, Lean searches its registered simplification rules and repeatedly rewrites from the inside out.'],
    example:'把定理标上 @[simp] 就能将它注册为默认化简规则。能用 rw 的等式不一定已注册。化简后若还剩目标，就接着证明。',
    task:['证明 0 + (n + 0) = n。先找出括号里能化简的部分，再观察整个等式怎样变成真命题。','Prove 0 + (n + 0) = n. What changes inside the parentheses first? Observe how the equation becomes True.'],
    vars:'(n : Nat)',goal:'0 + (n + 0) = n',proof:'simp',
    others:['rw [Nat.add_zero]\nrw [Nat.zero_add]','rw [Nat.add_zero]\nsimp'],
  },{
    title:['先整理已知条件','Simplify a hypothesis'],
    concept:['作用位置','目标是要证明的结论，假设是已经知道的条件。两处都能化简。','Destination','A goal is what remains to prove. A hypothesis is a known fact. Either can be simplified.'],
    example:'已知 0 + x = 5，可以先把这条条件整理成 x = 5。',
    task:['已知 0 + n = m。证明 n + 1 = m + 1。','Given 0 + n = m, prove n + 1 = m + 1.'],
    vars:'(n m : Nat) (h : 0 + n = m)',goal:'n + 1 = m + 1',proof:'simp at h\nrw [h]',others:['simp at h\nrw [← h]','simp\nsimp at h\nrw [h]'],
  },{
    unlock:'intro',title:['加法左消去律','Cancel a common addend'],
    concept:['全称与蕴含','∀ b 表示「对任意自然数 b」。P → Q 表示「如果 P 成立，那么 Q 成立」。','For all and if','∀ b means “for every b”. P → Q means “if P then Q”.'],
    example:'例如 (5 + 3) − 5 = 3。一般地，先加 n 再减 n，结果还是原来的数。',
    task:['给定自然数 n 和 a。证明对任意自然数 b，如果 n + a = n + b，那么 a = b。看到 ∀ 时，任取一个数。看到 → 时，假设箭头左边的条件成立。这两步都用「'+tacticLabel('intro','zh')+'」。',
      'Given natural numbers n and a, prove that for every natural number b, if n + a = n + b then a = b. Introduce b and then the equality.'],
    vars:'(n a : Nat)',goal:'∀ b : Nat, n + a = n + b → a = b',
    proof:'intro b\nintro h\nrw [← undoAdd n a]\nrw [h]\nsimp',
    others:['intro x\nintro hx\nrw [← undoAdd n a]\nrw [hx]\nrw [undoAdd]'],
    // Keep the cancellation theorem being proved out of simp in this lesson.
    // The independent law for addition followed by subtraction remains available.
    prelude:'attribute [-simp] Nat.add_left_cancel_iff\ntheorem undoAdd (n x : Nat) : n + x - n = x := Nat.add_sub_cancel_left n x',
    rule:['undoAdd','∀ n x : Nat, n + x - n = x','先加再减','Undo addition'],
    rewrites:['[← undoAdd n a]','[undoAdd]'],
    takeaway:['两个和都至少是 n，所以两边都能减去 n。把这一步写成等式链，就得到 a = (n + a) − n = (n + b) − n = b。',
      'Both sums are at least n, so we can subtract n on each side. This gives a = (n + a) − n = (n + b) − n = b.'],
  },{
    unlock:'exact',logic:'cite',title:['找出目标的证明','Cite a proof'],
    concept:['命题与证明','P : Prop 表示 P 是一个命题。若有 h : P，冒号左边的 h 是证明的名字，右边的 P 是它证明的命题。',
      'Propositions and proofs','P : Prop declares a proposition. In h : P, the name h refers to a proof and P is the proposition it proves.'],
    example:'例如，设 P 表示“这张牌是红色的”，Q 表示“这张牌的点数是 7”。先看每条依据直接证明了哪句话。',
    task:['已知 h1 : Q 和 h2 : P。要证明 P，请用「'+tacticLabel('exact','zh')+'」积木选出与目标相符的假设。',
      'Given h1 : Q and h2 : P, prove P. Select the proof that matches the goal directly.'],
    vars:'(P Q : Prop) (h1 : Q) (h2 : P)',goal:'P',proof:'exact h2',
    takeaway:['h2 直接证明了 P。换成目标 P → P 时，恒等函数 id 就够了，它把输入的证明原样交还，无须事先知道 P 是否成立。',
      'Here h2 proves P directly. For the different goal P → P, the identity function id returns its input unchanged. It requires no prior proof of P.'],
  },{
    unlock:'assumption',logic:'weaken',title:['自动匹配已有条件','Match the right hypothesis'],
    concept:['连续的箭头','P → Q → P 读作 P → (Q → P)。先假设 P，再假设 Q，最后证明 P。',
      'Nested implications','P → Q → P means P → (Q → P). Assume P, then Q, and finally prove P.'],
    example:'增加一条已知条件不会让先前的结论失效。一份证明也不必用上所有条件。',
    task:['证明 P → Q → P。引入两个条件后，试用「'+tacticLabel('assumption','zh')+'」让 Lean 找出与目标一致的条件。',
      'Prove P → Q → P. Introduce both premises and let Lean match the goal to an existing proof.'],
    vars:'(P Q : Prop)',goal:'P → Q → P',proof:'intro hp\nintro hq\nassumption',
    others:['intro first\nintro second\nexact first'],
    takeaway:['exact 由你指出依据，assumption 自动找与目标匹配的条件。它不会把多条推理规则串起来。',
      'With exact you supply the proof. With assumption Lean finds a matching hypothesis, without chaining rules.'],
  },{
    unlock:'apply',logic:'backward',title:['从结论倒推','Work backwards'],
    concept:['命题与推理','当目标还没有现成的证明时，可以找一条能推出它的规则。如果要证 Q，手中有 P → Q，就只需证明 P。',
      'Propositions and implications','To prove Q using P → Q, it suffices to prove P.'],
    example:'例如，对同一个四边形，P 表示“它是正方形”，Q 表示“它是矩形”，R 表示“它的两条对角线等长”。',
    task:['设 P、Q、R 是三个命题。已知 P 成立，还有两条规则 P → Q 和 Q → R。证明 R。用「'+tacticLabel('apply','zh')+'」从目标倒推，直到能直接引用已有的证明。',
      'For a quadrilateral, P could mean it is a square, Q that it is a rectangle and R that its diagonals are equal in length. For any propositions P, Q and R, given P, P → Q and Q → R, prove R. Use “'+tacticLabel('apply','en')+'” to work backwards by matching a conclusion to the goal.'],
    vars:'(P Q R : Prop) (hp : P) (h1 : P → Q) (h2 : Q → R)',goal:'R',
    apply:['hp','h1','h2'],proof:'apply h2\napply h1\nexact hp',
    others:['apply h2\napply h1\nassumption','apply h1 at hp\napply h2\nexact hp','apply h1 at hp\napply h2 at hp\nassumption'],
    takeaway:['用 Q → R 把目标从 R 换成 Q，是因为证明 Q 就足够了。箭头的方向没有变。比如矩形的对角线等长，但对角线等长的四边形未必是矩形。',
      'P implies Q, which implies R. When working backwards, proving Q is sufficient for R. This does not mean that R implies Q.'],
  },{
    logic:'forward',title:['从条件往前推','Work forwards'],
    concept:['把规则用在条件上','有 hp : P 和 h1 : P → Q 时，把 h1 用在 hp 上，可以得到 hp : Q。条件更新了，目标保持不变。',
      'Applying a rule to a fact','Given hp : P and h1 : P → Q, applying h1 at hp replaces it with hp : Q. The goal stays unchanged.'],
    example:'沿用上一关的例子。知道一个四边形是正方形，可以先得到它是矩形，再得到它的两条对角线等长。',
    task:['已知 P → Q 和 Q → R，证明 P → R。先假设 P 成立，再把规则用在这条条件上，看看它怎样一步步变成 R 的证明。',
      'Given P → Q and Q → R, prove P → R. Assume P, then apply each rule to that fact until it proves R.'],
    vars:'(P Q R : Prop) (h1 : P → Q) (h2 : Q → R)',goal:'P → R',apply:['h1','h2'],
    proof:'intro hp\napply h1 at hp\napply h2 at hp\nassumption',
    others:['intro start\napply h1 at start\napply h2 at start\nexact start','intro givenP\napply h2\napply h1\nexact givenP'],
    takeaway:['向前推，改变的是手里的条件。倒着推，改变的是还需要证明的目标。两种方法都沿用 P → Q 和 Q → R。',
      'Forward reasoning changes a fact. Backward reasoning changes the goal. Both use the same implications.'],
  },{
    unlock:'use',title:['求方程的解','Solve an equation'],
    concept:['存在与见证','∃ n : Nat 表示“存在一个自然数 n”。使方程成立的解就是这个存在命题的见证。',
      'Existence and witnesses','A proof of ∃ n : Nat, … supplies a natural number and verifies the stated condition.'],
    example:'例如，求 2x = 10 的解，可以先给出 5，再验证 2 × 5 = 10。Lean 用 * 表示乘法。',
    task:['求方程 2n = 6 的一个自然数解。','Find a natural number n satisfying 2n = 6.'],
    goal:'∃ n : Nat, 2 * n = 6',proof:'use 3\nrfl',
  },{
    title:['解含参数的方程','Solve an equation with a parameter'],
    concept:['依赖输入的见证','∀ n, ∃ k 表示 n 可以任意给定，接着由你选择 k。不同的 n 可以对应不同的 k。',
      'A witness depending on the input','For each given n you can choose a different k.'],
    example:'这里 n 是给定的参数，k 是要求的未知数。可以用含 n 的式子表示 k。',
    task:['给定任意自然数 n，求方程 2k = 2n + 2 的一个自然数解 k。','For each natural number n, find a natural number k satisfying 2k = 2n + 2.'],
    goal:'∀ n : Nat, ∃ k : Nat, 2 * k = 2 * n + 2',proof:'intro n\nuse (n+1)\nrfl',others:['intro m\nuse (m+1)\nrfl'],
    takeaway:['一个固定的数不能适合所有 n。选 k = n + 1 后，Lean 按乘法的递推定义把 2 * (n + 1) 算成 2 * n + 2。',
      'The witness n + 1 depends on n. By the recursive definition of multiplication, 2 * (n + 1) reduces to 2 * n + 2.'],
  },{
    unlock:'obtain',title:['从条件里取出一个数','Unpack an existence claim'],
    concept:['存在性假设','若 h 说某个数存在，就能从 h 里取出这个数和它满足的条件。','Existence as a hypothesis','An existence proof supplies a number together with a fact about it.'],
    example:'知道 n 是某个数加 1 的结果，可以把那个数叫作 k，把等式 n = k + 1 叫作 hk。',
    task:['已知存在自然数 k 使 n = k + 1。证明 n ≠ 0。','Given that n = k + 1 for some natural number k, prove n ≠ 0.'],
    vars:'(n : Nat) (h : ∃ k : Nat, n = k + 1)',goal:'n ≠ 0',proof:'obtain ⟨k, hk⟩ := h\nrw [hk]\nsimp',obtain:[['h','k','hk']],
  },{
    title:['把两段加法接起来','Join two additions'],
    concept:['加法结合律','(x + a) + b = x + (a + b)。改变括号的位置，结果不变。','Associativity','(x + a) + b = x + (a + b).'],
    example:'从 x 加一个数到 y，再从 y 加另一个数到 z。想想从 x 一次走到 z 该加多少。',
    task:['已知存在 m 使 x + m = y，也存在 n 使 y + n = z。证明存在 t 使 x + t = z。','Given x + m = y and y + n = z for some m and n, find t with x + t = z.'],
    vars:'(x y z : Nat) (h1 : ∃ m, x + m = y) (h2 : ∃ n, y + n = z)',goal:'∃ t : Nat, x + t = z',
    proof:'obtain ⟨a, ha⟩ := h1\nobtain ⟨b, hb⟩ := h2\nuse (a+b)\nrw [← Nat.add_assoc]\nrw [ha]\nrw [hb]',
    obtain:[['h1','a','ha'],['h2','b','hb']],
    rule:['Nat.add_assoc','∀ x a b : Nat, x + a + b = x + (a + b)','加法结合律','Associativity'],
  },{
    unlock:'induction',title:['证明递推数列的通项公式','Prove a formula for a recursive sequence'],
    concept:['数学归纳法','先证明 n = 0 时的结论，再假设结论对 n = k 成立，证明它对 n = k + 1 也成立。这个临时假设叫作归纳假设，记为 ih。',
      'Mathematical induction','Prove the base case n = 0. Then assume the claim at k (the induction hypothesis ih) and prove it at k + 1.'],
    example:'数列的下标从 0 开始。Lean 把第 n 项 f(n) 写作 f n，把下一项 f(n + 1) 写作 f (n + 1)。',
    task:['数列 f 由初值 f(0) = 0 和递推式 f(k + 1) = f(k) + 1 定义。证明对任意 n ∈ ℕ，都有 f(n) = n。',
      'The sequence f is defined by f(0) = 0 and f(k + 1) = f(k) + 1. Prove f(n) = n for every natural number n. Lean writes f(n) as f n.'],
    vars:'(f : Nat → Nat) (base : f 0 = 0) (step : ∀ k, f (k + 1) = f k + 1) (n : Nat)',
    goal:'f n = n',proof:'induction n with k ih\nexact base\nrw [step]\nrw [ih]',
    others:['induction n with k ih\nrw [base]\nrw [step]\nrw [ih]'],
    takeaway:['初值给出 f(0) = 0。由递推式和归纳假设可得 f(k + 1) = f(k) + 1 = k + 1，因此通项公式 f(n) = n 成立。',
      'The initial value establishes the base case. The recurrence and the induction hypothesis give f(k + 1) = f(k) + 1 = k + 1.'],
  },{
    title:['证明两个数列逐项相等','Prove two sequences agree term by term'],
    concept:['归纳假设','要证明两个数列逐项相等，归纳假设 ih 就是它们的第 k 项相等，即 f(k) = g(k)。',
      'Induction hypothesis','To prove equality term by term, the induction hypothesis ih is f(k) = g(k).'],
    example:'下标从 0 开始。初值相等只要求 f(0) = g(0)，它们的共同初值可以是任意自然数。',
    task:['设数列 f 和 g 满足 f(0) = g(0)，且对任意 k ∈ ℕ，\nf(k + 1) = f(k) + 2，g(k + 1) = g(k) + 2。\n证明对任意 n ∈ ℕ，都有 f(n) = g(n)。',
      'Let f(0) = g(0). For every natural number k, let f(k + 1) = f(k) + 2 and g(k + 1) = g(k) + 2. Prove f(n) = g(n) for every natural number n.'],
    vars:'(f g : Nat → Nat) (base : f 0 = g 0) (left : ∀ k, f (k + 1) = f k + 2) (right : ∀ k, g (k + 1) = g k + 2) (n : Nat)',
    goal:'f n = g n',proof:'induction n with k ih\nexact base\nrw [left]\nrw [right]\nrw [ih]',
    others:['induction n with k ih\nassumption\nrw [right]\nrw [left]\nrw [← ih]'],
    takeaway:['由归纳假设 f(k) = g(k)，得到 f(k + 1) = f(k) + 2 = g(k) + 2 = g(k + 1)。因此两个数列逐项相等。',
      'By the induction hypothesis, f(k + 1) = f(k) + 2 = g(k) + 2 = g(k + 1). Thus the sequences agree term by term.'],
  },
  ...practice,
];

const samples={rfl:'rfl',rw:'rw [h]',simp:'simp',intro:'intro n',apply:'apply h',
  use:'use w',obtain:'obtain ⟨k, hk⟩ := h',induction:'induction n with k ih',
  exact:'exact h',assumption:'assumption',symm:'symm',intros:'intros',
  have:'have h1 := h x',constructor:'constructor',contradiction:'contradiction',
  decide:'decide',interval_cases:'interval_cases j',unfold:'unfold Even'};

function block(op,spec) {
  const b={id:'itp-'+op,code:op};
  if(op==='simp' && spec.expressions) b.simpExpressions=spec.expressions;
  if(['rfl','simp','assumption','symm','intros','constructor','contradiction','decide'].includes(op)) return b;
  if(op==='unfold') return {...b,code:'unfold Even'};
  b.code+=' {arg}';
  b.args=[];
  if(op==='intro') b.args=spec.logic?['hp','hq','h','h1','h2']:['n','h','h1','k','a','b'];
  if(op==='apply') b.args=spec.logic?spec.apply:[...(spec.apply??[]),'Eq.symm'];
  if(op==='use') b.witnessType='Nat';
  if(op==='rw' && spec.rule) b.args=spec.rewrites??['['+spec.rule[0]+']','[← '+spec.rule[0]+']'];
  if(op==='obtain') b.args=(spec.obtain ?? []).map(([h,k,hk])=>({
    value:'⟨'+k+', '+hk+'⟩ := '+h, label:h+' → '+k+', '+hk,
  }));
  if(op==='induction') {
    b.code='induction {arg} with k ih';
    b.args=[...(spec.vars||'').matchAll(/\(([a-z ]+) : Nat\)/gu)].flatMap(m=>m[1].split(' '));
    if(!b.args.length) b.args=['n','j','a','b'];
  }
  return b;
}

// Retain a visible (disabled) brick for an unlocked witness even when the
// current goal does not yet call for one.
function witnessEditor(doc,options) {
  const editor=createWitnessEditor(doc,options);
  const update=editor.update;
  editor.update=target=>{
    const ready=update(target);
    editor.node.hidden=!ready;
    return true;
  };
  return editor;
}

function buildIntro() {
  const unlocked=[];
  return lessons.map((spec,index)=>{
    if(spec.unlock) unlocked.push(spec.unlock);
    const number=index+1;
    const title=spec.title.map(text=>spec.unlock?spec.unlock+' · '+text:text);
    const [base]=buildWorld({
      id:'ring-0',title:['0 · ITP introduction','0 · ITP introduction'],
      description:['用自然数和命题逻辑小题，练习环论第一世界用到的所有积木。','Practise all World 1 tactics on short exercises in arithmetic and logic.'],
      lessons:[{number,title,intro:spec.task,hint:['',''],takeaway:spec.takeaway??[spec.concept[1],spec.concept[3]],
        binders:spec.vars||'',goal:spec.goal,steps:spec.proof.split('\n'),
        prelude:[unlocked.includes('use')?useTactic:'',unlocked.includes('induction')?induction:'',
          unlocked.includes('interval_cases')?intervalCases:'',
          unlocked.includes('unfold')?'def Even (n : Nat) : Prop := ∃ k : Nat, n = k + k':'',
          spec.prelude].filter(Boolean).join('\n\n')}],
    });
    base.blocks=unlocked.map(op=>block(op,spec));
    if(unlocked.includes('intros')) enableIntros(base);
    const level=withTacticBricks({...base,worldGraph,gameTitle:'Ring Theory',courseTitle:'Ring Theory',
      guidedPractice:true,teachTactics:true,simpleByDefault:true,createWitnessEditor:witnessEditor,
      brickBudget:25,initialGoals:[{target:spec.display??spec.goal,context:base.context}]});
    // Give a syntax example for the new tactic. In particular, introduce
    // plain simp before showing the version that acts on a hypothesis.
    level.tacticSamples={...samples,simp:spec.unlock==='simp'?'simp':'simp at h'};
    if(spec.unlock==='intro') {
      level.tacticSamples.intro='intro b';
      level.tacticSamples.simp='simp';
      level.tacticNotes.simp=[
        '在「作用于」中选择目标或假设。本关要证明加法左消去律，所以化简时不直接使用这条定理。先加再减的规则仍然可用。',
        'Choose a goal or hypothesis under At. Here simp can undo addition by subtraction, but the cancellation law you are proving is excluded from its rules.',
      ];
    }
    if(spec.unlock==='apply') {
      level.tacticSamples.apply='apply h2';
      level.tacticNotes.apply=[
        '若 h1 : P → Q，目标是 Q，应用 h1 后只需证明 P。若依据本身就是目标的证明，应用它就能完成目标。倒推时「作用于」选「目标」。',
        'Given h1 : P → Q and a goal Q, applying h1 leaves P to prove. Applying a proof of the goal itself finishes it. Set At to Goal to work backwards.',
      ];
    }
    if(spec.unlock==='have') level.tacticSamples.have='have h1 := h 5';
    if(spec.logic) {
      if(spec.logic!=='cite') Object.assign(level.tacticSamples,{intro:'intro hp',exact:'exact hp'});
      if(spec.logic==='forward') level.tacticSamples.apply='apply h1 at hp';
      if(spec.logic==='cite') {
        level.tacticNotes.exact=[
          '若目标是 A，已有 h : A，要找的证明恰好是 h。用 exact h 就能完成目标。先看冒号右边的命题，再选左边的名字。',
          'With h : A and goal A, write exact h. Match the proposition on the right of the colon and cite the name on the left.',
        ];
      }
    }
    if(unlocked.includes('unfold')) level.tacticNotes.unfold=[
      '把一个定义换成它的具体含义。展开 Even 后，能看见需要给出的自然数和要验证的等式。',
      'Replace a definition by its meaning. Unfolding Even reveals a number to supply and an equation to check.',
    ];
    level.fixtures.valid.push(...spec.others??[]);
    const rules=[];
    if(spec.rule) rules.push(spec.rule);
    if(unlocked.includes('apply') && !spec.logic) rules.push(['Eq.symm','∀ {x y : Nat}, x = y → y = x','等式的对称性','Symmetry of equality']);
    for(const language of ['zh','en']) {
      const page=level.courseText[language];
      const zh=language==='zh';
      page.priorTheorems=rules.map(([name,type,cn,en])=>{
        const signature=name+' : '+type;
        if(name==='undoAdd') return {
          name,signature,label:zh?cn:en,descriptionLang:language,
          declaration:'undoAdd (n x : Nat) : n + x - n = x',
          description:zh?'加上 n 再减去 n，得到原来的数。反向使用时，可以把 x 写成 (n + x) − n。':
            'Adding n and then subtracting n returns the original number. In reverse, write x as (n + x) − n.',
          given:'n, x ∈ ℕ',conclusion:'(n + x) − n = x',
        };
        const symmetry=name==='Eq.symm';
        return {name,label:zh?cn:en,signature,declaration:signature,descriptionLang:language,
          description:symmetry?(zh?'等式的左右两边可以交换。':'The sides of an equality can be exchanged.'):(zh?spec.example:spec.concept[3]),
          given:symmetry?'x = y':'x, a, b ∈ ℕ',
          conclusion:symmetry?'y = x':type.slice(type.indexOf(',')+1).trim()};
      });
      page.rewriteLabels=Object.fromEntries(page.priorTheorems.map(r=>[r.name,r.label]));
      page.ruleLabels=page.rewriteLabels;
    }
    if(spec.unlock==='simp') explainSimp(level);
    const {priorTheorems,ruleLabels,rewriteLabels}=level.courseText.zh;
    Object.assign(level,{priorTheorems,ruleLabels,rewriteLabels});
    teach(level,number,spec);
    for(const lang of ['zh','en']) {
      level.courseText[lang].hints[0].text=level.stepHelp(level.initialGoals[0],lang).reason;
    }
    replaceExamples(level);
    return level;
  });
}
export const intro=buildIntro();
