import {enableIntros} from '../../runtime/intros.js';
import {intervalCases} from '../../runtime/interval-cases.js';
import {practice} from './intro-practice.js';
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
    unlock:'rfl',title:['等式的自反性','Reflexivity of equality'],
    concept:['目标','⊢ 右边是要证明的命题。Nat 表示自然数集 ℕ，包含 0。','Goal','The statement after ⊢ is the goal. Nat includes zero.'],
    example:'等式的自反性是指对任意 x，都有 x = x。',
    task:['设 n ∈ ℕ。证明 n + 1 = n + 1。','Let n ∈ ℕ. Prove n + 1 = n + 1.'],
    vars:'(n : Nat)',goal:'n + 1 = n + 1',proof:'rfl',
  },{
    title:['自然数加法的计算','Computing a sum'],
    concept:['按定义计算','等式两边的表达式按定义化为同一个数时，等式成立。','Computation','Two expressions are equal if they reduce to the same value by definition.'],
    example:'自然数加法满足 x + 0 = x 和 x + (y + 1) = (x + y) + 1。',
    task:['证明 2 + 2 = 4。','Prove 2 + 2 = 4.'],goal:'2 + 2 = 4',proof:'rfl',
  },{
    unlock:'rw',title:['等量代换','Substitution'],
    concept:['等式改写','h : a = b 表示 h 是等式 a = b 的证明。','Rewriting','The name h refers to the equality a = b. Equal values can replace one another.'],
    example:'若 x = y，则表达式中出现的 x 可以用 y 代替。',
    task:['设 a, b ∈ ℕ。已知 a = b，证明 a + 1 = b + 1。','Let a, b ∈ ℕ with a = b. Prove a + 1 = b + 1.'],
    vars:'(a b : Nat) (h : a = b)',goal:'a + 1 = b + 1',proof:'rw [h]',others:['rw [← h]'],
  },{
    title:['等式的反向改写','Rewriting in reverse'],
    concept:['改写方向','若 h : x = y，正向改写将 x 替换为 y，反向改写将 y 替换为 x。','Rewrite direction','Given h : x = y, a forward rewrite replaces x with y. A reverse rewrite replaces y with x.'],
    example:'记号 ← h 表示反向使用等式 h。',
    task:['设 a, b, c ∈ ℕ。已知 a = b 且 c = b，证明 a + 1 = c + 1。','Let a, b, c ∈ ℕ. Given a = b and c = b, prove a + 1 = c + 1.'],
    vars:'(a b c : Nat) (h1 : a = b) (h2 : c = b)',goal:'a + 1 = c + 1',proof:'rw [h1]\nrw [← h2]',others:['rw [h2]\nrw [← h1]','rw [h1]\nrw [h2]'],
  },{
    unlock:'simp',title:['加法中的零元','Zero as an additive identity'],
    concept:['自动化简','simp 是 Lean 中自动证明的基本工具。用 rw 时，你自己选等式和方向。用 simp 时，Lean 会在已注册的化简规则里自动寻找匹配项，从里向外反复改写。下面的箭头表示化简方向。','Automatic simplification','With rw you choose the equality and direction. With simp, Lean searches its registered simplification rules and repeatedly rewrites from the inside out.'],
    example:'把定理标上 @[simp] 就能将它注册为默认化简规则。能用 rw 的等式不一定已注册。化简后若还剩目标，就接着证明。',
    task:['设 n ∈ ℕ。证明 0 + (n + 0) = n。','Let n ∈ ℕ. Prove 0 + (n + 0) = n.'],
    vars:'(n : Nat)',goal:'0 + (n + 0) = n',proof:'simp',
    others:['rw [Nat.add_zero]\nrw [Nat.zero_add]','rw [Nat.add_zero]\nsimp'],
  },{
    title:['化简假设中的等式','Simplifying an equality in a hypothesis'],
    concept:['作用位置','目标是要证明的结论，假设是已经知道的条件。两处都能化简。','Destination','A goal is what remains to prove. A hypothesis is a known fact. Either can be simplified.'],
    example:'对任意 x ∈ ℕ，都有 0 + x = x。',
    task:['设 n, m ∈ ℕ。已知 0 + n = m，证明 n + 1 = m + 1。','Let n, m ∈ ℕ. Given 0 + n = m, prove n + 1 = m + 1.'],
    vars:'(n m : Nat) (h : 0 + n = m)',goal:'n + 1 = m + 1',proof:'simp at h\nrw [h]',others:['simp at h\nrw [← h]','simp\nsimp at h\nrw [h]'],
  },{
    unlock:'intro',title:['加法左消去律','Cancel a common addend'],
    concept:['全称量词与蕴含','∀ b : Nat 表示“对任意自然数 b”。P → Q 表示“若 P 成立，则 Q 成立”。','Universal quantification and implication','∀ b : Nat means “for every natural number b”. P → Q means “if P, then Q”.'],
    example:'全称命题中的变量可以任取。证明蕴含命题时，可以暂时假设其前提成立。',
    task:['设 n, a ∈ ℕ。证明对任意 b ∈ ℕ，若 n + a = n + b，则 a = b。','Let n, a ∈ ℕ. Prove that for every b ∈ ℕ, if n + a = n + b then a = b.'],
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
    unlock:'exact',logic:'cite',title:['引用已知命题的证明','Citing a proof'],
    concept:['命题与证明','P : Prop 声明 P 是一个命题。声明一个命题并不能证明它。',
      'Propositions and proofs','P : Prop declares a proposition. In h : P, the name h refers to a proof and P is the proposition it proves.'],
    example:'在 h : P 中，冒号左边是证明的名字，右边是它证明的命题。',
    task:['设 P、Q 为命题。已知 h1 : Q 和 h2 : P，证明 P。','Let P and Q be propositions. Given h1 : Q and h2 : P, prove P.'],
    vars:'(P Q : Prop) (h1 : Q) (h2 : P)',goal:'P',proof:'exact h2',
    takeaway:['h2 直接证明了 P。换成目标 P → P 时，恒等函数 id 就够了，它把输入的证明原样交还，无须事先知道 P 是否成立。',
      'Here h2 proves P directly. For the different goal P → P, the identity function id returns its input unchanged. It requires no prior proof of P.'],
  },{
    unlock:'assumption',logic:'weaken',title:['含多个前提的蕴含命题','Nested implications'],
    concept:['连续的蕴含','P → Q → P 表示 P → (Q → P)，其中两个前提依次是 P 和 Q。','Nested implications','P → Q → P means P → (Q → P). Its successive premises are P and Q.'],
    example:'命题成立时，增加一个假设不影响原结论。',
    task:['设 P、Q 为命题。证明 P → Q → P。','Let P and Q be propositions. Prove P → Q → P.'],
    vars:'(P Q : Prop)',goal:'P → Q → P',proof:'intro hp\nintro hq\nassumption',
    others:['intro first\nintro second\nexact first'],
    takeaway:['exact 由你指出依据，assumption 自动找与目标匹配的条件。它只能直接匹配假设。',
      'With exact you supply the proof. With assumption Lean finds a matching hypothesis, without chaining rules.'],
  },{
    unlock:'apply',logic:'backward',title:['从结论倒推','Working backwards'],
    concept:['充分条件','P → Q 表示 P 是 Q 的充分条件。已知 P → Q 时，证明 P 即可得到 Q。','Sufficient conditions','If P → Q holds, then P is sufficient for Q. To prove Q it suffices to prove P.'],
    example:'由 P → Q 一般不能推出逆命题 Q → P。',
    task:['设 P、Q、R 为命题。已知 P、P → Q 和 Q → R，证明 R。','Let P, Q and R be propositions. Given P, P → Q and Q → R, prove R.'],
    vars:'(P Q R : Prop) (hp : P) (h1 : P → Q) (h2 : Q → R)',goal:'R',
    apply:['hp','h1','h2'],proof:'apply h2\napply h1\nexact hp',
    others:['apply h2\napply h1\nassumption','apply h1 at hp\napply h2\nexact hp','apply h1 at hp\napply h2 at hp\nassumption'],
    takeaway:['由 P 和 P → Q 得到 Q，再由 Q 和 Q → R 得到 R。倒推时，待证目标依次是 R、Q、P。','From P and P → Q we obtain Q. From Q and Q → R we obtain R. The goals in a backward proof are R, Q and P, in that order.'],
  },{
    logic:'forward',title:['蕴含的传递性','Transitivity of implication'],
    concept:['正向推理','由 P 和 P → Q 可以推出 Q。','Modus ponens','From P and P → Q one can infer Q. This rule is called modus ponens.'],
    example:'要证明 P → R，可以先在假设 P 成立的条件下证明 R。',
    task:['设 P、Q、R 为命题。已知 P → Q 和 Q → R，证明 P → R。','Let P, Q and R be propositions. Given P → Q and Q → R, prove P → R.'],
    vars:'(P Q R : Prop) (h1 : P → Q) (h2 : Q → R)',goal:'P → R',apply:['h1','h2'],
    proof:'intro hp\napply h1 at hp\napply h2 at hp\nassumption',
    others:['intro start\napply h1 at start\napply h2 at start\nexact start','intro givenP\napply h2\napply h1\nexact givenP'],
    takeaway:['假设 P 成立。由 P → Q 得 Q，再由 Q → R 得 R。因此 P → R 成立。','Assume P. The first implication yields Q and the second yields R. Hence P → R.'],
  },{
    unlock:'use',title:['求方程的解','Solve an equation'],
    concept:['存在与见证','∃ n : Nat 表示“存在一个自然数 n”。使方程成立的解就是这个存在命题的见证。',
      'Existence and witnesses','A proof of ∃ n : Nat, … supplies a natural number and verifies the stated condition.'],
    example:'Lean 用 * 表示乘法，2 * n 即 2n。',
    task:['求方程 2n = 6 的一个自然数解。','Find a natural number n satisfying 2n = 6.'],
    goal:'∃ n : Nat, 2 * n = 6',proof:'use 3\nrfl',
  },{
    title:['解含参数的方程','Solve an equation with a parameter'],
    concept:['依赖输入的见证','∀ n, ∃ k 表示 n 可以任意给定，接着由你选择 k。不同的 n 可以对应不同的 k。',
      'A witness depending on the input','For each given n you can choose a different k.'],
    example:'n 是给定的参数，k 是未知数。',
    task:['对任意 n ∈ ℕ，求方程 2k = 2n + 2 的一个自然数解 k。','For each natural number n, find a natural number k satisfying 2k = 2n + 2.'],
    goal:'∀ n : Nat, ∃ k : Nat, 2 * k = 2 * n + 2',proof:'intro n\nuse (n+1)\nrfl',others:['intro m\nuse (m+1)\nrfl'],
    takeaway:['取 k = n + 1。Lean 按乘法的递推定义把 2 * (n + 1) 算成 2 * n + 2。',
      'The witness n + 1 depends on n. By the recursive definition of multiplication, 2 * (n + 1) reduces to 2 * n + 2.'],
  },{
    unlock:'obtain',title:['有前驱的自然数非零','A successor is nonzero'],
    concept:['存在性假设','若已知 ∃ k, A(k)，可以取一个满足 A(k) 的 k。','Existential hypothesis','The hypothesis ∃ k : ℕ, n = k + 1 asserts that n is a successor.'],
    example:'若 n = k + 1，则称 k 为 n 的前驱。',
    task:['设 n ∈ ℕ。已知存在 k ∈ ℕ 使 n = k + 1，证明 n ≠ 0。','Let n ∈ ℕ. If there exists k ∈ ℕ such that n = k + 1, prove n ≠ 0.'],
    vars:'(n : Nat) (h : ∃ k : Nat, n = k + 1)',goal:'n ≠ 0',proof:'obtain ⟨k, hk⟩ := h\nrw [hk]\nsimp',obtain:[['h','k','hk']],
  },{
    title:['自然数序关系的传递性','Transitivity of ≤ on ℕ'],
    concept:['自然数的大小关系','对 x, y ∈ ℕ，x ≤ y 当且仅当存在 m ∈ ℕ 使 x + m = y。','Order on ℕ','For x, y ∈ ℕ, x ≤ y if and only if x + m = y for some m ∈ ℕ.'],
    example:'加法结合律给出 (x + a) + b = x + (a + b)。',
    task:['设 x, y, z ∈ ℕ。已知存在 m, n ∈ ℕ，使 x + m = y 且 y + n = z。证明存在 t ∈ ℕ，使 x + t = z。','Let x, y, z ∈ ℕ. Suppose x + m = y for some m ∈ ℕ and y + n = z for some n ∈ ℕ. Prove that x + t = z for some t ∈ ℕ.'],
    vars:'(x y z : Nat) (h1 : ∃ m, x + m = y) (h2 : ∃ n, y + n = z)',goal:'∃ t : Nat, x + t = z',
    proof:'obtain ⟨a, ha⟩ := h1\nobtain ⟨b, hb⟩ := h2\nuse (a+b)\nrw [← Nat.add_assoc]\nrw [ha]\nrw [hb]',
    obtain:[['h1','a','ha'],['h2','b','hb']],
    rule:['Nat.add_assoc','∀ x a b : Nat, x + a + b = x + (a + b)','加法结合律','Associativity'],
  },{
    unlock:'induction',title:['证明递推数列的通项公式','Prove a formula for a recursive sequence'],
    concept:['数学归纳法','先证明 n = 0 时的结论，再假设结论对 n = k 成立，证明它对 n = k + 1 也成立。这个临时假设叫作归纳假设，记为 ih。',
      'Mathematical induction','Prove the base case n = 0. Then assume the claim at k (the induction hypothesis ih) and prove it at k + 1.'],
    example:'数列的下标从 0 开始。Lean 把第 n 项 f(n) 写作 f n，把下一项 f(n + 1) 写作 f (n + 1)。',
    task:['数列 f 由初值 f(0) = 0 和递推式 f(k + 1) = f(k) + 1 定义。证明对任意 n ∈ ℕ，都有 f(n) = n。','The sequence f is defined by f(0) = 0 and f(k + 1) = f(k) + 1. Prove f(n) = n for all n ∈ ℕ.'],
    vars:'(f : Nat → Nat) (base : f 0 = 0) (step : ∀ k, f (k + 1) = f k + 1) (n : Nat)',
    goal:'f n = n',proof:'induction n with k ih\nexact base\nrw [step]\nrw [ih]',
    others:['induction n with k ih\nrw [base]\nrw [step]\nrw [ih]'],
    takeaway:['初值给出 f(0) = 0。由递推式和归纳假设可得 f(k + 1) = f(k) + 1 = k + 1，因此通项公式 f(n) = n 成立。',
      'The initial value establishes the base case. The recurrence and the induction hypothesis give f(k + 1) = f(k) + 1 = k + 1.'],
  },{
    title:['证明两个数列逐项相等','Prove two sequences agree term by term'],
    concept:['归纳假设','要证明两个数列逐项相等，归纳假设 ih 就是它们的第 k 项相等，即 f(k) = g(k)。',
      'Induction hypothesis','To prove equality term by term, the induction hypothesis ih is f(k) = g(k).'],
    example:'两个数列的下标都从 0 开始，共同初值可以是任意自然数。',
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
          name,signature,label:zh?cn:en,descriptionLang:language,group:zh?'自然数运算':'Natural number arithmetic',
          declaration:'undoAdd (n x : Nat) : n + x - n = x',
          description:zh?'加上 n 再减去 n，得到原来的数。反向使用时，可以把 x 写成 (n + x) − n。':
            'Adding n and then subtracting n returns the original number. In reverse, write x as (n + x) − n.',
          given:'n, x ∈ ℕ',conclusion:'(n + x) − n = x',
        };
        const symmetry=name==='Eq.symm';
        return {name,label:zh?cn:en,signature,declaration:signature,descriptionLang:language,
          group:symmetry?(zh?'等式':'Equality'):(zh?'自然数运算':'Natural number arithmetic'),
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
