import assert from 'node:assert/strict';
import test from 'node:test';
import {productLesson as level} from '../course/ring/product.js';
import {createWitnessEditor,witnessKind,witnessStep} from '../course/ring/witness-editor.js';
import {applicationOperation} from '../ui/application-choices.js';
import {restoreDraft,serializeSteps} from '../ui/model.js';
import {levelReference} from '../ui/reference/index.js';

const pair=level.blocks.find(b=>b.id==='ring-product-witness');
const split=level.blocks.find(b=>b.argumentKind==='interval');
const [,period,third]=level.initialGoals;

test('period and element inputs do not expose sample answers or invoke application matching',()=>{
  assert.equal(witnessKind(null),null);
  assert.equal(witnessKind(period.target),'period');
  assert.equal(witnessKind(third.target),'x');
  assert.equal(witnessKind('∃ y, (7, 1) ≠ y ∧ 3 • (7, 1) = 3 • y'),'y');
  for(const block of [pair,split]){
    assert.deepEqual(block.args,[]);
    assert.equal(applicationOperation(block),null);
  }
  for(const lang of ['zh','en']){
    const examples=levelReference(level,[level],undefined,lang,{structure:{}}).tactics.map(t=>t.example);
    const hints=level.courseText[lang].hints.map(h=>h.text);
    const args=level.blocks.flatMap(b=>b.args ?? []);
    assert.doesNotMatch([...args,...examples,...hints].join('\n'),/Exists\.intro|use (?:\(|\d)|checkEarlier \[/);
  }
});

test('a second witness must be entered afresh and the two choices survive restoring a draft',()=>{
  const doc={createElement:()=>Object.assign(new EventTarget(),{value:'',children:[],append(...xs){this.children.push(...xs);},setAttribute(){}})};
  let current;
  const field=createWitnessEditor(doc,{block:pair,onPreview:s=>{current=s;}});
  const input=field.node.children[0].children[1];
  const type=value=>{input.value=value;input.dispatchEvent(new Event('input'));};
  assert.equal(field.update(null),false);
  assert.equal(field.update(third.target),true);
  assert.equal(input.value,'');
  assert.equal(current,null);
  type('（−8，1）');
  const x=current;
  assert.equal(x.text,'use (-8,1)');
  field.update('∃ y, (-8, 1) ≠ y ∧ 3 • (-8, 1) = 3 • y');
  assert.equal(input.value,'');
  assert.equal(current,null);
  type('-8,5');
  const steps=[x,current];
  assert.equal(current.text,'use (-8,5)');
  const source=serializeSteps(steps);
  for(const draft of [{source},{source,steps}]){
    const saved=restoreDraft(draft,level);
    assert.deepEqual(saved.steps,steps);
  }
  assert.equal(witnessStep(pair,'x','(1,)'),null);
});

test('feedback distinguishes missing the origin, missing minimality, and invalid counterexamples',()=>{
  const read=target=>level.guide.describe(target).text;
  const candidate=k=>period.target.replace('∃ k : Nat, ','').replaceAll('k',String(k));
  assert.match(read(candidate(2)),/没有回到零/);
  assert.match(read(candidate(6)),/此前也回到过零/);
  assert.match(read('(4, 1) ≠ (4, 1) ∧ 3 • (4, 1) = 3 • (4, 1)'),/两个元素相同/);
  assert.match(read('(4, 1) ≠ (4, 2) ∧ 3 • (4, 1) = 3 • (4, 2)'),/不相等/);
  assert.match(read('(4, 1) ≠ (4, 3) ∧ 3 • (4, 1) = 3 • (4, 3)'),/两个三倍都是/);
});

test('the period is stated in full, with interval and inequality proofs and definitions in both languages',()=>{
  assert.doesNotMatch(JSON.stringify(level),/FirstReturn|NoEarlierReturn|EarlierSeconds/);
  assert.match(period.target,/0 < k.*k •.*0 < j.*j < k.*j •/);
  assert.equal(level.showBlock,undefined);
  for(const locale of ['zh','en']){
    const page=levelReference(level,[level],null,locale,{structure:{}});
    const order=page.definitions.find(d=>d.id==='order');
    assert.match(order.signature,/k • x = \(0,0\)/);
    assert.match(order.description,/0 < j < k.*j • x ≠ \(0,0\)/);
    assert.ok(page.tactics.some(t=>t.name==='interval_cases' && t.example==='interval_cases j'));
  }
  assert.doesNotMatch(JSON.stringify(level),/excludeLast|belowOne|checkEarlier|remainders/);
  assert.ok(level.fixtures.valid.every(body=>body.split('\n').length<=level.brickBudget));
  for(const rule of ['belowModulus','zero_iff_dvd']){
    assert.ok(level.fixtures.valid.some(body=>body.includes(rule)),rule);
    assert.ok(level.priorTheorems.some(t=>t.name===rule),rule);
  }
  const target='∀ (j : Nat), 0 < j → j < 3 → j • (0, 2) ≠ (0, 0)';
  assert.equal(witnessKind(target),null);
  assert.match(level.guide.describe(target).text,/0 < j < 3/);
  assert.doesNotMatch(level.guide.describe(target).text,/列出/);
});

test('Gaussian coordinates have no preset answers and both subring proofs accept student input',async()=>{
  const {rings}=await import('../course/ring/rings.js');
  const l=rings.find(item=>item.id==='ring-1-2');
  const field=l.blocks.find(b=>b.coordinate);
  assert.ok(l.prelude.includes('def subring'));
  assert.deepEqual(field.args,[]);
  assert.ok(l.blocks.every(b=>typeof b.label==='string'));
  assert.ok(!l.blocks.flatMap(b=>b.args||[]).some(s=>s.startsWith('Exists.intro ')));
  assert.equal(witnessKind('∃ r s, (a + b ⅈ) * (c + d ⅈ) = r + s ⅈ',field),'real');
  assert.equal(witnessKind('∃ r s, 0 = r + s ⅈ',field),'real');
  assert.equal(witnessKind('∃ s, 1 = 1 + s ⅈ',field),'imag');
  assert.equal(witnessStep(field,'real','1，0').text,'use 1, 0');
  assert.equal(witnessStep(field,'real','（1,0）').text,'use 1, 0');
  assert.equal(witnessStep(field,'real','ac−bd, ad+bc').text,'use (a*c-b*d), (a*d+b*c)');
  for(const bad of ['1,','1,0,2',',1','_']) assert.equal(witnessStep(field,'real',bad),null);
  assert.equal(witnessStep(field,'imag','0,0'),null);
  assert.doesNotMatch(l.theoremHeader,/coordZero|coordOne/u);
  assert.match(l.guide.describe('1 ∈ ℤ[ⅈ]').text,/复数环的乘法单位元 1/u);
  assert.equal(l.stepHelp({target:'(1, 0) = (1, 0)',context:[]},'zh').example,'decide');
  assert.equal(witnessStep(field,'real','ac−bd').text,'use (a*c-b*d)');
  assert.equal(witnessStep(field,'imag','a·d + b·c').text,'use (a*d + b*c)');
});

test('interval goals, hints and saved progress track the variable while keeping cases distinct',()=>{
  const context=['步数 : Nat','pos : 0 < 步数','bound : 步数 < 3'];
  const target='步数 • (0, 2) ≠ (0, 0)';
  assert.equal(level.stepHelp({target,context},'zh').example,'interval_cases 步数');
  assert.match(level.guide.explainBinding(context[1]),/正整数/);
  assert.match(level.guide.explainBinding(context[2]),/小于 3/);
  const states=[1,2].map(n=>level.guide.describe(target.replace('步数',String(n))));
  assert.notEqual(states[0].label,states[1].label);
  for(const state of states) assert.doesNotMatch(state.text,/decide|interval_cases|余数/);
  const first=level.fixtures.valid[0];
  for (const old of ['apply checkEarlier [2,4]\ndecide\ndecide',
    'apply excludeLast\ndecide\napply excludeLast\ndecide\nexact belowOne']) {
    const source=first.replace('intro j\nintro hj\nintro hjk\ninterval_cases j\ndecide\ndecide',old);
    assert.equal(restoreDraft({source},level).source,first);
  }
});

test('successive abstract witnesses accept expressions and start blank for each binder',async()=>{
  const {rings}=await import('../course/ring/rings.js');
  const level=rings.find(l=>l.id==='ring-1-4');
  const block=level.blocks.find(b=>b.argumentKind==='witness');
  const doc={createElement:()=>Object.assign(new EventTarget(),{value:'',children:[],append(...xs){this.children.push(...xs);},setAttribute(){}})};
  let step;
  const field=createWitnessEditor(doc,{block,onPreview:s=>{step=s;}});
  const [caption,input]=field.node.children[0].children;
  assert.equal(field.update('∃ x y, P x y'),true);
  assert.equal(caption.textContent,'元素 x');
  assert.equal(input.value,'');
  input.value='D a 0';
  input.dispatchEvent(new Event('input'));
  assert.equal(step.text,'use (D a 0)');
  field.update('∃ y, P (D a 0) y');
  assert.equal(caption.textContent,'元素 y');
  assert.equal(input.value,'');
  assert.equal(step,null);
  assert.equal(field.update('P (D a 0) (D b 0)'),false);
});

test('the product walkthrough teaches intro and follows student-selected names without supplying an answer',()=>{
  const help=(target,context=[])=>level.stepHelp({target,context},'zh');
  const first=help(level.initialGoals[0].target);
  assert.doesNotMatch(first.reason,/引入|intro|积木|点击/u);
  assert.match(first.operation.steps.join(' '),/策略.*下拉框.*选 n.*点一下.*引入.*工作区.*证明状态.*n : Nat.*自然数.*全部引入/);
  const context=['m : Nat','pos : 0 < m','all : ∀ (x : R), m • x = (0,0)'];
  const premise=help('0 < m → (∀ x : R, m • x = (0,0)) → False',context.slice(0,1));
  assert.match(premise.operation.steps.join(' '),/策略.*选 hn.*引入.*0 < m.*箭头.*假设/);
  const useFact=help('False',context);
  assert.match(useFact.operation.steps.join(' '),/取名.*h1.*依据.*all.*代入/);
  for (const occupied of [1,2,9]) {
    const rows=Array.from({length:occupied},(_,i)=>'h'+(i+1)+' : True');
    const name=help('False',[...context,...rows]).operation.steps[0];
    assert.ok(name.includes('例如 h'+(occupied+1)+'。'),name);
  }
  assert.doesNotMatch(JSON.stringify(useFact.operation),/\(1,0\)/);
  const simplified=help('False',[...context,'结果 : m • (2,3) = (0,0)']);
  assert.equal(simplified.operation.command,'simp at 结果');
  const rewrite=help('False',[...context,'结果 : m = 0']);
  assert.equal(rewrite.operation.command,'rw [结果] at pos');
  assert.match(rewrite.operation.steps.join(' '),/结果 : m → 0.*作用于.*pos/);
  for(const {target} of level.initialGoals.slice(1)) {
    const {operation}=help(target);
    assert.equal(operation.op,'use');
    assert.doesNotMatch(JSON.stringify(operation),/\(0,2\)|\(0,0\)|use 3|周期是 3/);
  }
});
