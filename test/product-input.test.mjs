import assert from 'node:assert/strict';
import test from 'node:test';
import {productLesson as level} from '../course/ring/product.js';
import {createWitnessEditor,witnessKind,witnessStep} from '../ui/witness-editor.js';
import {applicationOperation} from '../ui/application-choices.js';
import {restoreDraft,serializeSteps} from '../ui/model.js';
import {levelReference} from '../ui/reference/index.js';

const pair=level.blocks.find(b=>b.id==='ring-product-witness');
const list=level.blocks.find(b=>b.id==='ring-product-earlier');
const [,period,third]=level.initialGoals;

test('period and element inputs do not expose sample answers or invoke application matching',()=>{
  assert.equal(witnessKind(null),null);
  assert.equal(witnessKind(period.target),'period');
  assert.equal(witnessKind(third.target),'x');
  assert.equal(witnessKind('∃ y, (7, 1) ≠ y ∧ 3 • (7, 1) = 3 • y'),'y');
  for(const block of [pair,list]){
    assert.deepEqual(block.args,[]);
    assert.equal(applicationOperation(block),null);
  }
  for(const lang of ['zh','en']){
    const examples=levelReference(level,[level],undefined,lang,{structure:{}}).tactics.map(t=>t.example);
    const hints=level.courseText[lang].hints.map(h=>h.text);
    const args=level.blocks.flatMap(b=>b.args ?? []);
    assert.doesNotMatch([...args,...examples,...hints].join('\n'),/Exists\.intro (?:\(|\d)|checkEarlier \[/);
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
  assert.equal(x.text,'apply Exists.intro (-8,1)');
  field.update('∃ y, (-8, 1) ≠ y ∧ 3 • (-8, 1) = 3 • y');
  assert.equal(input.value,'');
  assert.equal(current,null);
  type('-8,5');
  const steps=[x,current];
  assert.equal(current.text,'apply Exists.intro (-8,5)');
  const source=serializeSteps(steps);
  for(const draft of [{source},{source,steps}]){
    const saved=restoreDraft(draft,level);
    assert.deepEqual(saved.steps,steps);
  }
  assert.equal(witnessStep(pair,'x','(1,)'),null);
  assert.equal(witnessStep(list,'earlier','4，2').text,'apply checkEarlier [4,2]');
  assert.equal(witnessStep(list,'earlier','8,2'),null);
});

test('feedback distinguishes missing the origin, missing minimality, and invalid counterexamples',()=>{
  const read=target=>level.guide.describe(target).text;
  const candidate=k=>period.target.replace('∃ k : Nat, ','').replaceAll('k',String(k));
  assert.match(read(candidate(2)),/没有回到零/);
  assert.match(read(candidate(6)),/此前也回到过零/);
  assert.match(read('[4, 2] = remainders 3'),/第 1 步/);
  assert.match(read('[2] = remainders 3'),/不包含起点/);
  assert.match(read('(4, 1) ≠ (4, 1) ∧ 3 • (4, 1) = 3 • (4, 1)'),/两个元素相同/);
  assert.match(read('(4, 1) ≠ (4, 2) ∧ 3 • (4, 1) = 3 • (4, 2)'),/不相等/);
  assert.match(read('(4, 1) ≠ (4, 3) ∧ 3 • (4, 1) = 3 • (4, 3)'),/两个三倍都是/);
});

test('the period is stated in full, with three open proof routes and definitions in both languages',()=>{
  assert.doesNotMatch(JSON.stringify(level),/FirstReturn|NoEarlierReturn|EarlierSeconds/);
  assert.match(period.target,/0 < k.*k •.*0 < j.*j < k.*j •/);
  assert.equal(level.showBlock,undefined);
  for(const locale of ['zh','en']){
    const page=levelReference(level,[level],null,locale,{structure:{}});
    const order=page.definitions.find(d=>d.id==='order');
    assert.match(order.signature,/k • x = \(0,0\)/);
    assert.match(order.description,/0 < j < k.*j • x ≠ \(0,0\)/);
    assert.ok(!page.definitions.find(d=>d.id==='remainders' && !d.referenceOnly));
  }
  for(const name of ['excludeLast','belowOne','belowModulus','checkEarlier'])
    assert.match(level.priorTheorems.find(t=>t.name===name).signature,/∀ j : Nat, 0 < j → j < .* → j • .* ≠ \(0,0\)/);
  for(const rule of ['checkEarlier','excludeLast','belowOne','belowModulus','zero_iff_dvd']){
    assert.ok(level.fixtures.valid.some(body=>body.includes(rule)),rule);
    assert.ok(level.priorTheorems.some(t=>t.name===rule),rule);
  }
  const target='∀ (j : Nat), 0 < j → j < 3 → j • (0, 2) ≠ (0, 0)';
  assert.equal(witnessKind(target),'earlier');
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
  assert.equal(witnessKind('∃ a_1 b_1, g a b * g c d = g a_1 b_1'),'real');
  assert.equal(witnessKind('(fun x => ∃ a b, x = g a b) 0'),'real');
  assert.equal(witnessKind('∃ b, 1 = g 1 b'),'imag');
  assert.equal(witnessStep(field,'real','ac−bd').text,'apply Exists.intro (a*c-b*d)');
  assert.equal(witnessStep(field,'imag','a·d + b·c').text,'apply Exists.intro (a*d + b*c)');
});
