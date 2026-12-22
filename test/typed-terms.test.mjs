import {addMemFixture} from './add-mem-fixture.mjs';
import assert from 'node:assert/strict';
import test from 'node:test';
import {application,ref,value,termText} from '../ui/term-bricks.js';
import {slotParams,parameterTypes,inspectable,submittedTerm} from '../ui/term-types.js';
import {composeStep} from '../ui/composed-step.js';
import {blocksFromSource} from '../ui/model.js';
import {allRingLevels as ringLevels} from '../course/ring/index.js';

const lesson=id=>id==='fixture'?addMemFixture:ringLevels.find(l=>l.id==='ring-'+id);
const block=(id,code)=>lesson(id).blocks.find(b=>b.code===code);
test('explicit parameters skip implicit and instance arguments, with dependent substitution',()=>{
  assert.equal(slotParams('h','∀ (x : R), n • x = (0, 0)').length,1);
  assert.equal(slotParams('hx','n = 0').length,0);
  assert.equal(slotParams('a','∀ {a b : R}, I a → I b → I (a + b)').length,2);
  assert.equal(slotParams('f','∀ {α : Type} [s : Add α] (x y : α), x = y').length,2);
  assert.equal(slotParams('g','∀ a b, N (a*b) = N a * N b').length,2);
  const iso=lesson('2-3').context.find(row=>row.startsWith('iso : '));
  assert.equal(slotParams('iso',iso.slice(6)).length,6);
  const f=slotParams('f','(n : Nat) → Fin n → Nat');
  assert.equal(parameterTypes(f,[value('7')])[1].type,'Fin 7');
  assert.equal(parameterTypes(f,[value('k + 2')])[1].type,'Fin (k + 2)');
});

test('unfinished arguments never become placeholders in the real proof',()=>{
  const t=application(ref('f'),[ref('x'),null]);
  assert.equal(submittedTerm(t,'exact'),null);
  assert.equal(submittedTerm(t,'have'),null);
  assert.equal(submittedTerm(t,'apply'),'f x');
  assert.equal(submittedTerm(t,'rw'),'f x');
  assert.equal(submittedTerm(t,'witness'),null);
  assert.equal(submittedTerm(application(ref('f'),[null,ref('s')]),'apply'),null);
  const nested=application(ref('f'),[t,null]);
  const plan=inspectable(nested);
  assert.deepEqual([...plan.holes.values()],['root.0.1','root.1']);
  assert.equal(submittedTerm(nested,'apply'),null);
  assert.equal(termText(nested),null);
});

test('composed expressions round-trip through tactic blocks and respect scope and parentheses',()=>{
  for (const [lessonId,pattern,terms,location,expected] of [
    ['fixture','exact {arg}',[{text:'addMem hs ht'}],null,'exact addMem hs ht'],
    ['fixture','apply {arg}',[{text:'addMem'}],undefined,'apply addMem'],
    ['fixture','apply {arg}',[{text:'addMem'}],'⊢','apply addMem'],
    ['1-3','apply {arg}',[{text:'primeFactors'}],'hp','apply primeFactors at hp'],
    ['1-1','rw {arg}',[{text:'foo (g a b)',reverse:true},{text:'h1'}],'hn','rw [← foo (g a b), h1] at hn'],
    ['1-1','use {arg}',[{text:'g a b'}],null,'use (g a b)'],
    ['1-1','use {arg}',[{text:'(4,1)'}],null,'use (4,1)'],
  ]) {
    const step=composeStep(block(lessonId,pattern),terms,location);
    assert.equal(step?.text,expected);
    assert.equal(blocksFromSource(step.text,lesson(lessonId).blocks)[0].kind,'brick');
  }
});
