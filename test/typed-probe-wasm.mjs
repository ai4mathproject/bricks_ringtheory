import {addMemFixture} from './add-mem-fixture.mjs';
import assert from 'node:assert/strict';
import {makeTermProbe} from '../ui/term-probe.js';
import {application,ref,value} from '../ui/term-bricks.js';
import {inspectable} from '../ui/term-types.js';
import {allRingLevels as ringLevels} from '../course/ring/index.js';

export async function checkTermSlots(compile) {
  const probe=makeTermProbe(compile);
  const lesson=id=>ringLevels.find(l=>l.id==='ring-'+id);
  const add=addMemFixture;
  const prefix='intro s t hs ht';
  const query=(l,p,mode,term,command)=>{
    const {text,holes}=inspectable(term);
    return probe(l,p,{text,mode,head:term?.fn?.name||term?.name,
      partial:holes.size>0,arity:term?.args?.length||0,command});
  };
  const rule=ref('addMem');
  const empty=application(rule,[null,null]);
  for (const op of ['apply','exact']) {
    const initial=await query(add,prefix,op,empty);
    assert.deepEqual([...initial.expected.values()],['I s','I t']);
    const filled=await query(add,prefix,op,application(rule,[ref('hs'),ref('ht')]));
    assert.ok(filled.ok);
    assert.deepEqual([...filled.outer.values()],['I s','I t']);
  }
  const mismatch=await query(add,prefix,'exact',application(rule,[ref('ht'),ref('hs')]));
  assert.deepEqual(mismatch.mismatch,{term:'ht',actual:'I t',expected:'I s'});

  const example={id:'term-dependent',prelude:'',
    theoremHeader:'example (f : ∀ n : Nat, Fin n → Nat) : True := by'};
  const partial=application(ref('f'),[value('5'),null]);
  const dependent=await query(example,'','have',partial);
  assert.equal(dependent.expected.get('brickSlot0'),'Fin 5');
  const norm=lesson('1-3');
  const forward='apply primeFactors at hp';
  const preForward=norm.fixtures.valid[0].split(forward)[0].trimEnd();
  const transformed=await query(norm,preForward,'apply',ref('primeFactors'),forward);
  assert.ok(transformed.ok);
  assert.equal(transformed.goals[0].target,'unit a ∨ unit b');
  assert.ok(transformed.goals[0].context.includes('hp : N a = 1 ∨ N b = 1'));
  const product=lesson('1-1');
  const pre=i=>product.fixtures.valid[0].split('\n').slice(0,i).join('\n');
  const rw=await query(product,pre(5),'rw',ref('h1'),'rw [h1] at hn');
  assert.ok(rw.ok && rw.goals[0].context.includes('hn : 0 < 0'));
  const period=await query(product,pre(7),'witness',null);
  assert.equal(period.expected.get('brickSlot0'),'Nat');
  const pairStart=product.fixtures.valid[0].split('\n').findIndex(s=>s.startsWith('use ('));
  const point=await query(product,pre(pairStart),'witness',null);
  assert.equal(point.expected.get('brickSlot0'),'R');
  const use=await query(product,pre(pairStart),'witness',value('7,1'),'use (7,1)');
  assert.ok(use.ok);
  assert.match(use.goals[0].target,/^∃ y, \(7, 1\) ≠ y/);
  const intro=await query(product,pre(pairStart),'apply',application(ref('Exists.intro'),[value('7,1'),null]));
  assert.match(intro.expected.get('brickSlot0'),/^∃ y, \(7, 1\) ≠ y/);
}
