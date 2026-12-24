import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

test('4-1 · enter both cubics, check the roots and prove completeness', {timeout:200000},async t=>{
  const p=await playLevel(t,'4-1');
  assert.match(p.guide(),/三元组 p.*二次项.*一次项.*常数项/);
  assert.doesNotMatch(p.target(),/true|false|xor|0, 1, 1/);
  await p.play('use (1,1,1)',{typed:'1,1,1'});
  assert.match(p.hint(),/代入/);
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use (1,0,1)',{typed:'1，0，1'});
  await p.play('use (0,1,1)',{typed:'0,1,1'});
  for(let i=0;i<2;i++){
    await p.sequence(['constructor','rw [rootTest]','constructor']);
    assert.deepEqual(p.labels().slice(0,2),['② 代入 0','② 代入 1']);
    await p.sequence(['decide','decide']);
  }
  await p.sequence(['constructor','decide','intros','rcases r with ⟨a, b, c⟩','rw [rootTest] at h','rcases h with ⟨hz, ho⟩']);
  await p.sequence(['rw [atZero] at hz','rw [hz] at ho','rw [atOne] at ho']);
  assert.match(p.facts(),/hz : c = 1.*ho : a ≠ b/);
  await p.sequence(['rw [hz]','apply twoPairs','assumption','decide']);
  p.done(25);
});
