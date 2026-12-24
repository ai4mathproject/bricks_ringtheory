import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

test('3-1 · specialize evaluation and choose an integer that is not a unit', {timeout:160000}, async t=>{
  const p=await playLevel(t,'3-1');
  assert.deepEqual(p.labels(),['① 满射','① 商环','① 素理想','② 极大性']);
  await p.play('intros');
  assert.match(p.guide(),/多项式 p/);
  await p.play('use (C z)',{typed:'C z'});
  await p.sequence(['rw [evalC]','apply firstIso']);
  assert.match(p.guide(),/自动匹配假设/);
  await p.sequence(['assumption','rw [primeTest]','apply transfer','assumption','rw [maxTest]','apply notField','assumption']);
  assert.match(p.guide(),/整数 z/);
  await p.play('use 1');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use (-3)',{typed:'-3'});
  await p.sequence(['constructor','decide','rw [units]','decide']);
  p.done(16);
});
