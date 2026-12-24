import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

test('5-1 · choose a quotient, evaluate the remainder and compare both degree bounds',{timeout:180000},async t=>{
  const p=await playLevel(t,'5-1');
  assert.match(p.guide(),/带余除法.*f、m、hm0/);
  await p.sequence(['have hd := division f m hm0','obtain ⟨v, w, de, dr⟩ := hd']);
  assert.match(p.guide(),/多项式 q/);
  await p.play('use w');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use v');
  assert.match(p.guide(),/de.*hf/);
  await p.sequence(['rw [de] at hf','rw [evalAdd] at hf','rw [evalMul] at hf','rw [hm] at hf',
    'rw [zeroMul] at hf','rw [zeroAdd] at hf']);
  assert.match(p.facts(),/ev w = 0/);
  await p.play('by_cases hw : w = 0');
  assert.deepEqual(p.labels(),['余式为零','非零余式的上界']);
  await p.sequence(['rw [de]','rw [hw]','rw [addZero]']);
  assert.match(p.guide(),/dr.*hw/);
  await p.sequence(['have lt := dr hw','have le := minimal w hw hf','apply noSmaller at le','contradiction']);
  p.done(17);
});
