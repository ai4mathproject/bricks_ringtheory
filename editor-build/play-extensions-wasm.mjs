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

test('5-2 · distinguish the two sides of the tower, including the excluded case',{timeout:160000},async t=>{
  const p=await playLevel(t,'5-2');
  await p.sequence(['rw [← degree] at hp','have product := tower inside','rw [product] at hp','apply factors at hp']);
  assert.match(p.facts(),/d E \(gen u\) = 1 ∨ d \(gen u\) F = 1/);
  await p.play('rcases hp with upper | lower');
  assert.deepEqual(p.labels(),['上层次数为一','下层次数为一']);
  await p.sequence(['apply topOne','assumption','assumption']);
  assert.match(p.guide(),/中间域等于底域.*lower/);
  await p.sequence(['apply baseOne at lower','have hu := generator u','rw [lower] at hu']);
  assert.match(p.facts(),/u ∈ F/);
  await p.play('contradiction');
  p.done(12);
});
