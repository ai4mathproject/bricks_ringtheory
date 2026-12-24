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

test('3-2 · the learner supplies the full divisor list and identifies the unique simple submodule', {timeout:180000},async t=>{
  const p=await playLevel(t,'3-2');
  assert.deepEqual(p.labels(),['① 列举子模','② 单子模']);
  assert.doesNotMatch(p.target(),/H [1248]/);
  await p.play('use 8');
  await p.play('use 8');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.sequence(['use 4','use 2','use 1','apply cover','decide']);
  await p.play('use 2');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.sequence(['use 4','constructor','decide','intros','constructor','intro hs','rw [simpleTest] at hs']);
  assert.match(p.facts(),/hs : Prime \(size U\)/);
  await p.sequence(['apply identify','assumption','decide','intro h','rw [h]','rw [simpleTest]','rw [order]']);
  assert.deepEqual(p.labels(),['② 验证素性','② 整除条件']);
  await p.sequence(['decide','decide']);
  p.done(22);
});

test('3-3 · exhibit a nonzero element of (a), then obtain one from an arbitrary nonzero ideal',{timeout:180000},async t=>{
  const p=await playLevel(t,'3-3');
  assert.deepEqual(p.labels(),['① 单模 ⇒ 域','② 域 ⇒ 单模']);
  await p.sequence(['intro hs','rw [submodules] at hs','rw [fieldDef]','constructor','assumption','intros']);
  assert.match(p.target(),/^∃ b, a \* b = 1/);
  await p.sequence(['rw [← memPrincipal]','apply hs']);
  assert.match(p.guide(),/环元素/);
  await p.sequence(['use a','constructor','rw [memPrincipal]','use 1','rw [mulOne]','assumption']);
  await p.sequence(['intro hf','apply inverses at hf','rw [submodules]','intros','obtain ⟨y, hy, neq⟩ := hn']);
  assert.match(p.guide(),/hf.*y.*neq/);
  await p.sequence(['have hu := hf y neq','obtain ⟨b, hb⟩ := hu','apply whole','rw [← hb]','apply absorb','assumption']);
  p.done(25);
});

test('3-4 · distinguish the two zero-map contradictions in Schur’s lemma', {timeout:180000}, async t=>{
  const p=await playLevel(t,'3-4');
  await p.play('by_cases h : f = 0');
  assert.deepEqual(p.labels(),['零映射','非零映射']);
  await p.sequence(['left','assumption','right','apply bijective']);
  assert.deepEqual(p.labels(),['① 单射','② 满射']);
  await p.play('apply inject');
  assert.match(p.guide(),/定义域的单性.*kernelSub.*核是子模/);
  await p.sequence(['have hk := simpleM kernelSub','rcases hk with hKer0 | hKerM','assumption','exfalso','apply h','apply zeroByValues','exact hKerM']);
  assert.match(p.guide(),/陪域的单性.*rangeSub.*像是子模/);
  await p.sequence(['have hi := simpleN rangeSub','rcases hi with hIm0 | hImN','exfalso','apply h','apply zeroByValues','intros','apply hIm0','rw [memImage]']);
  assert.match(p.guide(),/模元素 z/);
  await p.sequence(['use x','rfl','assumption']);
  p.done(24);
});
