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

test('4-2 · count residues, exclude zero and verify each chosen inverse', {timeout:210000},async t=>{
  const p=await playLevel(t,'4-2');
  assert.deepEqual(p.labels(),['① 商域','① 元素个数','② 列举非零元','② 1 的逆元','② u 的逆元','② u + 1 的逆元']);
  await p.sequence(['apply quotField','rw [rootTest]','constructor','decide','decide']);
  assert.match(p.guide(),/自然数 n/);
  await p.play('use 2');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.sequence(['use 4','rw [countQ]','intros','have hc := normalForm x','rcases hc with hz | rest','contradiction','assumption']);
  assert.match(p.guide(),/域元素 i/);
  await p.sequence(['use 1','decide','use u']);
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use (u+1)',{typed:'u+1'});
  await p.sequence(['rw [dist]','rw [mulOne]','rw [reduceSquare]','use u','rw [commute]','rw [dist]','rw [mulOne]','rw [reduceSquare]']);
  p.done(23);
});

test('4-3 · choose a prime, then give the coefficients of the actual remainder',{timeout:190000},async t=>{
  const p=await playLevel(t,'4-3');
  await p.play('apply eisenstein');
  assert.match(p.guide(),/自然数 ℓ/);
  await p.play('use 3');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use 2');
  for(const tag of ['素数','首项系数','零系数','常数项']) {
    await p.play('constructor');
    assert.equal(p.labels()[0],'① '+tag);
    await p.play('decide');
  }
  assert.equal(p.labels()[0],'① 平方条件');
  await p.sequence(['decide','intros','have hs := representative z','obtain ⟨f, hf⟩ := hs',
    'have hd := division f','obtain ⟨q, r, he, hr⟩ := hd','have hc := coeffs r hr',
    'obtain ⟨i, j, k, expansion⟩ := hc']);
  assert.match(p.guide(),/有理数 a/);
  await p.sequence(['use i','use j','use k','rw [hf]','rw [he]','rw [reduceMod]']);
  assert.match(p.guide(),/expansion/);
  await p.play('rw [expansion]');
  p.done(25);
});

test('4-4 · isolate zero before using the order of the multiplicative group',{timeout:160000},async t=>{
  const p=await playLevel(t,'4-4');
  await p.play('apply splitRoots');
  assert.deepEqual(p.labels(),['① 首一性','② 次数','③ 全部根']);
  await p.sequence(['apply monicDiff','exact cardMin','apply degreeDiff','exact cardMin','intro t',
    'rw [evalSub]','rw [evalPow]','rw [evalX]','rw [subZero]']);
  assert.match(p.guide(),/按排中律分类.*t = 0/);
  await p.play('by_cases hz : t = 0');
  assert.deepEqual(p.labels(),['③ 零元','③ 非零元']);
  await p.sequence(['rw [hz]','apply zeroPow','apply positive','exact cardMin','rw [powerStep]','rw [lagrange]']);
  assert.equal(p.labels().length,2);
  await p.play('rw [oneMul]');
  assert.equal(p.target(),'t ≠ 0');
  await p.play('assumption');
  p.done(19);
});
