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

test('5-3 · find both degrees, then test rationality by comparing rational coordinates',{timeout:180000},async t=>{
  const p=await playLevel(t,'5-3');
  assert.deepEqual(p.labels(),['①a 极小多项式的次数','①b 第一个扩张次数','②a 生成域','②b 第二个扩张次数']);
  await p.sequence(['apply degreeRoot','exact cubic','assumption']);
  await p.play('use 2');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.sequence(['use 3','constructor','rw [hd]','rw [cubicDegree]','decide']);
  assert.match(p.facts(),/Prime \(d E\)/);
  await p.sequence(['apply primeExtension','assumption','intro rational','obtain ⟨s, eqn⟩ := rational']);
  assert.match(p.guide(),/相等元素的坐标相同.*eqn/);
  await p.sequence(['apply takeCoeff at eqn','rw [coordSum] at eqn','rw [coordA] at eqn',
    'rw [coordSquare] at eqn','rw [coordRat] at eqn','rw [addZero] at eqn']);
  assert.match(p.facts(),/eqn : 1 = 0/);
  await p.play('contradiction');
  assert.match(p.guide(),/自然数 m/);
  await p.sequence(['use 3','constructor','rw [← hgen]','rw [hd]','rw [cubicDegree]','decide']);
  p.done(25);
});

test('5-4 · compute the composite, exhibit both inverses and verify the isomorphism',{timeout:500000},async t=>{
  const p=await playLevel(t,'5-4');
  assert.deepEqual(p.labels(),['① 固定整数','② 自同构分类','③a 复合代入','③b 双侧逆','④ 代入是自同构','⑤ 矩阵群同构']);
  await p.sequence(['intros','apply onInts','apply mapAdd','assumption','apply mapOne','assumption']);
  await p.sequence(['intros','have hdiv := degreeProduct hs fixed','obtain ⟨d, hd⟩ := hdiv',
    'apply factorOne at hd','apply linear at hd','obtain ⟨a, b, hx⟩ := hd',
    'have hu := inverseSlope hs fixed hx','apply intUnit at hu']);
  assert.match(p.guide(),/两个整数.*逗号/);
  await p.sequence(['use a, b','constructor','assumption','have action := determined hs fixed hx','exact action','intros']);
  await p.play('use (c*a), (c*b+d)',{typed:'ca,cb+d'});
  assert.match(p.guide(),/撤销/);
  await p.undo();
  const matrixFirst=p.root.dataset.difficulty==='hard';
  if(matrixFirst)await p.play('use (c*a), (d*a+b)',{typed:'ca，da+b'});
  else await p.play('use (a*c), (a*d+b)',{typed:'ac，ad+b'});
  await p.sequence(['constructor','apply compTest','rw [subLinear]','rw [expand]']);
  if(matrixFirst) {
    assert.match(p.hint(),/交换律/);
    await p.sequence(['simp','rw [matrixProduct]']);
  } else await p.play('rfl');
  await p.sequence(['intros','apply signSquare at ha']);
  await p.play('use a, (-b)',{typed:'a,-b'});
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use a, (-(a*b))',{typed:'a,−ab'});
  await p.play('constructor');
  assert.deepEqual(p.labels().slice(0,2),['③b 验证右逆','③b 验证左逆']);
  await p.sequence(['rw [compose]','rw [ha]','rw [addNeg]','exact identity','rw [compose]','rw [ha]',
    'rw [cancelShift]','exact identity','assumption','intros','apply inverseTest','apply endo','apply inverse',
    'assumption','apply buildIso']);
  assert.deepEqual(p.labels(),['⑤ 表示存在','⑤ 满射','⑤ 唯一性','⑤ 运算相容']);
  await p.sequence(['exact classes','exact auto','exact unique','exact compose']);
  p.done(matrixFirst?50:49);
});
