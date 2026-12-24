import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

test('2-1 · distinguish a zero ideal, a nonzero prime ideal and a maximal ideal', {timeout:160000},async t=>{
  const p=await playLevel(t,'2-1');
  assert.deepEqual(p.labels(),['① 素理想','② 极大理想']);
  assert.match(p.facts(),/n : Nat/);
  await p.sequence(['constructor','intro h','by_cases hz : n = 0']);
  assert.match(p.facts(),/hz : n = 0/);
  await p.sequence(['left','assumption']);
  assert.match(p.facts(),/hz : ¬n = 0/);
  await p.sequence(['right','rw [← irreducible_iff]','rw [← generator]','apply nonzeroMax','assumption','assumption']);
  await p.play('intro h');
  await p.play('rcases h with hz | hp');
  await p.sequence(['rw [hz]','exact zeroPrime']);
  assert.match(p.facts(),/hp : Prime n/);
  await p.sequence(['apply maxPrime','rw [generator]','rw [irreducible_iff]','assumption']);
  assert.equal(p.target(),'MaximalIdeal (n ℤ) ↔ Prime n');
  await p.sequence(['rw [generator]','rw [irreducible_iff]']);
  p.done(21);
});

test('2-1 · rename the cases and reason forward from both assumptions', {timeout:160000},async t=>{
  const p=await playLevel(t,'2-1');
  await p.sequence(['constructor','intro pi','by_cases zero : n = 0','left','exact zero','right']);
  await p.play('have hm := nonzeroMax zero pi');
  assert.match(p.facts(),/hm : MaximalIdeal/);
  assert.match(p.guide(),/作用于.*hm/);
  await p.sequence(['rw [generator] at hm','rw [irreducible_iff] at hm','exact hm','intro p0']);
  assert.match(p.guide(),/条件.*p0/);
  await p.sequence(['rcases p0 with z | p','rw [z]','exact zeroPrime',
    'apply maxPrime','rw [generator]','rw [irreducible_iff]','exact p','rw [← irreducible_iff]','rw [generator]']);
  p.done(20);
});

test('2-2 · translate each definition, adjoin an element and lift an inverse', {timeout:180000},async t=>{
  const p=await playLevel(t,'2-2');
  assert.deepEqual(p.labels(),['① 极大理想 ⇒ 域','② 域 ⇒ 极大理想']);
  await p.sequence(['intro hm','rw [maxDef] at hm','rcases hm with ⟨hp, top⟩','rw [fieldDef]','constructor','assumption','intros']);
  assert.match(p.target(),/^∃ b, 1 - a \* b ∈ I/);
  await p.sequence(['rw [← member]','apply top','apply adjoin','assumption']);
  assert.match(p.target(),/IsFieldQuotient I → Maximal I/);
  await p.sequence(['intro hf','rw [fieldDef] at hf','rcases hf with ⟨hp, inv⟩','rw [maxDef]','constructor','assumption','intros']);
  assert.equal(p.target(),'1 ∈ J');
  await p.sequence(['have hx := outside hj','obtain ⟨a, ha, hi⟩ := hx','have hu := inv a hi','obtain ⟨b, hb⟩ := hu']);
  assert.match(p.facts(),/hb : 1 - a \* b ∈ I/);
  await p.sequence(['have prod := absorb ha b','have one := restore hj hb prod','assumption']);
  p.done(25);
});

test('2-3 · evaluation, explicit preimage, kernel, quotient and containment', {timeout:180000},async t=>{
  const p=await playLevel(t,'2-3');
  assert.deepEqual(p.labels(),['① 满同态','② 核','③ 极大性','④ 任意真理想']);
  await p.sequence(['constructor','constructor','exact evalAdd','constructor','exact evalMul','exact evalOne']);
  assert.match(p.guide(),/全部引入/);
  await p.play('intros');
  assert.match(p.palette('use').querySelector('.witness-fields span').textContent,/多项式 p/);
  await p.play('use L');
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use (C b)',{typed:'C b'});
  await p.play('rw [evalConst]');
  assert.match(p.guide(),/全部引入/);
  await p.sequence(['intros','rw [factor]']);
  assert.equal(p.target(),'Maximal L');
  assert.match(p.facts(),/surj : .*原像.*ker : .*核等于/);
  await p.sequence(['rw [criterion]','apply byKernel']);
  assert.deepEqual(p.labels(),['③ 同态','③ 满射性','③ 核的条件','④ 任意真理想']);
  await p.sequence(['exact hom','exact surj','exact ker']);
  await p.sequence(['intros','apply maxDef','assumption','assumption']);
  p.done(20);
});

test('2-4 · finite-sum containment and the two ordered products', {timeout:180000},async t=>{
  const p=await playLevel(t,'2-4');
  assert.deepEqual(p.labels(),['① 积包含于交','② 交包含于积']);
  assert.match(p.hint(),/有限和/);
  await p.sequence(['apply productsSubset','intros','constructor','apply absorb','assumption']);
  assert.equal(p.target(),'a * b ∈ J');
  await p.sequence(['rw [comm]','apply absorb','assumption','intros','rw [memInter] at hx',
    'rcases hx with ⟨hi, hj⟩','have unitSum := hSum 1','obtain ⟨a, b, ha, hb, hab⟩ := unitSum']);
  assert.match(p.facts(),/hab : a \+ b = 1/);
  await p.sequence(['have h1 := mulOne x','rw [← h1]','rw [← hab]','rw [dist]','apply sumProducts']);
  assert.equal(p.target(),'x * a ∈ I ⋅ J');
  await p.sequence(['rw [comm]','apply single']);
  assert.equal(p.target(),'a ∈ I');
  assert.equal(new Set(p.labels()).size,p.labels().length);
  await p.sequence(['assumption','assumption','apply single','assumption','assumption']);
  p.done(25);
});
