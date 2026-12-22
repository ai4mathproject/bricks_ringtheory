import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

test('1-2 · compute the coordinates and correct the sign of i squared',{timeout:120000},async t=>{
  const p=await playLevel(t,'1-2');
  assert.equal(p.facts(),'');
  assert.equal(p.target(),'subring ℤ[ⅈ]');
  await p.play('apply subringTest');
  assert.deepEqual(p.labels(),['零元','单位元','差的坐标','积的坐标']);
  await p.play('unfold Gaussian');
  assert.equal(p.palette('use').querySelector('.witness-fields label span').textContent,'两个整数');
  await p.play('use 0');
  assert.equal(p.palette('use').querySelector('.witness-fields label span').textContent,'整数 s');
  assert.match(p.guide(),/整数 s.*只填.*虚部/);
  await p.play('use 0');
  assert.equal(p.target(),'(0, 0) = (0, 0)');
  await p.sequence(['decide','use 1','use 0','decide']);
  const coords=['intros'];
  await p.sequence(coords);
  assert.match(p.facts(),/a b c d : ℤ/);
  assert.doesNotMatch(p.facts(),/✝/u);
  await p.play('use (a-c)',{typed:'a−c'});
  await p.play('use (b-d)',{typed:'b−d'});
  await p.play('exact coordSub _ _ _ _');
  await p.sequence(coords);
  assert.match(p.facts(),/a b c d : ℤ/);
  assert.doesNotMatch(p.facts(),/✝/u);
  assert.equal(p.target(),'(a + b ⅈ) * (c + d ⅈ) ∈ ℤ[ⅈ]');
  await p.play('use (a*c+b*d)',{typed:'ac+bd'});
  assert.match(p.text(),/ⅈ²/);
  await p.play('use (a*d+b*c)',{typed:'ad+bc'});
  assert.match(p.text(),/ⅈ²/);
  await p.play('apply coordMul',{expectError:true});
  await p.undo();
  await p.undo();
  await p.undo();
  await p.play('use (a*c-b*d)',{typed:'ac−bd'});
  await p.play('use (b*c+a*d)',{typed:'b·c+a·d'});
  await p.play('rw [Int.add_comm]');
  await p.play('rw [coordMul]');
  p.done(17);
});

test('1-2 · derive membership from named coordinate equalities, including a wrong input order',{timeout:120000},async t=>{
  const p=await playLevel(t,'1-2');
  await p.play('apply subringSubMul');
  assert.equal(p.target(),'1 ∈ ℤ[ⅈ]');
  assert.match(p.text(),/复数环的乘法单位元 1/u);
  assert.doesNotMatch(p.text(),/给出|rfl|2ℤ|1 = a/u);
  assert.match(p.hint(),/偶数集 2ℤ/);
  assert.match(p.guide(),/1 = r \+ sⅈ/u);
  assert.match(p.guide(),/展开定义/u);
  await p.play('unfold Gaussian');
  assert.equal(p.target(),'∃ r s, 1 = r + s ⅈ');
  assert.match(p.text(),/两个整数/);
  assert.match(p.hint(),/实轴/);
  assert.match(p.guide(),/给出.*存在/);
  assert.match(p.guide(),/实部, 虚部/);
  assert.doesNotMatch(p.guide(),/1, ?0|1，0/);
  await p.play('use 0, 1');
  assert.equal(p.target(),'(1, 0) = (0, 1)');
  assert.match(p.text(),/虚数单位/);
  assert.match(p.guide(),/撤销/);
  await p.play('decide',{expectError:true});
  await p.undo();
  await p.undo();
  await p.play('use 1, 0',{typed:'1，0'});
  assert.equal(p.target(),'(1, 0) = (1, 0)');
  assert.match(p.hint(),/计算/);
  await p.sequence(['decide','intros']);
  const difference=p.target();
  assert.match(difference,/∈ ℤ\[ⅈ\]$/u);
  await p.play('have wrong := coordSub c d a b');
  await p.play('apply mem_of_coords at wrong');
  assert.match(p.text(),/被减数和减数/);
  assert.equal(p.target(),difference);
  await p.play('assumption',{expectError:true});
  await p.undo();
  await p.undo();
  await p.undo();
  await p.play('have myDifference := coordSub a b c d');
  assert.match(p.facts(),/myDifference : .* = /);
  assert.match(p.hint(),/myDifference/);
  assert.match(p.guide(),/高斯整数的坐标判定.*作用于.*myDifference.*点一下「应用定理」/);
  await p.play('apply mem_of_coords at myDifference');
  assert.equal(p.target(),difference);
  assert.ok(p.facts().includes('myDifference : '+difference));
  assert.doesNotMatch(p.facts(),/myDifference✝/);
  assert.match(p.hint(),/myDifference/);
  await p.sequence(['assumption','intros']);
  assert.doesNotMatch(p.facts(),/myDifference/);
  await p.play('have myProduct := coordMul a b c d');
  await p.play('apply mem_of_coords at myProduct');
  assert.ok(p.facts().includes('myProduct : '+p.target()));
  await p.play('exact myProduct');
  p.done(12);
});

test('1-2 · choose a goal, a named fact or one subterm on the same Simplify brick',{timeout:120000},async t=>{
  const p=await playLevel(t,'1-2');
  const simp=p.palette('simp');
  assert.equal(simp.querySelector('.piece-caption').textContent,'化简');
  const location=()=>simp.querySelector('.simp-location');
  assert.equal(location().value,'⊢');
  await p.sequence(['apply subringSubMul','unfold Gaussian','use 1, 0','decide','intros','have h1 := coordSub a b c d']);
  const before=p.target(), expr='(a + b ⅈ) - (c + d ⅈ)';
  assert.ok([...location().options].some(o=>o.value==='h1'));
  assert.ok(![...location().options].some(o=>o.value==='a'),'coordinates are not hypotheses');
  await p.focusSimp(expr,'conv at h1 in ('+expr+') => simp','h1');
  assert.equal(p.target(),before);
  assert.match(p.facts(),/h1 : \(a - c\).* = \(a - c\)/u);
  await p.undo();
  await p.play('simp at h1');
  assert.equal(p.target(),before);
  assert.match(p.facts(),/h1 : True/u);
  await p.undo();
  await p.focusSimp(expr,'conv in ('+expr+') => simp','⊢');
  assert.ok(p.target().startsWith('(a - c)'));
  assert.ok(p.facts().includes('h1 : '+expr));
  await p.undo();
  await p.sequence(['simp at h1','unfold Gaussian','use (a-c), (b-d)']);
  assert.match(p.guide(),/「化简」.*「作用于」.*「目标」.*「化简」/u);
  await p.play('simp');
  assert.equal(location().value,'⊢');
  assert.ok(![...location().options].some(o=>o.value==='h1'),'no stale choice in next branch');
  await p.sequence(['intros','unfold Gaussian','use (a*c-b*d), (a*d+b*c)','simp']);
  p.done(14);
});

test('1-3 · rewrite a named hypothesis, recover from a bad target, and handle both factors',{timeout:120000},async t=>{
  const p=await playLevel(t,'1-3');
  assert.deepEqual(p.labels(),['① 非零','② 非单位','③ 任意分解']);
  assert.ok(p.palette('intros').querySelector('button').disabled);
  assert.equal(p.palette('assumption').querySelector('.piece-caption').textContent,'自动匹配假设');
  assert.equal(p.palette('assumption').querySelector('select'),null);
  assert.match(p.guide(),/引入.*下拉框.*hz.*hz : z = 0.*矛盾/);
  await p.play('intro zeroEq');
  await p.play('rw [zeroEq]',{expectError:true});
  await p.undo();
  assert.match(p.guide(),/改写.*zeroEq.*作用于.*hp/);
  await p.play('rw [zeroEq] at hp');
  assert.doesNotMatch(p.facts(),/¬prime [01]/u);
  assert.match(p.guide(),/证明状态.*hp.*下划线.*N 0.*化简.*hp · N 0/);
  await p.focusSimp('N 0','conv at hp in (N 0) => simp');
  assert.match(p.facts(),/zeroEq : z = 0/);
  assert.equal(p.palette('simp').querySelector('.simp-location').value,'hp');
  assert.match(p.facts(),/prime 0/);
  assert.doesNotMatch(p.hint(),/建立中间结论|zero_not_prime/);
  assert.match(p.guide(),/取名.*h1.*依据.*0 不是素数.*建立中间结论.*自动匹配假设.*化简/);
  await p.play('have notZero := zero_not_prime');
  assert.match(p.facts(),/notZero : ¬prime 0/);
  assert.match(p.hint(),/notZero/);
  await p.play('contradiction');
  assert.doesNotMatch(p.facts(),/zeroEq|notZero/);
  assert.match(p.guide(),/引入.*hu : unit z/);
  await p.play('intro inv');
  assert.match(p.guide(),/可逆与范数为 1 等价.*作用于.*inv/);
  await p.sequence(['rw [normUnit] at inv','rw [inv] at hp']);
  assert.match(p.hint(),/1/);
  assert.match(p.guide(),/1 不是素数/);
  await p.play('apply one_not_prime');
  assert.equal(p.target(),'prime 1');
  assert.match(p.guide(),/自动匹配假设/);
  await p.play('assumption');
  assert.ok(!p.palette('intros').querySelector('button').disabled);
  await p.play('intros');
  assert.match(p.facts(),/hab : z = a \* b/);
  await p.sequence(['rw [hab] at hp','rw [normMul] at hp']);
  assert.match(p.facts(),/hp : prime \(N a \* N b\)/);
  const goal=p.target();
  await p.play('apply primeFactors at hab',{expectError:true});
  await p.undo();
  assert.match(p.hint(),/自然数/);
  assert.match(p.guide(),/应用定理.*素数的乘积分解.*作用于.*hp.*至少有一个/);
  await p.play('apply primeFactors at hp');
  assert.equal(p.target(),goal);
  assert.match(p.facts(),/hp : N a = 1 ∨ N b = 1/);
  assert.doesNotMatch(p.facts(),/hp✝|prime \(N a/);
  assert.match(p.guide(),/← 可逆与范数为 1 等价.*作用于.*hp.*一边/);
  await p.play('rw [← normUnit] at hp');
  assert.match(p.guide(),/← 可逆与范数为 1 等价.*另一边/);
  await p.sequence(['rw [← normUnit] at hp','assumption']);
  p.done(17);
});

test('1-4 · recover from a wrong denominator and build a quotient of two dyadics',{timeout:120000},async t=>{
  const p=await playLevel(t,'1-4');
  assert.deepEqual(p.labels(),['① 子环','② 逆元','③ 分式域的像']);
  await p.play('apply subringSubMul');
  assert.deepEqual(p.labels(),['① 单位元','① 差','① 积','② 逆元','③ 分式域的像']);
  assert.match(p.guide(),/给出.*整数 m.*整数分子/);
  await p.play('use 2');
  assert.match(p.guide(),/自然数 k.*整个分母/);
  await p.play('use 1');
  assert.match(p.guide(),/改写.*分数等于 1 的判据.*作用于.*目标/);
  await p.sequence(['rw [oneD]','decide','intros']);
  assert.match(p.facts(),/分母中 2 的指数/);
  await p.play('use (a-b)');
  assert.match(p.text(),/1\/2 − 1\/4/);
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('use (a*2^l-b*2^k)',{typed:'a·2ˡ−b·2ᵏ'});
  await p.sequence(['use (k+l)','apply diff','intros']);
  await p.play('use (a*b)',{typed:'ab'});
  await p.play('use (k*l)');
  assert.match(p.text(),/分母 2/);
  await p.play('apply prodD',{expectError:true});
  await p.undo();
  await p.undo();
  await p.sequence(['use (k+l)','apply prodD']);
  assert.match(p.guide(),/改写.*消去分母.*作用于.*目标/);
  await p.sequence(['rw [clearDen]','apply coprime']);
  assert.match(p.guide(),/全部引入.*通过包含所有整数证明覆盖/);
  await p.play('intros');
  assert.match(p.facts(),/hb : Z b ≠ 0/);
  for(const [caption,step] of [['整数 m','use a'],['自然数 k','use 0'],['整数 n','use b'],['自然数 l','use 0']]) {
    assert.ok(p.guide().includes('「'+caption+'」'),caption);
    assert.equal(p.palette('use').querySelector('.witness-fields label span').textContent,caption);
    await p.play(step);
  }
  assert.match(p.guide(),/分母为 1.*下一步.*x/);
  await p.play('rw [integer]');
  assert.match(p.guide(),/分母为 1.*x 和 y/);
  await p.sequence(['rw [integer]','constructor']);
  assert.match(p.guide(),/指定依据.*hb/);
  await p.sequence(['exact hb','rfl']);
  p.done(25);
});

const pairSteps={
  '单位元':['unfold Gaussian','use 1, 0','decide'],
  '零元':['unfold Gaussian','use 0, 0','decide'],
  '差的坐标':['intros','unfold Gaussian','use (a-c), (b-d)','simp'],
  '和的坐标':['intros','unfold Gaussian','use (a+c), (b+d)','simp'],
  '相反数的坐标':['intros','unfold Gaussian','use (-a), (-b)','simp'],
  '积的坐标':['intros','unfold Gaussian','use (a*c-b*d), (a*d+b*c)','simp'],
};
for(const [criterion,labels] of [
  ['subringTest',['零元','单位元','差的坐标','积的坐标']],
  ['subringSubMul',['单位元','差的坐标','积的坐标']],
  ['subringAddNegMul',['单位元','和的坐标','相反数的坐标','积的坐标']],
  ['subringAddGroup',['零元','和的坐标','相反数的坐标','单位元','积的坐标']],
]) test('1-2 · '+criterion,{timeout:120000},async t=>{
  const p=await playLevel(t,'1-2');
  await p.play('apply '+criterion);
  assert.deepEqual(p.labels(),labels);
  const steps=labels.flatMap(label=>pairSteps[label]);
  await p.sequence(steps);
  p.done(1+steps.length);
});

const fractions={
  zero:['use 0','use 0','exact zeroD'],
  one:['use 1','use 0','rw [oneD]','decide'],
  add:['intros','use (a*2^l+b*2^k)','use (k+l)','apply sumD'],
  neg:['intros','use (-a)','use k','apply negD'],
  sub:['intros','use (a*2^l-b*2^k)','use (k+l)','apply diff'],
  mul:['intros','use (a*b)','use (k+l)','apply prodD'],
};
for(const [criterion,parts] of [
  ['subringTest',['zero','one','sub','mul']],
  ['subringAddNegMul',['one','add','neg','mul']],
  ['subringAddGroup',['zero','add','neg','one','mul']],
]) test('1-4 · '+criterion+' and inclusion of integers',{timeout:150000},async t=>{
  const p=await playLevel(t,'1-4');
  await p.play('apply '+criterion);
  assert.equal(p.labels().length,parts.length+2);
  const steps=parts.flatMap(part=>part==='zero' && parts.includes('neg')?['apply zeroMem']:fractions[part]);
  await p.sequence(steps);
  await p.sequence(['rw [clearDen]','apply coprime','apply viaIntegers','intro a','use a','use 0','rw [integer]']);
  p.done(steps.length+8);
});
