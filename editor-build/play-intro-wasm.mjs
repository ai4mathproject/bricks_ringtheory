import test from 'node:test';
import assert from 'node:assert/strict';
import {playLevel} from './brick-player.mjs';

// Play from the visible controls without reading a lesson's reference solution.
const routes=[
  ['rfl'],
  ['rfl'],
  ['rw [h]'],
  ['rw [h1]','rw [← h2]'],
  ['simp'],
  ['simp at h','rw [h]'],
  ['intro b','intro h','rw [← undoAdd n a]','rw [h]','simp'],
  ['exact h2'],
  ['intro hp','intro hq','assumption'],
  ['apply h2','apply h1','exact hp'],
  ['intro hp','apply h1 at hp','apply h2 at hp','assumption'],
  ['use 3','rfl'],
  ['intro n','use (n+1)','rfl'],
  ['obtain ⟨k, hk⟩ := h','rw [hk]','simp'],
  ['obtain ⟨a, ha⟩ := h1','obtain ⟨b, hb⟩ := h2','use (a+b)','rw [← Nat.add_assoc]','rw [ha]','rw [hb]'],
  ['induction n with k ih','exact base','rw [step]','rw [ih]'],
  ['induction n with k ih','exact base','rw [left]','rw [right]','rw [ih]'],
  ['symm','exact h'],
  ['intros','rw [h1]','exact h2'],
  ['have h1 := h 2','rw [h1]'],
  ['constructor','exact hp','apply h','exact hp'],
  ['intros','rw [hz] at hp','contradiction'],
  ['decide'],
  ['intros','interval_cases j','decide','decide'],
  ['unfold Even','use 2','rfl'],
  ['conv at h in (0 + n) => simp','exact h'],
];

const tactic=s=>s.startsWith('conv ')?'simp':s.split(' ')[0];
for(const [i,steps] of routes.entries()) test('ITP · 0-'+(i+1),{timeout:90000},async t=>{
  const p=await playLevel(t,'0-'+(i+1));
  const unlocked=new Set(routes.slice(0,i+1).flat().map(tactic));
  for(const op of unlocked) assert.ok(p.palette(op));
  for(const [j,command] of steps.entries()){
    const op=tactic(command);
    const name=p.palette(op).querySelector('.piece-caption').textContent;
    const guide=p.guide();
    assert.ok(guide.includes('「'+name+'」'),command+' '+guide);
    if(op==='use') {
      assert.doesNotMatch(guide,/use \d|填 3|填 0|a\s*\+\s*b/);
      assert.match(p.palette('use').querySelector('.witness-fields label span').textContent,/自然数/);
    }
    const task=p.root.querySelector('[data-intro]').textContent;
    const concepts=p.root.querySelector('[data-concepts]').textContent;
    const math=p.root.querySelector('.hint-body').textContent;
    assert.doesNotMatch([concepts,task,p.text(),p.facts(),math,guide].join(' '),
      /棋子|计数器|读数|身高|比丙矮|这张牌|四边形|正方形|矩形|对角线|在例子中|走到|走回|每组|平分/u);
    if(i===15 || i===16) {
      if(j===0) {
        assert.match(task,i===15?/f\(0\) = 0.*f\(k \+ 1\).*f\(n\) = n/:/f\(0\) = g\(0\).*f\(k \+ 1\).*g\(k \+ 1\).*f\(n\) = g\(n\)/s);
        assert.match(p.facts(),/初值.*数列 f 的递推式/);
        if(i===16) assert.match(p.facts(),/数列 g 的递推式/);
      }
      if(j===2) assert.match(p.facts(),i===15?/归纳假设，第 k 项等于 k/:/归纳假设，两个数列的第 k 项相等/);
    }
    if(i===6 && j<2) {
      assert.equal(p.palette('intro').querySelector('select.argument').value,j===0?'b':'h');
      assert.match(guide,j===0?/选 b.*Nat/:/选 h.*条件/);
    }
    if(i===7) {
      assert.equal(p.target(),'P');
      assert.equal(p.text(),'证明命题 P。');
      assert.match(p.facts(),/h1 : Q.*h2 : P/);
      assert.match(guide,/恰好是.*h2 : P.*恰好是 h2/);
      assert.doesNotMatch(guide,/手动输入/);
      assert.equal(p.palette('exact').querySelector('.theorem-trigger').textContent,'选择假设或定理…');
      await p.play('exact h1',{expectError:true});
      assert.match(p.guide(),/撤销/);
      await p.undo();
      assert.equal(p.target(),'P');
    }
    if(i===8 && j===2) assert.match(p.facts(),/hp : P.*hq : Q/);
    if(i===9) {
      assert.equal(p.target(),['R','Q','P'][j]);
      assert.equal(p.text(),'证明命题 '+p.target()+'。');
      assert.match(p.facts(),/hp : P已知 P 成立.*h1 : P → Q.*h2 : Q → R/);
      assert.ok(guide.includes(['h2 : Q → R','h1 : P → Q','hp : P'][j]));
      if(j<2) {
        assert.match(guide,/作用于.*「目标」/);
        assert.ok(guide.includes(['从 R 变成了 Q','从 Q 变成了 P'][j]));
      } else assert.match(guide,/恰好是.*hp : P/);
    }
    if(i===11 && j===0) {
      assert.match(p.root.querySelector('[data-intro]').textContent,/求方程 2n = 6 的一个自然数解/);
      assert.match(p.text(),/2n = 6/);
      await p.play('use 2');
      assert.match(p.guide(),/撤销/);
      await p.undo();
    }
    if(i===12 && j===1) {
      assert.match(p.root.querySelector('[data-intro]').textContent,/2k = 2n \+ 2/);
      assert.match(p.text(),/表示方程的解 k/);
      for(const trial of ['use 3','use (n+2)']) {
        await p.play(trial);
        assert.match(p.guide(),/撤销/);
        await p.undo();
      }
    }
    if(op==='obtain') {
      assert.match(guide,/证明状态.*等式/);
      const option=[...p.palette('obtain').querySelector('select.argument').options].find(o=>o.value===command.slice(7));
      assert.ok(option && guide.includes(option.textContent));
    }
    if(op==='rw' && command.includes('←')) assert.match(guide,/左箭头/);
    if(command==='simp at h') assert.match(guide,/作用于.*「h」/);
    if(op==='have') assert.match(guide,/取名.*依据.*代入.*建立中间结论/);
    if(op==='interval_cases') assert.match(guide,/变量.*j.*区间枚举/);
    if(command.startsWith('conv ')) {
      assert.match(guide,/证明状态.*0 \+ n.*作用于.*化简/);
      await p.focusSimp('0 + n',command,'h');
      assert.match(p.facts(),/h : n = 0 \+ m/);
    } else if(command==='use (n+1)') await p.play(command,{typed:'n+1'});
    else await p.play(command);
    if(i===6) {
      if(j===0) assert.equal(p.target(),'n + a = n + b → a = b');
      if(j===1) {
        assert.match(p.facts(),/h : n \+ a = n \+ b/);
        assert.equal(p.target(),'a = b');
      }
      if(j===2) assert.equal(p.target(),'n + a - n = b');
      if(j===3) assert.equal(p.target(),'n + b - n = b');
    }
    if(i===18 && j===0) assert.match(p.facts(),/h1 : a = b.*h2 : b < c/);
    if(i===20 && j===1) assert.equal(p.target(),'Q');
    if(i===23 && j===1) assert.match(p.target(),/1 \* 1.*% 3 = 1/);
    if(op==='constructor') assert.deepEqual(p.labels(),['① 证明 P','② 证明 Q']);
    if(op==='interval_cases') assert.deepEqual(p.labels(),['取值 1','取值 2']);
    if(op==='unfold') assert.match(p.target(),/^∃ k, 4 = k \+ k/u);
    if(op==='have') assert.match(p.facts(),/h1 : f 2 = 2 \+ 1/u);
    if(op==='induction') {
      assert.deepEqual(p.labels(),['① 归纳基础','② 归纳步']);
      assert.match(guide,/归纳基础.*归纳步.*ih/);
      assert.match(p.text(),/初值相等|n = 0/);
    }
    if(i===10 && op==='apply') {
      assert.match(guide,/作用于.*「hp」/);
      assert.equal(p.target(),'R');
      assert.ok(p.facts().includes(j===1?'hp : Q':'hp : R'));
    }
    if(command==='simp at h') assert.match(p.facts(),/h : n = m/);
    if(command==='obtain ⟨k, hk⟩ := h') assert.match(p.facts(),/hk : n = k \+ 1/);
    if(i===15 && j===1) assert.match(p.facts(),/ih : f k = k/);
    if(i===16 && j===1) assert.match(p.facts(),/ih : f k = g k/);
  }
  p.done(steps.length);
});

test('ITP · 0-5 can be solved by replaying both arithmetic rewrites',async t=>{
  const p=await playLevel(t,'0-5');
  assert.match(p.guide(),/右边加零.*左边加零/);
  await p.play('rw [Nat.add_zero]');
  assert.equal(p.target(),'0 + n = n');
  assert.match(p.guide(),/左边加零/);
  await p.play('rw [Nat.zero_add]');
  p.done(2);
});

test('ITP · 0-7 follows renamed hypotheses and also closes by rewriting',async t=>{
  const p=await playLevel(t,'0-7');
  await p.play('intro x');
  assert.match(p.text(),/n \+ x/);
  await p.play('intro hx');
  await p.play('rw [← undoAdd n a] at hx');
  assert.match(p.guide(),/作用于.*「hx」/);
  await p.play('simp at hx');
  assert.match(p.facts(),/hx : n \+ a = n \+ x/);
  assert.match(p.guide(),/左箭头.*先加再减/);
  await p.play('rw [← undoAdd n a]');
  assert.match(p.guide(),/hx.*作用于.*目标/);
  await p.play('rw [hx]');
  assert.equal(p.target(),'n + x - n = x');
  assert.match(p.guide(),/正向.*先加再减/);
  await p.play('rw [undoAdd]');
  p.done(7);
});

test('ITP · 0-11 keeps a custom proof name as it changes type',async t=>{
  const p=await playLevel(t,'0-11');
  await p.play('intro start');
  assert.match(p.guide(),/「h1」.*作用于.*「start」/);
  await p.play('apply h1 at start');
  assert.match(p.guide(),/「h2」.*作用于.*「start」/);
  await p.play('apply h2 at start');
  assert.match(p.guide(),/自动匹配假设/);
  await p.play('exact start');
  p.done(4);
});

test('ITP · 0-10 rejects the wrong conclusion and follows the live proof of Q or R',async t=>{
  const p=await playLevel(t,'0-10');
  assert.match(p.hint(),/推出 R/);
  await p.play('apply h1',{expectError:true});
  assert.match(p.guide(),/撤销/);
  await p.undo();
  await p.play('apply h1 at hp');
  assert.equal(p.target(),'R');
  assert.match(p.facts(),/hp : Q已知 Q 成立/);
  await p.play('apply h2');
  assert.equal(p.target(),'Q');
  assert.match(p.guide(),/hp : Q/);
  await p.undo();
  await p.play('apply h2 at hp');
  assert.equal(p.target(),'R');
  assert.match(p.facts(),/hp : R已知 R 成立/);
  assert.match(p.guide(),/hp : R/);
  await p.play('exact hp');
  p.done(3);
});

test('ITP · a contradiction uses the learner’s variable and hypothesis names',async t=>{
  const p=await playLevel(t,'0-22');
  await p.sequence(['intro x','intro pos','intro zeroEq']);
  assert.match(p.guide(),/zeroEq.*作用于.*pos/);
  await p.sequence(['rw [zeroEq] at pos','contradiction']);
  p.done(5);
});
