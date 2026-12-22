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
  ['intro n','intro h','rw [h]'],
  ['apply h','rfl'],
  ['apply h2 at h1','rw [h1]'],
  ['use 3','rfl'],
  ['intro n','use 0','rfl'],
  ['obtain ⟨k, hk⟩ := h','rw [hk]','simp'],
  ['obtain ⟨a, ha⟩ := h1','obtain ⟨b, hb⟩ := h2','use (a+b)','rw [← Nat.add_assoc]','rw [ha]','rw [hb]'],
  ['induction n with k ih','rfl','rw [nextAdd]','rw [ih]'],
  ['induction n with k ih','rw [base]','rw [step]','rw [ih]'],
];

for(const [i,steps] of routes.entries()) test('ITP · 0-'+(i+1),{timeout:90000},async t=>{
  const p=await playLevel(t,'0-'+(i+1));
  const unlocked=new Set(routes.slice(0,i+1).flat().map(s=>s.split(' ')[0]));
  for(const op of unlocked) assert.ok(p.palette(op));
  for(const [j,command] of steps.entries()){
    const op=command.split(' ')[0];
    const name=p.palette(op).querySelector('.piece-caption').textContent;
    const guide=p.guide();
    assert.ok(guide.includes('「'+name+'」'),command+' '+guide);
    if(op==='use') {
      assert.doesNotMatch(guide,/use \d|填 3|填 0|a\s*\+\s*b/);
      assert.match(p.palette('use').querySelector('.witness-fields label span').textContent,/自然数/);
    }
    if(i===9 && j===0) {
      await p.play('use 2');
      assert.match(p.guide(),/撤销/);
      await p.undo();
    }
    if(op==='obtain') {
      assert.match(guide,/证明状态.*等式/);
      const option=[...p.palette('obtain').querySelector('select.argument').options].find(o=>o.value===command.slice(7));
      assert.ok(option && guide.includes(option.textContent));
    }
    if(op==='rw' && command.includes('←')) assert.match(guide,/左箭头/);
    if(command==='simp at h') assert.match(guide,/作用于.*「h」/);
    await p.play(command);
    if(op==='induction') assert.deepEqual(p.labels(),['① 起点','② 递推']);
    if(op==='induction' || command==='apply h2 at h1') assert.ok(p.target());
    if(command==='apply h2 at h1') assert.match(p.facts(),/h1 : b = 2/);
    if(command==='simp at h') assert.match(p.facts(),/h : n = m/);
    if(command==='obtain ⟨k, hk⟩ := h') assert.match(p.facts(),/hk : n = k \+ 1/);
    if(i>=13 && j===1) assert.match(p.facts(),/ih : .* = k/);
  }
  p.done(steps.length);
});
