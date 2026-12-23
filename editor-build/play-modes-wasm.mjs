import test from 'node:test';
import assert from 'node:assert/strict';
import {setTimeout as delay} from 'node:timers/promises';
import {playLevel} from './brick-player.mjs';

function controls(p) {
  const $=selector=>p.root.querySelector(selector);
  function switchTo(mode) {
    const before=[...p.root.querySelectorAll('.step-row pre')].map(row=>row.textContent);
    $('input[data-difficulty][value='+mode+']').click();
    assert.equal(p.root.dataset.difficulty,mode);
    assert.deepEqual([...p.root.querySelectorAll('.step-row pre')].map(row=>row.textContent),before);
  }
  function open(op) {
    const button=p.palette(op).querySelector('.theorem-trigger:not([hidden])');
    assert.ok(button && !button.disabled);
    button.click();
    assert.ok($('.theorem-picker[open]'));
    assert.equal($('.theorem-match'),null);
    assert.equal(!!$('.theorem-check'),p.root.dataset.difficulty==='easy');
  }
  async function matches(op) {
    const current=p.palette(op).querySelector('.palette-code').textContent;
    const target=p.target();
    const check=op==='simp'?$('.simp-check'):$('.theorem-check');
    assert.ok(check && !check.closest('[hidden]'));
    const status=check.parentNode.querySelector('[role=status]');
    check.click();
    for(let i=0;i<2000&&status.textContent==='检查中…';i++) await delay(10);
    assert.equal(p.palette(op).querySelector('.palette-code').textContent,current);
    assert.equal(p.target(),target);
    assert.doesNotMatch(status.textContent,/检查中|重试/);
    if(op==='simp') return status.textContent;
    return [...p.root.querySelectorAll('.theorem-match')].map(b=>b.dataset.value);
  }
  function close(){ $('.theorem-close').click(); }
  return {$,switchTo,open,matches,close};
}

test('0-8 · Easy verifies the two actual hypotheses and Hard keeps both without a recommendation',async t=>{
  const p=await playLevel(t,'0-8','easy');
  const {$,switchTo,open,matches,close}=controls(p);
  open('exact');
  assert.deepEqual(await matches('exact'),['h2']);
  assert.equal($('[data-value=h1]').textContent,'h1');
  close();
  assert.ok(p.palette('exact').querySelector('.palette-piece').disabled);
  switchTo('hard');
  open('exact');
  assert.equal($('[data-value=h2]').textContent,'h2');
  assert.ok($('[data-value=h1]'));
  close();
  await p.play('exact h2');
  switchTo('easy');
  assert.equal($('.step-row .theorem-trigger').textContent,'h2');
  p.done(1);
});

test('0-6 · Easy can check simplification destinations without setting them, then Hard can use the same brick',async t=>{
  const p=await playLevel(t,'0-6','easy');
  const {$,switchTo,matches}=controls(p);
  assert.equal(await matches('simp'),'可以化简 目标、h');
  assert.equal($('.simp-location').value,'⊢');
  await p.play('simp');
  assert.equal(p.target(),'n = m');
  assert.match(p.text(),/现在要证 n = m/);
  assert.match(p.facts(),/h : 0 \+ n = m/);
  assert.match(p.guide(),/作用于.*「h」/);
  await p.undo();
  switchTo('hard');
  assert.equal($('.simp-check'),null);
  await p.play('simp at h');
  assert.match(p.facts(),/h : n = m/);
  await p.play('rw [h]');
  p.done(2);
});

test('0-7 · Easy and Hard retain the necessary parameters of a reverse rewrite',async t=>{
  const p=await playLevel(t,'0-7','easy');
  const {$,switchTo,open,matches,close}=controls(p);
  await p.sequence(['intro b','intro h']);
  open('rw');
  assert.deepEqual(await matches('rw'),['rw [← undoAdd n a]']);
  assert.ok($('[data-value="rw [h]"]'));
  close();
  switchTo('hard');
  open('rw');
  assert.equal($('[data-value="rw [← undoAdd n a]"]').textContent,'← 先加再减 n a');
  close();
  await p.sequence(['rw [← undoAdd n a]','rw [h]','simp']);
  p.done(5);
});

test('0-11 · Easy checks the selected hypothesis and Hard can finish a forward proof with custom names',async t=>{
  const p=await playLevel(t,'0-11','easy');
  const {switchTo,open,matches,close}=controls(p);
  await p.play('intro start');
  const location=p.palette('apply').querySelector('.apply-location');
  location.value='start';
  location.dispatchEvent(new Event('change',{bubbles:true}));
  open('apply');
  assert.deepEqual(await matches('apply'),['h1']);
  close();
  await p.play('apply h1 at start');
  open('apply');
  assert.deepEqual(await matches('apply'),['h2']);
  close();
  switchTo('hard');
  await p.sequence(['apply h2 at start','exact start']);
  p.done(4);
});

test('0-26 · checking simp preserves the selected subexpression across modes',async t=>{
  const p=await playLevel(t,'0-26','easy');
  const {$,switchTo,matches}=controls(p);
  const command='conv at h in (0 + n) => simp';
  const part=[...p.root.querySelectorAll('.simp-subterm')].find(el=>el.dataset.simpCommand===command);
  part.click();
  assert.match(await matches('simp'),/h · 0 \+ n/);
  assert.equal($('.simp-location').value,command);
  switchTo('hard');
  assert.equal($('.simp-location').value,command);
  assert.equal($('.simp-check'),null);
  const selected=[...p.root.querySelectorAll('.simp-subterm')].find(el=>el.dataset.simpCommand===command);
  assert.equal(selected?.getAttribute('aria-pressed'),'true');
  selected.click();
  await p.focusSimp('0 + n',command,'h');
  await p.play('exact h');
  p.done(2);
});
