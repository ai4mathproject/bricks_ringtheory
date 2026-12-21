import assert from 'node:assert/strict';
import test from 'node:test';
import {setTimeout as delay} from 'node:timers/promises';
import {setup,site,key} from './game-fixture.mjs';
import {levels} from '../course/levels.js';
import {mountGame} from '../ui/game.js';
import {appliesCourseHint} from '../i18n/courses/index.js';
import {createNodeChecker} from '../scripts/lean-node.mjs';
import {makeProofChecker} from '../proof.js';
import {makeTermProbe} from '../ui/term-probe.js';
import {makeApplicationMatchChecker} from '../ui/application-matches.js';
import {makeRewriteMatchChecker} from '../ui/rewrite-matches.js';
import {makeApplicableRulesChecker} from '../ui/applicable-rules.js';

// Play through the actual palette with a fresh in-memory document. No saved
// proof, suggested step or synthetic Lean state is supplied to the game.
for (const bulk of [false,true]) test('play Ring 1-1 with '+(bulk?'intros':'individual intro steps'), {timeout:120000},async t=>{
  const root=setup(t,'?level=ring-1-1&lang=zh&mode=blocks');
  const runtime=await createNodeChecker();
  t.after(()=>runtime.dispose());
  const check=makeProofChecker(runtime.check);
  const outcomes=[];
  mountGame(root,{
    levels,siteId:site.id,appliesCourseHint,
    checkTerm:makeTermProbe(runtime.check),
    checkApplicationMatches:makeApplicationMatchChecker(runtime.check),
    checkRewriteMatches:makeRewriteMatchChecker(runtime.check),
    checkApplicableRules:makeApplicableRulesChecker(runtime.check),
    async checkProof(...args) {
      const result=await check(...args);
      outcomes.push({source:args[1],result});
      return result;
    },
  });
  const $=selector=>root.querySelector(selector);
  const palette=()=>Array.from(root.querySelectorAll('.palette-entry'));
  const brick=label=>{
    const entry=palette().find(e=>e.querySelector('.piece-caption')?.textContent===label);
    assert.ok(entry,'missing '+label+' in '+palette().map(e=>e.querySelector('.piece-caption')?.textContent));
    return entry;
  };
  const choose=(selector,value)=>{
    const el=$('.palette-entry '+selector);
    assert.ok(el && !el.closest('[hidden]') && !el.disabled,'unavailable '+selector);
    el.value=value;
    assert.equal(el.value,value,selector+' choices: '+[...el.options??[]].map(o=>o.value));
    el.dispatchEvent(new Event(el.tagName==='SELECT'?'change':'input',{bubbles:true}));
  };
  function expectInterval(available,reason) {
    const entry=brick('区间枚举');
    const button=entry.querySelector('.palette-piece');
    assert.equal(button.closest('[hidden]'),null,'interval_cases disappeared');
    assert.equal(button.disabled,!available);
    assert.equal(button.draggable,available);
    assert.equal(entry.querySelector('.interval-variable').disabled,!available);
    assert.equal(entry.querySelector('.palette-code').textContent,available?'interval_cases j':'interval_cases');
    if (reason) assert.match(entry.querySelector('.interval-field').textContent,reason);
  }
  async function play(label,expected) {
    const entry=brick(label);
    const trigger=entry.querySelector('.palette-piece');
    assert.ok(!trigger.closest('[hidden]') && !trigger.disabled,'unavailable '+label);
    const n=outcomes.length;
    // Click the exposed frame or gap instead of the caption/button.
    const face=entry.querySelector('.name-piece, .rewrite-palette-title') ?? entry.querySelector('.tactic-trigger');
    assert.ok(face && face.contains(trigger),label);
    const saved=()=>JSON.parse(localStorage.getItem(key)).drafts['ring-1-1']?.source ?? '';
    const before=saved();
    for (const control of face.querySelectorAll('label, input, select')) {
      if (control.disabled || control.closest('[hidden]')) continue;
      control.click();
      assert.equal(saved(),before,'editing a field added '+label);
    }
    face.click();
    assert.equal(saved(),[before,expected].filter(Boolean).join('\n'),'one click should add exactly one brick');
    for(let i=0;i<1500 && outcomes.length===n;i++) await delay(10);
    assert.ok(outcomes.length>n,'no Lean result for '+label+' '+$('[data-feedback]').textContent);
    const {source,result}=outcomes.at(-1);
    const line=source.split('\n').at(-1);
    assert.equal(line,expected);
    assert.ok(result.incomplete || result.ok, line+' '+JSON.stringify(result.diagnostics));
    const goal=$('[data-goals]').textContent;
    if (!result.ok) assert.equal(goal,result.goalStates[0].target);
    assert.equal(root.querySelectorAll('[data-hint] > *').length,0,'hints must be opt-in');
    const interval=brick('区间枚举');
    const state=interval.hidden?'hidden':interval.querySelector('button').disabled?'disabled':'enabled';
    t.diagnostic(line+' → '+$('[data-goal-meaning]').textContent+' ['+state+']');
  }
  // Do not reselect the name between consecutive intro actions.
  const intro=async name=>{
    const menu=$('.palette-entry select.name-choice');
    assert.equal(menu.value,name);
    assert.equal(menu.selectedOptions[0].disabled,false);
    await play('引入','intro '+name);
  };
  const supply=async value=>{
    assert.equal($('.palette-entry .witness-fields input').value,'');
    const entry=brick('给出');
    assert.equal(entry.querySelector('.palette-code').textContent,'use');
    assert.ok(entry.querySelector('.palette-piece').disabled);
    choose('.witness-fields input',value);
    assert.equal(entry.querySelector('.palette-code').textContent,'use '+value);
    await play('给出','use '+value);
  };
  const decide=()=>play('核对计算','decide');
  const split=()=>play('拆分目标','constructor');
  assert.equal(root.querySelectorAll('[data-steps] .step-row').length,0);
  expectInterval(false,/上下界/);
  if (bulk) await play('全部引入','intros');
  else {
    await intro('n');
    await intro('hn');
    await intro('h');
  }
  choose('.have-name','eq');
  choose('.have-source','h');
  choose('.have-argument','(1,0)');
  await play('建立中间结论','have eq := h (1,0)');
  choose('.simp-location','eq');
  await play('化简','simp at eq');
  choose('.rewrite-rule-select','rw [eq]');
  choose('.rewrite-controls .rewrite-location','hn');
  await play('改写','rw [eq] at hn');
  await play('推出矛盾','contradiction');
  await supply('6');
  assert.match($('[data-goal-meaning]').textContent,/此前也回到过零/);
  assert.doesNotMatch($('[data-goal-meaning]').textContent,/第 3 步|周期是 3/);
  const beforeUndo=outcomes.length;
  $('[data-undo]').click();
  for(let n=0;n<1500 && outcomes.length===beforeUndo;n++) await delay(10);
  assert.equal(outcomes.at(-1).source.split('\n').at(-1),'contradiction');
  await supply('3');
  await split();
  await decide();
  await split();
  await decide();
  expectInterval(false,/上下界/);
  if (bulk) await play('全部引入','intros');
  else {
    await intro('j');
    expectInterval(false,/上下界/);
    assert.ok($('.palette-entry .name-choice option[value="j"]').disabled);
    await intro('hj');
    expectInterval(false,/j.*上界/);
    await intro('hjk');
  }
  expectInterval(true);
  choose('.interval-variable','j');
  await play('区间枚举','interval_cases j');
  expectInterval(false);
  assert.deepEqual([...$('[data-branch]').options].map(o=>o.textContent),
    ['② 第 1 步','② 第 2 步','③ 三倍相等']);
  await decide();
  await decide();
  await supply('(7,1)');
  await supply('(7,5)');
  await split();
  await decide();
  await decide();
  assert.ok(outcomes.at(-1).result.ok);
  assert.equal($('[data-goals]').textContent,'没有待证目标');
  assert.ok($('[data-goal-meaning]').hidden);
  assert.equal($('[data-next]').hidden,false);
  const draft=JSON.parse(localStorage.getItem(key)).drafts['ring-1-1'];
  assert.ok(draft.passed);
  assert.equal(draft.steps.length,bulk?19:23);
  assert.ok(draft.steps.every(step=>step.kind==='brick'));
});
