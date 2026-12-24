// Exercise the same mounted palette, draft store and Wasm checker as the app.
// Each action below is driven by the controls. The reference proof is never loaded as a draft.
import assert from 'node:assert/strict';
import {setTimeout as delay} from 'node:timers/promises';
import {setup,site,key} from './game-fixture.mjs';
import {levels} from '../course/levels.js';
import {readPattern} from '../ui/pattern-input.js';
import {mountGame} from '../ui/game.js';
import {appliesCourseHint} from '../i18n/courses/index.js';
import {createNodeChecker} from '../scripts/lean-node.mjs';
import {makeProofChecker} from '../proof.js';
import {makeTermProbe} from '../ui/term-probe.js';
import {makeApplicationMatchChecker} from '../ui/application-matches.js';
import {makeRewriteMatchChecker} from '../ui/rewrite-matches.js';
import {makeApplicableRulesChecker} from '../ui/applicable-rules.js';

export async function playLevel(t,number,difficulty=process.env.BRICK_DIFFICULTY || 'auto') {
  const id='ring-'+number;
  const level=levels.find(l=>l.id===id);
  const root=setup(t,'?level='+id+'&lang=zh&mode=blocks&difficulty='+difficulty);
  const runtime=await createNodeChecker();
  t.after(()=>runtime.dispose());
  const check=makeProofChecker(runtime.check);
  const calls=[];
  mountGame(root,{
    levels,siteId:site.id,appliesCourseHint,
    checkTerm:makeTermProbe(runtime.check),
    checkApplicationMatches:makeApplicationMatchChecker(runtime.check),
    checkRewriteMatches:makeRewriteMatchChecker(runtime.check),
    checkApplicableRules:makeApplicableRulesChecker(runtime.check),
    async checkProof(...args) {
      const result=await check(...args);
      calls.push({source:args[1],result});
      return result;
    },
  });
  const $=selector=>root.querySelector(selector);
  assert.equal(root.dataset.difficulty,difficulty);
  const draft=()=>JSON.parse(localStorage.getItem(key)).drafts[id];
  const text=()=>$('[data-goal-meaning]').textContent;
  const target=()=>$('[data-goals]').textContent;
  const facts=()=>$('[data-facts]').textContent;
  const labels=()=>[...$('[data-branch]').options].map(o=>o.textContent);
  const palette=op=>{
    const i=level.blocks.findIndex(b=>b.code.split(' ')[0]===op);
    const el=root.querySelectorAll('.palette-entry')[i];
    assert.ok(el && !el.closest('[hidden]'),'missing '+op+' at '+target());
    return el;
  };
  function inspect() {
    assert.ok(text(),'missing reading at '+target());
    assert.doesNotMatch(text(),/\b(?:intro|rw|apply|exact|use|constructor)\b/u,'no automatic instruction');
    assert.doesNotMatch(facts(),/inst✝|: Type|coordMul|normMul|clearDen|diff :|prodD/);
    assert.equal(root.querySelectorAll('[data-hint] > *').length,0,'hints must be requested');
  }
  function set(field,value) {
    assert.ok(field && !field.disabled && !field.closest('[hidden]'),'input unavailable for '+value);
    if(field.matches('select[data-theorem],select.have-source,select.rewrite-rule-select')) {
      const before=field.value;
      const source=draft()?.source;
      const trigger=field.nextElementSibling;
      assert.ok(trigger.matches('.theorem-trigger:enabled') && !trigger.hidden,value+' missing trigger');
      trigger.click();
      const popup=$('dialog.theorem-picker[open]');
      assert.ok(popup,value+' missing picker');
      const items=[...popup.querySelectorAll('.theorem-option')];
      const item=items.find(o=>o.dataset.value===value);
      assert.ok(item,'choice unavailable for '+value+' in '+items.map(o=>o.dataset.value));
      item.dispatchEvent(new window.MouseEvent('pointerenter'));
      assert.equal(before,field.value,'preview changed selected rule');
      assert.equal(source,draft()?.source,'preview edited the proof');
      const preview=popup.querySelector('.theorem-preview').textContent;
      const card=level.priorTheorems.find(t=>t.name===value.replace(/^rw \[←?\s*|\]$/gu,'').split(' ')[0]);
      if((number==='1-2'||level.examPractice) && card) {
        assert.ok(item.textContent.includes(card.label),item.textContent);
        for(const text of [card.description,card.given,card.conclusion,card.signature]) assert.ok(preview.includes(text),preview);
      } else if(number==='1-2') {
        assert.ok(preview.includes(value+' : '),preview);
      }
      item.click();
      assert.ok(!popup.isConnected);
      assert.equal(draft()?.source,source,'picking a palette argument must not add a brick');
      return;
    }
    field.value=value;
    assert.equal(field.value,value,'options for '+value+': '+[...field.options??[]].map(o=>o.value));
    field.dispatchEvent(new Event(field.tagName==='SELECT'?'change':'input',{bubbles:true}));
  }
  async function click(el,expectError=false) {
    const start=calls.length;
    const backToStart=el.hasAttribute('data-undo') && draft()?.steps?.length===1;
    el.click();
    if(backToStart) {
      // An empty proof reuses the initial goals without calling Lean.
      assert.equal(root.querySelectorAll('[data-steps] .step-row').length,0);
      assert.equal(target(),level.initialGoals[0].target);
      assert.equal(calls.length,start);
      inspect();
      return;
    }
    for(let i=0;i<1800 && calls.length===start;i++) await delay(10);
    assert.equal(calls.length,start+1,'check did not run once at '+target());
    const {source,result}=calls.at(-1);
    const step=source.split('\n').at(-1);
    assert.equal(!!(result.ok||result.incomplete),!expectError,step+' '+JSON.stringify(result.diagnostics).slice(0,450));
    if(!expectError && !result.ok) {
      assert.equal(target(),result.goalStates[0].target);
      inspect();
    }
    t.diagnostic(step+' → '+(result.ok?'完成':text()));
  }
  async function play(command,{typed,expectError=false}={}) {
    if(level.isLegacyHint) guide();
    const [op,...xs]=command.split(' ');
    const arg=xs.join(' ');
    const entry=palette(op);
    const field=s=>entry.querySelector(s);
    if(field('.pattern-source')) {
      const parsed=readPattern(op,arg);
      assert.ok(parsed,command);
      set(field('.pattern-source'),parsed.source);
      const names=entry.querySelectorAll('.pattern-name');
      assert.equal(names.length,parsed.names.length);
      parsed.names.forEach((name,i)=>set(names[i],name));
    } else if(op==='have') {
      const [name,rhs]=arg.split(' := ');
      const [rule,...values]=rhs.split(' ');
      set(field('.have-name'),name);
      set(field('.have-source'),rule);
      const slots=entry.querySelectorAll('.have-quick .have-argument');
      assert.equal(slots.length,values.length,'wrong number of slots for '+rule);
      for(const [index,value] of values.entries()){
        assert.equal(slots[index].value,'','witness or coordinate was pre-filled');
        set(slots[index],value);
      }
    } else if(op==='interval_cases') {
      set(field('.interval-variable'),arg);
    } else if(op==='simp' && field('.simp-location')) {
      set(entry.querySelector('.simp-location'),arg ? arg.slice(3) : '⊢');
    } else if(op==='use') {
      const input=field('.witness-fields input');
      assert.equal(input.value,'','answer leaked from previous input');
      set(input,typed??arg);
    } else if(op==='apply' && entry.querySelector('.apply-location')) {
      const [term,dest='⊢']=arg.split(' at ');
      set(field('.apply-rule'),term);
      set(field('.apply-location'),dest);
    } else if(op==='rw') {
      const [rule,dest='⊢']=command.split(' at ');
      set(field('.rewrite-rule-select'),rule);
      set(field('.rewrite-controls .rewrite-location'),dest);
    } else if(arg && level.blocks.some(b=>b.code===op+' {arg}')) {
      const menu=field('select.argument');
      if(op==='intro' && ![...menu.options].some(o=>o.value===arg)) {
        menu.selectedIndex=menu.options.length-1;
        menu.dispatchEvent(new Event('change',{bubbles:true}));
        const dialog=document.querySelector('dialog.argument-dialog');
        set(dialog.querySelector('input'),arg);
        dialog.querySelector('.argument-actions button:last-child').click();
      } else set(menu,arg);
    }
    assert.equal(field('.palette-code').textContent,command);
    assert.equal(field('.palette-piece').disabled,false,'disabled '+command);
    const choice=op==='exact' && field('.theorem-trigger').textContent;
    await click(field('.brick-face'),expectError);
    assert.equal(calls.at(-1).source.split('\n').at(-1),command);
    if(op==='exact') {
      const placed=[...root.querySelectorAll('[data-steps] .step-row')].at(-1);
      assert.equal(placed.querySelector('.step-title strong').textContent,'恰好是');
      assert.equal(placed.querySelector('.theorem-trigger').textContent,choice);
      if(number==='0-8') {
        assert.equal(choice,arg);
        assert.equal(placed.querySelector('pre').textContent,command);
        const menu=placed.querySelector('select[data-theorem=exact]');
        assert.equal(menu.value,arg);
        assert.deepEqual([...menu.options].filter(o=>!o.hidden && !o.dataset.manual).map(o=>o.value),['h1','h2']);
      }
    }
  }
  async function sequence(steps) {for(const step of steps) await play(step);}
  async function focusSimp(expression,command,location='hp') {
    if(level.isLegacyHint) guide();
    const span=[...root.querySelectorAll('.simp-subterm')].find(b=>b.textContent===expression && b.dataset.simpCommand===command);
    assert.ok(span,'missing clickable expression '+expression);
    const previous=draft()?.source;
    const panel=palette('simp');
    span.click();
    assert.equal(span.getAttribute('aria-pressed'),'true');
    assert.equal(panel.querySelector('.simp-location').value,command);
    assert.equal(draft()?.source,previous);
    span.click();
    assert.equal(span.getAttribute('aria-pressed'),'false');
    span.click();
    assert.equal(panel.querySelector('.palette-code').textContent,command);
    await click(panel.querySelector('.brick-face'));
    assert.equal(calls.at(-1).source.split('\n').at(-1),command);
  }
  function guide() {
    const previous=draft()?.source, start=calls.length;
    const math=hint();
    const toggle=$('.operation-toggle');
    assert.ok(toggle,'missing operations for '+target()+' '+math);
    if(toggle.getAttribute('aria-expanded')==='false') toggle.click();
    const panel=$('.operation-guide');
    assert.equal($('.hint-body').textContent,math);
    assert.ok(panel?.querySelector('li'),target());
    assert.equal($('.hint-card pre,.hint-card code'),null);
    const active=$('.operation-target');
    assert.ok(active && !active.closest('[hidden]'),'missing highlighted control for '+target());
    if(active.matches('.palette-entry')) {
      const label=active.querySelector('.piece-caption').textContent;
      assert.ok(panel.querySelector('ol').textContent.includes('「'+label+'」'),label+' missing in '+panel.textContent);
    }
    panel.querySelector('.locate-operation')?.click();
    assert.equal(draft()?.source,previous);
    assert.equal(calls.length,start);
    return panel.textContent;
  }
  function hint(){
    if(level.isLegacyHint) {
      if(!$('.hint-card')) {
        const button=$('[data-help]');
        assert.ok(!button.hidden && !button.disabled,'missing hint at '+target());
        button.click();
        assert.equal($('.operation-target,.operation-guide'),null);
        assert.equal($('.hint-card strong')?.textContent,'数学思路',target());
      }
      const idea=$('.hint-body').textContent;
      assert.doesNotMatch(idea,/点「|积木|下拉框|选择框|\b(?:apply|use|simp|rw|assumption|intro|intros|exact|have|decide|rfl)\b/);
      return idea;
    }
    const button=$('[data-help]');
    assert.ok(!button.hidden && !button.disabled,'no more hints');
    const before=root.querySelectorAll('.hint-card').length;
    button.click();
    const cards=[...root.querySelectorAll('.hint-card')];
    assert.equal(cards.length,before+1);
    return cards.map(c=>c.textContent).join('\n');
  }
  function done(count) {
    assert.ok(calls.at(-1).result.ok && draft().passed);
    assert.equal($('.hint-card,.operation-target'),null);
    assert.equal(draft().steps.length,count);
    assert.ok(count<=level.brickBudget && draft().steps.every(s=>s.kind==='brick'));
    assert.equal($('[data-next]').hidden,level===levels.at(-1),'only the final lesson has no successor');
    assert.equal(target(),'没有待证目标');
  }
  assert.equal(root.querySelectorAll('[data-steps] .step-row').length,0);
  inspect();
  return {play,sequence,focusSimp,hint,guide,done,labels,text,target,facts,palette,root,undo:()=>click($('[data-undo]'))};
}
