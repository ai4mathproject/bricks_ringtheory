import assert from 'node:assert/strict';
import test from 'node:test';
import {setup,site,key} from './game-fixture.mjs';
import {levels,upgradeIntroProgress} from '../course/levels.js';
import {loadHintOverrides} from '../author.js';
import {mountGame} from '../ui/game.js';
import {appliesCourseHint} from '../i18n/courses/index.js';

test('ITP opens at 0-1 and archives old exercises without changing exam saves',t=>{
  const root=setup(t,'?lang=zh');
  localStorage.setItem('lean4game.natural-number-bricks.v1','{"current":"ring-1-1"}');
  const old={source:'intro s',passed:false,steps:[{kind:'code',text:'intro s'}]};
  const previous={current:'ring-0-3',drafts:{'ring-0-3':old,'ring-0-1':{passed:true},'ring-1-2':{source:'apply subringSubMul'}}};
  const next=upgradeIntroProgress(previous);
  assert.equal(upgradeIntroProgress(next),next);
  assert.equal(upgradeIntroProgress({...previous,current:'ring-1-2'}).current,'ring-1-2');
  assert.deepEqual(next.drafts['ring-1-2'],previous.drafts['ring-1-2']);
  localStorage.setItem(key,JSON.stringify(next));
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  assert.equal(root.querySelector('.identity strong').textContent,'Ring Theory');
  assert.equal(root.querySelector('[data-game]'),null);
  assert.equal(root.querySelector('[data-world-select]').options.length,6);
  assert.equal(root.querySelector('[data-level]').options.length,26);
  const stored=JSON.parse(localStorage.getItem(key));
  assert.equal(stored.current,'ring-0-1');
  assert.equal(stored.drafts['ring-0-1']?.passed,undefined);
  assert.deepEqual(stored.drafts['ring-archive-itp-v1']['ring-0-3'],old);
  assert.equal(stored.drafts['ring-archive-itp-v1']['ring-0-1'].passed,true);
  assert.match(root.querySelector('[data-count]').textContent,/0\/46/u);
  assert.match(root.querySelector('[data-world-select]').textContent,/ITP introduction/);
  assert.equal(localStorage.getItem('lean4game.natural-number-bricks.v1'),'{"current":"ring-1-1"}');
});

test('the cancellation lesson keeps other drafts and archives the old 0-7 exactly once',t=>{
  const root=setup(t,'?level=ring-0-7&lang=zh&mode=blocks');
  const id='ring-0-7';
  const old={source:'intro n\nintro h\nrw [h]',passed:true};
  const before={current:id,drafts:{'ring-archive-itp-v1':{},'ring-0-6':{passed:true},
    [id]:old,'ring-0-18':{source:'symm'}}};
  const next=upgradeIntroProgress(before);
  assert.equal(next.current,id);
  assert.equal(before.drafts[id],old);
  assert.equal(next.drafts[id],undefined);
  assert.equal(next.drafts['ring-0-6'],before.drafts['ring-0-6']);
  assert.equal(next.drafts['ring-0-18'],before.drafts['ring-0-18']);
  const oldHint='lean4bricks.bricks_ringtheory.hints.v2.zh.'+id;
  localStorage.setItem(oldHint,JSON.stringify([{text:'n = 2'}]));
  assert.equal(loadHintOverrides(id,'zh'),null);
  assert.ok(localStorage.getItem(oldHint));
  localStorage.setItem(key,JSON.stringify(next));
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  assert.match(root.querySelector('[data-goals]').textContent,/n \+ a = n \+ b → a = b/);
  assert.equal(root.querySelectorAll('[data-steps] .step-row').length,0);
  const stored=JSON.parse(localStorage.getItem(key));
  assert.deepEqual(stored.drafts['ring-archive-itp-v2'][id],old);
  assert.ok(!stored.drafts[id]?.passed);
  stored.drafts[id]={source:'intro b'};
  assert.equal(upgradeIntroProgress(stored),stored);
});

test('0-8 starts with P as the goal even after the previous arithmetic exercise was solved',t=>{
  const id='ring-0-8';
  const root=setup(t,'?level='+id+'&lang=zh&mode=blocks');
  const saved=upgradeIntroProgress({current:id,drafts:{
    'ring-archive-itp-v1':{},'ring-archive-itp-v2':{},
    'ring-0-7':{source:'intro b'},[id]:{source:'apply h\nrfl',passed:true},
  }});
  assert.equal(saved.current,id);
  assert.equal(saved.drafts['ring-0-7'].source,'intro b');
  assert.equal(saved.drafts['ring-archive-itp-v3'][id].source,'apply h\nrfl');
  assert.equal(saved.drafts[id],undefined);
  localStorage.setItem('lean4bricks.bricks_ringtheory.hints.v2.zh.'+id,JSON.stringify([{text:'n = 3'}]));
  assert.equal(loadHintOverrides(id,'zh'),null);
  localStorage.setItem(key,JSON.stringify(saved));
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  assert.equal(root.querySelector('[data-goals]').textContent,'P');
  assert.match(root.querySelector('[data-facts]').textContent,/h1 : Q.*h2 : P/);
  assert.match(root.querySelector('[data-concepts]').textContent,/Prop.*h : P.*命题/);
  assert.doesNotMatch(root.querySelector('[data-intro]').textContent,/1 \+ 1|n = 3|P → P|exact h2/);
  assert.equal(root.querySelector('[data-new-tactics] .new-tactic').dataset.tacticName,'exact');
  assert.equal(root.querySelectorAll('[data-steps] .step-row').length,0);
  const stored=JSON.parse(localStorage.getItem(key));
  assert.equal(stored.drafts['ring-archive-itp-v3'][id].passed,true);
  assert.ok(!stored.drafts[id]?.passed);
  stored.drafts[id]={source:'exact h2'};
  assert.equal(upgradeIntroProgress(stored),stored);
});

test('0-8 preserves the old identity proof separately and keeps the moved chain at 0-10',t=>{
  setup(t,'?lang=zh');
  const id='ring-0-8';
  const old={source:'intro hp\nexact hp',passed:true};
  const chain={source:'apply h2\napply h1\nexact hp',passed:true};
  const drafts={'ring-archive-itp-v1':{},'ring-archive-itp-v2':{},'ring-archive-itp-v3':{},
    'ring-archive-itp-v4':{},[id]:old,'ring-0-10':chain};
  const next=upgradeIntroProgress({current:id,drafts});
  assert.equal(next.current,id);
  assert.equal(next.drafts[id],undefined);
  assert.equal(next.drafts['ring-archive-itp-v5'][id],old);
  assert.equal(next.drafts['ring-0-10'],chain);
  localStorage.setItem('lean4bricks.bricks_ringtheory.hints.v4.zh.'+id,JSON.stringify([{text:'intro hp'}]));
  assert.equal(loadHintOverrides(id,'zh'),null);
  next.drafts[id]={source:'exact h2',passed:true};
  assert.equal(upgradeIntroProgress(next),next);
});

test('ITP reorders solved lessons, saved proofs, settings and author hints once',t=>{
  setup(t,'?lang=zh');
  const drafts={'ring-archive-itp-v1':{},'ring-archive-itp-v2':{},'ring-archive-itp-v3':{}};
  for(let n=1;n<=26;n++) drafts['ring-0-'+n]={source:'proof '+n,passed:true,savedProofs:['proof '+n]};
  drafts['ring-1-1']={source:'intro n'};
  const original={drafts,current:'ring-0-8',lastVisits:{ring:'ring-0-8','ring/ITP':'ring-0-13'},
    difficulties:{'ring-0-12':'hard'},matchFilters:{'ring-0-15':true}};
  const next=upgradeIntroProgress(original);
  assert.equal(next.current,'ring-0-10');
  assert.deepEqual(next.lastVisits,{ring:'ring-0-10','ring/ITP':'ring-0-15'});
  assert.deepEqual(next.difficulties,{'ring-0-14':'hard'});
  assert.deepEqual(next.matchFilters,{'ring-0-16':true});
  for(const [from,to] of [[8,10],[12,14],[13,15],[15,16]]) {
    assert.equal(next.drafts['ring-0-'+to],drafts['ring-0-'+from]);
  }
  for(const n of [9,10,11,14,16,17,19,21,23,24]) {
    const id='ring-0-'+n;
    assert.equal(next.drafts['ring-archive-itp-v4'][id],drafts[id]);
  }
  for(const n of [8,9,11,12,13,17,19,21,23,24]) assert.equal(next.drafts['ring-0-'+n],undefined);
  for(const n of [1,2,3,4,5,6,7,18,20,22,25,26]) assert.equal(next.drafts['ring-0-'+n],drafts['ring-0-'+n]);
  assert.equal(next.drafts['ring-1-1'],drafts['ring-1-1']);
  assert.equal(upgradeIntroProgress(next),next);
  localStorage.setItem('lean4bricks.bricks_ringtheory.hints.v3.zh.ring-0-8',JSON.stringify([{text:'旧的连锁推理提示'}]));
  assert.equal(loadHintOverrides('ring-0-8','zh'),null);
  assert.equal(loadHintOverrides('ring-0-10','zh')[0].text,'旧的连锁推理提示');
});

test('the interval control follows a renamed variable and distinguishes the resulting branches',async t=>{
  const root=setup(t,'?level=ring-1-1&lang=zh&mode=blocks');
  const level=levels.find(l=>l.id==='ring-1-1');
  const source=level.fixtures.valid[0].split('interval_cases')[0].trim().replace('intro j','intro t');
  localStorage.setItem(key,JSON.stringify({drafts:{[level.id]:{source}}}));
  const pair=level.initialGoals[2];
  const before={id:'a',context:['t : Nat','hj : 0 < t','hjk : t < 3'],target:'t • (0, 2) ≠ (0, 0)'};
  const cases=[1,2].map(n=>({id:String(n),context:[],target:n+' • (0, 2) ≠ (0, 0)'}));
  const calls=[];
  async function checkProof(_,body) {
    calls.push(body);
    const states=body===source ? [before,pair] : [...cases,pair];
    return {ok:false,incomplete:true,goalStates:states,diagnostics:[],goals:states.map(s=>s.target)};
  }
  mountGame(root,{levels,siteId:site.id,checkProof,appliesCourseHint});
  const waitFor=async fn=>{
    for(let i=0; i<100 && !fn(); i++) await new Promise(resolve=>setTimeout(resolve,10));
    assert.ok(fn());
  };
  const interval=root.querySelector('.palette-entry .interval-variable');
  await waitFor(()=>interval?.value==='t');
  const entry=interval.closest('.palette-entry');
  assert.equal(entry.hidden,false);
  assert.equal(entry.querySelector('.palette-code').textContent,'interval_cases t');
  entry.querySelector('.simp-piece').click();
  const branches=root.querySelector('[data-branch]');
  await waitFor(()=>branches.options[0]?.textContent==='② 第 1 步');
  assert.equal(calls.at(-1),source+'\ninterval_cases t');
  assert.equal(branches.options[1].textContent,'② 第 2 步');
  assert.equal(branches.options[2].textContent,'③ 三倍相等');
  const inactive=root.querySelector('.palette-entry .interval-variable').closest('.palette-entry');
  assert.equal(inactive.hidden,false);
  assert.ok(inactive.querySelector('.palette-piece').disabled);
  assert.equal(inactive.querySelector('.palette-code').textContent,'interval_cases');
});

test('1-2 explains the set, shows all 12 cards and keeps exact open to local facts',t=>{
  const root=setup(t,'?level=ring-1-2&lang=zh&mode=blocks');
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  const level=levels.find(l=>l.id==='ring-1-2');
  const $=s=>root.querySelector(s);
  const book=new Map(level.priorTheorems.map(t=>[t.name,t]));
  const seen=new Set();
  assert.match($('[data-intro]').textContent,/共用乘法单位元/);
  for(const selector of ['select.apply-rule','select[data-theorem=exact]','select.rewrite-rule-select','.have-quick select.have-source']){
    const field=$('[data-palette] '+selector);
    const before=field.value;
    const trigger=field.nextElementSibling;
    const entry=field.closest('.palette-entry');
    const command=entry.querySelector('.palette-code').textContent;
    assert.ok(trigger.matches('button.theorem-trigger:enabled') && !trigger.hidden);
    trigger.click();
    const popup=$('.theorem-picker');
    assert.ok(popup);
    const options=[...popup.querySelectorAll('.theorem-option')];
    let count=0;
    for(const option of options) {
      const name=option.dataset.value.replace(/^rw \[←?\s*|\]$/gu,'');
      const card=book.get(name.split(' ')[0]);
      if(!card) continue;
      option.dispatchEvent(new window.MouseEvent('pointerenter'));
      assert.ok(option.textContent.includes(card.label),name);
      const preview=popup.querySelector('.theorem-preview').textContent;
      for(const text of [card.description,card.given,card.conclusion,card.signature]) assert.ok(preview.includes(text),text);
      assert.equal(field.value,before);
      assert.equal(entry.querySelector('.palette-code').textContent,command);
      count++;
      seen.add(card.name);
    }
    assert.ok(count>0);
    if(selector==='select[data-theorem=exact]') {
      assert.equal(count,4);
      assert.doesNotMatch(options.map(o=>o.textContent).join(' '),/_ _/);
    }
    popup.querySelector('.theorem-close').click();
    assert.equal($('[data-steps] .step-row'),null);
  }
  assert.equal(seen.size,12);
  assert.match($('[data-concepts]').textContent,/⊆ ℂ.*∈.*⇔.*存在整数/);
  assert.doesNotMatch($('[data-palette]').textContent,/coordOne|coordZero/);
  assert.equal($('.apply-location.theorem-native,.rewrite-location.theorem-native,.name-choice.theorem-native'),null);
  assert.match($('[data-inventory-item=coordMul]').textContent,/复数乘法公式.*ac − bd/u);
});

for (const mode of ['blocks','lines','code']) test('1-1 '+mode+' never falls back to the old intro n hint',async t=>{
  const {loadHintOverrides}=await import('../author.js');
  const {localizeLevel}=await import('../i18n/courses/index.js');
  const root=setup(t,'?level=ring-1-1&lang=zh&mode='+mode);
  const original=localizeLevel(levels.find(l=>l.id==='ring-1-1'),null,'zh');
  const old=[
    {trigger:'help',anchor:'stage',kind:'text',text:'两个坐标的加法有什么不同？'},
    {trigger:'help',anchor:'toolbox',kind:'example',text:'intro n',sourcePrefix:''},
  ];
  const key='lean4bricks.bricks_ringtheory.hints.v1.zh.ring-1-1';
  localStorage.setItem(key,JSON.stringify(old));
  const level={...original,defaultHints:original.hints,hints:loadHintOverrides(original.id,'zh')};
  assert.equal(level.hints[1].text,'intro n');
  mountGame(root,{levels:levels.map(l=>l.id===level.id?level:l),siteId:site.id,appliesCourseHint});
  const $=s=>root.querySelector(s);
  if(mode==='code') {
    await import('../ui/vendor/lean-editor.mjs');
    await new Promise(resolve=>setImmediate(resolve));
    assert.ok($('.cm-editor'),'the editor mounted before checking the hint');
  }
  assert.equal($('.hint-card'),null);
  $('[data-help]').click();
  assert.match($('.hint-body').textContent,/正整数/);
  assert.doesNotMatch($('.hint-card').textContent,/intro|积木|点一下|提示 · 示例/);
  $('.operation-toggle').click();
  assert.equal($('.operation-target').dataset.proofOp,'intro');
  assert.match($('.operation-guide').textContent,/在「策略」里找到「引入」积木.*下拉框，选 n.*点一下写着「引入」的积木.*工作区.*证明状态.*n : Nat/u);
  assert.doesNotMatch($('.hint-card').textContent,/intro n|提示 · 示例/);
  assert.equal($('.hint-card code'),null);
  assert.equal(localStorage.getItem(key),JSON.stringify(old));
  assert.equal($('.step-row'),null);
});

for(const [index,op,expected] of [
  [1,'apply',/应用定理.*子环判据.*作用于.*目标/],
  [2,'intro',/引入.*下拉框.*hz.*证明状态/],
  [3,'apply',/应用定理.*子环.*作用于.*目标/],
]) test('World 1 level '+(index+1)+' replaces old example cards without changing the saved draft',async t=>{
  const {localizeLevel}=await import('../i18n/courses/index.js');
  const original=localizeLevel(levels.find(l=>l.id==='ring-1-'+(index+1)),null,'zh');
  const root=setup(t,'?level='+original.id+'&lang=zh&mode=blocks');
  const old=[...original.hints,{trigger:'help',kind:'example',anchor:'toolbox',
    sourcePrefix:'',text:original.fixtures.valid[0].split('\n')[0]}];
  const level={...original,defaultHints:original.hints,hints:old};
  mountGame(root,{levels:levels.map(l=>l.id===level.id?level:l),siteId:site.id,appliesCourseHint});
  const $=s=>root.querySelector(s);
  assert.equal($('.hint-card,.operation-target'),null);
  $('[data-help]').click();
  const idea=$('.hint-body').textContent;
  assert.ok(idea);
  assert.doesNotMatch(idea,/积木|下拉框|提示 · 示例|apply |intro /u);
  assert.equal($('.operation-guide,.operation-target,.hint-card pre'),null);
  $('.operation-toggle').click();
  assert.equal($('.operation-target').dataset.proofOp,op);
  assert.match($('.operation-guide').textContent,expected);
  assert.equal($('.hint-body').textContent,idea);
  $('.locate-operation').click();
  $('.operation-toggle').click();
  assert.equal($('.operation-guide,.operation-target'),null);
  $('[data-help]').click();
  assert.equal($('.hint-card,.step-row'),null);
  assert.equal(level.hints,old);
});

test('new players see rfl, can skip to the ring questions, and can return to their introduction',t=>{
  const root=setup(t,'?lang=zh&mode=blocks');
  const $=s=>root.querySelector(s);
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  assert.equal($('[data-level]').value,'0');
  assert.match($('[data-title]').textContent,/rfl/);
  assert.equal($('[data-new-tactics] .new-tactic').dataset.tacticName,'rfl');
  assert.equal($('.hint-card'),null);
  const visit=(selector,index)=>{
    const field=$(selector);
    field.selectedIndex=index;
    field.dispatchEvent(new Event('change'));
  };
  visit('[data-level]',4);
  assert.equal($('[data-new-tactics] code').textContent,'simp');
  for(const [index,op] of [[7,'exact'],[8,'assumption'],[9,'apply']]) {
    visit('[data-level]',index);
    assert.equal($('[data-new-tactics] .new-tactic').dataset.tacticName,op);
    assert.equal(Boolean($('.palette-entry .apply-rule')),op==='apply');
  }
  visit('[data-level]',11);
  assert.equal($('[data-new-tactics] code').textContent,'use w');
  assert.equal($('.witness-fields input').value,'');
  visit('[data-level]',13);
  assert.equal($('[data-new-tactics] .new-tactic').dataset.tacticName,'obtain');
  assert.equal(root.querySelectorAll('.palette-entry').length,9);
  visit('[data-level]',16);
  assert.equal(root.querySelectorAll('.palette-entry').length,10);
  assert.equal($('[data-new-tactics] .new-tactic'),null);
  visit('[data-world-select]',1);
  assert.equal($('[data-title]').textContent,'直积环中的加法周期');
  visit('[data-world-select]',0);
  assert.equal($('[data-title]').textContent,levels[16].title);
});

test('0-5 shows all three simp rules with their meanings and no automatic operation hint',t=>{
  const root=setup(t,'?level=ring-0-5&lang=zh&mode=blocks');
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  const concepts=root.querySelector('[data-concepts]').textContent;
  assert.match(concepts,/自动证明.*注册.*从里向外.*Nat.add_zero.*n \+ 0.*Nat.zero_add.*0 \+ n.*eq_self.*True.*@\[simp\]/u);
  for(const rule of ['Nat.add_zero','Nat.zero_add','eq_self']) {
    assert.ok(root.querySelector('[data-inventory-item="'+rule+'"]'),rule);
  }
  assert.equal(root.querySelector('.operation-guide,.hint-card'),null);
});
