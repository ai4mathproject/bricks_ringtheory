import assert from 'node:assert/strict';
import test from 'node:test';
import {levels} from '../course/levels.js';
import {localizeLevel} from '../i18n/courses/index.js';
import {levelReference} from '../ui/reference/index.js';

test('each theorem has the same formula, full conditions, conclusion and explanation in both languages',()=>{
  for(const [index,level] of levels.entries()) {
    const names=level.priorTheorems.map(t=>t.name);
    assert.equal(new Set(names).size,names.length,level.id);
    for(const lang of ['zh','en']){
      const page=localizeLevel(level,null,lang);
      const ref=levelReference(page,levels,null,lang,{structure:{}});
      assert.deepEqual(ref.theorems.map(r=>r.name),names);
      assert.equal(new Set(ref.theorems.map(r=>r.label)).size,names.length,level.id);
      for(const [i,r] of ref.theorems.entries()) {
        const key=[level.id,lang,r.name].join(' ');
        for(const field of ['label','group','given','conclusion','description','signature'])assert.ok(r[field]?.trim(),key+' '+field);
        assert.notEqual(r.label,r.name,key);
        assert.equal(page.ruleLabels[r.name],r.label,key);
        assert.equal(level.priorTheorems[i].signature,r.signature,key);
        assert.equal(r.descriptionLang,lang,key);
        const content=[r.description,r.given,r.conclusion].join(' ');
        if(lang==='en')assert.doesNotMatch(content,/\p{Script=Han}/u,key);
        if(lang==='zh')assert.doesNotMatch(content,/点「|积木|下拉框|下一步|\b(rw|exact|apply|intro|intros)\b/u,key);
        if(r.origin) assert.ok(levels.slice(0,index).some(l=>l.id===r.origin),key);
      }
    }
  }
});

test('all exam picker options point to a live local fact or a theorem card',()=>{
  for(const level of levels.filter(l=>!l.id.startsWith('ring-0-'))){
    const names=new Set(level.priorTheorems.map(t=>t.name));
    for(const block of level.blocks) {
      const op=block.code.split(' ')[0];
      if(!['apply','exact','rw','have'].includes(op))continue;
      for(const arg of op==='have'?block.bookFacts||[]:block.args||[]) {
        const rule=arg.replace(/^\[←?\s*|\]$/gu,'').split(' ')[0];
        assert.ok(names.has(rule),level.id+' '+op+' '+arg);
      }
      if(op==='have')assert.deepEqual(block.args,[],level.id+' has a prefilled specialization');
    }
  }
});

test('the walkthrough follows the same fresh names as the case and unpacking controls',()=>{
  const lookup=id=>levels.find(l=>l.id==='ring-'+id);
  const cases=[
    ['2-1','n = 0 ∨ Prime n',['n : Nat','hz : PrimeIdeal (n ℤ)'],'by_cases hz1 : n = 0'],
    ['2-1','PrimeIdeal (n ℤ)',['n : Nat','hp : n = 0 ∨ Prime n'],'rcases hp with hz | hp1'],
    ['5-1','∃ q, f = m * q',['m f : P','q : ∃ q r, f = m * q + r ∧ (r ≠ 0 → deg r < deg m)'],'obtain ⟨q1, r, he, hr⟩ := q'],
  ];
  for(const [id,target,context,command] of cases){
    for(const lang of ['zh','en']){
      const help=lookup(id).stepHelp({target,context},lang);
      assert.equal(help.operation.command,command);
      assert.ok(help.operation.steps.join(' ').includes(command.match(/\w+1/u)[0]));
    }
  }
});
