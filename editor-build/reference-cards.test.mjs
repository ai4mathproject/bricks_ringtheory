import test from 'node:test';
import assert from 'node:assert/strict';
import {setup,site} from './game-fixture.mjs';
import {levels} from '../course/levels.js';
import {mountGame} from '../ui/game.js';
import {configureUI} from '../i18n/ui.js';
import {appliesCourseHint,localizeLevel} from '../i18n/courses/index.js';

for(const lang of ['zh','en']) {
  const localized=levels.map(level=>localizeLevel(level,null,lang));
  for(const level of localized.filter(l=>l.priorTheorems.length)) {
    test(lang+' '+level.id+' · theorem inventory and previews keep the same mathematics',t=>{
      const root=setup(t,'?level='+level.id+'&lang='+lang+'&mode=blocks&difficulty=hard');
      configureUI(lang);
      t.after(()=>configureUI('zh'));
      mountGame(root,{levels:localized,siteId:site.id,appliesCourseHint});
      const book=new Map(level.priorTheorems.map(r=>[r.name,r]));
      for(const r of book.values()){
        const item=root.querySelector('[data-tool-page=theorems] [data-inventory-item="'+r.name+'"]');
        assert.ok(item,r.name);
        for(const text of [r.label,r.given,r.conclusion,r.description,r.declaration||r.signature])assert.ok(item.textContent.includes(text),r.name+' missing '+text);
      }
      const controls=root.querySelectorAll('[data-palette] :is(select.apply-rule,select[data-theorem=exact],select.rewrite-rule-select,select.have-source)');
      for(const field of controls){
        const trigger=field.nextElementSibling;
        if(!trigger?.matches('button.theorem-trigger:enabled') || trigger.closest('[hidden]'))continue;
        const before=field.value;
        trigger.click();
        const popup=root.querySelector('dialog.theorem-picker[open]');
        assert.ok(popup);
        for(const item of popup.querySelectorAll('.theorem-option')){
          const name=item.dataset.value.replace(/^rw \[←?\s*|\]$/gu,'').split(' ')[0];
          if(!book.has(name))continue;
          const r=book.get(name);
          item.dispatchEvent(new window.MouseEvent('pointerenter'));
          const peek=popup.querySelector('.theorem-preview');
          for(const text of [r.label,r.description,r.given,r.conclusion,r.signature])assert.ok(peek.textContent.includes(text),r.name+' missing '+text);
          assert.equal(field.value,before);
        }
        popup.querySelector('.theorem-close').click();
      }
      assert.equal(root.querySelector('.step-row,.hint-card,.operation-target'),null);
    });
  }
}
