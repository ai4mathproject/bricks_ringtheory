import assert from 'node:assert/strict';
import test from 'node:test';
import {JSDOM} from 'jsdom';
import {levels} from '../course/levels.js';
import {mountGame} from '../ui/game.js';
import {appliesCourseHint} from '../i18n/courses/index.js';
import {readFileSync} from 'node:fs';

const site=JSON.parse(readFileSync(new URL('../game.json',import.meta.url),'utf8'));
const key='lean4bricks.'+site.id+'.v1';

function setup(t,url) {
  const dom=new JSDOM('<main></main>',{url:'https://example.test/'+url,pretendToBeVisual:true});
  const w=dom.window;
  for (const name of ['window','document','localStorage','location','history','navigator','HTMLElement',
    'Node','Event','CustomEvent','MutationObserver','requestAnimationFrame','cancelAnimationFrame','getComputedStyle']) {
    const before=Object.getOwnPropertyDescriptor(globalThis,name);
    Object.defineProperty(globalThis,name,{value:w[name],configurable:true});
    t.after(()=>before ? Object.defineProperty(globalThis,name,before) : delete globalThis[name]);
  }
  t.after(()=>w.close());
  return w.document.querySelector('main');
}

test('a fresh Ring Theory session starts in World 0 with an isolated save and six worlds',t=>{
  const root=setup(t,'?lang=zh');
  localStorage.setItem('lean4game.natural-number-bricks.v1','{"current":"ring-1-1"}');
  mountGame(root,{levels,siteId:site.id,appliesCourseHint});
  assert.equal(root.querySelector('.identity strong').textContent,'Ring Theory');
  assert.equal(root.querySelector('[data-game]'),null);
  assert.equal(root.querySelector('[data-world-select]').options.length,6);
  assert.equal(root.querySelector('[data-level]').options.length,5);
  assert.equal(JSON.parse(localStorage.getItem(key)).current,'ring-0-1');
  assert.equal(localStorage.getItem('lean4game.natural-number-bricks.v1'),'{"current":"ring-1-1"}');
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
  entry.querySelector('.palette-piece').dispatchEvent(new Event('click',{bubbles:true}));
  const branches=root.querySelector('[data-branch]');
  await waitFor(()=>branches.options[0]?.textContent==='② 第 1 步');
  assert.equal(calls.at(-1),source+'\ninterval_cases t');
  assert.equal(branches.options[1].textContent,'② 第 2 步');
  assert.equal(branches.options[2].textContent,'③ 三倍相等');
  assert.equal(root.querySelector('.palette-entry .interval-variable').closest('.palette-entry').hidden,true);
});
