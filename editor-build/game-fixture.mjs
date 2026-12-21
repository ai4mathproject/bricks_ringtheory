import {JSDOM} from 'jsdom';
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

export {setup,site,key};
