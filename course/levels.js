import {ringLevels} from './ring/index.js';
import {showIntro} from './ring/graph.js';
import {moveTutorials} from './ring/tutorial-progress.js';

export const levels=ringLevels;

export function visibleURL(href) {
  const url=new URL(href);
  if (!showIntro) {
    if (/^ring-0-\d+$/u.test(url.searchParams.get('level'))) {
      url.searchParams.set('level',levels[0].id);
      url.searchParams.delete('ref');
      url.searchParams.delete('difficulty');
    }
    if (url.searchParams.get('world')==='ring-0') url.searchParams.set('world','ring-1');
  }
  return url.href;
}

// A reused URL can point to a different exercise. Keep replaced drafts
// under dormant keys that survive normal saves, including old solutions.
const replacedTutorials=[
  ['ring-archive-itp-v1',[1,2,3,4,5]],
  ['ring-archive-itp-v2',[7]],
  ['ring-archive-itp-v3',[8]],
];
export function upgradeIntroProgress(saved={}) {
  if(!showIntro) return saved;
  let result=saved;
  for(const [key,numbers] of replacedTutorials) {
    if(result?.drafts?.[key]) continue;
    const drafts={...result?.drafts};
    const previous={};
    for(const number of numbers) {
      const id='ring-0-'+number;
      if(!Object.hasOwn(drafts,id)) continue;
      previous[id]=drafts[id];
      delete drafts[id];
    }
    drafts[key]=previous;
    // Only the original five tutorials moved. Keep later replacements open at their original URLs.
    const reset=key==='ring-archive-itp-v1' && /^ring-0-[1-5]$/u.test(result?.current);
    result={...result,current:reset?levels[0].id:result?.current,drafts};
  }
  return moveTutorials(result,Boolean(saved?.drafts?.['ring-archive-itp-v3']));
}
