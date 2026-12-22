import {ringLevels} from './ring/index.js';
import {showIntro} from './ring/graph.js';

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

// The former five tutorials used the same public URLs for different
// challenges. Preserve their drafts under a dormant key that the studio
// retains across saves, without granting credit on the new exercises.
export function upgradeIntroProgress(saved={}) {
  const key='ring-archive-itp-v1';
  if(!showIntro || saved?.drafts?.[key]) return saved;
  const drafts={...saved?.drafts};
  const previous={};
  for(let i=1;i<=5;i++) {
    const id='ring-0-'+i;
    if(!Object.hasOwn(drafts,id)) continue;
    previous[id]=drafts[id];
    delete drafts[id];
  }
  drafts[key]=previous;
  const current=/^ring-0-[1-5]$/u.test(saved?.current)?levels[0].id:saved?.current;
  return {...saved,current,drafts};
}
