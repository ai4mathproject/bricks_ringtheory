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
