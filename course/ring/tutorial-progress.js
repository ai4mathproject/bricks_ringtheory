import {revisedPractice} from './practice-progress.js';

// Only identical mathematical tasks carry proof credit to a new URL.
// Read from the original snapshot: 13 moves to 15 while 15 moves to 16.
const moved=new Map([[8,10],[12,14],[13,15],[15,16]]);
const changed=[8,9,10,11,12,13,14,15,16,17,19,21,23,24];
const id=n=>'ring-0-'+n;
const archive='ring-archive-itp-v4';

export function moveTutorials(saved,hadImplicationLesson) {
  if(saved.drafts[archive]) return saved;
  const previous={};
  const drafts={...saved.drafts};
  for(const n of changed) {
    if(!Object.hasOwn(drafts,id(n))) continue;
    if(!moved.has(n)) previous[id(n)]=drafts[id(n)];
    delete drafts[id(n)];
  }
  for(const [from,to] of moved) {
    if(Object.hasOwn(saved.drafts,id(from))) drafts[id(to)]=saved.drafts[id(from)];
  }
  drafts[archive]=previous;
  const destination=key=>{
    if(key===id(8) && !hadImplicationLesson) return key;
    for(const [from,to] of moved) if(key===id(from)) return id(to);
    return key;
  };
  const result={...saved,drafts,current:destination(saved.current)};
  if(saved.lastVisits) result.lastVisits=Object.fromEntries(
    Object.entries(saved.lastVisits).map(([key,value])=>[key,destination(value)]));
  for(const setting of ['difficulties','matchFilters']) {
    if(!saved[setting]) continue;
    const updated={...saved[setting]};
    for(const n of changed) delete updated[id(n)];
    for(const [from,to] of moved) {
      if(Object.hasOwn(saved[setting],id(from))) updated[id(to)]=saved[setting][id(from)];
    }
    result[setting]=updated;
  }
  return result;
}

// Retain custom teacher hints alongside their original exercise, without
// rewriting or deleting local keys belonging to superseded lessons.
export function hintStorageKey(level) {
  if(revisedPractice(level))return ['v2',level];
  for(const [from,to] of moved) {
    if(id(to)===level) return [from===8?'v3':'v2',id(from)];
  }
  if(level===id(8)) return ['v5',level];
  if(changed.some(n=>id(n)===level)) return ['v4',level];
  if(level===id(7)) return ['v3',level];
  return [level.startsWith('ring-0-')?'v2':'v1',level];
}
