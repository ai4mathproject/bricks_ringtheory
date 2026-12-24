// The questions keep their mathematical meaning and URLs. The signatures
// and local names of the old proofs no longer match their new statements.
const key='ring-archive-practice-v1';
export const revisedPractice=id=>/^ring-[2-5]-[1-4]$/u.test(id);

export function upgradePracticeProgress(saved={}) {
  if(Object.hasOwn(saved?.drafts??{},key))return saved;
  const drafts={...saved?.drafts};
  const archive={};
  for(const [id,draft] of Object.entries(drafts)){
    if(!revisedPractice(id))continue;
    archive[id]=draft;
    drafts[id]={source:'',steps:[],mode:draft?.mode||'blocks',passed:draft?.passed===true};
  }
  // Unknown draft keys are preserved verbatim by the editor's save path.
  drafts[key]=archive;
  return {...saved,drafts};
}

export function previousProofs(saved,id) {
  if(!revisedPractice(id))return [];
  const draft=saved?.drafts?.[key]?.[id];
  if(!draft)return [];
  const attempts=Array.isArray(draft.savedProofs)?draft.savedProofs:[];
  const sources=[draft.source,...attempts].filter(s=>typeof s==='string'&&s.trim());
  return [...new Set(sources)];
}
