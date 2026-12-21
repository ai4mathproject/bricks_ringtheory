// A single switch controls the public catalog, graph and legacy links.
// Intro IDs stay stable so their local drafts survive an exam-only release.
export const showIntro=false;

export function graphFor(includeIntro) {
  const start=includeIntro?1:0;
  return {
    width:180,
    nodes:{
      ...(includeIntro ? {'ring-0':[240,0]} : {}),
      'ring-1':[240,start], 'ring-2':[240,start+1],
      'ring-3':[128,start+2], 'ring-4':[352,start+2], 'ring-5':[352,start+3],
    },
    edges:[...(includeIntro?[['ring-0','ring-1']]:[]),
      ['ring-1','ring-2'],['ring-2','ring-3'],['ring-2','ring-4'],['ring-4','ring-5']],
  };
}
export const worldGraph=graphFor(showIntro);
