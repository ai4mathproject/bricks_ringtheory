export const worldGraph = {
  width: 180,
  nodes: {
    'ring-0':[240,0], 'ring-1':[240,1], 'ring-2':[240,2],
    'ring-3':[128,3], 'ring-4':[352,3], 'ring-5':[352,4],
  },
  edges:[['ring-0','ring-1'],['ring-1','ring-2'],['ring-2','ring-3'],
    ['ring-2','ring-4'],['ring-4','ring-5']],
};
