export const worldGraphs = {
  ring: {
    width: 180,
    nodes: {
      'ring-0':[240,0], 'ring-1':[240,1], 'ring-2':[240,2],
      'ring-3':[128,3], 'ring-4':[352,3], 'ring-5':[352,4],
    },
    edges:[['ring-0','ring-1'],['ring-1','ring-2'],['ring-2','ring-3'],
      ['ring-2','ring-4'],['ring-4','ring-5']],
  },

};

export function connections(graph, id) {
  return {
    before: graph.edges.filter(([, target]) => target === id).map(([from]) => from),
    after: graph.edges.filter(([source]) => source === id).map(([, to]) => to),
  };
}

// References are to rules explicitly named in the playable sample solution.
// Prioritize an earlier introduction in the same world, then the nearest
// prerequisite world. These links explain one proof, not a gate on other proofs.
export function solutionReferences(graph, worlds, levels) {
  const introductions = new Map();
  for (const world of worlds) {
    for (const entry of world.entries) {
      const level = levels[entry.index];
      const rules = level.authoredCourse
        ? (level.authoredCourse.library?.theorems || []).filter(f => f.origin === entry.id).map(f => f.name || f.id)
        : level.provedTheorem ? [level.provedTheorem.name] : [];
      for (const rule of rules) {
        if (!introductions.has(rule)) introductions.set(rule, []);
        introductions.get(rule).push({ world, entry });
      }
    }
  }
  const all = new Map();
  for (const world of worlds) {
    const distance = new Map([[world.id, 0]]);
    const queue = [world.id];
    for (const id of queue) {
      for (const parent of connections(graph, id).before) {
        if (distance.has(parent)) continue;
        distance.set(parent, distance.get(id) + 1);
        queue.push(parent);
      }
    }
    for (const entry of world.entries) {
      const source = levels[entry.index].fixtures?.valid?.[0] || '';
      const references = new Map();
      for (const name of new Set(source.match(/[A-Za-z_][A-Za-z_0-9']*/g))) {
        const candidates = (introductions.get(name) || []).filter(origin =>
          distance.has(origin.world.id) && (origin.world !== world || origin.entry.number < entry.number));
        candidates.sort((a,b) => distance.get(a.world.id) - distance.get(b.world.id) || b.entry.number - a.entry.number);
        const origin = candidates[0];
        if (!origin) continue;
        if (!references.has(origin.entry.id)) references.set(origin.entry.id, {
          id: origin.entry.id, index: origin.entry.index, title: origin.entry.title, world: origin.world.title, rules: [],
        });
        references.get(origin.entry.id).rules.push(name);
      }
      all.set(entry.id, [...references.values()]);
    }
  }
  return all;
}

// Geometry is expressed in a 480-unit-wide board, with one 72-unit row
// per dependency layer. Tall bypass edges run outside the intervening nodes.
export function edgePath(graph, [from, to, side]) {
  const [x, layer] = graph.nodes[from], [u, targetLayer] = graph.nodes[to];
  if (side) {
    const direction = side === 'left' ? -1 : 1;
    const rail = side === 'left' ? 7 : 477;
    return 'M ' + (x + direction * graph.width / 2) + ' ' + (layer * 72 + 28)
      + ' H ' + rail + ' V ' + (targetLayer * 72 + 28)
      + ' H ' + (u + direction * (graph.width / 2 + 1));
  }
  const y = layer * 72 + 50, v = targetLayer * 72 + 4;
  const mid = (y + v) / 2;
  return 'M ' + x + ' ' + y + ' C ' + x + ' ' + mid + ' ' + u + ' ' + mid + ' ' + u + ' ' + v;
}
