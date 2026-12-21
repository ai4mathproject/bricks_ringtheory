import { theoremBinders } from '../ui/theorem-binders.js';

const labels = {
  apply: '应用定理', cases: '分情况', constructor: '构造目标', decide: '用判定算法',
  left: '选择左侧', right: '选择右侧', exact: '恰好就是', have: '建立中间结论', intro: '引入假设', obtain: '提取见证',
  refine: '搭建证明项', rfl: '自反', rw: '改写', simp: '化简', symm: '对称',
  change: '展开目标', show: '展开目标', funext: '逐点证明', omega: '整数推理',
  rcases: '拆开条件', use: '给出见证', subst: '代入等式',
};

function palette(steps, options = {}) {
  const commands = new Set(steps);
  for (const [op, args] of Object.entries(options)) {
    for (const arg of args) {
      commands.add(op === 'rw' ? 'rw [' + arg + ']' : [op, arg].filter(Boolean).join(' '));
    }
  }
  const blocks = new Map();
  for (const line of [...commands].sort()) {
    const [op, ...rest] = line.split(' ');
    const argument = rest.join(' ');
    const code = argument ? op + ' {arg}' : op;
    if (!blocks.has(code)) blocks.set(code, {
      id: 'algebra-' + op + (argument ? '-arg' : ''), label: labels[op] ?? op, code,
      ...(argument ? {args: []} : {}),
    });
    if (argument) blocks.get(code).args.push(argument);
  }
  return [...blocks.values()];
}

const courseTitle = ['Ring Theory','Ring Theory'];

export function buildWorld({ id, title, description, prelude = '', uses = [], afterUses = '', lessons }) {
  const imported = [prelude, ...uses.map(fact => fact.source), afterUses].filter(Boolean).join('\n\n');
  const chapterFacts = [];
  return lessons.map((lesson, index) => {
    const levelId = id + '-' + (lesson.number ?? index + 1);
    const signature = [lesson.binders, ':', lesson.goal].filter(Boolean).join(' ');
    const body = lesson.steps.join('\n');
    const librarySource = [prelude, afterUses, lesson.prelude].filter(Boolean).join('\n\n');
    const stepHints = lesson.steps.map((step, n) => ({
      trigger: 'help', anchor: 'toolbox', kind: 'example',
      text: step, sourcePrefix: lesson.steps.slice(0, n).join('\n'),
    })).filter(h=>!h.text.startsWith('use '));
    const courseText = {};
    for (const [i, lang] of ['zh', 'en'].entries()) {
      courseText[lang] = {
        courseTitle: courseTitle[i], worldTitle: title[i], worldDescription: description[i],
        title: lesson.title[i], intro: lesson.intro[i], conclusion: lesson.takeaway[i],
        hints: [
          {trigger: 'help', anchor: 'stage', kind: 'text', text: lesson.hint[i]},
          ...stepHints,
        ],
      };
    }
    const theoremHeader = 'theorem brickChallenge ' + signature + ' := by';
    const declaration = lesson.name && lesson.name + ' ' + signature;
    const provedTheorem = declaration && {
      name: lesson.name, declaration, signature: declaration, origin: levelId,
      source: 'theorem ' + declaration + ' := by\n' + lesson.steps.map(s => '  ' + s).join('\n'),
    };
    const level = {
      id: levelId, gameId: 'ring', gameTitle: courseTitle[0], world: title[0],
      courseText, ...courseText.zh, courseLocale: 'zh', context: theoremBinders(theoremHeader),
      statement: lesson.goal, theoremHeader, blocks: palette(lesson.steps, lesson.options),
      prelude: [imported, ...chapterFacts.map(fact => fact.source), lesson.prelude].filter(Boolean).join('\n\n'),
      fixtures: {valid: [body], invalid: [...new Set(['skip', ...(lesson.invalid ?? [])])]},
      priorTheorems: [...uses, ...chapterFacts], librarySource, provedTheorem,
    };
    if (provedTheorem) chapterFacts.push(provedTheorem);
    return level;
  });
}
