import {blocksFromSource,serializeSteps} from '../../ui/model.js';
import {enableApplyAt} from '../../runtime/apply-at.js';

// One caption and editor per tactic throughout Ring Theory. Individual
// lessons may add mathematical input fields, allowed facts and subterms.
const titles={
  intro:['引入','Introduce'], intros:['全部引入','Introduce all'],
  apply:['应用定理','Apply a theorem'], exact:['指定依据','Specify proof'],
  assumption:['自动匹配假设','Match assumption'], have:['建立中间结论','Establish a fact'],
  use:['给出','Supply'], obtain:['提取见证','Obtain witnesses'],
  simp:['化简','Simplify'], decide:['核对计算','Check computation'],
  rw:['改写','Rewrite'], rfl:['自反','Reflexivity'], symm:['对称','Symmetry'],
  unfold:['展开定义','Unfold definition'], constructor:['拆分目标','Split goal'],
  contradiction:['推出矛盾','Contradiction'], interval_cases:['区间枚举','Enumerate interval'],
  by_cases:['按排中律分类','Split by cases'], induction:['数学归纳','Induction'],
  clear:['移除已用条件','Clear a hypothesis'],
};

export function tacticLabel(op,language='zh') {
  if(!Object.hasOwn(titles,op)) throw new Error('Unknown Ring Theory tactic: '+op);
  const labels=titles[op];
  return labels[language==='zh'?0:1];
}

export function withTacticBricks(level) {
  enableApplyAt(level);
  // A focused simplification is selected on the simp brick itself.
  level.blocks=level.blocks.filter(block=>!block.code.startsWith('conv '));
  for(const block of level.blocks) {
    const op=block.code.split(' ')[0];
    block.label=tacticLabel(op);
    block.labels={zh:block.label,en:tacticLabel(op,'en')};
    switch(op) {
      case 'simp': {
        const names=(block.args??[]).map(arg=>arg.replace(/^at /u,''));
        Object.assign(block,{code:'simp at {arg}',argumentKind:'location',args:[...new Set(['⊢',...names])]});
        break;
      }
      case 'apply':
        block.args=[...new Set(block.args.map(s=>s.split(' at ')[0]))];
        break;
      case 'rw': block.selectLocation=true; break;
      case 'exact': block.liveFacts=true; break;
      case 'intro': block.argumentKind='name'; break;
      case 'have': block.argumentKind='have'; break;
      case 'interval_cases': block.argumentKind='interval'; block.args=[]; break;
      case 'use': block.argumentKind='witness'; block.args=[]; break;
    }
  }
  if(level.blocks.some(b=>b.argumentKind==='location')) {
    level.tacticSamples={...level.tacticSamples,simp:'simp at h'};
    level.tacticNotes={...level.tacticNotes,simp:[
      '「作用于」选「目标」时，化简当前目标。选假设 h 时，只化简 h。点证明状态中带下划线的式子，可以只化简那一处。',
      'Choose Goal to simplify the goal or a named hypothesis to simplify just that fact. Select an underlined expression to simplify that occurrence.',
    ]};
  }
  return level;
}

// Before 1-2 had a location picker, a single simp-at could cause a whole
// draft to be stored as code. Upgrade only losslessly recognized groups.
export function recoverSimpSteps(saved,levels) {
  const id='ring-1-2';
  const draft=saved?.drafts?.[id];
  if(!Array.isArray(draft?.steps) || !draft.steps.some(s=>s?.kind==='code')) return saved;
  const level=levels.find(l=>l.id===id);
  if(!level) return saved;
  let changed=false;
  const steps=draft.steps.flatMap(step=>{
    if(step?.kind!=='code' || typeof step.text!=='string' || !/^simp at /mu.test(step.text)) return [step];
    const parsed=blocksFromSource(step.text,level.blocks);
    if(!parsed.length || parsed.some(s=>s.kind!=='brick')) return [step];
    changed=true;
    return parsed;
  });
  if(!changed || steps.some(s=>!s) || serializeSteps(steps)!==draft.source) return saved;
  return {...saved,drafts:{...saved.drafts,[id]:{...draft,steps}}};
}
