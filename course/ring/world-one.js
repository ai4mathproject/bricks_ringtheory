import {controls,replaceExamples} from './walkthrough.js';
import {bindings} from '../../ui/rewrite-scope.js';

// The proof state contains just the reading. The mathematical hint and the
// control walkthrough are revealed separately, both on request.
export function move(label,text,zh,en,example) {
  return {label,text,zh,en,example};
}
export function firstName(target) {
  return /^∀\s*\(?\s*([^\s,:]+)/u.exec(target)?.[1];
}

export function prepare(level,{setup,goals,read,explain,rules,rewrites,en,conclusion,walkthrough}) {
  const book=level.priorTheorems.map(r=>r.name);
  level.referenceBindings=[...setup,...book];
  level.simpleByDefault=true;
  level.ruleLabels=rules;
  level.rewriteLabels=rewrites;
  level.tacticSamples={apply:'apply h',exact:'exact h',intro:'intro x',rw:'rw [e]',have:'have hx := h x'};
  level.initialGoals=goals.map(([name,target,more=[]])=>({
    id:name,name,target,context:[...level.context,...more],
  }));
  const block=op=>level.blocks.find(b=>b.code===op+' {arg}');
  // No arguments from a specific proof branch should be offered elsewhere.
  block('have').args=[];
  block('apply').args=[...new Set(block('apply').args.map(s=>s.split(' at ')[0]))];
  block('exact').args=block('exact').args.filter(n=>book.includes(n));
  block('exact').liveFacts=true;
  block('rw').args=Object.keys(rewrites).map(key=>'['+key+']');
  for(const b of level.blocks) {
    const label={assumption:'自动匹配假设',contradiction:'推出矛盾',exact:'指定依据'}[b.code.split(' ')[0]];
    if(typeof label==='string') {
      b.label=label;
      b.labels={zh:label,en:{assumption:'Match assumption',contradiction:'Contradiction',exact:'Specify proof'}[b.code.split(' ')[0]]};
    }
  }
  const original=level.guide.explainBinding;
  level.guide.explainBinding=row=>explain(row) || original(row);
  level.guide.describe=(target,context='')=>{
    const state=read(target.replace(/\s+/gu,' ').trim(),bindings(context.split('\n')));
    if(!state) return null;
    return {label:state.label,text:state.text};
  };
  replaceExamples(level);
  level.stepHelp=({target,context},lang)=>{
    const goal=target.replace(/\s+/gu,' ').trim();
    const facts=bindings(context);
    const state=read(goal,facts);
    if (!state) return null;
    const operation=walkthrough(state,goal,facts,controls(level,lang));
    return {operation,reason:lang==='zh'?state.zh||state.text:state.en||'Read the current goal and the local facts.',
      example:state.example};
  };
  level.definitionsEn=en.map(([label,signature,description],i)=>{
    const def=level.guide.definitions[i];
    return {...def,label,signature:def.id+' : '+signature,description,origin:level.id};
  });
  level.conclusion=level.courseText.zh.conclusion=conclusion[0];
  level.courseText.en.conclusion=conclusion[1];
  return level;
}
