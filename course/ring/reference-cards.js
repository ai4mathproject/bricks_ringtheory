// A declaration has one Lean signature. Each locale adds a mathematical
// title, a justification and the hypotheses and conclusion shown on hover.
export function nameRules(level,translations) {
  for (const lang of ['zh','en']) {
    const page=level.courseText[lang];
    page.priorTheorems=level.priorTheorems.map(rule=>{
      const info=translations[lang][rule.name];
      if(!info) throw new Error('Missing theorem card for '+level.id+' '+rule.name+' '+lang);
      return {...rule,...info,descriptionLang:lang};
    });
    page.ruleLabels=Object.fromEntries(page.priorTheorems.map(rule=>[rule.name,rule.label]));
    page.rewriteLabels=Object.fromEntries(Object.keys(level.rewriteLabels||{}).map(name=>[name,page.ruleLabels[name]]));
  }
  const {priorTheorems,ruleLabels,rewriteLabels}=level.courseText.zh;
  Object.assign(level,{priorTheorems,ruleLabels,rewriteLabels});
}

export function addReference(level,name,type) {
  const signature=name+' : '+type;
  if(!level.priorTheorems.some(r=>r.name===name))level.priorTheorems.push({name,signature,declaration:signature});
}

export function cards(group,entries) {
  const select=(item,i)=>Array.isArray(item)?item[i]:item;
  const result={zh:{},en:{}};
  for(const [key,[label,description,given,conclusion,category=group]] of Object.entries(entries)){
    for(const [i,lang] of ['zh','en'].entries()){
      result[lang][key]={label:select(label,i),description:select(description,i),
        given:select(given,i),conclusion:select(conclusion,i),group:select(category,i)};
    }
  }
  return result;
}

export const logic=['逻辑规则','Logic'];
export const conjunction=[
  ['分别证明两项','Prove both statements'],
  ['合取 P ∧ Q 要求 P 和 Q 同时成立。两个条件都要验证。','A conjunction holds when both constituent statements hold.'],
  ['有 P 的证明和 Q 的证明','A proof of P and a proof of Q'],'P ∧ Q',logic,
];
