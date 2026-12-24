// Book declarations are explicit premises of a Lean theorem. A result proved
// in the level's prelude is displayed on the same shelf, never assumed again.
import {buildWorld} from '../../world.js';
import {worldGraph} from '../graph.js';
import {withTacticBricks} from '../tactics.js';
import {createWitnessEditor} from '../witness-editor.js';
import {enableIntros} from '../../../runtime/intros.js';
import {useTactic} from '../../../runtime/use.js';
import {induction} from '../lesson.js';
import {bindings,practiceContext} from '../../../ui/rewrite-scope.js';
import {theoremBinders} from '../../../ui/theorem-binders.js';
import {readPattern,patternStep,freshPatternNames} from '../../../ui/pattern-input.js';
import {witnessField} from '../../../ui/witness-types.js';
import {controls,replaceExamples} from '../walkthrough.js';
import {words} from '../../../ui/lean-words.js';

const chapters={
  2:['理想与商环','Ideals and quotients','素理想、极大理想及商环。','Prime ideals, maximal ideals and quotient rings.'],
  3:['同态与模','Homomorphisms and modules','核、像与单模。','Kernels, images and simple modules.'],
  4:['多项式与有限域','Polynomials and finite fields','不可约性、商域与多项式的根。','Irreducibility, quotient fields and roots.'],
  5:['域扩张与自同构','Extensions and automorphisms','极小多项式、扩张次数与自同构。','Minimal polynomials, extension degrees and automorphisms.'],
};
export const compact=text=>text.replace(/\s+/gu,'').replace(/¬([\p{L}\p{N}_']+)∈/gu,'$1∉');
export const clean=text=>text.replace(/\s+/gu,' ').trim();
export const def=(label,en,zhText,enText,note=zhText,explanation=enText)=>({label,en,zhText,enText,note,explanation});
export function fact(name,type,label,en,description,translation,given,conclusion,options={}) {
  return {name,type,label,en,description,translation,given,conclusion,...options};
}

function card(r,lang) {
  const zh=lang==='zh';
  const text=x=>Array.isArray(x)?x[zh?0:1]:x;
  const signature=r.name+' : '+r.type;
  return {name:r.name,signature,declaration:signature,label:zh?r.label:r.en,
    description:zh?r.description:r.translation,descriptionLang:lang,
    group:r.origin?(zh?'前关结论':'Previous results'):r.proved?(zh?'已证引理':'Proved lemmas'):(zh?'课本定理与定义':'Theorems and definitions'),
    given:text(r.given),conclusion:text(r.conclusion),...(r.origin?{origin:'ring-'+r.origin}:{})};
}

// Branch controls consume a live local hypothesis. Suggested names only
// describe new binders and are always editable, including on saved rows.
export function unpack(source,names,kind='tuple') {
  return {source,names:names.split(' '),kind};
}
export function splitOptions(facts,match) {
  const out=[];
  for(const [source,type] of facts) {
    const item=match(source,compact(type),type);
    if(item) out.push(...(Array.isArray(item)?item:[item]));
  }
  return out;
}
export const either=(source,names)=>unpack(source,names,'or');
export const testCase=(source,name='h')=>unpack(source,name,'test');
export const fresh=(facts,base)=>freshPatternNames([base],facts)[0];

function menu(spec) {
  const names=spec.book.map(c=>c.name);
  const apply=spec.apply??names, exact=spec.exact??names;
  const blocks=[];
  function add(op,args,extra={}) {
    const id='ring-'+op;
    blocks.push({id,code:op+(args?' {arg}':''),...(args?{args}:{}),...extra});
  }
  add('intro',Array.from(new Set([...(spec.names||[]),'h','h1','h2','x','hx','a','ha'])));
  add('intros');
  add('exact',exact);
  add('assumption');
  add('apply',apply,{liveFacts:true});
  add('rw',(spec.rw??[]).map(name=>'['+name+']'));
  if(spec.simp) add('simp',undefined,spec.simp===true?{}:{simpExpressions:spec.simp});
  if(spec.use) add('use',[],{witnessType:spec.use,...spec.witness});
  if(spec.have) add('have',[],{bookFacts:spec.have});
  for(const op of ['obtain','rcases','by_cases']) {
    const fn=spec[op];
    if(fn) add(op,[],{argumentKind:'pattern',patterns:({facts,target})=>fn(facts,compact(target||''))});
  }
  if(spec.unfold) add('unfold',spec.unfold);
  if(spec.induct) add('induction',spec.induct,{code:'induction {arg} with k ih'});
  if(spec.clear) add('clear',spec.clear);
  if(spec.cases) add('cases',spec.cases);
  for(const op of ['constructor','symm','rfl',...(spec.tools??[])]) add(op);
  return blocks;
}

function splitHeader(goals) {
  return goals.length===1?'':'refine ⟨'+goals.map(g=>'?'+g[0]).join(', ')+'⟩';
}

function stateFor(level,target,context,name) {
  const rows=practiceContext(level,context);
  const facts=bindings(rows);
  const types=[...facts].map(([key,val])=>[key,compact(val)]);
  const find=type=>types.find(([,t])=>t===compact(type))?.[0];
  const vars=type=>types.filter(([,t])=>t===compact(type)).map(([n])=>n);
  const like=pattern=>types.find(([,t])=>pattern.test(t))?.[0];
  const match=(pat)=>types.map(([key,t])=>[key,pat.exec(t)]).find(([,m])=>m) || [];
  return {target:clean(target),key:compact(target),name,rows,facts,types,find,vars,like,match,
    has:type=>!!find(type),fresh:base=>fresh(facts,base)};
}

// Keep the goal reading declarative. Only the two requested layers expose
// the mathematical suggestion, then the actual controls in the current mode.
export function move(label,text,zh,en,cmd) {
  return {label,text,zh,en,cmd};
}

function walk(level,state,language,context) {
  const {say,guide,standard,click,tap}=controls(level,language);
  const command=state.cmd;
  if(!command || command==='undo') return {op:'undo'};
  const [op,...args]=command.split(' ');
  const arg=args.join(' ');
  const block=level.blocks.find(b=>b.code.split(' ')[0]===op);
  if(!block) throw new Error(level.id+' has no '+op+' for '+command);
  if(block.argumentKind==='pattern') {
    const pattern=readPattern(op,arg);
    const {source,kind}=pattern;
    const facts=bindings(practiceContext(level,context.context));
    const names=freshPatternNames(pattern.names,facts);
    const choice=patternStep(block,pattern,names,facts);
    const branch=op==='by_cases' ? say('两个分支分别增加 '+names[0]+' : '+source+' 和 '+names[0]+' : ¬('+source+')。先完成肯定分支，再处理否定分支。',
      'The cases add '+source+' and its negation. Complete the positive case first.') :
      kind==='or'?say('在「目标」中检查各个分支，每个分支只假设析取中的一项。','Each branch assumes one alternative.'):
      say('在「证明状态」里找到新出现的 '+names.join('、')+'，核对各自的含义。','Check the new entries '+names.join(', ')+' in the proof state.');
    const noun=op==='by_cases'?say('命题','Proposition'):say('条件','Fact');
    const fields=names.join('、');
    return guide(op,choice.text,
      say('在「策略」中找到「{'+op+'}」，点「'+noun+'」下拉框，选 '+source+'。',
        'In Tactics, open '+noun+' on {'+op+'} and select '+source+'.'),
      say('在「取名」栏依次填入 '+fields+'。已有合适的名字可以保留。点「{'+op+'}」积木。',
        'Enter '+names.join(', ')+' under Names or keep the suggested names. Click {'+op+'}.'),
      branch);
  }
  if(op==='use') {
    const {caption,type}=witnessField(context.target,block,say);
    return guide(op,null,
      say('在「策略」中找到「{use}」，点「'+caption+'」输入框。','Under {use}, click the “'+caption+'” field.'),
      block.integerPair&&Array.isArray(type)?say('依次填一次项系数和常数项，用逗号分隔。乘号写 *。再点「{use}」，核对两个式子。','Enter the linear and constant coefficients, separated by a comma. Write * for multiplication. Click {use} and check both expressions.'):
      block.numericAnswer&&type==='Nat'?say('填入你算出的自然数，再点「{use}」。检查代入后需要证明的条件。','Enter the natural number you calculated and click {use}. Check the resulting condition.'):
      block.binaryTriple?say('依次填二次项、一次项、常数项的系数，用逗号分隔，再点「{use}」。','Enter the quadratic, linear and constant coefficients separated by commas, then click {use}.'):
      say('填入你选的数或表达式，再点「{use}」积木。核对代入后需要证明的条件。','Enter your own expression and click {use}. Check the resulting condition.'));
  }
  if(op==='have') {
    const [name,rhs]=arg.split(' := ');
    const [source,...values]=words(rhs);
    const labels=level.courseText[language].ruleLabels;
    const title=labels[source] || source;
    const inputs=values.map(v=>Object.hasOwn(labels,v)?v+'（'+labels[v]+'）':v);
    return guide(op,null,
      say('在「策略」的「{have}」积木中，点「取名」框，填 '+name+'。','Under {have}, enter '+name+' in Name.'),
      say('点「依据」，在浮窗中选「'+title+'」。','Open Fact and choose “'+title+'”.')+tap,
      (values.length?say('在'+(values.length===1?'「代入」框':'各参数框中依次')+'填 '+inputs.join('、')+'。','Enter '+inputs.join(', ')+' in the input fields. '):'')+
        say('点「{have}」积木，在「证明状态」里找到 '+name+'。','Click {have} and locate '+name+' in the proof state.'));
  }
  if(op==='constructor') return click(op,say('在「目标」下拉框中查看拆出的命题。先完成第一项。','Check the resulting goals. Complete the first one first.'));
  if(op==='induction') return guide(op,command,
    say('在「策略」中找到「{induction}」，选变量 '+args[0]+'，再点这块积木。','In Tactics select '+args[0]+' beside {induction}, then click the block.'),
    say('先验证归纳基础，再看归纳步中的假设 ih。','Check the base case first, then the induction hypothesis ih.'));
  if(['unfold','clear','cases'].includes(op)) return guide(op,command,
    say('在「策略」里点「{'+op+'}」旁的下拉框，选 '+arg+'。','In Tactics, choose '+arg+' beside {'+op+'}.'),
    say('点「{'+op+'}」积木，在证明状态中核对变化。','Click {'+op+'} and inspect the changed proof state.'));
  if(op==='simp') {
    const at=command.split(' at ')[1]||say('目标','Goal');
    return guide(op,command,say('在「策略」中找到「{simp}」，把「作用于」设为「'+at+'」。','Set At to '+at+' on {simp}.'),
      say('点「{simp}」积木，核对所选位置的变化。','Click {simp} and check the selected expression.'));
  }
  const extra={
    left:['选择析取命题左边的一项。','Prove the left alternative.'],
    right:['选择析取命题右边的一项。','Prove the right alternative.'],
    symm:['看「现在要证」中等式的两边是否已经交换。','Check that the two sides are exchanged.'],
    rfl:['Lean 会核对两边按定义是否相等。','Lean checks definitional equality.'],
    decide:['Lean 会核对这个具体命题的真假。','Lean evaluates this concrete proposition.'],
    exfalso:['当前目标会变成 False。','The new goal is False.'],
    funext:['在证明状态中查看新引入的自变量。','Check the new variable in the proof state.'],
  }[op];
  if(extra) return click(op,say(...extra));
  const action=standard(command);
  if(!action) throw new Error(level.id+' lacks instructions for '+command);
  return action;
}

export function exercise(spec) {
  const [world,number]=spec.id.split('-').map(Number);
  const [zhWorld,enWorld,...description]=chapters[world];
  const parameters=spec.book.filter(r=>!r.proved).map(r=>'('+r.name+' : '+r.type+')');
  const binders=[spec.setup,spec.vars,...parameters].filter(Boolean).join(' ');
  const goal=spec.statement??spec.goals.map(g=>'('+g[2]+')').join(' ∧ ');
  const opening=spec.opening??splitHeader(spec.goals);
  const [base]=buildWorld({id:'ring-'+world,title:[world+' · '+zhWorld,world+' · '+enWorld],description,
    lessons:[{number,title:spec.title,intro:spec.task,hint:['',''],takeaway:spec.conclusion,
      binders,goal,steps:spec.proof.split('\n'),prelude:spec.prelude||''}]});
  const level=withTacticBricks({...base,blocks:menu(spec),worldGraph,gameTitle:'Ring Theory',
    courseTitle:'Ring Theory',guidedPractice:true,composable:true,simpleByDefault:true,createWitnessEditor,
    brickBudget:spec.id==='5-4'?50:25,propositionHeads:spec.heads||[],examPractice:true});
  if(opening) level.theoremHeader+='\n  '+opening;
  if(spec.use) level.prelude=useTactic+'\n'+level.prelude;
  if(spec.induct) level.prelude=induction+'\n'+level.prelude;
  enableIntros(level);
  level.fixtures.valid.push(...spec.alternatives??[]);
  level.referenceBindings=[...theoremBinders('theorem t '+(spec.setup||'')+' : True').map(t=>t.split(' : ')[0]),
    ...spec.book.map(r=>r.name),...spec.hide??[]];
  level.initialGoals=spec.goals.map(([id,,target,extra=[]])=>({name:id,id,target,context:[...level.context,...extra]}));
  level.tacticSamples={intro:'intro h',intros:'intros',rw:'rw [h]',apply:'apply h',have:'have h1 := h x',exact:'exact h',
    obtain:'obtain ⟨x, hx⟩ := h',rcases:'rcases h with h1 | h2',by_cases:'by_cases h : P',induction:'induction n with k ih',
    unfold:'unfold f',clear:'clear h',cases:'cases x',simp:'simp at h',use:'use w'};
  for(const lang of ['zh','en']) {
    const page=level.courseText[lang];
    page.priorTheorems=spec.book.map(r=>card(r,lang));
    page.ruleLabels=Object.fromEntries(page.priorTheorems.map(r=>[r.name,r.label]));
    page.rewriteLabels=page.ruleLabels;
  }
  const {priorTheorems,ruleLabels,rewriteLabels}=level.courseText.zh;
  Object.assign(level,{priorTheorems,ruleLabels,rewriteLabels});
  const defs=spec.defs.map((d,i)=>({id:spec.id+'-'+i,label:d.label,signature:d.zhText,description:d.note}));
  level.definitionsEn=spec.defs.map((d,i)=>({...defs[i],label:d.en,signature:d.enText,description:d.explanation}));
  function describeState(target,context,name) {
    const view=stateFor(level,target,context,name);
    const result=spec.read(view);
    if(result) return result;
    const first=spec.goals[0];
    if(compact(goal)===view.key) return {label:first[1],text:spec.summary || spec.task[0]};
    return null;
  }
  level.guide={definitions:defs,example:spec.note,
    describe(target,context='',name='') {
      const state=describeState(target,context?context.split('\n'):level.context,name);
      return state && {label:state.label,text:state.text};
    },
    explainBinding(row) {
      const [names,...rest]=row.split(' : ');
      const type=clean(rest.join(' : '));
      return spec.explain?.(names,compact(type),type) || bindingReading(names,type);
    }};
  level.stepHelp=({target,context=[],name=''},language)=>{
    const state=describeState(target,context,name);
    if(!state?.cmd) return null;
    const operation=walk(level,state,language,{target,context});
    return {reason:language==='zh'?state.zh:state.en,operation};
  };
  for(const lang of ['zh','en']) {
    level.courseText[lang].hints[0].text=level.stepHelp(level.initialGoals[0],lang)?.reason || '';
  }
  replaceExamples(level);
  return level;
}

function bindingReading(names,type) {
  if(type==='Nat') return names+' 为自然数';
  if(type==='Int' || type==='ℤ') return names+' 为整数';
  if(type==='R') return '环 R 中的元素';
  if(type==='F') return '域 F 中的元素';
  if(type==='P') return '多项式';
  if(type==='E') return '域 E 中的元素';
  if(type==='R → Prop') return '环 R 的子集';
  if(type.startsWith('∃')) return '存在满足这些条件的元素';
  if(type.startsWith('∀')) return '对所有指定的变量成立';
  if(type.includes('↔')) return '两个命题等价';
  if(type.includes('→')) return '已知的蕴含关系';
  if(type.includes('∨')) return '至少有一项成立';
  if(type.includes('∧')) return '各项同时成立';
  if(type.includes('≠')) return '两边不相等';
  if(type.includes('=')) return '已知等式';
  if(type.startsWith('¬')) return '该命题不成立';
  return '';
}
