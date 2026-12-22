import {tacticLabel} from '../../ui/tactic-labels.js';
// Step suggestions are private metadata. The player sees only the mathematical
// reason and, on a second click, instructions for the actual visible controls.
export function replaceExamples(level) {
  const old=new Set();
  const key=h=>JSON.stringify([h.kind,h.sourcePrefix ?? '',h.text]);
  for(const page of Object.values(level.courseText)) {
    for(const hint of page.hints) old.add(key(hint));
    page.hints=page.hints.filter(hint=>hint.kind!=='example');
  }
  level.hints=level.courseText.zh.hints;
  level.isLegacyHint=hint=>old.has(key(hint));
}

// All World 1 lessons share the same picker and destination controls. Read
// labels after the lesson has installed its own subring tests and translations.
// Only the control names are interpolated. All mathematical choices stay
// with the learner and local hypothesis names come from the current goal.
export function instruction(language) {
  return (zh,en)=>(language==='zh'?zh:en).replace(/\{([a-z_]+)\}/gu,(_,op)=>tacticLabel(op,language));
}

export function controls(level,language) {
  const zh=language==='zh';
  const say=instruction(language);
  const label=name=>level.courseText[language]?.ruleLabels?.[name] ||
    (zh && (level.ruleLabels?.[name] || level.rewriteLabels?.[name])) || name;
  const guide=(op,command,...steps)=>({op,command,steps});
  const tap=say('触屏上选好后再点「选用」。','On a touchscreen, confirm with Choose.');
  const goal=say('目标','Goal');
  const at=name=>say('点「作用于」的下拉框，选「'+(name||goal)+'」。',
    'Set At to “'+(name||goal)+'”.');
  const click=(op,after)=>guide(op,op,
    say('在「策略」里点一下「'+tacticLabel(op,language)+'」积木。','In Tactics, click '+tacticLabel(op,language)+'.'),after);
  function standard(command) {
    if(!command) return null;
    const [op,arg]=command.split(' ');
    if(op==='intro') return guide(op,command,
      say('在「策略」里找到「{intro}」积木，点右边的下拉框，选 '+arg+'。已经选好就不用改。',
        'In Tactics, select '+arg+' beside {intro}. If it is already selected, leave it as is.'),
      say('点一下「{intro}」积木。看「证明状态」里多出的 '+arg+'，接下来可以用这个名字引用它。',
        'Click {intro}. The new entry '+arg+' in the proof state is now available by name.'));
    if(op==='intros') return click(op,
      say('不用逐个取名。「证明状态」会列出新变量和条件，后面要用这里显示的名字。','The proof state lists the new variables and assumptions. Use those names in the next steps.'));
    if(op==='apply') {
      const name=command.split(' at ')[1];
      const rule=label(arg);
      const criteria=arg.startsWith('subring');
      return guide(op,command,
        say('在「策略」里点「{apply}」旁的定理选择框。'+(criteria?'四种判据任选一种，例如「'+rule+'」。':'在浮窗选「'+rule+'」。')+tap,
          'In Tactics, open the picker beside {apply}. '+(criteria?'Choose any subring criterion, for example “'+rule+'”.':'Select “'+rule+'”.')+' '+tap),
        at(name)+say('再点一下「{apply}」积木。',' Then click {apply}.'),
        name?say('看「证明状态」里的 '+name+'。这条条件会换成定理的结论，当前目标不变。','Check '+name+' in the proof state. Its statement changes and the goal stays the same.'):
          criteria?say('在「证明状态」的「目标」框查看拆出的条件。先做第一项，完成后会自动切换。','Check the goals in the proof state. Complete the first one to move on.'):
          say('看「证明状态」。如果定理还需要前提，它们就会成为接下来要证的目标。','Any premises still needed appear as new goals in the proof state.'));
    }
    if(op==='rw') {
      const parsed=/^rw \[(← )?([^\]]+)\](?: at (\S+))?$/u.exec(command);
      if(!parsed) return null;
      const [,back,key,name]=parsed;
      const title=label(key);
      return guide(op,command,
        say('在「策略」里点「{rw}」旁的规则框。选「'+(back?'← ':'')+title+'」'+(back?'，找带左箭头的那一行。':'，选不带左箭头的那一行。')+tap,
          'In Tactics, open the picker beside {rw}. Choose “'+title+'” '+(back?'with':'without')+' the left arrow. '+tap),
        at(name)+say('再点一下「{rw}」积木。',' Then click {rw}.'),
        name?say('在「证明状态」里看 '+name+' 这一行，核对改写后的条件。','Check the changed hypothesis '+name+' in the proof state.'):
          say('看「现在要证」里的新式子。若等式已经成立，就会自动进入下一项。','Inspect the new goal. A completed equality advances to the next goal.'));
    }
    if(op==='exact') return guide(op,command,
      say('在「策略」里点「{exact}」旁的选择框，在浮窗选「'+label(arg)+'」。'+tap,'Open the picker beside {exact} and select “'+label(arg)+'”. '+tap),
      say('点一下「{exact}」积木，用这条依据完成当前目标。','Click {exact} to finish this goal.'));
    if(op==='assumption') return click(op,
      say('不用选名字，系统会查找和目标完全相同的条件。','The game finds the matching local fact automatically.'));
    if(op==='contradiction') return click(op,
      say('不用选条件。系统会找到互相矛盾的两条条件，并切到下一个目标。','The contradictory facts close the branch. No selection is needed.'));
    if(op==='constructor') return click(op,
      say('先完成 ∧ 左边的要求，再看右边的要求。','Prove the left part of ∧ first, then the right part.'));
    return null;
  }
  return {say,guide,click,standard,label,tap};
}
