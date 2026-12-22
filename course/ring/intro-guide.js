import {bindings} from '../../ui/rewrite-scope.js';
import {tacticLabel} from '../../ui/tactic-labels.js';
import {witnessField} from '../../ui/witness-types.js';
import {controls} from './walkthrough.js';

// Read the live statement and local facts, not a prefix of the sample proof.
function read(number,target,context) {
  const facts=bindings(context);
  const key=target.replace(/\s+/gu,'');
  const find=type=>[...facts].find(([,value])=>value.replace(/\s+/gu,'')===type)?.[0];
  const step=(text,zh,en,command,label='当前目标')=>({text,zh,en,command,label});
  const invalid=()=>step('核对所选的数能否使等式成立。','比较等号两边的值。若不相等，回想一下刚才选的数。',
    'Check the proposed number against both sides of the equation.','undo');
  if(!/[=≠∀∃]/u.test(key)) return null;
  switch(number) {
    case 1: return step('证明一个数等于它自己。','从左到右逐项比较等号两边，需要知道 n 的值吗？','Do you need to know n if both sides are identical?','rfl');
    case 2: return step('核对左边的和与右边的数。','先算出左边的和。两个式子算完后是否相同？','Evaluate the sum. Do the results match?','rfl');
    case 3: return step('证明两个相等的数各加 1 后仍相等。','把等号两边的加数换成同一个数。','Can you express both sides with the same addend?','rw [h]');
    case 4:
      if(key==='b+1=c+1') return step('证明 b 和 c 加 1 的结果相同。','h2 把 c 和 b 联系起来。试着从 b 走回 c。','Use the equality between c and b in reverse.','rw [← h2]');
      if(key==='a+1=b+1') return step('证明 a 和 b 加 1 的结果相同。','哪条已知等式把 a 和 b 联系起来？','Which fact connects a and b?','rw [h1]');
      return step('证明 a + 1 和 c + 1 相等。','a 和 c 都等于同一个数，先把 a 换成那个数。','Both equal the same number. Replace a first.','rw [h1]');
    case 5: return step('证明加上两个零仍得到 n。','先看括号里，再看外面。加上零会改变原来的数吗？','What does each zero contribute to the sum?','simp');
    case 6:
      if(find('n=m')) return step('证明 n 和 m 各加 1 后相等。','现在有了 n = m，两边可以写成一样的式子。','Use the simplified equality to make both sides identical.','rw [h]');
      return step('证明 n + 1 = m + 1。','多余的零在条件 h 里。去掉它，n 和 m 有什么关系？','The zero is in h. What does h say without it?','simp at h');
    case 7: {
      if(key.startsWith('∀')) return step('对任意自然数，证明这个如果……那么……的命题。','先任取一个自然数，暂时不限制它的值。','Start with an arbitrary natural number.','intro n');
      const n=key.split(/[+=]/u)[0];
      if(key.includes('→')) return step('假设 '+n+' 等于 2，再证明箭头右边的等式。','要证明一个蕴含，可以先假设它的前提成立。','Assume the premise of the implication.','intro '+(facts.has('h')?'h1':'h'));
      const h=find(n+'=2');
      return step('比较两边各加 1 的结果。','现在知道了这个数的值。把它代入等式。','Substitute the value you just assumed.',h?'rw ['+h+']':'rfl');
    }
    case 8:
      if(key==='n=3') return step('从已知条件推出 n = 3。','h 的结论正是要证的等式。要使用它，需要先证哪件事？','Your goal is the conclusion of h. What does h require?','apply h');
      return step('核对这条规则的前提。','把左边两个 1 相加，和右边比较。','Compare the sum with the right-hand side.','rfl');
    case 9:
      if(find('b=2')) return step('证明 b 和 2 各加 1 后相等。','现在已经知道 b 的值。','Use the new equality for b.','rw ['+find('b=2')+']');
      return step('从关于 a 的已知条件得到关于 b 的结论。','h1 正好满足 h2 的前提，两条条件合起来能推出什么？','The premise of h2 is h1. What follows?','apply h2 at h1');
    case 10:
      if(key.startsWith('∃')) return step('找一个自然数，加 1 后是 4。','在数轴上，哪个数往右走一步到 4？','Which number lies one step before 4?','use');
      if(/^\d+\+1=4$/u.test(key) && key!=='3+1=4') return invalid();
      return step('验证你给出的自然数满足等式。','算出左边，再比较两个结果。','Evaluate the left side and compare.','rfl');
    case 11:
      if(key.startsWith('∀')) return step('对任意 n，证明存在满足条件的 k。','先考虑一个任意的自然数，再选加数。','Take an arbitrary natural number before choosing the addend.','intro n');
      if(key.startsWith('∃')) return step('选一个加数，使原来的数不变。','哪一个自然数加到任何数上，都不会改变它？','Which addend leaves every number unchanged?','use');
      if(/\+[1-9]\d*=/u.test(key)) return invalid();
      return step('验证加法结果没有变化。','右边的加数是零时，和等于原来的数。','Compare the sum with the original number.','rfl');
    case 12:
      if(facts.has('h')) return step('证明 n 不等于零。','条件 h 保证存在一个自然数，知道它与 n 的关系就够了。','Use the number and the equality supplied by h.','obtain h');
      if(key==='n≠0') {
        const proof=[...facts].find(([,value])=>value.startsWith('n = '))?.[0];
        return step('证明 n 不可能是零。','把 n 写成一个自然数加 1。','Express n as a natural number plus one.','rw ['+proof+']');
      }
      return step('证明自然数加 1 不可能是零。','即使从最小的自然数开始，加 1 也会大于零。','Even the smallest natural number becomes positive after adding one.','simp');
    case 13:
      if(facts.has('h1')) return step('找出从 x 到 z 的总增量。','先看从 x 到 y 的第一段。已知它存在，可以给它取一个名字。','Start with the increment from x to y.','obtain h1');
      if(facts.has('h2')) return step('还需要从 y 到 z 的增量。','第二条存在性条件给出剩下的一段。','Use the second existence claim.','obtain h2');
      if(key.startsWith('∃')) return step('把两段的增量合成一个自然数。','先增加 a，再增加 b，一共增加了多少？','How much do two successive increments add up to?','use');
      if(key==='x+(a+b)=z') return step('把两段加法和已知条件对齐。','怎样挪动括号，能让 x + a 先出现？','Regroup the sum so x + a appears first.','rw [← Nat.add_assoc]');
      if(key==='x+a+b=z') return step('先核对从 x 到 y 的一段。','在条件中找 x + a 等于哪个数。','Look for the value of x + a.','rw [ha]');
      if(key==='y+b=z') return step('核对从 y 到 z 的一段。','剩下的等式正是第二段的条件。','The second equality matches this goal.','rw [hb]');
      return invalid();
    case 14:
    case 15: {
      const count=number===15;
      if(facts.has('n')) return step(count?'证明走 n 步后的读数是 n。':'证明对每个自然数 n 都有 0 + n = n。',
        '从 0 开始。如果结论对某一步成立，能否推出它对下一步也成立？','Start at zero and consider how the claim passes to the next number.','induction');
      if(!facts.has('ih')) return step(count?'核对第 0 步的读数。':'证明 0 + 0 = 0。',count?'初始读数已经给出。':'这是一个具体的加法等式。',
        count?'Use the given initial value.':'Evaluate both sides.',count?'rw [base]':'rfl','① 起点');
      if(key.startsWith('f(k+1)')||key.startsWith('0+(k+1)')) return step('假设第 k 步成立，证明第 k + 1 步也成立。',
        '先用递推关系，把下一步写成上一步的结果加 1。','Write the next value as the previous one plus one.',count?'rw [step]':'rw [nextAdd]','② 递推');
      return step('利用第 k 步的结论核对等式。','归纳假设 ih 正好给出了上一步的结果。','The induction hypothesis gives the preceding value.','rw [ih]','② 递推');
    }
    default: return null;
  }
}

function explanation(row) {
  const [name,...rest]=row.split(' : ');
  const type=rest.join(' : ');
  if(name==='ih') return '归纳假设，即第 k 步的结论';
  if(name==='base') return '计数器的初始读数';
  if(name==='step') return '计数器每一步的变化规律';
  if(type==='Nat') return name.includes(' ')?'给定的自然数':'一个自然数';
  if(type==='Nat → Nat') return '输入步数，输出计数器读数';
  if(type.startsWith('∃')) return '存在一个满足等式的自然数';
  if(type.includes('→')) return '从箭头左边的条件可以推出右边的结论';
  if(type.includes('=')) return '已知的等式';
  return '已知条件';
}

export function teach(level,number,spec) {
  const [label,signature,enLabel,enSignature]=spec.concept;
  const definition={id:'concept-'+number,label,signature,description:spec.example};
  level.definitionsEn=[{...definition,label:enLabel,signature:enSignature,description:spec.task[1]}];
  level.guide={definitions:[definition],example:spec.example,explainBinding:explanation,
    describe(target,context='') {
      const state=read(number,target,context.split('\n'));
      return state && {text:state.text,label:state.label};
    }};
  level.stepHelp=({target,context=[]},lang)=>{
    const state=read(number,target,context);
    if(!state) return null;
    const {say,guide,standard,click}=controls(level,lang);
    const {command}=state;
    let operation=standard(command);
    if(command==='rfl') operation=click('rfl',say('不用填写任何参数。等号两边相同时，这个目标就完成了。','No fields are needed. Identical sides close this goal.'));
    if(command.startsWith('simp')) {
      const dest=command.split(' at ')[1] || say('目标','Goal');
      operation=guide('simp',command,
        say('在「策略」里找到「{simp}」积木，点「作用于」的下拉框，选「'+dest+'」。','In Tactics, set At on the {simp} block to “'+dest+'”.'),
        say('点一下「{simp}」积木。','Click {simp}. ')+(number===6?say('检查 h 是否变成 n = m，目标保持不变。','Check that h becomes n = m and the goal stays unchanged.'):say('看「证明状态」里是否还有目标。','Check whether any goals remain.')));
    }
    if(command==='use') {
      const block=level.blocks.find(b=>b.argumentKind==='witness');
      const {caption}=witnessField(target,block,say);
      operation=guide('use',null,
        say('在「策略」里找到「{use}」积木，点「'+caption+'」框。','Find {use} in Tactics and click the “'+caption+'” field.'),
        say('填你想到的自然数或式子，再点「{use}」积木。下一步要核对代入后的等式。','Enter your own number or expression, then click {use} and check the resulting equation.'));
    }
    if(command.startsWith('obtain ')) {
      const [from,k,hk]=spec.obtain.find(([name])=>name===command.split(' ')[1]);
      const option=from+' → '+k+', '+hk;
      operation=guide('obtain',null,
        say('在「策略」里找到「{obtain}」积木，在选择框里选「'+option+'」。','Select “'+option+'” beside {obtain} in Tactics.'),
        say('点一下「{obtain}」。在「证明状态」里找到自然数 '+k+' 和等式 '+hk+'。','Click {obtain}. Look for the number '+k+' and equality '+hk+'.'));
    }
    if(command==='induction') operation=guide('induction',null,
      say('在「策略」里找到「{induction}」积木，选择 n，再点「{induction}」。','In Tactics, select n beside {induction}, then click the block.'),
      say('看「目标」下拉框。先证起点，再证递推。第二个目标中会出现假设 ih。','Check the two goals. Prove the base first, then use ih in the step case.'));
    if(command==='undo') operation={op:'undo'};
    return {reason:lang==='zh'?state.zh:state.en,operation};
  };
}
