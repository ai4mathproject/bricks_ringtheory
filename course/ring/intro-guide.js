import {practiceStep} from './intro-practice.js';
import {bindings} from '../../ui/rewrite-scope.js';
import {tacticLabel} from '../../ui/tactic-labels.js';
import {witnessField} from '../../ui/witness-types.js';
import {controls} from './walkthrough.js';

// Read the live statement and local facts, not a prefix of the sample proof.
function read(number,target,context,spec) {
  const facts=bindings(context);
  const key=target.replace(/\s+/gu,'');
  const find=type=>[...facts].find(([,value])=>value.replace(/\s+/gu,'')===type)?.[0];
  const step=(text,zh,en,command,label='当前目标')=>({text,zh,en,command,label});
  const invalid=()=>step('核对所选的数能否使等式成立。','比较等号两边的值。若不相等，回想一下刚才选的数。',
    'Check the proposed number against both sides of the equation.','undo');
  if(spec.logic && /^[PQR](?:→[PQR])*$/u.test(key)) {
    if(spec.logic==='cite' && key==='P') {
      return step('在例子中，要证这张牌是红色的。','把目标 P 与每条依据冒号右边的命题比较。哪一条直接给出了 P？',
        'Compare P with the proposition to the right of each colon. Which fact proves P directly?','exact '+(find('P')??'h2'));
    }
    const forward=spec.logic==='forward';
    const chain=forward || spec.logic==='backward';
    if(key.includes('→')) {
      const first=key[0];
      const preferred=first==='P'?'hp':'hq';
      const name=facts.has(preferred)?'h':preferred;
      return step('假设 '+first+' 成立，证明 '+key.slice(2).split('→').join(' → ')+'。',
        first==='P'?'箭头左边的 P 是可以暂时假设的条件。怎样给这条条件一个名字？':'先前的条件仍然有效。现在还有哪个前提可以假设？',
        'Assume the premise '+first+' and give its proof a name.','intro '+name);
    }
    const reading=chain?{P:'在例子中，要证这个四边形是正方形。',Q:'在例子中，要证这个四边形是矩形。',R:'在例子中，要证这个四边形的两条对角线等长。'}[key]:'证明命题 '+key+'。';
    const proof=find(key);
    if(proof) return step(reading,'哪条条件本身就说明 '+key+' 成立？比较每个名字右边的命题和当前目标。',
      'Which hypothesis already proves '+key+'? Compare each fact with the current goal.',
      forward || spec.logic==='weaken'?'assumption':'exact '+proof);
    if(forward && key==='R') {
      const q=find('Q'), p=find('P');
      if(q || p) return step(reading,q?'现在已知 Q。哪条规则能把它变成 R 的证明？':'已知 P。哪条规则能用 P 得到一个新的事实？',
        q?'Which rule takes you from Q to R?':'Which rule has P as its premise?',
        q?'apply h2 at '+q:'apply h1 at '+p);
    }
    if(key==='R') return step(reading,'看两条规则的箭头右边。哪一条能推出 R？要用它，需要先证明什么？',
      'Which rule concludes R? What premise does it need?','apply h2');
    if(key==='Q') return step(reading,'哪条规则能推出 Q？看看它的前提是否已经给出。',
      'Which rule concludes Q? Is its premise already available?','apply h1');
    return step(reading,'回看哪一步改变了证明 P 的条件。','Which step changed the original proof of P?','undo');
  }
  if(spec.unlock==='constructor' && ['P∧Q','P','Q'].includes(key)) {
    return practiceStep('constructor',{key,step,find});
  }
  if(!/[=≠∀∃<≤]/u.test(key) && !['False','Even4'].includes(key)) return null;
  if(number>17) return practiceStep(spec.practice??spec.unlock,{key,step,find,facts,invalid});
  switch(number) {
    case 1: return step('证明一个数等于它自己。','从左到右逐项比较等号两边，需要知道 n 的值吗？','Do you need to know n if both sides are identical?','rfl');
    case 2: return step('核对左边的和与右边的数。','先算出左边的和。两个式子算完后是否相同？','Evaluate the sum. Do the results match?','rfl');
    case 3: return step('证明两个相等的数各加 1 后仍相等。','把等号两边的加数换成同一个数。','Can you express both sides with the same addend?','rw [h]');
    case 4:
      if(key==='b+1=c+1') return step('证明 b 和 c 加 1 的结果相同。','h2 把 c 和 b 联系起来。试着从 b 走回 c。','Use the equality between c and b in reverse.','rw [← h2]');
      if(key==='a+1=b+1') return step('证明 a 和 b 加 1 的结果相同。','哪条已知等式把 a 和 b 联系起来？','Which fact connects a and b?','rw [h1]');
      return step('证明 a + 1 和 c + 1 相等。','a 和 c 都等于同一个数，先把 a 换成那个数。','Both equal the same number. Replace a first.','rw [h1]');
    case 5:
      if(key==='0+n=n') return step('核对左边的 0 + n。','右边的零已经去掉了。还剩哪个零？','Which zero remains?','rw [Nat.zero_add]');
      return step('证明加上两个零仍得到 n。','先看 n + 0，再看 0 加上这个结果。两次加法是否改变了 n？','Look at n + 0, then at zero plus that result. Does either addition change n?','simp');
    case 6:
      if(key==='n=m') {
        if(find('n=m')) return step('证明 n = m。','目标和条件已经是同一个等式。怎样把两边换成同一个数？',
          'The hypothesis and goal now agree. How can you make both sides identical?','rw [h]');
        return step('两边的 1 已消去，现在要证 n = m。','条件 h 中还多了一个 0。去掉它，能得到什么等式？',
          'The extra zero is still in h. What equality does removing it give?','simp at h');
      }
      if(find('n=m')) return step('证明 n 和 m 各加 1 后相等。','现在有了 n = m，两边可以写成一样的式子。','Use the simplified equality to make both sides identical.','rw [h]');
      return step('证明 n + 1 = m + 1。','多余的零在条件 h 里。去掉它，n 和 m 有什么关系？','The zero is in h. What does h say without it?','simp at h');
    case 7: {
      if(key.includes('n+(n+a-n)')) {
        return step('比较等式中加上又减去的数。','式子里多出了一次加减。先把它还原，看看原来的两个和在哪里。',
          'Undo the extra addition and subtraction before working with the premise and conclusion.','simp');
      }
      if(key.startsWith('∀')) return step('要证明这个结论对每个自然数 b 都成立。','n 和 a 已经给定。要对所有 b 成立，就得让 b 也能取任意值。',
        'The numbers n and a are given. Let b be an arbitrary natural number.','intro b');
      const b=key.split('=').at(-1);
      if(key.includes('→')) return step('假设 n + a 与 n + '+b+' 相等，证明 a = '+b+'。',
        '箭头左边是可以使用的条件，右边是要证明的结论。','Assume the equality of the sums to prove the conclusion.', 'intro '+(facts.has('h')?'h1':'h'));
      const known=find('a='+b);
      if(known) return step('现有条件与目标相同。','等式两边可以用同一个数表示。','Use the matching equality.','rw ['+known+']');
      const h=find('n+a=n+'+b);
      const expanded=find('n+(n+a-n)=n+'+b);
      if(!h && expanded) return step('已知等式里多了一次加减。','条件中先加 n 再减 n 的部分能化成什么？',
        'Simplify the extra addition and subtraction in the hypothesis.','simp at '+expanded);
      if(key==='a='+b && h) return step('证明两个和中除 n 以外的部分相等。',
        '要用上关于 n + a 的等式，怎样把 a 写成先加 n、再减 n 的式子？',
        'How can you express a using n + a and a subtraction?','rw [← undoAdd n a]');
      if(key==='n+a-n='+b && h) return step('证明从 n + a 中减去 n 会得到 '+b+'。',
        '哪个已知条件能把 n + a 换成 n + '+b+'？','Which hypothesis lets you replace n + a by the other sum?','rw ['+h+']');
      if(key==='n+'+b+'-n='+b) return {...step('证明先加 n 再减 n 会回到 '+b+'。',
        '左边加上了多少，又减去了多少？','Which number was added and then subtracted?','simp'),canUndoAdd:true};
      return step('比较等号两边的式子。','回看上一步，能否保留两个和相等的条件，再去改写结论？',
        'Keep the equality of the two sums available as you work on the conclusion.','undo');
    }
    case 12:
      if(key.startsWith('∃')) return step('求方程 2n = 6 的一个自然数解。','哪个自然数的两倍是 6？','Which natural number doubles to 6?','use');
      if(/^2\*\d+=6$/u.test(key) && key!=='2*3=6') return invalid();
      return step('验证代入的数是否满足方程。','算出左边的乘积，看看结果是否等于 6。','Evaluate the product and compare it with the total.','rfl');
    case 13: {
      if(key.startsWith('∀')) return step('证明对每个自然数 n，方程都有自然数解。','先任取参数 n，再求解 k。','Start with an arbitrary parameter n, then solve for k.','intro n');
      const n=[...facts].find(([,type])=>type==='Nat')?.[0] ?? 'n';
      if(key.startsWith('∃')) return step('用 '+n+' 表示方程的解 k。','右边的两项都有因数 2。提取公因数后，括号里是什么？',
        'What remains inside the parentheses after factoring out 2 on the right?','use');
      const extra=/^2\*\(([^()+]+)\+(\d+)\)=/u.exec(key);
      if(/^2\*\d+=/u.test(key) || key.startsWith('2*'+n+'=') || (extra?.[1]===n && Number(extra[2])!==1)) return step('检查代入的式子能否对任意 '+n+' 成立。',
        '分别取 '+n+' = 0 和 '+n+' = 1。代入的式子在两种情况下都满足方程吗？','Check your proposed solution for two different values of the parameter.','undo');
      return step('验证代入 k 后等式两边是否相等。','乘法按第二个因子递推。第二个因子增加 1 时，乘积就增加第一个因子。',
        'Multiplication recurses on the second factor. Increasing it by one adds the first factor to the product.','rfl');
    }
    case 14:
      if(facts.has('h')) return step('证明 n 不等于零。','条件 h 保证存在一个自然数，知道它与 n 的关系就够了。','Use the number and the equality supplied by h.','obtain h');
      if(key==='n≠0') {
        const proof=[...facts].find(([,value])=>value.startsWith('n = '))?.[0];
        return step('证明 n 不可能是零。','把 n 写成一个自然数加 1。','Express n as a natural number plus one.','rw ['+proof+']');
      }
      return step('证明自然数加 1 不可能是零。','即使从最小的自然数开始，加 1 也会大于零。','Even the smallest natural number becomes positive after adding one.','simp');
    case 15:
      if(facts.has('h1')) return step('找出从 x 到 z 的总增量。','先看从 x 到 y 的第一段。已知它存在，可以给它取一个名字。','Start with the increment from x to y.','obtain h1');
      if(facts.has('h2')) return step('还需要从 y 到 z 的增量。','第二条存在性条件给出剩下的一段。','Use the second existence claim.','obtain h2');
      if(key.startsWith('∃')) return step('把两段的增量合成一个自然数。','先增加 a，再增加 b，一共增加了多少？','How much do two successive increments add up to?','use');
      if(key==='x+(a+b)=z') return step('把两段加法和已知条件对齐。','怎样挪动括号，能让 x + a 先出现？','Regroup the sum so x + a appears first.','rw [← Nat.add_assoc]');
      if(key==='x+a+b=z') return step('先核对从 x 到 y 的一段。','在条件中找 x + a 等于哪个数。','Look for the value of x + a.','rw [ha]');
      if(key==='y+b=z') return step('核对从 y 到 z 的一段。','剩下的等式正是第二段的条件。','The second equality matches this goal.','rw [hb]');
      return invalid();
    case 16:
    case 17: {
      const pair=number===17;
      if(facts.has('n')) return step(pair?'证明两个数列的第 n 项相等。':'证明数列 f 的第 n 项等于 n。',
        '初值对应哪个下标？递推式把哪两个下标的项联系起来？','Which index gives the initial term? Which two indices does the recurrence connect?','induction');
      if(!facts.has('ih')) return step(pair?'证明两个数列的初值相等。':'验证通项公式在 n = 0 时成立。',
        '哪条已知条件描述了第 0 项？','Which hypothesis describes the initial term?','exact base','① 归纳基础');
      if(key.includes('f(k+1)')) return step(pair?'证明两个数列的第 k + 1 项相等。':'证明数列 f 的第 k + 1 项等于 k + 1。',
        '根据数列 f 的递推式，怎样用 f(k) 表示 f(k + 1)？',
        'How does the recurrence for f express f(k + 1) in terms of f(k)?',pair?'rw [left]':'rw [step]','② 归纳步');
      if(key.includes('g(k+1)')) return step('证明左边的式子等于 g(k + 1)。',
        '怎样用 g(k) 表示 g(k + 1)？','How does the recurrence for g express g(k + 1) in terms of g(k)?','rw [right]','② 归纳步');
      return step(pair?'证明两项分别加 2 后仍相等。':'证明 f(k) + 1 等于 k + 1。',
        pair?'归纳假设说明 f(k) 和 g(k) 有什么关系？':'归纳假设给出了 f(k) 的值。把它代入左边会得到什么？',
        pair?'How does the induction hypothesis relate f(k) and g(k)?':'What value does the induction hypothesis give for f(k)?','rw [ih]','② 归纳步');
    }
    default: return null;
  }
}

function explanation(row,number) {
  const [name,...rest]=row.split(' : ');
  const type=rest.join(' : ');
  if(type==='Prop') return name.includes(' ')?name.split(' ').join('、')+' 各表示一个命题':name+' 是一个命题';
  if(['P','Q','R'].includes(type)) return '已知 '+type+' 成立';
  if(type==='P → Q') return '如果 P 成立，那么 Q 成立';
  if(type==='Q → R') return '如果 Q 成立，那么 R 成立';
  if(number===16 || number===17) {
    if(type==='Nat → Nat') return name==='f g'?'两个以自然数为下标的数列':'以自然数为下标的数列';
    if(type==='Nat') return '数列的下标';
    if(name==='base') return number===17?'两个数列的初值相等':'数列 f 的初值';
    if(name==='step' || name==='left') return '数列 f 的递推式';
    if(name==='right') return '数列 g 的递推式';
    if(name==='ih') return number===17?'归纳假设，两个数列的第 k 项相等':'归纳假设，第 k 项等于 k';
  }
  if(type==='Nat') return name.includes(' ')?'给定的自然数':'一个自然数';
  if(type==='Nat → Nat') return '输入和输出都是自然数的函数';
  if(type.startsWith('∀')) return '对每个自然数都成立的规则';
  if(type==='0 < 0') return '零不可能小于自己';
  if(type.includes('<')) return '已知的严格不等式';
  if(type.startsWith('∃')) return '存在一个满足等式的自然数';
  if(type.includes('→')) return '从箭头左边的条件可以推出右边的结论';
  if(type.includes('=')) return '已知的等式';
  return '已知条件';
}

// These are the three rewrites in the game's Lean trace, in application
// order. The first two are the arithmetic lemmas reported by simp?.
const zeroRules=[
  ['Nat.add_zero','∀ n : Nat, n + 0 = n','n + 0','n',
    '右边加零','先看括号。一个自然数加上 0，仍是原来的数。',
    'Add zero on the right','Start inside the parentheses. Adding zero leaves the number unchanged.'],
  ['Nat.zero_add','∀ n : Nat, 0 + n = n','0 + n','n',
    '左边加零','括号化简后，左边只剩 0 + n。把 0 加到 n 上，结果仍然是 n。',
    'Add zero on the left','After the inner rewrite the left side is 0 + n, which simplifies to n.'],
  ['eq_self','∀ n : Nat, (n = n) = True','n = n','True',
    '自己等于自己','等号两边已经相同。这个等式化成真命题 True，证明自动完成。',
    'Equality with itself','The two sides now agree. The equality simplifies to True and the proof closes.'],
];
export function explainSimp(level) {
  for(const lang of ['zh','en']) {
    const page=level.courseText[lang];
    const zh=lang==='zh';
    for(const [name,type,left,right,cn,why,en,reason] of zeroRules) {
      const label=zh?cn:en;
      const signature=name+' : '+type;
      page.priorTheorems.push({name,label,signature,declaration:signature,
        description:zh?why:reason,descriptionLang:lang,
        given:left,conclusion:right,group:zh?'本关化简规则':'Simplification rules'});
      page.ruleLabels[name]=page.rewriteLabels[name]=label;
    }
  }
  level.tacticNotes.simp=[
    'simp 自动查找适用的化简规则，按规则的方向反复改写。能把目标化成 True 时，证明就完成了。在「作用于」中选择目标或假设。',
    'Lean applies matching simplification rules in their registered direction. If the goal reduces to True, the proof is complete.',
  ];
}
function ruleReadings(zh) {
  return zeroRules.map(([name,,left,right,cn,why,en,reason],i)=>({
    id:name,label:(i+1)+' · '+(zh?cn:en)+' ('+name+')',
    signature:(name==='eq_self'?'('+left+')':left)+'  →  '+right+(zh?'。':'. ')+(zh?why:reason),
    description:zh?why:reason,
  }));
}

export function teach(level,number,spec) {
  const [label,signature,enLabel,enSignature]=spec.concept;
  const definition={id:'concept-'+number,label,signature,description:spec.example};
  level.definitionsEn=[{...definition,label:enLabel,signature:enSignature,description:spec.task[1]}];
  level.guide={definitions:[definition],example:spec.example,explainBinding:row=>explanation(row,number),
    describe(target,context='') {
      const state=read(number,target,context.split('\n'),spec);
      return state && {text:state.text,label:state.label};
    }};
  if(spec.unlock==='simp') {
    level.guide.definitions.push(...ruleReadings(true));
    level.definitionsEn.push(...ruleReadings(false));
    level.definitionsEn[0].description='The @[simp] attribute registers default simplification rules. Other goals may still require more steps.';
  }
  level.stepHelp=({target,context=[]},lang)=>{
    const state=read(number,target,context,spec);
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
    if(spec.logic && command.startsWith('apply ')) {
      const [name,at]=command.slice(6).split(' at ');
      const type=bindings(context).get(name) ?? bindings(level.context).get(name);
      const [from,to]=type.split(' → ');
      const dest=at || say('目标','Goal');
      operation=guide('apply',command,
        say('在「策略」里找到「{apply}」积木，点旁边的依据选择框。在浮窗里选「'+name+'」，核对 '+name+' : '+type+'。触屏上再点「选用」。',
          'In Tactics, open the picker beside {apply}. Choose '+name+' and check '+name+' : '+type+'. On a touchscreen, tap Choose.'),
        say('把「作用于」设为「'+dest+'」，再点一下「{apply}」积木。','Set At to '+dest+' and click {apply}.'),
        at?say('看「证明状态」中 '+at+' 那一行，条件从 '+from+' 变成了 '+to+'，目标仍是 '+target+'。',
          'Look at '+at+'. The fact changes from '+from+' to '+to+', while the goal stays '+target+'.'):
          say('看「现在要证」，目标从 '+target+' 变成了 '+from+'。上面的条件没有改变。',
            'The goal changes from '+target+' to '+from+'. The hypotheses stay the same.'));
    }
    if(spec.logic && command.startsWith('exact ')) {
      const name=command.slice(6);
      operation=guide('exact',command,
        say('在「策略」里找到「{exact}」积木，点旁边的选择框。在浮窗中选「'+name+'」，核对 '+name+' : '+target+'。触屏上再点「选用」。',
          'Open the picker beside {exact} in Tactics. Choose '+name+' and check '+name+' : '+target+'. On touchscreens, tap Choose.'),
        say('选好后，积木上会显示「{exact} '+name+'」。点一下「{exact}」积木，用 '+name+' 完成目标 '+target+'。',
          'Click {exact}. The proof '+name+' establishes '+target+' directly.'));
    }
    if(number===7) {
      if(command.startsWith('intro ')) {
        const name=command.slice(6);
        const variable=target.startsWith('∀');
        operation=guide('intro',command,
          say('在「策略」里找到「{intro}」积木，在右边的下拉框里选 '+name+'，再点一下积木。',
            'In Tactics, select '+name+' beside {intro}, then click the block.'),
          variable?say('看「证明状态」里标着 Nat 的那一行。b 和 n、a 列在一起，表示它也是任意一个自然数。目标里的 ∀ 消失了。',
            'Look for the new variable b. The goal now starts with a premise and an arrow.'):
            say('看「证明状态」。箭头左边的等式出现在条件里，名字是 '+name+'。右边的等式成为当前目标。',
              'The premise becomes the hypothesis '+name+'. The conclusion becomes the new goal.'));
      }
      if(command==='rw [← undoAdd n a]') operation=guide('rw',command,
        say('在「策略」里点「{rw}」旁的规则框。选带左箭头的「← 先加再减 n a」。触屏上再点「选用」。','Open the {rw} rule picker and select “← Undo addition n a”.'),
        say('把「作用于」设为「目标」，再点一下「{rw}」。检查左边的 a 是否变成了 n + a − n。',
          'Set At to Goal and click {rw}. The left-hand a should become n + a − n.'));
      if(command.startsWith('simp at ')) operation.steps.push(say('看「证明状态」里 '+command.slice(8)+' 那一行。左边应该恢复为 n + a。',
        'Check that the left side in '+command.slice(8)+' is n + a again.'));
      if(state.canUndoAdd) operation.steps.push(say('也可以在「{rw}」旁选正向的「先加再减」，作用于「目标」，再点「{rw}」积木。',
        'You can also use the forward Undo addition rule in {rw}.'));
    }
    if(number===5 && command==='simp') operation.steps.push(
      say('想逐步观察时，也可以先用「{rw}」选「右边加零」，再用「{rw}」选「左边加零」，两次都作用于「目标」。',
        'To see the arithmetic rewrites separately, use {rw} on Goal with Add zero on the right, then Add zero on the left.'));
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
      say('在「目标」下拉框中，先完成「① 归纳基础」，验证 n = 0 的情形。再看「② 归纳步」中的归纳假设 ih。','Check the two goals. Prove the base first, then use ih in the step case.'));
    if(command==='symm') operation=click('symm',say('看「现在要证」，等号两边交换了位置。上方的条件没有改变。',
      'The goal has exchanged sides. The hypotheses are unchanged.'));
    if(command==='decide') operation=click('decide',say('不用填写参数。它会核对当前这一项，如果还有目标，再检查下一项。',
      'No input is needed. Check the next case if one remains.'));
    if(command.startsWith('have ')) {
      const name=command.split(' ')[1];
      operation=guide('have',null,
        say('在「策略」里找到「{have}」积木，在下方的「取名」框填新名字，例如 '+name+'。','Under {have}, enter a new name such as '+name+'.'),
        say('点「依据」的选择框，在浮窗中选 h。触屏上再点「选用」。','Open Fact and select h. On touchscreens, tap Choose.'),
        say('在新出现的「代入」框填 2，再点上方的「{have}」积木。「证明状态」里会多出一条关于 f 2 的等式。',
          'Enter 2 in Input and click {have}. Look for a new equality about f 2.'));
    }
    if(command.startsWith('interval_cases ')) {
      const name=command.split(' ')[1];
      operation=guide('interval_cases',command,
        say('在「策略」里找到「{interval_cases}」积木。在「变量」下拉框里选 '+name+'。','In Tactics, choose '+name+' under Variable on the {interval_cases} block.'),
        say('点一下「{interval_cases}」。看「目标」下拉框里有几个取值，先核对第一项，再核对下一项。',
          'Click {interval_cases}. Check the cases in the goal list one at a time.'));
    }
    if(command==='unfold Even') operation=click('unfold',say('看「现在要证」，Even 4 会变成以 ∃ 开头的目标。接下来由你选一个自然数。',
      'Even 4 becomes an existence claim. Next choose a natural number.'));
    if(command.startsWith('conv ')) operation=guide('simp',command,
      say('在「证明状态」找到 h 这一行，点左边带下划线的「0 + n」。','In the proof state, select the underlined 0 + n on the left of h.'),
      say('在「策略」里找到「{simp}」。确认「作用于」显示「h · 0 + n」，再点「{simp}」积木。','Under {simp}, check that At reads “h · 0 + n”, then click {simp}.'),
      say('检查 h 是否变成 n = 0 + m，右边的式子应该保留。','Check that the right side of h has not changed.'));
    if(command==='undo') operation={op:'undo'};
    return {reason:lang==='zh'?state.zh:state.en,operation};
  };
}
