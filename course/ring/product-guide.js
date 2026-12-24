import {witnessField} from '../../ui/witness-types.js';
import {productType} from './witness-editor.js';
import {instruction} from './walkthrough.js';
export const productDefinitions = [
  ['R','直积环 R','R = ℤ × (ℤ/6ℤ)。元素是数对 (a,b)，第一项是整数，第二项用 0 到 5 表示。零元是 (0,0)。','两个坐标分别运算，只有第二项取模 6。','abbrev R'],
  ['smul','加法倍数 n • x','把 n 个 x 相加。例如 3 • x = x + x + x。','从零元出发，每走一步加一次 x。走 n 步到达 n • x。'],
  ['order','加法周期','x 的加法周期是使 k • x = (0,0) 的最小正整数 k。','从零开始，每次加一个 x。第 k 步第一次回到零，意味着对所有满足 0 < j < k 的整数 j，都有 j • x ≠ (0,0)。'],
  ['divides','整除 a ∣ b','存在整数 t 使 b = a·t。','特别地，6 ∣ b 等价于 b 除以 6 的余数是 0。'],
].map(([id,label,signature,description,source])=>({id,label,signature,description,source,referenceOnly:id==='divides'}));

export const productDefinitionsEn = [
  ['R','Product ring R','R = ℤ × (ℤ/6ℤ). The second coordinate is reduced modulo six.','The additive identity is (0,0).'],
  ['smul','Repeated addition','n • x is the sum of n copies of x.','Start at zero and add x at every step.'],
  ['order','Additive order','The additive order of x is the least positive integer k such that k • x = (0,0).','For every integer j with 0 < j < k, we must have j • x ≠ (0,0).'],
  ['divides','Divisibility','a ∣ b means b is a multiple of a.','6 ∣ b iff the remainder modulo six is zero.'],
].map(([id,label,signature,description],i)=>({...productDefinitions[i],id,label,signature:id+' : '+signature,description,origin:'ring-1-1'}));

// Ignore the type annotations that Lean omits when printing the goals.
const compact = text => text.replace(/\s+/gu,'')
  .replace(/∀(?:\(n:Nat\)|n:Nat),/gu,'∀n,')
  .replace(/∀(?:\(x:R\)|x:R),/gu,'∀x,')
  .replaceAll('∃xy:R,','∃xy,').replaceAll('∃k:Nat,','∃k,')
  .replaceAll('((0,2):R)','(0,2)')
  .replace(/∀(?:\(j:Nat\)|j:Nat),/gu,'∀j,');
const common = '∀n,0<n→(∀x,n•x=(0,0))→False';
const period = '∃k,0<k∧k•(0,2)=(0,0)∧∀j,0<j→j<k→j•(0,2)≠(0,0)';
const proposed = /^0<(\d+)∧\1•\(0,2\)=\(0,0\)∧∀j,0<j→j<\1→j•\(0,2\)≠\(0,0\)$/u;
const minimal = /^∀j,0<j→j<(\d+)→j•\(0,2\)≠\(0,0\)$/u;
const remaining = /^(\d+)•\(0,2\)=\(0,0\)∧∀j,0<j→j<\1→j•\(0,2\)≠\(0,0\)$/u;
function periodIssue(k) {
  const steps=BigInt(k);
  if (!steps) return '起点不计入周期。请填正整数。';
  const remainder=2n*steps%6n;
  if (remainder) return '走 '+k+' 步到达 (0,'+remainder+')，没有回到零。请修改周期。';
  for(let j=1n;j<steps && j<=6n;j++) if(2n*j%6n===0n)
    return '第 '+k+' 步回到了零，但此前也回到过零。请修改周期。';
  return '';
}
// Once j is introduced the name comes from the student, including in code mode.
const bothBounds=/^0<([\p{L}_][\p{L}\p{N}_']*)→\1<(\d+)→\1•\(0,2\)≠\(0,0\)$/u;
const upperBound=/^([\p{L}_][\p{L}\p{N}_']*)<(\d+)→\1•\(0,2\)≠\(0,0\)$/u;
const variableStep=/^([\p{L}_][\p{L}\p{N}_']*)•\(0,2\)≠\(0,0\)$/u;
const concreteStep=/^(\d+)•\(0,2\)≠\(0,0\)$/u;
const pair = '∃xy,x≠y∧3•x=3•y';
const readings = new Map([
  ['('+common+')∧('+period+')∧('+pair+')',['三问','判断能否让所有元素同时回到零，求出 (0,2) 的周期，并找一对三倍相等的不同元素。']],
  [common,['① 同一个 n','证明不存在一个正整数 n，能使每个元素 x 都满足 n • x = (0,0)。','在「策略」里找到「引入」积木。旁边选 n，再点一下「引入」。']],
  ['0<n→(∀x,n•x=(0,0))→False',['① 正整数','若 n 是正整数且所有元素的 n 倍为零，推出矛盾。','在「策略」里找到「引入」积木。旁边选 hn，再点一下「引入」。新条件 hn 表示 0 < n。']],
  ['(∀x,n•x=(0,0))→False',['① 假设','假设对每个元素 x 都有 n • x = (0,0)，然后找出矛盾。','在「策略」里找到「引入」积木。旁边选 h，再点一下「引入」。h 表示对所有元素都成立的条件。']],
  ['n=0',['① 同一个 n','证明 n = 0。','试试 (1,0)。把它加 n 次会得到 (n,0)。要让它等于 (0,0)，第一项必须是多少？']],
  ['n•(1,0)=(0,0)',['① 同一个 n','证明 n • (1,0) = (0,0)。','条件 h 对每个元素都成立。把其中的 x 取成 (1,0)。']],
  [period,['② 加法周期','找出 (0,2) 第一次回到零的正整数步数 k。']],
  [pair,['③ 三倍相等','找两个不同的元素 x、y，使 3 • x = 3 • y。','先选 x，再选 y。回想一下，哪个非零元素的三倍是零？']],
]);

export function productGoal(target, context='') {
  const key = compact(target);
  let entry = readings.get(key);
  if (key==='False') {
    const rows = context.split('\n').map(row=>row.match(/^(\S+)\s*:\s*(.+)$/u)).filter(Boolean);
    const nameOf = type => rows.find(row=>compact(row[2])===type)?.[1];
    const all = nameOf('∀x,n•x=(0,0)');
    const positive = nameOf('0<n');
    const atPoint = nameOf('n•(1,0)=(0,0)');
    const zero = nameOf('n=0');
    if (nameOf('0<0')) entry = ['① 推出矛盾','推出矛盾。','用 contradiction 结束第一问。'];
    else if (nameOf('n<n')) entry = ['① 推出矛盾','推出矛盾。','用 contradiction 结束第一问。'];
    else if (positive && zero && !all) entry = ['① 同一个 n','推出矛盾。','选择等式 '+zero+'，在“作用于”中选 '+positive+'。'];
    else if (!all || !positive) entry=['① 同一个 n','从当前假设推出矛盾。'];
    else if (rows.some(([,type])=>compact(type).startsWith('n•(0,'))) entry=['① 同一个 n','所选元素的第一项为零。这个等式没有限制第一项的相加次数。'];
    else if (zero) entry = ['① 同一个 n','推出矛盾。','用 rw ['+zero+'] at '+positive+' 把 '+positive+' 中的 n 换成 0。'];
    else if (atPoint) entry = ['① 同一个 n','推出矛盾。','用 simp at '+atPoint+' 化简这条等式，看看 n 必须等于多少。'];
    else entry = ['① 找到矛盾','证明这两个条件不能同时成立。','用 have h1 := '+all+' (1,0) 把全称假设用在 (1,0) 上。'];
  }
  const candidate=proposed.exec(key)?.[1];
  if (candidate) entry=['② 验证周期',periodIssue(candidate)||'证明 '+candidate+' 是正数、第 '+candidate+' 步回到零、此前没有回到零。'];
  const rest=remaining.exec(key)?.[1];
  if (rest) entry=['② 返回与最小性','证明第 '+rest+' 步回到零，并排除此前每一个正整数步数。'];
  const dvd=/^6∣(\d+)\*2$/u.exec(key)?.[1];
  if (dvd) entry=['② 整除','证明 '+dvd+' × 2 是 6 的倍数。'];
  const bound=/^(\d+)\*2≤6$/u.exec(key)?.[1];
  if (bound) entry=['② 上界','证明 '+bound+' × 2 不超过 6。'];
  const missed=concreteStep.exec(key)?.[1];
  if (missed) entry=['② 第 '+missed+' 步','证明把 (0,2) 相加 '+missed+' 次，结果不等于 (0,0)。'];
  const positive=/^0<(\d+)$/u.exec(key)?.[1];
  if (positive) entry=['② 正数','检验 '+positive+' 是正整数。'];
  const step=/^(\d+)•\(0,2\)=\(0,0\)$/u.exec(key)?.[1];
  if (step) entry=['② 回到零','检验走 '+step+' 步是否到达零元。'];
  const earlier=minimal.exec(key)?.[1];
  if (earlier) entry=['② 最小性','证明每个满足 0 < j < '+earlier+' 的整数 j 都有 j • (0,2) ≠ (0,0)。'];
  const proper=bothBounds.exec(key);
  if (proper) entry=['② 任取步数','若 '+proper[1]+' 是小于 '+proper[2]+' 的正整数，证明第 '+proper[1]+' 步没有回到零。'];
  const upper=upperBound.exec(key);
  if (upper) entry=['② 范围','假设 '+upper[1]+' < '+upper[2]+'，证明第 '+upper[1]+' 步没有回到零。'];
  const variable=variableStep.exec(key)?.[1];
  if (variable) entry=['② 最小性','证明第 '+variable+' 步没有回到零。'];
  const x = /^∃y,(\(-?\d+,\d+\))≠y∧3•\1=3•y$/u.exec(key);
  if (x) entry = ['③ 选择 y','已选 x = '+x[1]+'。找一个与它不同的 y，使 3 • y = 3 • '+x[1]+'。'];
  const test = /^(?:3•)?(\(-?\d+,\d+\))([≠=])(?:3•)?(\(-?\d+,\d+\))(?:∧3•\1=3•\3)?$/u.exec(key);
  if (!entry && test) {
    const [,a,,b] = test;
    if (key===a+'≠'+b+'∧3•'+a+'=3•'+b) {
      const triple=point=>{
        const [i,j]=point.slice(1,-1).split(',').map(BigInt);
        return '('+3n*i+','+(3n*j%6n)+')';
      };
      const left=triple(a), right=triple(b);
      const feedback=a===b ? '两个元素相同，不能作为反例。请修改其中一个。'
        :left!==right ? '两者的三倍分别为 '+left+' 和 '+right+'，不相等。请修改所选元素。'
        : '两个三倍都是 '+left+'。还需验证元素不同且三倍相等。';
      entry=['③ 验证两点',feedback];
    }
    if (key===a+'≠'+b) entry=['③ 元素不同','证明 '+a+' ≠ '+b+'。','看看哪一个坐标不同。'];
    if (key==='3•'+a+'=3•'+b)
      entry=['③ 三倍相等','证明 3 • '+a+' = 3 • '+b+'。','分别计算两个坐标，第二项要取除以 6 的余数。'];
  }
  if (!entry) return null;
  const [label,text,hint] = entry;
  return {label,text,hint};
}

// Resolve the next mathematical move from Lean's current goal. This also works
// after grouped introductions, renamed hypotheses or a different earlier proof.
export function productHelp(state,language) {
  const rows=state.context.flatMap(row=>{
    const match=/^(\S+)\s*:\s*(.+)$/u.exec(row);
    return match ? [[match[1],compact(match[2])]] : [];
  });
  const find=type=>rows.find(([,value])=>value===type)?.[0];
  const fresh=(base,start=0)=>{
    let i=start;
    while(rows.some(([key])=>key===base+(i||''))) i++;
    return base+(i||'');
  };
  const n=find('Nat') || 'n';
  const nameOf=type=>find(type.replaceAll('n',n));
  const all=nameOf('∀x,n•x=(0,0)');
  const expanded=find('∀(a:Int)(b:Fin6),'+n+'=0∨a=0∧'+n+'•b=0');
  const pos=nameOf('0<n');
  const zero=nameOf('n=0');
  const atPoint=rows.find(([,type])=>type.startsWith(n+'•(') && /^\(-?[1-9]\d*,\d+\)=\(0,0\)$/u.test(type.slice(n.length+1)))?.[0];
  const atZero=rows.some(([,type])=>type.startsWith(n+'•(0,') || type.startsWith(n+'=0∨'));
  const key=compact(state.target);
  // Keep the first panel mathematical. Control instructions belong
  // to the separately opened guide, using the student's actual local names.
  const say=instruction(language);
  const guide=(op,command,...steps)=>({op,command,steps});
  const make=(zh,en,example,operation)=>({reason:say(zh,en),example,operation});
  const introduce=(name,proposition,variable=false,shortcut=false)=>{
    const steps=[
      say('在「策略」里找到「{intro}」积木，点它右边的下拉框，选 '+name+'。如果已经显示 '+name+'，就不用再选。',
        'In Tactics, find {intro}. Choose '+name+' in the dropdown next to it. Skip this if it already shows '+name+'.'),
      say('点一下写着「{intro}」的积木。「工作区」会多出一步。',
        'Click the {intro} block itself. A new step appears in the workspace.'),
      variable
        ? say('看「证明状态」里的「'+name+' : Nat」。这表示你刚才引入了一个任意的自然数，名字叫 '+name+'。',
          'Look for '+name+' : Nat in the proof state. You have introduced an arbitrary natural number named '+name+'.')
        : say('看「证明状态」里的「'+name+' : '+proposition+'」。这次「{intro}」把箭头左边的条件变成了名叫 '+name+' 的假设。',
          'Look for '+name+' : '+proposition+' in the proof state. The premise to the left of the arrow is now an assumption named '+name+'.'),
    ];
    if(shortcut) steps[2]+=say('下次想一步引入变量和两个条件，可以改点「{intros}」。',
      ' To introduce the variable and both premises in one step, click {intros} instead.');
    return guide('intro','intro '+name,...steps);
  };
  const split=(zh,en)=>make(zh,en,'apply And.intro',guide('constructor','constructor',
    say('在「策略」里点一下「{constructor}」积木。它会把 ∧ 两边的要求拆开。',
      'Click {constructor}. The symbol ∧ means both parts are required. This creates two goals.'),
    say('看「证明状态」里的「现在要证」。先完成这一项，系统就会自动切换到下一项。','Complete the current goal first. The next one will appear automatically.')));
  const check=(zh,en,example='decide')=>make(zh,en,example,guide('decide','decide',
    say('在「策略」里点一下「{decide}」积木。这一步不用填任何框。','Click {decide}. Lean evaluates the concrete numbers in the current goal.'),
    say('看「证明状态」。如果又出现一个具体的算式，就再点一次「{decide}」。','Check the new goal if one remains. Each click verifies one case.')));
  const change=(zh,en)=>make(zh,en,undefined,{op:'undo'});
  const give=(which,zh,en)=>{
    const {caption}=witnessField(state.target,{witnessType:productType},say);
    return make(zh,en,undefined,guide('use',null,
      say('在「策略」里找到「{use}」积木，点旁边的「'+caption+'」输入框。',
        'In Tactics, find {use} and click the “'+caption+'” field.'),
      which==='k'
        ? say('只填你算出的步数，不用写 k =。填完还要证明这个数大于零。','Enter the step count without k =. Positivity is checked separately.')
        : say('填一个数对，格式为 (a,b)。把 a、b 换成你选的两个整数。','Enter a pair in the form (a,b), replacing both letters with integers.'),
      say('填好后点一下「{use}」积木。'+(which==='x'?'「证明状态」会显示你选的 x，接着再填 y。':'「证明状态」里会出现用你填的数写出的条件。'),
        'Then click {use}. '+(which==='x'?'You will choose y separately.':'You still need to verify the conditions.'))));
  };
  if(key===common) return make(
    '假设存在这样的正整数 n。第一项按整数相加，一个非零整数连续相加 n 次能变成零吗？',
    'Suppose a positive n works for every element. Can n copies of a nonzero integer sum to zero?',
    'intro n',introduce('n','Nat',true,true));
  if(key==='0<'+n+'→(∀x,'+n+'•x=(0,0))→False') {
    const name=fresh('hn');
    return make('现在考虑正整数 '+n+'。先假设次数大于零，看看它与回到零的条件能否同时成立。',
      'Assume the count is positive. Is that compatible with every element returning to zero?',
      'intro '+name,introduce(name,'0 < '+n));
  }
  if(key==='(∀x,'+n+'•x=(0,0))→False') {
    const name=fresh('h');
    return make('再假设同一个次数能让每个元素回到零。只要找到一个不可能回到零的元素，就有矛盾。',
      'Assume this count works for every element. One exception will contradict that claim.',
      'intro '+name,introduce(name,'∀ x, '+n+' • x = (0,0)'));
  }
  if(key==='False') {
    if(find('0<0')||nameOf('n<n')) return make('一个数不可能严格小于自己，所以这些条件不能同时成立。',
      'No number is strictly less than itself. The assumptions are inconsistent.','contradiction',
      guide('contradiction','contradiction',say('在「策略」里点一下「{contradiction}」积木。看到「证明状态」切换到第②问，就说明第①问完成了。',
        'False asks for a contradiction. Click {contradiction} to close the first question using the impossible inequality.')));
    if(zero && pos) {
      const command='rw ['+zero+'] at '+pos;
      return make('既然 '+n+' = 0，把正数条件里的 '+n+' 换成 0，会得到什么不等式？',
        'Substitute zero into the positivity assumption. What inequality do you get?',command,
        guide('rw',command,
          say('在「策略」里点「{rw}」旁边的等式框。在浮窗里选「'+zero+' : '+n+' → 0」这一行，箭头要朝右。触屏上再点「选用」。',
            'Open the rewrite rule picker. Choose '+zero+' in the direction '+n+' to 0. On touch screens, tap Choose.'),
          say('点「作用于」的下拉框，选 '+pos+'。这是要修改的条件。','Set At to '+pos+'. This is the hypothesis to change.'),
          say('点一下「{rw}」积木。看「证明状态」里的 '+pos+' 是否变成了 0 < 0。','Click {rw} and look for '+pos+' : 0 < 0.')));
    }
    if(atPoint) return make('第一项是非零整数。它的 '+n+' 倍等于零，说明 '+n+' 只能是多少？',
      'The first coordinate is nonzero. How many copies could sum to zero?', 'simp at '+atPoint,
      guide('simp','simp at '+atPoint,
        say('在「策略」里找到「{simp}」积木，点「作用于」的下拉框，选刚才的 '+atPoint+'。','In {simp}, change At from Goal to '+atPoint+'.'),
        say('点一下「{simp}」积木。在「证明状态」里找 '+atPoint+'，它应该变成「'+atPoint+' : '+n+' = 0」。','Click {simp}. Only '+atPoint+' changes. The goal is still False.')));
    if(expanded || all) {
      const fact=all || expanded;
      const suggested=fresh('h',1);
      return make(atZero?'刚选的数对第一项是零，不能限制相加的次数。换一个第一项非零的数对。':
        '条件 '+fact+' 对所有数对都成立。选一个第一项非零的数对，看看它能告诉你什么。',
        'The assumption '+fact+' applies to every pair. Choose one with a nonzero first coordinate.',undefined,
        guide('have',null,
          say('在「策略」里找到「{have}」积木。在下方的「取名」框填新名字，例如 '+suggested+'。','Give the new fact a fresh name such as '+suggested+'.'),
          say('点「依据」右边的选择框，在浮窗里选假设 '+fact+'。触屏上再点「选用」。','Open Fact and choose '+fact+'. On touch screens, confirm with Choose.'),
          all?say('在新出现的「代入」框里填数对，格式为 (a,b)。把 a、b 换成你选的整数。',
            'Enter your two integers as (a,b) in the new Input field.')
            :say('把两个坐标分别填入「参数 1」和「参数 2」。','Fill Arg 1 and Arg 2 with the two coordinates.'),
          say('回到输入框上方，点一下「{have}」积木。「证明状态」会多出一条用你取的名字标出的等式。',
            'Click {have} above the fields. The new equality appears under the name you chose.')));
    }
  }
  const cite=name=>make('已有条件直接给出了当前等式。','A local fact already states this equality.','exact '+name,
    guide('exact','exact '+name,say('在「策略」里点「{exact}」旁边的选择框，在浮窗里选「'+name+'」，再点「{exact}」积木。',
      'Open the picker beside {exact}, select '+name+' and click the block.')));
  if(key===n+'=0') {
    if(zero) return cite(zero);
    if(all || expanded || atPoint) return make('把 (1,0) 加若干次，第一项就是相加的次数。','The first coordinate of repeated sums of (1,0) is the count.',
      'apply firstCoord',guide('apply','apply firstCoord',say('在「策略」里点「{apply}」旁边的选择框，在浮窗选「比较数对的第一坐标」。把「作用于」设为「目标」，再点「{apply}」积木。','Select “Compare first coordinates” beside {apply}, set At to Goal and click the block.')));
  }
  if(key===n+'•(1,0)=(0,0)' && find(key)) return cite(find(key));
  if(key===n+'•(1,0)=(0,0)' && (all || expanded)) {
    const term=all?all+' (1,0)':expanded+' 1 0';
    return make('全称条件对这个数对也成立。','Apply the universal assumption to this pair.','exact '+term,
      guide('exact','exact '+term,say('在「策略」里点「{exact}」旁边的选择框，选「输入 Lean 表达式…」。填 '+term+'，点「确认参数」，再点「{exact}」积木。','Enter '+term+' manually in {exact}, confirm and click the block.')));
  }
  if(key===period) return give('k','只看第二项。从 0 开始每次加 2，记录除以 6 的余数，直到第一次得到 0。',
    'Start at zero. Add two repeatedly modulo six. When do you first reach zero again?');
  const k=proposed.exec(key)?.[1];
  if(k) {
    if(periodIssue(k)) return change('周期是第一次回到零的正步数。逐次写出余数，检查你选的次数。','Check the first positive return, not just any return.');
    return split('要验证周期，需要说明次数为正、这一步回到零、此前没有回到零。','Prove positivity, a return, and the absence of any earlier positive return.');
  }
  if(remaining.test(key)) return split('还要分别说明这一步回到零，以及之前每一步都没有回到零。','Separate return from minimality.');
  if(/^6∣\d+\*2$|^\d+\*2≤6$/u.test(key)) return check('先计算式子两边的值，再判断这个条件是否成立。','Compute both sides before comparing them.');
  if(/^0<\d+$/u.test(key)) return check('周期要从正整数中选。这个数大于零吗？','The order must be positive. Is the proposed number positive?');
  if(/^\d+•\(0,2\)=\(0,0\)$/u.test(key)) return check('把次数乘以 2，再求除以 6 的余数。','Multiply the count by two and take the remainder modulo six.','rw [zero_iff_dvd]');
  if(minimal.test(key)) {
    const name=fresh('j');
    return make('要排除所有更早的正步数，先任取一个小于所选周期的正整数。','Consider an arbitrary earlier positive step.',
      'intro '+name,introduce(name,'Nat',true,true));
  }
  const proper=bothBounds.exec(key);
  if(proper) {
    const name=fresh('h'+proper[1]);
    return make('更早的步数也要大于零。','The earlier step must be positive.','intro '+name,introduce(name,'0 < '+proper[1]));
  }
  const upper=upperBound.exec(key);
  if(upper) {
    const name=fresh('h'+upper[1]+'k');
    return make('还要用到 '+upper[1]+' 严格小于 '+upper[2]+' 这个上界。','Use the strict upper bound on '+upper[1]+'.',
      'intro '+name,introduce(name,upper[1]+' < '+upper[2]));
  }
  const variable=variableStep.exec(key)?.[1];
  if(variable) return make('上下界之间有哪些自然数？对每个可能的步数分别验证。','Which natural numbers lie strictly between the bounds?',
    'interval_cases '+variable,guide('interval_cases','interval_cases '+variable,
      say('在「策略」里找到「{interval_cases}」积木。点「变量」的下拉框，选 '+variable+'。如果已经选好了，就不用再选。',
        'Select '+variable+' under Variable in {interval_cases}. Both strict bounds are required.'),
      say('点一次「{interval_cases}」。「证明状态」会列出每个可能步数对应的目标，先做第一项。','Click {interval_cases} and prove each resulting case in turn.')));
  const step=concreteStep.exec(key)?.[1];
  if(step) {
    if(BigInt(step)*2n%6n===0n) return change('这一步已经回到零，所选的周期过大。','This earlier step also returns to zero. Your proposed order is too large.');
    return check('计算 '+step+' × 2 除以 6 的余数。它能说明这个数对不等于零吗？','Compute the remainder of '+step+' × 2 modulo six. Is the pair nonzero?');
  }
  if(key===pair) return give('x','第一项按整数相加，第二项只记录余数。两个不同的数对，哪一项可能有相同的三倍？',
    'One coordinate is an integer and the other a residue. Which allows different values with equal triples?');
  if(key.startsWith('∃y,')) return give('y','保持第一项不变。第二项要不同，而且两者之差乘以 3 后应是 6 的倍数。',
    'Keep the first coordinate. The difference of the second coordinates must be nonzero and become zero after tripling modulo six.');
  const pairs=/^(3•)?\((-?\d+),(\d+)\)(≠|=)(?:3•)?\((-?\d+),(\d+)\)(∧.*)?$/u.exec(key);
  if(!pairs) return null;
  const [,triple,a,b,,c,d,both]=pairs;
  if(a===c && Number(b)%6===Number(d)%6 && !triple) return change('两个数对表示同一个元素。要使元素不同，至少一个坐标必须不同。','The two pairs coincide. At least one coordinate must differ.');
  if((both || triple) && (a!==c || Number(b)%2!==Number(d)%2)) return change('这两个元素的三倍不同。检查第一项是否相同，以及第二项之差的三倍能否被 6 整除。','The triples differ. Compare the first coordinates and triple the difference in the second ones.');
  if(both) return split('要否定消去律，既要两个元素不同，又要它们的三倍相等。','A counterexample needs distinct elements with equal triples.');
  return triple ? check('逐项算三倍。第二项的差是 6 的倍数时，余数相同。','Compute both triples, reducing the second coordinates modulo six.')
    : check('比较两个数对的第二项，验证它们不同。','Compare the second coordinates to verify distinctness.');
}
