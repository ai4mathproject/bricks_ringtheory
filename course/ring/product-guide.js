export const productDefinitions = [
  ['R','直积环 R','R = ℤ × (ℤ/6ℤ)。元素是数对 (a,b)，第一项是整数，第二项用 0 到 5 表示。零元是 (0,0)。','两个坐标分别运算，只有第二项取模 6。','abbrev R'],
  ['smul','加法倍数 n • x','把 n 个 x 相加。例如 3 • x = x + x + x。','从零元出发，每走一步加一次 x。走 n 步到达 n • x。'],
  ['order','加法周期','x 的加法周期是使 k • x = (0,0) 的最小正整数 k。','从零开始，每次加一个 x。第 k 步第一次回到零，意味着对所有满足 0 < j < k 的整数 j，都有 j • x ≠ (0,0)。'],
  ['remainders','余数表 remainders k','按顺序列出第 1 步到第 k−1 步的第二项。','每次加 (0,2)，第 j 步的第二项就是 2j 除以 6 的余数。表中不含起点和第 k 步。','abbrev remainders'],
  ['divides','整除 a ∣ b','存在整数 t 使 b = a·t。','特别地，6 ∣ b 等价于 b 除以 6 的余数是 0。'],
].map(([id,label,signature,description,source])=>({id,label,signature,description,source,referenceOnly:['remainders','divides'].includes(id)}));

export const productDefinitionsEn = [
  ['R','Product ring R','R = ℤ × (ℤ/6ℤ). The second coordinate is reduced modulo six.','The additive identity is (0,0).'],
  ['smul','Repeated addition','n • x is the sum of n copies of x.','Start at zero and add x at every step.'],
  ['order','Additive order','The additive order of x is the least positive integer k such that k • x = (0,0).','For every integer j with 0 < j < k, we must have j • x ≠ (0,0).'],
  ['remainders','Remainders','remainders k lists the second coordinates of the first k−1 positive multiples of (0,2).','The entry at index j starting at 1 is 2j modulo six.'],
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
const earlierValues=/^\[([0-5,]+)\]=remainders(\d+)$/u;
function traceIssue(trace) {
  const values=trace[1].split(',').map(Number);
  if (BigInt(values.length)+1n!==BigInt(trace[2]))
    return '只列出第 1 步到第 '+(BigInt(trace[2])-1n)+' 步的余数，不包含起点和最后一步。';
  const mismatch=values.findIndex((r,i)=>r!==(i+1)*2%6);
  return mismatch<0 ? '' : '第 '+(mismatch+1)+' 步的余数不对，请重新计算。';
}
const pair = '∃xy,x≠y∧3•x=3•y';
const readings = new Map([
  ['('+common+')∧('+period+')∧('+pair+')',['三问','判断能否让所有元素同时回到零，求出 (0,2) 的周期，并找一对三倍相等的不同元素。']],
  [common,['① 同一个 n','证明不存在一个正整数 n，能使每个元素 x 都满足 n • x = (0,0)。','目标以 ∀ n 开头。用 intro n 引入变量 n，它代表任意一个自然数。']],
  ['0<n→(∀x,n•x=(0,0))→False',['① 正整数','若 n 是正整数且所有元素的 n 倍为零，推出矛盾。','目标现在以 0 < n → 开头。还是用 intro，这次用 intro hn 引入假设 hn，即 0 < n。']],
  ['(∀x,n•x=(0,0))→False',['① 假设','假设对每个元素 x 都有 n • x = (0,0)，然后找出矛盾。','用 intro h 引入第二条假设。h 表示这条对所有元素都成立的条件。']],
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
  const missed=/^(\d+)•\(0,2\)≠\(0,0\)$/u.exec(key)?.[1];
  if (missed) entry=['② 排除一步','证明第 '+missed+' 步没有回到零。'];
  const positive=/^0<(\d+)$/u.exec(key)?.[1];
  if (positive) entry=['② 正数','检验 '+positive+' 是正整数。'];
  const step=/^(\d+)•\(0,2\)=\(0,0\)$/u.exec(key)?.[1];
  if (step) entry=['② 回到零','检验走 '+step+' 步是否到达零元。'];
  const trace=earlierValues.exec(key);
  if (trace) entry=['② 核对余数',traceIssue(trace)||'核对所填的余数是否依次等于第 1 步到第 '+(BigInt(trace[2])-1n)+' 步的第二项。'];
  const nonzero=/^¬0∈\[([0-5,]+)\]$/u.exec(key);
  if (nonzero) entry=['② 排除提前返回','证明这些余数中没有 0。'];
  const earlier=minimal.exec(key)?.[1];
  if (earlier) entry=['② 最小性','证明每个满足 0 < j < '+earlier+' 的整数 j 都有 j • (0,2) ≠ (0,0)。'];
  const proper=/^0<j→j<(\d+)→j•\(0,2\)≠\(0,0\)$/u.exec(key);
  if (proper) entry=['② 任取步数','若 j 是小于 '+proper[1]+' 的正整数，证明第 j 步没有回到零。'];
  const upper=/^j<(\d+)→j•\(0,2\)≠\(0,0\)$/u.exec(key);
  if (upper) entry=['② 范围','假设 j < '+upper[1]+'，证明第 j 步没有回到零。'];
  if (key==='j•(0,2)≠(0,0)') entry=['② 最小性','证明第 j 步没有回到零。'];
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
  const fresh=base=>{
    let name=base;
    for(let i=1;rows.some(([key])=>key===name);i++) name=base+i;
    return name;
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
  const make=(zh,en,example)=>({reason:language==='zh'?zh:en,example});
  const split='apply And.intro';
  if (key===common) return make('第一项按整数相加。任取一个自然数，想想第一项非零的元素反复相加会怎样。','How does a nonzero integer change after repeated addition? Start with an arbitrary natural number.','intro n');
  if (key==='0<'+n+'→(∀x,'+n+'•x=(0,0))→False') return make('反证法的第一个条件是次数为正。给这个假设取个名字。','Name the assumption that the number of steps is positive.','intro '+fresh('hn'));
  if (key==='(∀x,'+n+'•x=(0,0))→False') return make('再假设同一个次数能让每个元素回到零。这个条件稍后可以用于任意一个数对。','Assume that the same number of steps sends every pair to zero.','intro '+fresh('h'));
  if (key==='False') {
    if (find('0<0') || nameOf('n<n')) return make('任何数都不可能严格小于自身。现在可以直接推出矛盾。','No number is strictly less than itself. Close this branch by contradiction.','contradiction');
    if (zero && pos) return make('要让矛盾显现出来，把等式 '+zero+' 代入正数条件 '+pos+'。在“改写”中选正向等式，再把“作用于”设为 '+pos+'。','Rewrite '+pos+' using '+zero+' to make the contradiction explicit.','rw ['+zero+'] at '+pos);
    if (atPoint) return make('第一项是非零整数。要让它的倍数等于零，次数必须是多少？试着化简 '+atPoint+'。','The first coordinate is nonzero. Simplify '+atPoint+' to see which multiple could be zero.','simp at '+atPoint);
    if (expanded) return make('假设已经按坐标展开，请分别代入整数和模 6 的剩余类。','Supply the two coordinates as separate arguments to the expanded assumption.');
    if (all) return make(atZero ? '这个元素的第一项是零。换一个第一项非零的元素，仍然可以使用原来的全称假设。' : '全称假设对每个数对都成立。用“建立中间结论”自己选一个数对，让第一项提供有用的信息。','Choose a pair with a nonzero first coordinate. Apply the universal hypothesis to it using the new fact block.');

  }
  if (key===n+'=0') {
    if (zero) return make('已有假设直接给出了当前等式。','Cite the equality already in your assumptions.','exact '+zero);
    if(all || expanded || atPoint) return make('把 (1,0) 加若干次，第一项就是相加的次数。应用第一坐标的性质。','Apply the first-coordinate lemma to the repeated sum of (1,0).','apply firstCoord');
  }
  if (key===n+'•(1,0)=(0,0)' && (all || expanded || atPoint)) return make('把全称假设中的元素取为 (1,0)，就得到了这个等式。','Specialize the universal hypothesis at (1,0).','exact '+(atPoint || (all ? all+' (1,0)' : expanded+' 1 0')));
  if (key===period) return make('只看第二项。从 0 开始每次加 2，记录每次除以 6 的余数，直到第一次得到 0。','Start at zero. Add two repeatedly modulo six and count the steps to the first return.');
  const k=proposed.exec(key)?.[1];
  if (k) {
    if (periodIssue(k))
      return make('回到“给出”积木修改周期。逐次记录余数，注意第一次得到零的位置。','Edit the proposed period. Track the remainders up to the first positive return.');
    return make('一个周期要满足三个条件：次数为正、回到零、之前没有回到零。','Separate positivity, return, and minimality.','apply And.intro');
  }
  if (remaining.test(key)) return make('把“回到零”和“没有更早回到零”分别证明。','Separate the return from minimality.',split);
  if (/^6∣\d+\*2$|^\d+\*2≤6$|^\d+•\(0,2\)≠/u.test(key)) return make('这是一个具体的数值判断，先自行计算再核对。','Compute the concrete values, then check them.','decide');
  if (/^0<\d+$/u.test(key)) return make('周期要从正整数中选。核对这个不等式。','Check that the proposed period is positive.','decide');
  if (/^\d+•\(0,2\)=\(0,0\)$/u.test(key)) return make('把次数乘以 2，再求除以 6 的余数。','Multiply the number of steps by two and reduce modulo six.','rw [zero_iff_dvd]');
  if (minimal.test(key)) {
    if (minimal.exec(key)?.[1]==='1') return make('0 和 1 之间没有正整数。','There are no positive integers below one.','exact belowOne');
    return make('可以逐项列出余数，也可以用 excludeLast 从最后一步往前排除，或用 belowModulus 比较 2j 与 6 的大小。','List the remainders, exclude the last step recursively or show that 2j stays below six.');
  }
  const trace=earlierValues.exec(key);
  if (trace) {
    const feedback=traceIssue(trace);
    if (feedback) return make(feedback,'Check the length and order of your remainders.');
    return make('核对每一步的计算以及余数的个数。','Check the order and number of remainders.','decide');
  }
  if (key.startsWith('¬0∈[')) return make('如果此前的余数中没有零，就排除了所有更小的正整数。','Excluding zero from this list proves that no earlier positive step returns to zero.','decide');
  if (key===pair) return make('第一项是普通整数，第二项只记录余数。想想两个不同的数对在哪一项上可能有相同的三倍。','Which coordinate might give equal triples for distinct inputs?');
  if (key.startsWith('∃y,')) return make('保持第一项不变。第二项要不同，而且两者之差乘以 3 后应是 6 的倍数。','Keep the first coordinate. Choose a different second coordinate so three times the difference is divisible by six.');
  const pairs=/^(3•)?\((-?\d+),(\d+)\)(≠|=)(?:3•)?\((-?\d+),(\d+)\)(∧.*)?$/u.exec(key);
  if (!pairs) return null;
  const [,triple,a,b,,c,d,both]=pairs;
  if (a===c && Number(b)%6===Number(d)%6 && !triple)
    return make('两个数对表示同一个元素。回到选择第二个元素的步骤，将第二项加 2 后取模 6。','The two elements coincide. Change the second witness by adding 2 to its second coordinate modulo 6.');
  if ((both || triple) && (a!==c || Number(b)%2!==Number(d)%2))
    return make('这两个元素的三倍不同。回到第二个见证，保持第一项相同，让第二项相差 2。','These triples differ. Revisit the second witness and keep the first coordinate while changing the second by 2.');
  if (both) return make('分别检查元素互不相同、三倍相等。','Check distinctness and equality of the triples separately.',split);
  return triple ? make('逐项算三倍。第二项的差是 6 的倍数，所以余数相同。','Triple both pairs. The second coordinates differ by a multiple of 6.','decide')
    : make('比较两个数对的第二项，验证它们不同。','Compare the second coordinates to verify distinctness.','decide');
}
