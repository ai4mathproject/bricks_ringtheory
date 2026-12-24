import {dyadicCards} from './world-one-cards.js';
import {dyadicField} from './witness-editor.js';
import {subringLaws,criteria} from './subring.js';
import {lesson} from './lesson.js';
import {prepare,move,firstName} from './world-one.js';

const tests=criteria({
  member:x=>'∃ m k, '+x+' = D m k',
  binary:op=>'∀ (a : Int) (k : Nat) (b : Int) (l : Nat), ∃ m n, D a k '+op+' D b l = D m n',
  unary:'∀ (a : Int) (k : Nat), ∃ m n, -(D a k) = D m n',
  conclusion:'subring (dyadic D)',
});
const dyadicDefinitions=`${subringLaws}

def dyadic {Q : Type} (D : Int → Nat → Q) (x : Q) : Prop := ∃ m k, x = D m k
section
variable {Q : Type} [Sub Q] [Mul Q] [OfNat Q 0] [OfNat Q 1] [Add Q] [Neg Q]
  [SubtractionLaws Q] {D : Int → Nat → Q}
${tests.source}
end

theorem viaIntegers {Q : Type} [Div Q] [OfNat Q 0] {Z : Int → Q} {D : Int → Nat → Q}
    (inc : ∀ a, ∃ m k, Z a = D m k) :
    ∀ a b, Z b ≠ 0 → ∃ m k n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l := by
  intro a b hb
  obtain ⟨m,k,ha⟩ := inc a
  obtain ⟨n,l,hb'⟩ := inc b
  refine ⟨m,k,n,l,?_,?_⟩
  · rw [← hb']
    exact hb
  · rw [ha,hb']

theorem noInverse {Q : Type} [Mul Q] [OfNat Q 1] [OfNat Q 3] {D : Int → Nat → Q}
    (h : ∀ m k, ¬ 3 * D m k = 1) : ¬ ∃ x, dyadic D x ∧ 3*x = 1 := by
  rintro ⟨_,⟨m,k,rfl⟩,eq⟩
  exact h m k eq

theorem fractionImage {Q : Type} [Div Q] [OfNat Q 0] {Z : Int → Q} {D : Int → Nat → Q}
    (rat : ∀ q, ∃ a b, Z b ≠ 0 ∧ q = Z a / Z b)
    (cover : ∀ a b (hb : Z b ≠ 0), ∃ m k n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l) :
    ∀ q, ∃ x y, dyadic D x ∧ dyadic D y ∧ y ≠ 0 ∧ q = x/y := by
  intro q
  obtain ⟨a,b,hb,rfl⟩ := rat q
  obtain ⟨m,k,n,l,hn,hq⟩ := cover a b hb
  exact ⟨_,_,⟨m,k,rfl⟩,⟨n,l,rfl⟩,hn,hq⟩`;

const dyadic=lesson('1-4','分母为二的幂','Dyadic fractions',
'设 S = {m/2ᵏ | m ∈ ℤ，k ∈ ℕ}。\n① 证明 S 是 ℚ 的子环。任选一种子环判据，按需要写出分子和分母指数。\n② 判断 3 在 S 中是否可逆，说明理由。\n③ 将 S 的分式域自然嵌入 ℚ。任取整数 a、b 且 b ≠ 0，说明能否找到 x、y ∈ S，使 y ≠ 0 且 a/b = x/y。由此描述像。',
'Let S consist of m/2ᵏ for integers m and nonnegative k. Prove that S is a subring of ℚ, decide whether 3 is invertible in S and describe the image of its fraction field in ℚ.',
'先选一组子环条件，再分别验证。','Choose a subring test and verify its conditions.',
'(Q : Type) [Sub Q] [Mul Q] [Div Q] [OfNat Q 0] [OfNat Q 1] [OfNat Q 3] [Add Q] [Neg Q] [SubtractionLaws Q] (D : Int → Nat → Q) (Z : Int → Q)',
`zeroD : (0:Q) = D 0 0 # 零的标准表示
oneD : ∀ m k, (1:Q) = D m k ↔ m = (2:Int)^k # 分母非零时，分数等于 1 恰好意味着分子等于分母
sumD : ∀ a k b l, D a k + D b l = D (a*2^l+b*2^k) (k+l) # 通分后相加
negD : ∀ a k, -(D a k) = D (-a) k # 相反数的分子变号
diff : ∀ a k b l, D a k - D b l = D (a*2^l-b*2^k) (k+l) # 通分后相减
prodD : ∀ a k b l, D a k * D b l = D (a*b) (k+l) # 分数相乘
clearDen : ∀ m k, 3 * D m k = 1 ↔ (3:Int)*m = 2^k # 乘以非零的分母，等式两边同时去分母
coprime : ∀ m k, ¬ (3:Int)*m = 2^(k:Nat) # 2 的非负整数次幂不可能是 3 的倍数
integer : ∀ m, D m 0 = Z m # 分母为 1 的分数与对应的整数相等
rational : ∀ q, ∃ a b, Z b ≠ 0 ∧ q = Z a / Z b # 每个有理数都可表示为两个整数的商`,
'subring (dyadic D) ∧ (¬ ∃ x, dyadic D x ∧ 3*x = 1) ∧ ∀ q, ∃ x y, dyadic D x ∧ dyadic D y ∧ y ≠ 0 ∧ q = x/y',
`apply subringSubMul
use 1
use 0
rw [oneD]
decide
intros
use (a*2^l-b*2^k)
use (k+l)
apply diff
intros
use (a*b)
use (k+l)
apply prodD
rw [clearDen]
apply coprime
intros
use a
use 0
use b
use 0
rw [integer]
rw [integer]
constructor
exact hb
rfl`,dyadicDefinitions,{
  witnessType:({target})=>dyadicField(target)?.type,
  intro:['m','k','a','b','hb'],apply:['And.intro','zeroMem','viaIntegers','sumD','negD'],exact:['zeroD'],assumption:[''],have:['fact := hb'],symm:[''],rw:['diff','prodD','oneD'],
});
dyadic.theoremHeader+=`
  have zeroMem : ∃ m k, (0:Q) = D m k := ⟨0,0,zeroD⟩
  refine ⟨?closed, noInverse (fun m k => ?inverse), fractionImage rational ?image⟩`;

const unity='use 1\nuse 0\nrw [oneD]\ndecide';
const difference='intros\nuse (a*2^l-b*2^k)\nuse (k+l)\napply diff';
const product='intros\nuse (a*b)\nuse (k+l)\napply prodD';
const sum='intros\nuse (a*2^l+b*2^k)\nuse (k+l)\napply sumD';
const neg='intros\nuse (-a)\nuse k\napply negD';
const finalSteps='rw [clearDen]\napply coprime\napply viaIntegers\nintro a\nuse a\nuse 0\nrw [integer]';
dyadic.fixtures.valid.push(...[
  ['apply subringTest','use 0','use 0','exact zeroD',unity,difference,product,finalSteps],
  ['apply subringAddNegMul',unity,sum,neg,product,finalSteps],
  ['apply subringAddGroup','apply zeroMem',sum,neg,unity,product,finalSteps],
  ['apply subringSubMul',unity.replace('use 1\nuse 0','use 2\nuse 1'),difference,
    'intros\nuse (b*a)\nuse (l+k)\nrw [Int.mul_comm]\nrw [Nat.add_comm]\napply prodD',finalSteps],
].map(parts=>parts.join('\n')));

dyadic.blocks.find(b=>b.argumentKind==='witness').dyadic=true;
const zero='① 零元', add='① 和', negation='① 相反数', one='① 单位元', sub='① 差', mul='① 积', inverse='② 逆元', image='③ 分式域的像';
function read(goal,facts) {
  if (goal==='subring (dyadic D)') return move('① 子环','证明 S 是有理数环的子环。','如果集合含 1 且对减法封闭，为什么它一定也含 0？还需要检查哪种运算？','Choose a subring criterion. Subtraction gives zero from one.','apply subringSubMul');
  if (goal.startsWith('subring (dyadic D)')) return move('三个问题','证明子环封闭性，判断 3 是否可逆，并确定分式域的像。');
  const binder=firstName(goal);
  const compact=goal.replaceAll(' ','');
  if (/^\d+ = 2 \^ \d+$/u.test(goal))
    return move(one,'核对分子和分母的值是否相等。','先算出 2 的这个幂，再核对等式。','Evaluate the power of two and check the equality.','decide');
  if (/¬3\*/u.test(compact)) {
    if (binder) return move(inverse,'证明无论怎样选择整数 m 和非负整数 k，都有 3·(m/2ᵏ) ≠ 1。','把假想逆元写成一个分数，任取它的分子和分母指数。',
      'Take an arbitrary numerator and exponent.','intros');
    if (compact.includes('D')) return move(inverse,'证明 3 乘这个分数不等于 1。','分母不为零，等式两边乘以它会得到什么整数等式？',
      'Clear the nonzero denominator.','rw [clearDen]');
    return move(inverse,'证明 3 的倍数不可能等于 2 的非负整数次幂。','比较两边能否被 3 整除。','Compare divisibility by three.','apply coprime');
  }
  const part=goal.includes(' - D ')?sub:goal.includes(' + D ')?add:goal.includes(' * D ')?mul:
    /-\(?D /u.test(goal)?negation:goal.includes('1 = D ')?one:goal.includes('0 = D ')?zero:null;
  if(binder && part) return move(part,'用任意分子和非负整数指数表示元素，证明'+part.slice(2)+'仍属于 S。',
    '先任取参与运算的分子与分母指数。','Introduce the coordinates of the input fractions.','intros');
  if(!goal.includes(' / ') && /Z \S+ = D /u.test(goal)) {
    if (binder) return move(image,'证明每个整数都能写成 S 中的分数。','任取一个整数。','Consider an arbitrary integer.','intro '+binder);
    if (goal.startsWith('∃')) return move(image,'给出同一个整数在 S 中的分数表示。','哪个 2 的幂可以作整数的分母？','Which power of two can represent an integer denominator?');
    return move(image,'验证所填分数恰好等于这个整数。','比较分母与 1。','Compare the denominator to one.','rw [integer]');
  }
  if (binder || goal.includes(' → ')) return move(image,'给定任意有理数 a/b，证明它能写成两个 S 中元素的商，且除数非零。',
    '先引入任意整数 a、b 以及分母非零的条件。','Take two arbitrary integers and assume the denominator is nonzero.','intros');
  const pending=/^∃ (.+?), /u.exec(goal)?.[1].split(' ');
  if(goal.includes(' / ') || /^(?:Z |D )[^≠]* ≠ 0$/u.test(goal)) {
    const fraction=goal.match(/Z (\S+) \/ Z (\S+) =/u);
    const q=fraction?fraction[1]+'/'+fraction[2]:'给定的有理数';
    if(pending) {
      const [part,field]=({m:['x','分子'],k:['x','分母指数'],n:['y','分子'],l:['y','分母指数']})[pending[0]] ?? ['分数','坐标'];
      if (compact.includes('D0l≠0')) return move(image,'这个选择使 y 的分子为零，y 不能作除数。','修改 y 的分子，再检查分母不为零的条件。','The denominator of the quotient cannot be zero.');
      return move(image,'要使 '+q+' = x/y，请给出 '+part+' 的'+field+'。',
        field==='分子'?'尝试把原分数的两个整数分别看成 S 中的元素。':'哪个非负整数能让 2 的幂等于 1？',
        field==='分子'?'Regard each of the two integers as an element of S.':'Which power of two is one?');
    }
    if (/D \S+ 0\b/u.test(goal)) return move(image,goal.startsWith('Z ') && goal.includes(' ∧ ')?
      '除数已经写成了整数。还要核对被除数的表示。':'核对分母为 1 的分数与原整数的关系。','把分母为 1 的分数改写成整数。','Rewrite a fraction with denominator one as an integer.','rw [integer]');
    if (goal.includes('D ')) return move(image,'验证除数非零以及所构造的商等于给定分数。','检查你选择的分子和指数能否还原原来的两个整数。','Check whether your choices represent the intended integers.');
    if (goal.includes(' ∧ ')) return move(image,'证明除数非零，并核对商的值。','将两个条件分开验证。','Prove the two conditions separately.','constructor');
    if (goal.endsWith(' ≠ 0')) {
      const proof=[...facts].find(([,type])=>type===goal)?.[0];
      return move(image,'证明作为除数的整数非零。','引用分母非零的条件。','Use the nonzero denominator hypothesis.',proof?'exact '+proof:undefined);
    }
    const [left,right]=goal.split(' = ');
    return move(image,'验证所选两个元素的商为 '+q+'。','比较等式两边的分子和分母。','Compare the two quotients.',left===right?'rfl':undefined);
  }
  const item=part;
  if (!item) return null;
  const candidate=/^1 = D (\d+) (\d+)$/u.exec(goal);
  if (candidate) {
    const bits=BigInt(candidate[1]).toString(2);
    if(!/^10*$/u.test(bits) || BigInt(bits.length-1)!==BigInt(candidate[2]))
      return move(one,'这个分数不等于 1。请比较分子与分母的值。','要让一个分数等于 1，它的分子和分母应当是什么关系？','The second input is the exponent.');
  }
  const name=item===zero?'0':item===one?'1':item===negation?'−(a/2ᵏ)':item===add?'a/2ᵏ + b/2ˡ':item===sub?'a/2ᵏ − b/2ˡ':'(a/2ᵏ)·(b/2ˡ)';
  if(item===sub && compact.includes('=D(a-b)')) return move(sub,'这样相减忽略了分母。比如 1/2 − 1/4 不是零，而所填的分子是零。',
    '通分时分子和分母要乘同一个数。','Scale the numerator as well as the denominator.');
  if(item===mul && compact.endsWith('=D(a*b)(k*l)')) return move(mul,'取 k = l = 1，两个分母相乘得到 4，所填指数却给出分母 2。',
    '比较两个同底数幂相乘时的指数。','Recall the exponent law for a product of powers.');
  if (pending) {
    const numerator=pending.length===2;
    const zh=item===zero?'分数为零时，分子有什么特点？':item===negation?'分数变号时需要改变分母吗？':
      item===one?'先想一想 1 可以用哪个 2 的幂作分母。':item===sub || item===add
      ? numerator?'试用两个分母的积作公分母。原来的两个分子要分别乘什么？':'公分母是两个 2 的幂的乘积。如何把它写成一个 2 的幂？'
      : numerator?'先分别相乘两个分子和两个分母。':'同底数幂相乘，指数如何变化？';
    return move(item,'把 '+name+' 写成 S 中的分数，给出'+(numerator?'整数分子。':'分母中 2 的指数。'),
      zh,numerator?'Use a common denominator for subtraction, or multiply numerators for multiplication.':'Give only the exponent of two.');
  }
  if(item===mul && compact.endsWith('=D(b*a)(l+k)'))
    return move(mul,'核对两个分子的乘积。','两个整数相乘，交换顺序后积会改变吗？','Compare the factors in the numerator.','rw [Int.mul_comm]');
  if(item===mul && compact.endsWith('=D(a*b)(l+k)'))
    return move(mul,'核对相加的指数。','两个指数相加，可以交换顺序吗？','Can the two exponents be added in either order?','rw [Nat.add_comm]');
  const rule=item===sub?'diff':item===add?'sumD':item===negation?'negD':'prodD';
  return move(item,'验证分子和分母指数确实表示 '+name+'。','将所填结果与相应的分数运算公式核对。','Verify your representation using the matching fraction identity.',item===one?'rw [oneD]':item===zero?'exact zeroD':'apply '+rule);
}
const rules={zeroD:'零的表示',zeroMem:'零属于 S',sumD:'通分相加',negD:'分数取负',viaIntegers:'通过包含所有整数证明覆盖',oneD:'分数等于 1 的判据',diff:'通分相减',prodD:'分数相乘',clearDen:'消去分母',integer:'分母为 1',coprime:'3 不整除 2 的幂','And.intro':'分别证明两项'};
dyadic.priorTheorems.push(...[
  ['zeroMem','∃ m k, 0 = D m k','零可写成分母为 1 的分数。'],
  ['viaIntegers','(∀ a, ∃ m k, Z a = D m k) → ∀ a b, Z b ≠ 0 → ∃ m k n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l','若 S 包含所有整数，每个有理数都是 S 中两个元素的商。'],
  ['Int.mul_comm','∀ a b : Int, a*b = b*a','整数乘法交换律'],
  ['Nat.add_comm','∀ k l : Nat, k+l = l+k','指数加法交换律'],
].map(([name,type,description])=>({name,description,descriptionLang:'zh',signature:name+' : '+type,declaration:name+' : '+type})));
function walkthrough(state,goal,facts,{say,guide,standard,click,label}) {
  const cmd=state.example;
  const field=dyadicField(goal,say);
  if(field) {
    // A bad numerator can leave a valid existential goal for the exponent.
    // Correct the earlier choice before advising a second input.
    if(/=D\(a-b\)|D0l≠0/u.test(goal.replaceAll(' ',''))) return {op:'undo'};
    const next=guide('use',null,
      say('在「策略」里找到「{use}」积木。确认输入框旁写的是「'+field.caption+'」。',
        'In Tactics, find {use}. Check that the field is labelled “'+field.caption+'”.'),
      field.numerator?
        say('只填'+(field.part?field.part+' 的':'')+'整数分子或分子表达式，不用写分数线。再点一下「{use}」积木。','Enter just the integer numerator or its expression, without a fraction bar. Then click {use}.'):
        say('只填'+(field.part?field.part+' 分母中':'')+' 2 的指数，可以是自然数或式子。不要把整个分母填进去。填好点「{use}」积木。','Enter only the exponent of 2, as a natural number or expression. Leave out the base and click {use}.'),
      field.numerator?
        say('下一步仍用「{use}」，在自然数框里填分母的指数。','Next supply the denominator exponent as a natural number.'):
        field.part==='x'?
          say('x 已经填完。接下来在整数框里填 y 的分子。','This finishes x. Next supply the numerator of y.'):
          say('看「证明状态」里刚写出的分数，核对分子和指数。','Check the proposed fraction in the proof state.'));
    if(state.label===zero && field.numerator)
      next.steps.push(say('也可以直接在「{apply}」里选「零属于 S」，把「作用于」设为「目标」，点「{apply}」积木。','Alternatively, choose zeroMem in {apply}, set At to Goal and click the block.'));
    return next;
  }
  if(cmd==='decide') return click('decide',
    say('这一步不用填数字。系统会比较等号两边的值，等式成立就进入下一项。','The two numbers are checked automatically. No input is needed.'));
  if(cmd==='rfl') return click('rfl',
    say('两边已经是同一个商。这一步完成后查看是否还有目标。','Both sides are the same quotient. Check whether any goals remain.'));
  if(cmd==='intros' && /^∀ \(a b : Int\), Z b ≠ 0/u.test(goal)) {
    const next=standard(cmd);
    next.steps[1]=say('在「证明状态」里找到 a、b 和分母非零的条件。接下来分别给出 x 和 y 的分子、指数。','Look for a, b and the nonzero denominator condition. Each of x and y needs a numerator and an exponent.');
    next.steps.push(say('也可以先不引入，在「{apply}」里选「'+label('viaIntegers')+'」，作用于「目标」，点「{apply}」积木。这样只需证明每个整数都在 S 中。','Alternatively, before introducing variables, select viaIntegers and apply it to Goal to reduce the proof to integer membership.'));
    return next;
  }
  const action=standard(cmd);
  if(!action) return {op:'undo'};
  if(cmd==='rw [integer]' && goal.includes(' / ')) {
    action.steps[2]=goal.includes('∧') && /^D /u.test(goal)?
      say('先看除数 y。它改写成整数后，下一步再用同一条规则改写 x。','This rewrites the divisor y as an integer. Next use the same rule on x.'):
      say('核对 x 和 y 是否都已写成整数，再分别检查除数非零和两个商相等。','Once both x and y are integers, check nonzero denominator and quotient equality separately.');
  }
  if(cmd==='rw [clearDen]') action.steps[2]=say('看「现在要证」。分母消去后，比较 3 的倍数和 2 的幂。','After clearing denominators, compare a multiple of 3 with a power of 2.');
  return action;
}

prepare(dyadic,{
  walkthrough,
  setup:['Add Q','Neg Q','SubtractionLaws Q','Q','D','Z','Sub Q','Mul Q','Div Q','OfNat Q 0','OfNat Q 1','OfNat Q 3'],
  goals:[['closed','subring (dyadic D)'],['inverse','¬3 * D m k = 1',['m : Int','k : Nat']],
    ['image','∀ (a b : Int), Z b ≠ 0 → ∃ m k n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l']],
  read,rules,rewrites:{zeroD:rules.zeroD,negD:rules.negD,sumD:rules.sumD,oneD:rules.oneD,diff:rules.diff,prodD:rules.prodD,clearDen:rules.clearDen,integer:rules.integer,'Int.mul_comm':'整数乘法交换律','Nat.add_comm':'指数加法交换律'},
  explain(row) {
    const [name,type]=row.split(' : ');
    if(type==='Int') return name.includes(' ')?'任取的两个整数':'任取的整数';
    if(type==='Nat') return '分母中 2 的指数，可取 0';
    if(/^Z .+ ≠ 0$/u.test(type)) return '原分数的分母不为零';
    return '';
  },
  en:[
    ['Coordinates','D m k means m/2ᵏ. Z a is the rational number represented by the integer a.','The exponent k is nonnegative.'],
    ['Subring','Check one, differences and products.','The other laws are inherited from ℚ.'],
    ['Unit','A unit has an inverse inside the ring.','Its inverse must also belong to S.'],
    ['Fraction field','Map the formal fraction x/y to its value in ℚ.','Only the denominator has to be nonzero.'],
  ],
  conclusion:['两个分母都是 2 的幂，它们的积仍是 2 的幂。3 没有逆元，因为 3m = 2ᵏ 不可能成立。但每个整数都在 S 中，所以任意有理数 a/b 都是 S 中两个元素的商。分式域的像是整个 ℚ。',
    'Denominators stay powers of two. The equation 3m = 2ᵏ is impossible, but all integers belong to S. Every rational number is a quotient of two elements of S, so the image is ℚ.'],
});
tests.attach(dyadic,'subringSubMul');
// Match only recognized prefixes of the former fixed stack. Free-form work
// does not get discarded, and a partial stack never gains an unsolved witness.
const oldSteps=[
  ['apply And.intro',0],['apply test',0],['exact ⟨1,0,oneD⟩',4],
  ...['a*2^l-b*2^k,k+l,diff','a*b,k+l,prodD'].flatMap((term,i)=>[
    ['intro x y hx hy',0],['obtain ⟨a,k,ha⟩ := hx',0],['obtain ⟨b,l,hb⟩ := hy',0],
    ['rw [ha,hb]',0],['exact ⟨'+term+' a k b l⟩',i===0?7:10],
  ]),
  ['apply And.intro',0],['intro x hx h',11],['obtain ⟨m,k,hm⟩ := hx',0],
  ['rw [hm] at h',0],['apply coprime k',0],['use m',0],['exact clearDen m k h',13],
  ['intro q',0],['obtain ⟨a,b,hb,h⟩ := rational q',14],['use (D a 0)',16],
  ['use (D b 0)',18],['exact ⟨⟨a,0,rfl⟩,⟨b,0,rfl⟩,hb,h⟩',23],
];
dyadic.migrateDraft=source=>{
  // Earlier sessions started inside the three closure goals with a,k,b,l
  // already declared. Preserve the learner's actual choices and order.
  if (/^use /u.test(source)) {
    const body=source.replace(/^exact oneD$/gmu,'rw [oneD]\ndecide')
      .replace(/^(decide|apply diff|rw \[diff\])\n(?=use )/gmu,'$1\nintros\n')
      .replace(/^(apply prodD|rw \[prodD\])\n(?:intros|intro m(?:\nintro k)?)$/gmu,'$1');
    return 'apply subringSubMul\n'+body;
  }
  const lines=source.split('\n');
  if(lines.length<2 || lines.some((line,i)=>line!==oldSteps[i]?.[0])) return source;
  const completed=Math.max(...oldSteps.slice(0,lines.length).map(([,count])=>count));
  const updated=completed===0 ? 0 : completed===4 ? 5 : completed===7 ? 9 : completed<=11 ? 13 : completed+2;
  return dyadic.fixtures.valid[0].split('\n').slice(0,updated).join('\n');
};
export {dyadic};
dyadicCards(dyadic);
