import {slotParams} from '../../ui/term-types.js';
import {useForEmbedding} from '../../runtime/use.js';
import {nameGaussianRules,gaussianLabels as rules,gaussianRewrites as rewrites} from './gaussian-theorems.js';
import {subringLaws,criteria} from './subring.js';
import {words} from '../../ui/lean-words.js';
import {lesson} from './lesson.js';
import {prepare,move,firstName} from './world-one.js';

const tests=criteria({
  member:x=>x+' ∈ ℤ[ⅈ]',
  binary:op=>'∀ (a b c d : ℤ), (a + b ⅈ) '+op+' (c + d ⅈ) ∈ ℤ[ⅈ]',
  unary:'∀ (a b : ℤ), -(a + b ⅈ) ∈ ℤ[ⅈ]',
  conclusion:'subring ℤ[ⅈ]',
});
// The coordinate rules are the supplied arithmetic of the ambient complex
// plane. Use one source for the Lean class fields and the reference cards.
const formulas={
  coordAdd:'∀ a b c d, (a + b ⅈ) + (c + d ⅈ) = (a+c) + (b+d) ⅈ',
  coordNeg:'∀ a b, -(a + b ⅈ) = (-a) + (-b) ⅈ',
  coordSub:'∀ a b c d, (a + b ⅈ) - (c + d ⅈ) = (a-c) + (b-d) ⅈ',
  coordMul:'∀ a b c d, (a + b ⅈ) * (c + d ⅈ) = (a*c-b*d) + (a*d+b*c) ⅈ',
};
const gaussDefinitions = `${subringLaws}

class IntegerCoordinates (C : Type) where
  embed : Int × Int → C
  unique : ∀ {p q}, embed p = embed q → p = q

def ofPair {C : Type} (plane : IntegerCoordinates C) (p : Int × Int) : C :=
  plane.embed p
def Gaussian {C : Type} (plane : IntegerCoordinates C) (z : C) : Prop :=
  ∃ r s, z = ofPair plane (r,s)

${useForEmbedding('ofPair _')}

variable {C : Type} [plane : IntegerCoordinates C]
local instance : OfNat C 0 := ⟨ofPair plane (0,0)⟩
local instance : OfNat C 1 := ⟨ofPair plane (1,0)⟩

local notation "ℤ" => Int
local notation "ℤ[ⅈ]" => Gaussian plane
local notation:64 a:66 " + " b:71 " ⅈ" => ofPair plane (a,b)
local notation:50 z:51 " ∈ " "ℤ[ⅈ]" => Gaussian plane z

theorem mem_of_coords {z : C} {a b : ℤ} (h : z = a + b ⅈ) : z ∈ ℤ[ⅈ] :=
  ⟨a,b,h⟩

variable [Sub C] [Mul C] [Add C] [Neg C] [SubtractionLaws C]

class CoordinateLaws : Prop where
${Object.entries(formulas).map(([name,type])=>'  '+name+' : '+type).join('\n')}
attribute [local simp] ${Object.keys(formulas).map(n=>'CoordinateLaws.'+n).join(' ')}
${Object.keys(formulas).map(n=>'local notation "'+n+'" => CoordinateLaws.'+n+' (C := C)').join('\n')}

${tests.source}`;

const gaussian = lesson('1-2','高斯整数成环','Gaussian integers',
'证明高斯整数集 ℤ[ⅈ] 是复数环 ℂ 的子环。任选一种子环判据，逐项验证。\n本课要求子环与 ℂ 共用乘法单位元。这里的 1 是复数环中的 1，对任意复数 z 都有 1·z = z·1 = z。',
'Prove that ℤ[ⅈ] is a subring of ℂ using any subring criterion.\nIn this course a subring must contain the multiplicative identity of ℂ. The symbol 1 denotes the complex number satisfying 1·z = z·1 = z for every complex z.',
'复数的运算律可以继承。用子环判据确定要验证的条件。','Use the subring test to see which closure conditions remain.',
'[laws : CoordinateLaws (C := C)]','',
'subring ℤ[ⅈ]',
`apply subringSubMul
unfold Gaussian
use 1, 0
decide
intros
unfold Gaussian
use (a-c), (b-d)
simp
intros
unfold Gaussian
use (a*c-b*d), (a*d+b*c)
simp`,gaussDefinitions,{
  definesUse:true,assumption:[''],exact:['h'],rfl:[''],symm:[''],apply:[...Object.keys(formulas),'mem_of_coords','Eq.symm'],
  rw:Object.keys(formulas),have:['h := coordSub'],intro:['a','b','c','d'],
});

const memberSuffix=' ∈ ℤ[ⅈ]';
const operations={'+':'coordAdd','-':'coordSub','*':'coordMul'};
function read(goal,facts) {
  if(goal==='subring ℤ[ⅈ]') return move('子环判据','证明这个复数子集在原来的加法和乘法下是含幺子环。',
    '结合律和分配律从 ℂ 继承。选一个子环判据即可。若集合含 1 且对减法封闭，1 − 1 也在集合中。',
    'The ring laws are inherited. If the set contains 1 and is closed under subtraction, it contains 1 − 1.','apply subringSubMul');
  // Once both complex numbers have coordinates, use leaves a pair equality.
  const pair=/^\((.*), (.*)\) = \((.*), (.*)\)$/u.exec(goal);
  if(pair) {
    const [,a,b,r,s]=pair;
    const concrete=[a,b,r,s].every(x=>/^-?\d+$/u.test(x));
    const constant=b==='0' && (a==='0'||a==='1');
    const label=constant?(a==='0'?'零元':'单位元'):'坐标相等';
    if(concrete && (a!==r || b!==s)) {
      const mismatch=a!==r?'实部':'虚部';
      const reading=a==='1' && b==='0' && r==='0' && s==='1'?
        '你给出的是虚数单位 ⅈ，和乘法单位元 1 不同。':'两个数对的'+mismatch+'不相同。';
      return move(label,reading,'左边是要表示的数的坐标，右边是你给出的坐标。检查实部、虚部的顺序。',
        'Compare your real and imaginary parts to the two entries on the left.');
    }
    return move(label,constant?'左边是复数 '+a+' 的坐标，右边是你给出的两个整数。':'两个复数相等，当且仅当它们的实部、虚部分别相等。',
      concrete?'数对相等就是两个坐标分别相等。这里都是具体的整数，可以直接计算。':'先核对实部，再核对虚部。如果两个式子展开后相同，就能用自反性。',
      concrete?'Check the two integer coordinates by computation.':'Compare both coordinates. Reflexivity works for definitionally equal expressions.',
      concrete?'decide':a===r && b===s?'rfl':undefined);
  }
  const binder=firstName(goal);
  const body=goal.replace(/^∀[^,]+, /u,'');
  const exists=/^∃ ([^,]+), (.*)$/u.exec(body);
  const member=body.endsWith(memberSuffix);
  const [lhs,rhs]=member?[body.slice(0,-memberSuffix.length)]:(exists?.[2] ?? body).split(' = ');
  if (!member && !rhs) return null;
  const constant=lhs==='0'||lhs==='1';
  const xy=/^\((\S+) \+ (\S+) ⅈ\) ([-+*]) \((\S+) \+ (\S+) ⅈ\)$/u.exec(lhs);
  const negative=/^-\(\S+ \+ \S+ ⅈ\)$/u.test(lhs);
  const sum=xy?.[3]==='+', multiply=xy?.[3]==='*';
  const expanded=!negative && !xy && lhs.endsWith(' ⅈ');
  if(!constant && !xy && !negative && !expanded) return null;
  const item=negative?'相反数':sum?'和':multiply?'积':expanded?'结果':'差';
  const label=constant?(lhs==='0'?'零元':'单位元'):item+'的坐标';
  const symbol=lhs.replaceAll(' * ',' · ').replaceAll(' - ',' − ');
  if(binder) {
    const description=negative?'任取一个高斯整数，证明它的相反数仍在集合中。':
      '任取两个高斯整数，证明它们的'+item+'仍在集合中。';
    return move(label,description,
      negative?'一个高斯整数由两个整数坐标表示。':'把两个数分别写成 a + bⅈ 和 c + dⅈ。这里的四个整数是任意的，要覆盖所有高斯整数。',
      'Each input has two arbitrary integer coordinates. Introduce the coordinates of the inputs.','intros');
  }
  if(member) {
    const result=lhs==='1'?'证明复数环的乘法单位元 1 也是高斯整数。':
      lhs==='0'?'证明复数环的加法单位元 0 也是高斯整数。':
      '证明'+item+'的实部和虚部都是整数。';
    const local=[...facts].filter(([name])=>!gaussian.referenceBindings.includes(name));
    const done=local.find(([,type])=>type===goal)?.[0];
    if(done) return {...move(label,result,'条件 '+done+' 已经与目标完全相同。','The local fact '+done+' matches the goal.','assumption'),
      alternatives:[['也可以用 exact '+done+' 指定这条依据。','You can also use exact '+done+'.']]};
    const equation=local.find(([,type])=>type.startsWith(lhs+' = ') && type.endsWith(' ⅈ'))?.[0];
    if(equation) return move(label,result,'等式 '+equation+' 已经把这个数写成了两个整数坐标。它满足哪个集合的定义？',
      'The equality '+equation+' supplies two integer coordinates. Which set contains this number?','apply mem_of_coords at '+equation);
    if(xy?.[3]==='-'){
      const reversed=lhs.split(' - ').reverse().join(' - ');
      const wrong=local.find(([,type])=>type===reversed+memberSuffix || type.startsWith(reversed+' = '))?.[0];
      if(wrong) return move(label,'条件 '+wrong+' 中被减数和减数的位置与目标相反。',
        '你已经处理了反过来的差。核对减法公式的两组参数。','Check the order of the inputs in the difference.');
    }
    const reason=lhs==='1'?'为什么还要检查 1？偶数集 2ℤ 对减法和乘法都封闭，却不含 1。本课要求子环含有 ℂ 的乘法单位元。':
      lhs==='0'?'0 是复数加法的单位元，满足 z + 0 = z。所选判据单独要求它属于这个集合。':
      '怎样判断一个复数属于 ℤ[ⅈ]？看看能否把它写成实部和虚部都是整数的形式。';
    const meaning=(lhs==='1'?'复数乘法保持不变，1·z = z·1 = z 已经成立。':'')+
      '按集合定义，归属条件等价于存在整数 r、s，使 '+symbol+' = r + sⅈ。';
    const help={...move(label,result,reason,lhs==='1'?
      'Even integers are closed under subtraction and products but do not contain 1. A unital subring must contain the identity of ℂ.':
      'What does membership in the set of Gaussian integers mean?','unfold Gaussian'),
      meaning:[meaning,'Membership means there exist integers r and s with '+symbol+' = r + sⅈ.']};
    if(xy || negative) {
      const key=negative?'coordNeg':operations[xy[3]];
      const args=negative?lhs.match(/^-\((\S+) \+ (\S+) ⅈ\)$/u).slice(1):[xy[1],xy[2],xy[4],xy[5]];
      help.formula={key,args};
    }
    return help;
  }
  const [realPart]=words(rhs).map(x=>x.replaceAll(' ',''));
  if(multiply && realPart==='('+xy[1]+'*'+xy[4]+'+'+xy[2]+'*'+xy[5]+')')
    return move(label,'这个实部的符号有误。取两个因子都是 ⅈ，所填实部给出 1，但 ⅈ² = −1。',
      '单独算一算两个虚部相乘的那一项。ⅈ² 会改变它的符号。','Recheck the sign contributed by ⅈ².');
  if(exists) {
    const both=exists[1].includes(' ');
    const task=both?'找两个整数，分别作这个数的实部和虚部。':'实部已经选好，继续找一个整数作虚部。';
    const question=constant?(lhs==='1'?'1 在实轴上。它的横坐标和纵坐标各是多少？':'0 在复平面的原点。它的两个坐标各是多少？'):
      negative?'原数加上它的相反数，两个坐标都应为零。':
      multiply?'乘开两个括号。没有 ⅈ 的项和含 ⅈ² 的项组成实部，注意 ⅈ² = −1。再找只含一个 ⅈ 的项。':
      expanded?'右边要填的两个整数可以从左边的坐标中直接读出。':
      sum?'把两个实部相加，再把两个虚部相加。':'分别计算两数的实部之差与虚部之差，注意减号的作用范围。';
    return {...move(label,task,question,constant?'Locate the number in the complex plane.':multiply?'Expand the product using ⅈ² = −1.':'Compare the real and imaginary parts separately.'),
      coordinate:both?'both':'imag'};
  }
  if(multiply && rhs.replaceAll(' ','').endsWith('+('+xy[2]+'*'+xy[4]+'+'+xy[1]+'*'+xy[5]+')ⅈ'))
    return move(label,'核对虚部中两项的顺序。','虚部里的两个整数相加，交换次序会改变它们的和吗？',
      'Does interchanging the two summands change the imaginary part?','rw [Int.add_comm]');
  if(expanded || constant) return move(label,'核对等号两边的实部和虚部是否分别相同。',
    '把两边化成相同的坐标形式。','Check both coordinates.');
  return move(label,'核对你选的两个整数是否确实给出了'+item+'的坐标。',
    '实部和虚部都是整数表达式。按复数运算公式化简，检查等式是否成立。',
    'Simplify by the complex arithmetic formulas to check both coordinates.','simp');
}

gaussian.priorTheorems.push(...[
  ...Object.entries(formulas).map(([key,type])=>[key,type,rules[key]]),
  ['mem_of_coords','∀ {z : C} {a b : ℤ}, z = a + b ⅈ → z ∈ ℤ[ⅈ]','一个数能写成 a + b ⅈ，且 a、b 都是整数，就属于高斯整数环。'],
  ['Int.add_comm','∀ a b : Int, a+b = b+a','整数加法交换律'],
  ['Int.mul_comm','∀ a b : Int, a*b = b*a','整数乘法交换律'],
].map(([name,type,description])=>({name,description,descriptionLang:'zh',signature:name+' : '+type,declaration:name+' : '+type})));
function walkthrough(state,goal,facts,{say,standard,click,guide,label}) {
  if(state.example==='unfold Gaussian') {
    const steps=[
      say('在「策略」里点一下「展开集合定义」积木，不用填数字。','In Tactics, click Unfold membership. No input is required.'),
      say('看「证明状态」里新出现的 ∃。','Look for ∃ in the proof state. ')+say(...state.meaning),
    ];
    if(state.formula) {
      const {key,args}=state.formula;
      let i=1;
      while(facts.has('h'+i)) i++;
      steps.push(say('另一种做法是先不展开。在「建立中间结论」下取名 h'+i+'，点「依据」选「'+label(key)+'」，按顺序填 '+args.join('、')+'，再点「建立中间结论」积木。',
        'Alternatively, before unfolding, name a fact h'+i+', select “'+label(key)+'”, enter '+args.join(', ')+' in order and click Establish a fact.'));
    }
    return guide('unfold',state.example,...steps);
  }
  if(state.coordinate) return guide('use',null,
    state.coordinate==='both'?
      say('在「策略」里找到「给出整数坐标」。在「坐标」框按「实部, 虚部」的顺序填你算出的两个整数或式子，中间用逗号隔开。',
        'In Tactics, enter your real and imaginary parts in Coordinates on the Supply integer coordinates block. Separate them with a comma.'):
      say('实部已经填好。在「策略」里找到「给出整数坐标」，在「虚部」框只填你算出的虚部。',
        'The real part is set. Enter just the imaginary part under Supply integer coordinates.'),
    say('点一下「给出整数坐标」积木。∃ 表示存在，给出一组整数后，接下来要核对它们是否满足等式。',
      'Click Supply integer coordinates. To prove existence, it remains to check the equation for your chosen integers.'));
  if(state.example==='decide') return click('decide','计算数对是否相等','Check the pair',
    say('这里不用输入参数。两个坐标都相同就会进入下一项。','No input is needed. Equal pairs close this goal.'));
  if(state.example==='simp') return click('simp','化简坐标式','Simplify coordinates',
    say('系统会按复数运算公式核对坐标。如果还剩等式，比较左右两边的实部和虚部，检查符号和顺序。',
      'If an equation remains, check the sign and order of the terms in each coordinate.'));
  if(state.example==='rfl') return click('rfl','按定义相等','Equal by definition',
    say('如果两边展开后相同，这个目标就完成了。','This closes the goal if both sides agree by definition.'));
  if(state.known) return guide('assumption','assumption',
    say('在「策略」里点「自动匹配假设」积木，系统会找到 '+state.known+'。','Click Match assumption in Tactics to use '+state.known+'.'),
    say('也可以在「指定依据」旁选 '+state.known+'，再点「指定依据」积木。','Alternatively, choose '+state.known+' beside Specify proof and click that block.'));
  return standard(state.example) ?? {op:'undo'};
}
prepare(gaussian,{
  walkthrough,
  setup:['C','plane','laws','Sub C','Mul C','OfNat C 0','OfNat C 1'],goals:[['subring',gaussian.statement]],read,rules,rewrites,
  explain:row=>/ : (?:Int|ℤ)$/u.test(row)?'任取的整数坐标':
    row.endsWith(memberSuffix)?'这个数属于高斯整数环':
    row.includes(' = ') && row.includes('ⅈ')?'已知的整数坐标等式':'',
  en:[
    ['Gaussian integers','ℤ[ⅈ] consists of the complex numbers a + b ⅈ with integer coordinates.','Here ⅈ² = −1.'],
    ['Membership','z ∈ ℤ[ⅈ] means that there exist integers r and s such that z = r + sⅈ.','The two integers are the real and imaginary parts.'],
    ['Subring tests','Require one and products. Check differences, or sums and additive inverses.','Zero follows from 1 − 1. You may also verify it explicitly.'],
  ],
  conclusion:['1 = 1 + 0ⅈ。任取 a + bⅈ、c + dⅈ ∈ ℤ[ⅈ]，差的坐标为 (a−c,b−d)，积的坐标为 (ac−bd,ad+bc)。这些坐标都是整数，所以差和积仍在集合中。由含 1、差与积封闭可知 ℤ[ⅈ] 是 ℂ 的子环。',
    'The difference has coordinates (a−c,b−d) and the product has coordinates (ac−bd,ad+bc). Subtraction gives inverses and sums. The ring laws are inherited from ℂ.'],
});
tests.attach(gaussian,'subringSubMul');
const names={
  'unfold {arg}':['展开集合定义','Unfold membership'],
  'use {arg}':['给出整数坐标','Supply integer coordinates'],
  decide:['计算数对是否相等','Check the pair'],
  simp:['化简坐标式','Simplify coordinates'],
  rfl:['按定义相等','Equal by definition'],
};
for(const block of gaussian.blocks) {
  const title=names[block.code];
  if(!title) continue;
  block.label=title[0];
  block.labels={zh:title[0],en:title[1]};
  if(block.code==='unfold {arg}') {
    block.code='unfold Gaussian';
    delete block.args;
  }
}
// Put the definition before the witness editor, while allowing experienced
// players to give the two witnesses directly at a membership goal.
gaussian.blocks.unshift(...gaussian.blocks.splice(gaussian.blocks.findIndex(b=>b.code==='unfold Gaussian'),1));
gaussian.showBlock=(block,state)=>block.code!=='unfold Gaussian' ||
  (!state.target.startsWith('∀') && state.target.endsWith(memberSuffix));
gaussian.blocks.find(b=>b.argumentKind==='have').bookFacts=Object.keys(formulas);
// Allow direct citation after the player has supplied the coordinates.
gaussian.blocks.find(b=>b.code==='exact {arg}').args=Object.entries(formulas)
  .map(([name,type])=>name+' _'.repeat(slotParams(name,type).length));
gaussian.tacticSamples.use='use w';
gaussian.tacticNotes={
  unfold:['展开 ℤ[ⅈ] 的集合定义。z ∈ ℤ[ⅈ] 的意思是存在整数 r、s，使 z = r + sⅈ。','Unfold membership to see the two integers required by the definition.'],
  use:['存在量词 ∃ 要求给出一组满足条件的数。use r, s 选定实部和虚部，等式还需要验证。若两边都已经写成坐标，就直接比较数对。','Supply two integers for the existential goal. An equality remains to check, in coordinates when both sides have them.'],
  decide:['逐项比较两个具体的整数数对。含任意变量的坐标公式还需要代数运算。','Compare two concrete integer pairs, coordinate by coordinate.'],
  simp:['按复数运算公式化简等式，核对你给出的坐标。','Simplify with the arithmetic of complex numbers to check the proposed coordinates.'],
};
gaussian.priorTheorems.push({name:'Eq.symm',signature:'Eq.symm : x = y → y = x',
  declaration:'Eq.symm : x = y → y = x',description:'交换一个等式的两端。',descriptionLang:'zh'});

const one='use 1, 0\ndecide',zero='use 0, 0\ndecide';
const coords=(x,y,rule)=>['intros','use ('+x+')','use ('+y+')','apply '+rule].join('\n');
const sum=coords('a+c','b+d','coordAdd'),neg=coords('-a','-b','coordNeg');
const difference=coords('a-c','b-d','coordSub'),product=coords('a*c-b*d','a*d+b*c','coordMul');
const direct=['apply subringTest',zero,one,difference,product].join('\n');
const forward='intros\nhave hd := coordSub a b c d\napply mem_of_coords at hd\nassumption';
gaussian.fixtures.valid.push(direct,
  direct.replace('apply coordSub','exact coordSub _ _ _ _').replace('apply coordMul','exact coordMul _ _ _ _'),
  direct.replaceAll('intros','intro a\nintro b\nintro c\nintro d')
    .replace('apply coordSub','rw [coordSub]').replace('apply coordMul','rw [coordMul]'),
  direct.replace('use (a*d+b*c)','use (b*c+a*d)\nrw [Int.add_comm]'),
  ...[
    ['apply subringSubMul',one,forward,product],
    ['apply subringSubMul',one,forward,'intros\nhave hp := coordMul a b c d\napply mem_of_coords at hp\nexact hp'],
    ['apply subringAddNegMul',one,sum,neg,product],
    ['apply subringAddGroup',zero,sum,neg,one,product],
  ].map(steps=>steps.join('\n')));

// The previous closure proof unpacked each number before asking for coordinates.
// Those coordinates are the inputs of the new criterion. Keep all use steps.
gaussian.migrateDraft=source=>source
  .replace(/^constructor(?=\n|$)/u,'apply subringTest')
  .replace(/^(exact coord(?:One|Zero))\nconstructor$/gmu,'$1')
  .replace(/^intro x y hx hy(?:\nobtain ⟨a,b,ha⟩ := hx(?:\nobtain ⟨c,d,hc⟩ := hy(?:\nrw \[ha,hc\])?)?)?$/gmu,'intros')
  .replace(/^(?:exact coord(?:One|Zero)|apply coord(?:One|Zero)|rw \[coord(?:One|Zero)\])$/gmu,'decide')
  .replace(/^have (\S+) := coord(One|Zero)$/gmu,(_,name,c)=>'have '+name+' := Eq.refl (('+ (c==='One'?1:0) +',0) : Int × Int)')
  .replace(/^exact (coordSub|coordMul) a b c d$/gmu,'apply $1');

nameGaussianRules(gaussian);
export {gaussian};
