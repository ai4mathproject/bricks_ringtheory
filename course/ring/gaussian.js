import {subringLaws,criteria} from './subring.js';
import {words} from '../../ui/lean-words.js';
import {lesson} from './lesson.js';
import {prepare,move,firstName} from './world-one.js';

const tests=criteria({
  member:x=>'∃ r s, '+x+' = r + s ⅈ',
  binary:op=>'∀ a b c d, ∃ r s, (a + b ⅈ) '+op+' (c + d ⅈ) = r + s ⅈ',
  unary:'∀ a b, ∃ r s, -(a + b ⅈ) = r + s ⅈ',
  conclusion:'subring ℤ[ⅈ]',
});
const gaussDefinitions = `${subringLaws}

def ofPair {C : Type} (embed : Int × Int → C) (p : Int × Int) : C := embed p
def Gaussian {C : Type} (embed : Int × Int → C) (z : C) : Prop :=
  ∃ a b, z = ofPair embed (a,b)

variable {C : Type} [Sub C] [Mul C] [OfNat C 0] [OfNat C 1] {embed : Int × Int → C}
local notation "ℤ" => Int
local notation "ℤ[ⅈ]" => Gaussian embed
local notation:64 a:66 " + " b:71 " ⅈ" => ofPair embed (a,b)

variable [Add C] [Neg C] [SubtractionLaws C]
${tests.source}`;

const gaussian = lesson('1-2','高斯整数成环','Gaussian integers',
'证明 ℤ[ⅈ] 在通常的复数加法和乘法下构成环。任选一种子环判据，对其中的每个常数和运算给出整数数对，并验证坐标。',
'Prove that ℤ[ⅈ] is a ring under complex addition and multiplication. Choose any subring test. Give and verify integer coordinates for its constants and operations.',
'复数的运算律可以继承。用子环判据确定要验证的条件。','Use the subring test to see which closure conditions remain.',
'',
`coordZero : (0:C) = 0 + 0 ⅈ # 零的坐标
coordOne : (1:C) = 1 + 0 ⅈ # 单位元的坐标
coordAdd : ∀ a b c d, (a + b ⅈ) + (c + d ⅈ) = (a+c) + (b+d) ⅈ # 复数加法的坐标公式
coordNeg : ∀ a b, -(a + b ⅈ) = (-a) + (-b) ⅈ # 相反数的坐标公式
coordSub : ∀ a b c d, (a + b ⅈ) - (c + d ⅈ) = (a-c) + (b-d) ⅈ # 复数减法的坐标公式
coordMul : ∀ a b c d, (a + b ⅈ) * (c + d ⅈ) = (a*c-b*d) + (a*d+b*c) ⅈ # 复数乘法的坐标公式`,
'subring ℤ[ⅈ]',
`apply subringTest
use 0
use 0
exact coordZero
use 1
use 0
exact coordOne
intros
use (a-c)
use (b-d)
apply coordSub
intros
use (a*c-b*d)
use (a*d+b*c)
apply coordMul`,gaussDefinitions,{
  rfl:[''],symm:[''],apply:['coordZero','coordOne','coordAdd','coordNeg','Eq.symm'],rw:['coordSub','coordMul','coordZero','coordOne'],
  have:['fact := coordZero'],intro:['a','b','c','d'],
});
gaussian.fixtures.valid.push(gaussian.fixtures.valid[0]
  .replaceAll('intros','intro a\nintro b\nintro c\nintro d')
  .replace('exact coordZero','rw [coordZero]').replace('exact coordOne','rw [coordOne]')
  .replace('apply coordSub','rw [coordSub]').replace('apply coordMul','rw [coordMul]'));

function read(goal) {
  if (goal==='subring ℤ[ⅈ]') return move('子环判据','证明高斯整数在复数环中构成子环。',
    '复数的运算律可以继承。选择一组条件即可。用减法判据时，想想 1 − 1 能说明什么。',
    'Choose a subring criterion. Closure under subtraction gives zero from one.','apply subringTest');
  const binder=firstName(goal);
  const body=goal.replace(/^∀[^,]+, /u,'');
  const exists=/^∃ ([^,]+), (.*)$/u.exec(body);
  const eq=exists?.[2] ?? body;
  const [lhs,rhs]=eq.split(' = ');
  if (!rhs) return null;
  if (/^[01]$/u.test(rhs) && lhs.includes('ⅈ')) return move('常数的坐标','验证这个数对表示 '+rhs+'。','查找与目标方向一致的等式。','Look for an equality in this direction.');
  const constant=/^[01]$/u.test(lhs);
  const xy=/^\((\S+) \+ (\S+) ⅈ\) ([-+*]) \((\S+) \+ (\S+) ⅈ\)$/u.exec(lhs);
  const negative=/^-\(\S+ \+ \S+ ⅈ\)$/u.test(lhs);
  if (!constant && !xy && !negative) return null;
  const sum=xy?.[3]==='+';
  const multiply=xy?.[3]==='*';
  const item=constant?lhs:negative?'相反数':sum?'和':multiply?'积':'差';
  const label=constant?(lhs==='0'?'零元':'单位元'):item+'的坐标';
  if (binder) {
    const names=goal.match(/^∀ \((.+?) : (?:Int|ℤ)\)/u)?.[1] || binder;
    return move(label,'对任意整数 '+names.split(' ').join('、')+'，证明'+(negative?'这个高斯整数':'两数')+'的'+item+'仍是高斯整数。',
      '每个数有两个整数坐标。可以一起引入剩余的坐标，也可以逐个选名。',
      'Take the remaining coordinates as arbitrary integers, together or one at a time.','intros');
  }
  const symbol=lhs.replaceAll(' * ',' · ').replaceAll(' - ',' − ');
  const [realPart,,imagPart]=words(rhs).map(x=>x.replaceAll(' ',''));
  if(multiply && realPart==='('+xy[1]+'*'+xy[4]+'+'+xy[2]+'*'+xy[5]+')')
    return move(label,'这个实部的符号有误。取两个因子都是 ⅈ，所填实部给出 1，但 ⅈ² = −1。',
      '回到实部的「给出」积木，重新计算含 ⅈ² 的项。','Recheck the sign contributed by ⅈ².');
  if(constant && ((/^\d+$/u.test(realPart) && realPart!==lhs) || (/^\d+$/u.test(imagPart) && imagPart!=='0')))
    return move(label,'所填坐标与常数 '+lhs+' 不符。','检查常数在复平面上的位置。','Check the location of the constant on the complex plane.');
  if(exists) {
    const real=exists[1].includes(' ');
    const what=real?'实部':'虚部';
    const question=constant?'将常数写成实数加上纯虚数，区分两个坐标。':
      negative?'与原数相加后，两个坐标都应为零。':sum?'实部与实部相加，虚部与虚部相加。':
      multiply?(real?'展开乘积。哪两项不含 ⅈ 或含 ⅈ²？注意 ⅈ² 的符号。':'只看恰好含一个 ⅈ 的项，合并系数。'):
      '分别比较同一位置的坐标。括号前的减号对两项都起作用。';
    return move(label,'写出 '+symbol+' 的'+what+'，它应当是整数。',question,
      constant?'Write the constant in real and imaginary parts.':multiply?'Group terms using ⅈ² = −1.':negative?'Both coordinates should cancel.':sum?'Add corresponding coordinates.':'Subtract corresponding coordinates.');
  }
  const rule=constant?(lhs==='0'?'coordZero':'coordOne'):negative?'coordNeg':sum?'coordAdd':multiply?'coordMul':'coordSub';
  const example=(constant?'exact ':'apply ')+rule;
  return move(label,'验证所填的两个整数确实表示 '+symbol+'。','将自己算出的坐标与'+(constant?'常数的表示':item+'的坐标公式')+'核对。',
    'Check the chosen pair using the corresponding coordinate rule.',example);
}

const rules={'Eq.symm':'等式的对称性',subringTest:'子环判据',coordZero:'零的坐标',coordOne:'单位元的坐标',coordAdd:'加法的坐标公式',coordNeg:'相反数的坐标公式',coordSub:'减法的坐标公式',coordMul:'乘法的坐标公式'};
const {subringTest,'Eq.symm':symmetry,...rewrites}=rules;
rewrites['Int.add_comm']='整数加法交换律';
rewrites['Int.mul_comm']='整数乘法交换律';
gaussian.priorTheorems.push(...[
  ['Int.add_comm','∀ a b : Int, a+b = b+a','整数加法交换律'],
  ['Int.mul_comm','∀ a b : Int, a*b = b*a','整数乘法交换律'],
].map(([name,type,description])=>({name,description,descriptionLang:'zh',signature:name+' : '+type,declaration:name+' : '+type})));
gaussian.fixtures.valid.push(gaussian.fixtures.valid[0].replace('use (a*d+b*c)','use (b*c+a*d)\nrw [Int.add_comm]'));
prepare(gaussian,{
  setup:['C','embed','Sub C','Mul C','OfNat C 0','OfNat C 1'],goals:[['subring',gaussian.statement]],read,rules,rewrites,
  explain:row=>/ : (?:Int|ℤ)$/u.test(row)?'任取的整数数对':'',
  en:[
    ['Gaussian integers','ℤ[ⅈ] consists of the complex numbers a + b ⅈ with integer coordinates.','Here ⅈ² = −1.'],
    ['Coordinates','The pair (a,b) represents a + b ⅈ.','The first integer is the real part and the second is the imaginary part.'],
    ['Subring tests','Require one and products. Check differences, or sums and additive inverses.','Zero follows from 1 − 1. You may also verify it explicitly.'],
  ],
  conclusion:['减法封闭给出 0、相反数和加法封闭。反过来，x−y = x+(−y)，所以两种判据等价。乘积的坐标是 (ac−bd,ad+bc)，实部中的负号来自 ⅈ² = −1。结合律、分配律从复数环继承。',
    'The difference has coordinates (a−c,b−d) and the product has coordinates (ac−bd,ad+bc). Subtraction gives inverses and sums. The ring laws are inherited from ℂ.'],
});
tests.attach(gaussian);
gaussian.priorTheorems.push({name:'Eq.symm',signature:'Eq.symm : x = y → y = x',
  declaration:'Eq.symm : x = y → y = x',description:'交换一个等式的两端。也可以把它用在已经得到的等式上。',descriptionLang:'zh'});
gaussian.fixtures.valid.push(gaussian.fixtures.valid[0].replace('exact coordZero',
  'have zeroEq := coordZero\napply Eq.symm at zeroEq\nsymm\nexact zeroEq'));
const coords=(x,y,rule)=>['intros','use ('+x+')','use ('+y+')','apply '+rule].join('\n');
const zero='use 0\nuse 0\nexact coordZero', one='use 1\nuse 0\nexact coordOne';
const sum=coords('a+c','b+d','coordAdd'),neg=coords('-a','-b','coordNeg');
const difference=coords('a-c','b-d','coordSub'),product=coords('a*c-b*d','a*d+b*c','coordMul');
gaussian.fixtures.valid.push(...[
  ['apply subringSubMul',one,difference,product],
  ['apply subringAddNegMul',one,sum,neg,product],
  ['apply subringAddGroup',zero,sum,neg,one,product],
].map(steps=>steps.join('\n')));
// The previous closure proof unpacked each number before asking for coordinates.
// Those coordinates are the inputs of the new criterion. Keep all use steps.
gaussian.migrateDraft=source=>source
  .replace(/^constructor(?=\n|$)/u,'apply subringTest')
  .replace(/^(exact coord(?:One|Zero))\nconstructor$/gmu,'$1')
  .replace(/^intro x y hx hy(?:\nobtain ⟨a,b,ha⟩ := hx(?:\nobtain ⟨c,d,hc⟩ := hy(?:\nrw \[ha,hc\])?)?)?$/gmu,'intros')
  .replace(/^exact (coordSub|coordMul) a b c d$/gmu,'apply $1');

export {gaussian};
