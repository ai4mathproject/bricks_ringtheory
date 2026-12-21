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
const gaussDefinitions = `${subringLaws}

class IntegerCoordinates (C : Type) where
  embed : Int × Int → C

def ofPair {C : Type} (plane : IntegerCoordinates C) (p : Int × Int) : C :=
  plane.embed p
def Gaussian {C : Type} (plane : IntegerCoordinates C) (z : C) : Prop :=
  ∃ r s, z = ofPair plane (r,s)

variable {C : Type} [plane : IntegerCoordinates C]
local instance : OfNat C 0 := ⟨ofPair plane (0,0)⟩
local instance : OfNat C 1 := ⟨ofPair plane (1,0)⟩

local notation "ℤ" => Int
local notation "ℤ[ⅈ]" => Gaussian plane
local notation:64 a:66 " + " b:71 " ⅈ" => ofPair plane (a,b)
local notation:50 z:51 " ∈ " "ℤ[ⅈ]" => Gaussian plane z

theorem zeroCoordinates : (0:C) = 0 + 0 ⅈ := rfl
theorem oneCoordinates : (1:C) = 1 + 0 ⅈ := rfl

local notation "coordZero" => zeroCoordinates (C := C)
local notation "coordOne" => oneCoordinates (C := C)

theorem mem_of_coords {z : C} {a b : ℤ} (h : z = a + b ⅈ) : z ∈ ℤ[ⅈ] :=
  ⟨a,b,h⟩

variable [Sub C] [Mul C] [Add C] [Neg C] [SubtractionLaws C]
${tests.source}`;

const gaussian = lesson('1-2','高斯整数成环','Gaussian integers',
'证明高斯整数集 ℤ[ⅈ] 是复数环 ℂ 的子环。任选一种子环判据，逐项验证。\n本课要求子环与 ℂ 共用乘法单位元。这里的 1 是复数环中的 1，对任意复数 z 都有 1·z = z·1 = z。',
'Prove that ℤ[ⅈ] is a subring of ℂ using any subring criterion.\nIn this course a subring must contain the multiplicative identity of ℂ. The symbol 1 denotes the complex number satisfying 1·z = z·1 = z for every complex z.',
'复数的运算律可以继承。用子环判据确定要验证的条件。','Use the subring test to see which closure conditions remain.',
'',
`coordAdd : ∀ a b c d, (a + b ⅈ) + (c + d ⅈ) = (a+c) + (b+d) ⅈ # 复数加法的坐标公式
coordNeg : ∀ a b, -(a + b ⅈ) = (-a) + (-b) ⅈ # 相反数的坐标公式
coordSub : ∀ a b c d, (a + b ⅈ) - (c + d ⅈ) = (a-c) + (b-d) ⅈ # 复数减法的坐标公式
coordMul : ∀ a b c d, (a + b ⅈ) * (c + d ⅈ) = (a*c-b*d) + (a*d+b*c) ⅈ # 复数乘法的坐标公式`,
'subring ℤ[ⅈ]',
`apply subringTest
use 0, 0
rfl
use 1, 0
rfl
intros
have hd := coordSub a b c d
apply mem_of_coords at hd
assumption
intros
use (a*c-b*d)
use (a*d+b*c)
apply coordMul`,gaussDefinitions,{
  exact:['coordZero','coordOne'],symm:[''],apply:['coordZero','coordOne','coordAdd','coordSub','coordMul','coordNeg','Eq.symm'],rw:['coordSub','coordMul','coordZero','coordOne'],
  have:['fact := coordZero'],intro:['a','b','c','d'],
});
// Keep older two-step inputs and references playable along with the short proof.
const mixed=gaussian.fixtures.valid[0]
  .replace('use 0, 0\nrfl','use 0\nuse 0\nexact coordZero')
  .replace('use 1, 0\nrfl','use 1\nuse 0\nexact coordOne');
gaussian.fixtures.valid.push(mixed);
const direct=mixed.replace('have hd := coordSub a b c d\napply mem_of_coords at hd\nassumption',
  'use (a-c)\nuse (b-d)\napply coordSub');
gaussian.fixtures.valid.push(direct,direct
  .replaceAll('intros','intro a\nintro b\nintro c\nintro d')
  .replace('exact coordZero','rw [coordZero]').replace('exact coordOne','rw [coordOne]')
  .replace('apply coordSub','rw [coordSub]').replace('apply coordMul','rw [coordMul]'));

const memberSuffix=' ∈ ℤ[ⅈ]';
const operations={'+':'coordAdd','-':'coordSub','*':'coordMul'};
function read(goal,facts) {
  if (goal==='subring ℤ[ⅈ]') return move('子环判据','证明高斯整数在复数环中构成子环。',
    '复数的运算律可以继承。选择一组条件即可。用减法判据时，想想 1 − 1 能说明什么。',
    'Choose a subring criterion. Closure under subtraction gives zero from one.','apply subringTest');
  const binder=firstName(goal);
  const body=goal.replace(/^∀[^,]+, /u,'');
  const exists=/^∃ ([^,]+), (.*)$/u.exec(body);
  const member=body.endsWith(memberSuffix);
  const [lhs,rhs]=member?[body.slice(0,-memberSuffix.length)]:(exists?.[2] ?? body).split(' = ');
  if (!member && !rhs) return null;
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
  if (member) {
    const result=lhs==='1'?'证明复数环的乘法单位元 1 也是高斯整数。':
      lhs==='0'?'证明复数环的加法单位元 0 也是高斯整数。':'证明 '+symbol+' 属于 ℤ[ⅈ]。';
    const local=[...facts].filter(([name])=>!gaussian.referenceBindings.includes(name));
    const done=local.find(([,type])=>type===goal)?.[0];
    if (done) return {...move(label,result,'条件 '+done+' 已经与目标完全相同。','The local fact '+done+' matches the goal.','assumption'),
      alternatives:[['也可以用 exact '+done+'，自己指定这条依据。','You can also cite the fact with exact '+done+'.']]};
    const equation=local.find(([,type])=>type.startsWith(lhs+' = ') && type.endsWith(' ⅈ'))?.[0];
    if (equation) return {
      ...move(label,result,'等式 '+equation+' 已经把它写成了实部和虚部都是整数的形式。由此能得到哪个集合归属？',
        'The equality '+equation+' gives integer coordinates. What membership does it prove?','apply mem_of_coords at '+equation),
      details:[['选「应用定理」中的「高斯整数的坐标判定」，把「作用于」设为 '+equation+'。这会更新这条条件，目标保持不变。',
        'Choose mem_of_coords and target '+equation+'. Only that fact will change.']],
    };
    if(constant) {
      const one=lhs==='1';
      return {
        ...move(label,result,
          one?'为什么还要检查 1？例如，偶数集 2ℤ 对减法和乘法都封闭，却不含 1。本课要求子环含有 ℂ 的乘法单位元。':
            '0 是复数加法的单位元，满足 z + 0 = z。你选的子环判据要求单独验证它属于这个集合。',
          one?'Closure under subtraction and multiplication alone does not imply membership of 1. For example, the even integers are closed under both operations but do not contain 1.':
            'Zero is the additive identity in ℂ. The selected criterion asks you to verify that it lies in the subset.'),
        details:[
          [one?'乘法沿用复数的乘法，所以 1·z = z·1 = z 已经成立。只需按高斯整数的定义，找两个整数 a、b，使 1 = a + bⅈ。':
            '按高斯整数的定义，找两个整数 a、b，使 0 = a + bⅈ。',
          (one?'The identity law is inherited from ℂ. ':'')+'By definition, find integers a and b with '+lhs+' = a + bⅈ.'],
          [one?'在复平面上，1 位于实轴上。它的横坐标和纵坐标各是多少？':
            '0 是复平面的原点。它的横坐标和纵坐标各是多少？',
          one?'Where is 1 on the real axis? Read off its two coordinates.':'What are the two coordinates of the origin?'],
          ['在「给出」中按「实部, 虚部」填写两个整数。也可以分两次给出。','Enter the real and imaginary parts in order, separated by a comma, or supply them individually.'],
        ],
      };
    }
    if(xy?.[3]==='-'){
      const reversed=lhs.split(' - ').reverse().join(' - ');
      const wrong=local.find(([,type])=>type===reversed+memberSuffix || type.startsWith(reversed+' = '))?.[0];
      if(wrong) return move(label,'条件 '+wrong+' 中被减数和减数的位置与目标相反。',
        '你已经处理了反过来的差。核对坐标公式的两组参数，或利用取相反数的封闭性。','The two inputs of the difference are reversed. Check the coordinate order.');
    }
    const rule=negative?'coordNeg':operations[xy[3]];
    const names=xy?[xy[1],xy[2],xy[4],xy[5]]:negative?lhs.match(/^-\((\S+) \+ (\S+) ⅈ\)$/u).slice(1):[];
    const args=names.join(' ');
    let name='hd';
    while(facts.has(name)) name+="'";
    const forward='在「建立中间结论」中给等式取名，依据选「'+rules[rule]+'」'+(args?'，依次代入 '+args:'')+'。';
    const reverse='也可以在「给出」中填入实部和虚部，用逗号分隔，再核对坐标。';
    const directMethod=multiply?'展开乘积，区分实部和虚部。注意 ⅈ² = −1。':
      negative?'与原数相加后，两个坐标都应为零。':'同一坐标位置的两个整数怎样运算？';
    const byFact=xy?.[3]==='-';
    return {...move(label,result,byFact?'想一想，复数的减法公式能否直接提供一对整数坐标？':directMethod,
      'You can give two integer coordinates or start from an equality for this operation.',
      byFact?'have '+name+' := '+rule+' '+args:undefined),
      details:[[byFact?forward:'在「给出」中按「实部, 虚部」的顺序填写，也可以分两次填。',byFact?'Name the result of '+rule+' '+args+' using have.':'Enter real and imaginary parts separated by a comma, or give one at a time.']],
      alternatives:[[byFact?reverse:forward+'再将整数坐标判据用于这条等式。',
        byFact?'Alternatively, give both coordinates with use.':'Alternatively, use have with '+rule+' and apply mem_of_coords to the result.']]};
  }
  const [realPart,,imagPart]=words(rhs).map(x=>x.replaceAll(' ',''));
  if(multiply && realPart==='('+xy[1]+'*'+xy[4]+'+'+xy[2]+'*'+xy[5]+')')
    return move(label,'这个实部的符号有误。取两个因子都是 ⅈ，所填实部给出 1，但 ⅈ² = −1。',
      '回到实部的「给出」积木，重新计算含 ⅈ² 的项。','Recheck the sign contributed by ⅈ².');
  if(constant && ((/^\d+$/u.test(realPart) && realPart!==lhs) || (/^\d+$/u.test(imagPart) && imagPart!=='0')))
    return move(label,'所填坐标与常数 '+lhs+' 不符。','检查常数在复平面上的位置。','Check the location of the constant on the complex plane.');
  if(exists) {
    const real=exists[1].includes(' ');
    const what=real?'实部':'虚部';
    const question=constant?'这个数在实轴上。实轴上每个点的纵坐标都是多少？':
      negative?'与原数相加后，两个坐标都应为零。':sum?'实部与实部相加，虚部与虚部相加。':
      multiply?(real?'展开乘积。哪两项不含 ⅈ 或含 ⅈ²？注意 ⅈ² 的符号。':'只看恰好含一个 ⅈ 的项，合并系数。'):
      '分别比较同一位置的坐标。括号前的减号对两项都起作用。';
    return move(label,'写出 '+symbol+' 的'+what+'，它应当是整数。',question,
      constant?'Write the constant in real and imaginary parts.':multiply?'Group terms using ⅈ² = −1.':negative?'Both coordinates should cancel.':sum?'Add corresponding coordinates.':'Subtract corresponding coordinates.');
  }
  if(constant) return move(label,'核对右边的坐标是否表示复数 '+lhs+'。',
    '按本关的定义，复数 '+lhs+' 的坐标是 ('+lhs+',0)。两边展开后是同一个数对时，可以用「按定义相等」证明。',
    'Constants are defined by their coordinates. When both coordinates agree, the expressions are equal by definition.','rfl');
  const rule=negative?'coordNeg':sum?'coordAdd':multiply?'coordMul':'coordSub';
  const example='apply '+rule;
  return move(label,'验证所填的两个整数确实表示 '+symbol+'。','将自己算出的坐标与'+item+'的坐标公式核对。',
    'Check the chosen pair using the corresponding coordinate rule.',example);
}

gaussian.priorTheorems.push(...[
  ['coordZero','(0:C) = 0 + 0 ⅈ','零的坐标'],
  ['coordOne','(1:C) = 1 + 0 ⅈ','单位元的坐标'],
  ['mem_of_coords','∀ {z : C} {a b : ℤ}, z = a + b ⅈ → z ∈ ℤ[ⅈ]','一个数能写成 a + b ⅈ，且 a、b 都是整数，就属于高斯整数环。'],
  ['Int.add_comm','∀ a b : Int, a+b = b+a','整数加法交换律'],
  ['Int.mul_comm','∀ a b : Int, a*b = b*a','整数乘法交换律'],
].map(([name,type,description])=>({name,description,descriptionLang:'zh',signature:name+' : '+type,declaration:name+' : '+type})));
gaussian.fixtures.valid.push(gaussian.fixtures.valid[0].replace('use (a*d+b*c)','use (b*c+a*d)\nrw [Int.add_comm]'));
prepare(gaussian,{
  setup:['C','plane','Sub C','Mul C','OfNat C 0','OfNat C 1'],goals:[['subring',gaussian.statement]],read,rules,rewrites,
  explain:row=>/ : (?:Int|ℤ)$/u.test(row)?'任取的整数坐标':
    row.endsWith(memberSuffix)?'这个数属于高斯整数环':
    row.includes(' = ') && row.includes('ⅈ')?'已知的整数坐标等式':'',
  en:[
    ['Gaussian integers','ℤ[ⅈ] consists of the complex numbers a + b ⅈ with integer coordinates.','Here ⅈ² = −1.'],
    ['Coordinates','The pair (a,b) represents a + b ⅈ.','The first integer is the real part and the second is the imaginary part.'],
    ['Subring tests','Require one and products. Check differences, or sums and additive inverses.','Zero follows from 1 − 1. You may also verify it explicitly.'],
  ],
  conclusion:['减法封闭给出 0、相反数和加法封闭。反过来，x−y = x+(−y)，所以两种判据等价。乘积的坐标是 (ac−bd,ad+bc)，实部中的负号来自 ⅈ² = −1。结合律、分配律从复数环继承。',
    'The difference has coordinates (a−c,b−d) and the product has coordinates (ac−bd,ad+bc). Subtraction gives inverses and sums. The ring laws are inherited from ℂ.'],
});
tests.attach(gaussian);
const reflexivity=gaussian.blocks.find(b=>b.code==='rfl');
reflexivity.label='按定义相等';
reflexivity.labels={zh:reflexivity.label,en:'Equal by definition'};
gaussian.blocks.find(b=>b.argumentKind==='have').bookFacts=['coordZero','coordOne','coordAdd','coordNeg','coordSub','coordMul'];
gaussian.fixtures.valid.push(mixed.replace('use (a*c-b*d)\nuse (a*d+b*c)\napply coordMul',
  'have productEq := coordMul a b c d\napply mem_of_coords at productEq\nexact productEq'));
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

nameGaussianRules(gaussian);
export {gaussian};
