import {productDefinitions} from './product-guide.js';

// Each entry below is student-facing. The first definition is shown before
// the exercise. All entries are also available in the Definitions tab.
const glossary = {
  pair:['有序对','(a,b) 的第一坐标是 a','例如 (0,2) 的第一坐标是 0。Lean 中的 .fst 表示取出第一坐标。'],
  eq:['等式改写','若 a = b，则 f(a) = f(b)','等式两边表示同一个对象，可以用右边替换左边，也可以反向替换。'],
  ideal:['理想','I 含 0，对减法封闭，并且其中的元素乘以环中任意元素，结果仍在 I 中。','若 a∈I、r∈R，则 ra 和 ar 都属于 I。Lean 中 I a 表示 a∈I。'],
  em:['排中律','对任意命题 P，P 和 ¬P 至少有一个成立。','¬P 表示 P 不成立。by_cases 使用排中律，将同一目标分为两种情况。'],
  sum:['前缀和','S(n) 是前 n 项的和，S(0) = 0。','从第 0 项开始编号，所以 S(k+1) = S(k) + t(k)。'],
  gaussianMap:['集合归属','z ∈ ℤ[ⅈ] ⇔ 存在整数 r、s，使 z = r + sⅈ。数对 (r,s) 依次给出实部和虚部。','例如 2 − 3ⅈ 对应 (2,−3)。两个高斯整数相等，恰好是两个坐标分别相等。'],
  gaussianSubring:['子环判据（任选一条）','① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。','本课子环含原环的 1。由 1 − 1 得到 0。差封闭等价于对和与相反数都封闭。若教材不要求同一单位元，则非空且对差与积封闭就够了。'],
  gauss:['高斯整数集','ℤ[ⅈ] = {a + bⅈ | a,b ∈ ℤ} ⊆ ℂ。它由实部和虚部都是整数的复数组成，ⅈ² = −1。','例如 2 − 3ⅈ 是高斯整数，1/2 + ⅈ 不是。'],
  subring:['子环判据（任选一条）','① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。','减法封闭保证 0、相反数、和都在集合中。其余运算律从原环继承。'],
  gaussianNorm:['高斯范数','在 ℤ[ⅈ] 中，若 z = m + n ⅈ 对应数对 (m,n)，则 N z = m²+n²。prime (N z) 表示这个自然数是素数。','范数把高斯整数的乘法变成自然数的乘法。'],
  gaussianUnit:['单位','unit z 表示 z 可逆，即有高斯整数 w 使 zw = 1。','在 ℤ[ⅈ] 中，单位恰好是 1、−1、ⅈ 和 −ⅈ。'],
  irreducible:['不可约元','z 非零且不可逆，并且每次写成 z = ab 时，至少有一个因子可逆。','例如单位与 z 的乘积不会给出非平凡分解。'],
  norm:['高斯范数','N(a + b ⅈ) = a²+b²','它取非负整数值，且乘积的范数等于范数的乘积。'],
  dyadic:['分母和指数','D m k 表示 m/2ᵏ，其中 m 是整数，k 是非负整数。Z a 表示把整数 a 看作有理数。','例如 D 3 2 = 3/4。填指数时只填 k，不要把整个分母填进去。'],
  fractionImage:['自然嵌入','把分式域中的 x/y 送到 ℚ 中的商。只要求 x、y ∈ S 且 y ≠ 0。','若两分式相等，交叉乘积相等，因而在 ℚ 中取同一个值。反过来也成立。'],
  fractions:['分式域','将整环中所有 x/y（y ≠ 0）放在一起得到的域。','分母只需非零，无须在原环中可逆。'],
  unit:['可逆元','在交换环中，若存在 y 使 xy = 1，就称 x 可逆。','逆元 y 必须属于正在讨论的环。'],
  prime:['素理想','真理想 I 满足 ab∈I 时必有 a∈I 或 b∈I。','真理想指 I ≠ R。在整数环里，属于 nℤ 就是能被 n 整除。'],
  maximal:['极大理想','真理想 I 是极大的，指严格包含 I 的理想只能是整个环。','若真理想 J 包含极大理想 I，则 J = I。'],
  quotient:['商环','在 R/I 中，a 和 b 表示同一个元素，当且仅当 a−b∈I。','a 的类非零即 a∉I。类 a 与类 b 互逆即 1−ab∈I。'],
  field:['域','满足 1 ≠ 0 且每个非零元素均有乘法逆元的含一交换环。','验证逆元时要在所讨论的域内相乘得到 1。'],
  eval:['求值同态','固定 a，把每个多项式 f 送到 f(a)。','核由满足 f(a)=0 的多项式组成。满射表示陪域中每个值都能取到。'],
  product:['理想的积','IJ 由所有有限和 a₁b₁+⋯+aₙbₙ 组成，其中 aᵢ∈I、bᵢ∈J。','一个乘积属于 IJ。证明所有元素都有某性质时，还要考虑任意有限和。'],
  comax:['互素理想','I+J = R，也就是可取 a∈I、b∈J 使 a+b = 1。','交 I∩J 由同时属于两个理想的元素组成。'],
  submodule:['子模','对加法、取负和标量乘法封闭，并含 0 的子集。','在 ℤ-模中，整数倍由反复相加和取负得到。H d 指 d 在 ℤ/8ℤ 中的所有整数倍。'],
  simple:['单模','非零模 M 的子模只有零子模和 M 本身时，称 M 为单模，也叫不可约模。','因此只要一个子模含有非零元素，就能断定它等于 M。'],
  regular:['正则模','把 R 看作加法群，用环的乘法作标量乘法。','在交换环中，这个模的子模正好是环的理想。'],
  kernel:['核与像','核是被 f 映到零的元素全体，像是所有 f(x) 组成的集合。','模同态为同构，等价于它既是单射又是满射。'],
  poly:['不可约多项式','域上的非常数多项式，不能分解成两个次数都大于零的多项式的乘积。','二次或三次时，只需检查它在系数域中有没有根。'],
  finite:['有限域','只有有限个元素的域。每个非零元素都有唯一的乘法逆元。','在二元域中只用 0 和 1，且 1+1 = 0。'],
  residue:['多项式的剩余类','模 p 时，两个多项式之差是 p 的倍数，就表示同一个元素。','每个类都可以用除以 p 得到的余式表示。'],
  roots:['根与首一多项式','若 f(a)=0，a 就是 f 的根。最高次项系数为 1 的多项式称为首一多项式。','次数为 n 的首一多项式若有 n 个互异根，就等于对应线性因子的乘积。'],
  minimal:['极小多项式','在所有以 u 为根的非零多项式中，取次数最低且最高次项系数为 1 的那个。','系数取自底域。若 m 整除 f，就存在多项式 q，使 f=mq。'],
  degree:['扩张次数','[E:F] 是把 E 看作 F 上的向量空间时的维数。','当 F⊆L⊆E 时，[E:F] = [E:L]·[L:F]。'],
  generated:['生成域','F(u) 是包含 F 和元素 u 的最小子域。','若 u 已经在 F 中，那么 F(u) = F。'],
  automorphism:['环自同构','从环到自身的双射，保持加法、乘法和单位元。','这里的环是 ℤ[x]。σ∘τ 表示先做 τ，再做 σ。'],
  substitution:['代入映射','S(a,b) 把 f(x) 送到 f(ax+b)。','当 a = ±1 时，给 S(a,b) 配上第一行为 (a,0)、第二行为 (b,1) 的矩阵。'],
};

const concepts = {
  '0-1':['pair'], '0-2':['eq'], '0-3':['ideal'], '0-4':['em'], '0-5':['sum','ideal'],
  '1-2':['gauss','gaussianMap','gaussianSubring'], '1-3':['gaussianNorm','gaussianUnit','irreducible'], '1-4':['dyadic','subring','unit','fractionImage'],
  '2-1':['prime','maximal','ideal'], '2-2':['maximal','quotient','field'],
  '2-3':['eval','maximal'], '2-4':['product','comax','sum'],
  '3-1':['eval','prime','maximal'], '3-2':['submodule','simple'],
  '3-3':['regular','simple','field'], '3-4':['simple','kernel'],
  '4-1':['poly','finite'], '4-2':['residue','field','poly'], '4-3':['poly','residue'],
  '4-4':['roots','finite'], '5-1':['minimal'], '5-2':['degree','generated'],
  '5-3':['degree','generated','minimal'], '5-4':['automorphism','substitution'],
};

export function definitionsFor(id) {
  if (id==='1-1') return productDefinitions;
  return concepts[id].map(key=>{
    const [label,signature,description]=glossary[key];
    return {id:key,label,signature,description,...(key==='gaussianSubring'?{source:'def subring'}:{})};
  });
}
