import {productDefinitions} from './product-guide.js';

// Each entry below is student-facing. The first definition is shown before
// the exercise. All entries are also available in the Definitions tab.
const glossary = {
  gaussianMap:['集合归属','z ∈ ℤ[ⅈ] ⇔ 存在整数 r、s，使 z = r + sⅈ。数对 (r,s) 依次给出实部和虚部。','例如 2 − 3ⅈ 对应 (2,−3)。两个高斯整数相等，恰好是两个坐标分别相等。'],
  gaussianSubring:['子环判据（任选一条）','① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。','本课子环含原环的 1。由 1 − 1 得到 0。差封闭等价于对和与相反数都封闭。若教材不要求同一单位元，则非空且对差与积封闭就够了。'],
  gauss:['高斯整数集','ℤ[ⅈ] = {a + bⅈ | a,b ∈ ℤ} ⊆ ℂ。它由实部和虚部都是整数的复数组成，ⅈ² = −1。','例如 2 − 3ⅈ 是高斯整数，1/2 + ⅈ 不是。'],
  subring:['子环判据（任选一条）','① 1、差、积。② 0、1、差、积。③ 1、和、相反数、积。④ 加法子群、1、积。','减法封闭保证 0、相反数、和都在集合中。其余运算律从原环继承。'],
  gaussianNorm:['高斯范数','在 ℤ[ⅈ] 中，若 z = m + n ⅈ 对应数对 (m,n)，则 N z = m²+n²。prime (N z) 表示这个自然数是素数。','范数把高斯整数的乘法变成自然数的乘法。'],
  gaussianUnit:['单位','unit z 表示 z 可逆，即有高斯整数 w 使 zw = 1。','在 ℤ[ⅈ] 中，单位恰好是 1、−1、ⅈ 和 −ⅈ。'],
  irreducible:['不可约元','z 非零且不可逆，并且每次写成 z = ab 时，至少有一个因子可逆。','例如单位与 z 的乘积不会给出非平凡分解。'],
  dyadic:['分母和指数','D m k 表示 m/2ᵏ，其中 m 是整数，k 是非负整数。Z a 表示把整数 a 看作有理数。','例如 D 3 2 = 3/4。填指数时只填 k，不要把整个分母填进去。'],
  fractionImage:['自然嵌入','把分式域中的 x/y 送到 ℚ 中的商。只要求 x、y ∈ S 且 y ≠ 0。','若两分式相等，交叉乘积相等，因而在 ℚ 中取同一个值。反过来也成立。'],
  unit:['可逆元','在交换环中，若存在 y 使 xy = 1，就称 x 可逆。','逆元 y 必须属于正在讨论的环。'],
};

const concepts = {
  '1-2':['gauss','gaussianMap','gaussianSubring'], '1-3':['gaussianNorm','gaussianUnit','irreducible'], '1-4':['dyadic','subring','unit','fractionImage'],
};

export function definitionsFor(id) {
  if (id==='1-1') return productDefinitions;
  return concepts[id].map(key=>{
    const [label,signature,description]=glossary[key];
    return {id:key,label,signature,description,...(key==='gaussianSubring'?{source:'def subring'}:{})};
  });
}
