// Adapt the names for readers while retaining the exact declaration that
// Lean checks. These are theorem statements, independent of the player's goal.
const zh={}, en={};
function card(name,group,chinese,english) {
  for (const [locale,language,row] of [[zh,0,chinese],[en,1,english]]) {
    const [label,description,given,conclusion]=row;
    locale[name]={group:group[language],label,description,given,conclusion};
  }
}

const test=['子环判据','Subring criteria'];
const membership=['高斯整数','Gaussian integers'];
const constants=['常数的定义','Definitions of constants'];
const coords=['复数的坐标公式','Complex coordinates'];
const identities=['等式与整数运算','Equality and integer arithmetic'];
const subring='S 是 ℂ 的含幺子环，与 ℂ 共用单位元 1。';
const subringEn='S is a subring of ℂ with the same multiplicative identity.';
const set='S ⊆ ℂ，';
const complex='z = a + bⅈ，w = c + dⅈ，其中 a、b、c、d 都是整数。';
const complexEn='z = a + bⅈ and w = c + dⅈ with a, b, c, d ∈ ℤ.';

card('subringTest',test,[
  '子环判据 · 含 0、1，对减法和乘法封闭',
  '分别检查两个常数和两种运算。减法封闭也保证能取相反数和做加法。',
  set+'0、1 ∈ S。对任意 x、y ∈ S，x − y 和 xy 都属于 S。',subring,
],[
  'Subring test · zero, one, subtraction and multiplication',
  'Check both constants explicitly. Differences also give additive inverses and sums.',
  'S ⊆ ℂ contains 0 and 1. For all x, y ∈ S, both x − y and xy belong to S.',subringEn,
]);
card('subringSubMul',test,[
  '子环判据 · 含 1，对减法和乘法封闭',
  '只需单独检查 1。由 1 − 1 = 0 可知集合也含 0。',
  set+'1 ∈ S。对任意 x、y ∈ S，x − y 和 xy 都属于 S。',subring,
],[
  'Subring test · one, subtraction and multiplication',
  'Zero follows from 1 − 1 = 0.',
  'S ⊆ ℂ contains 1. For all x, y ∈ S, both x − y and xy belong to S.',subringEn,
]);
card('subringAddNegMul',test,[
  '子环判据 · 含 1，对加法、取负和乘法封闭',
  '把减法拆成取相反数和加法，因为 x − y = x + (−y)。',
  set+'1 ∈ S。对任意 x、y ∈ S，x + y、−x 和 xy 都属于 S。',subring,
],[
  'Subring test · one, addition, negation and multiplication',
  'Closure under addition and negation gives closure under subtraction by x − y = x + (−y).',
  'S ⊆ ℂ contains 1. For all x, y ∈ S, the elements x + y, −x and xy belong to S.',subringEn,
]);
card('subringAddGroup',test,[
  '子环判据 · 含 1 的加法子群对乘法封闭',
  '加法子群的三个条件是含 0、加法封闭、取相反数封闭。',
  set+'S 是 (ℂ,+) 的子群，1 ∈ S，且任意 x、y ∈ S 都满足 xy ∈ S。',subring,
],[
  'Subring test · additive subgroup containing one, closed under products',
  'An additive subgroup contains zero and is closed under sums and additive inverses.',
  'S is a subgroup of (ℂ,+), contains 1 and is closed under multiplication.',subringEn,
]);
card('mem_of_coords',membership,[
  '高斯整数的坐标判定',
  '一个复数的实部和虚部都是整数，它就属于高斯整数环。',
  'a,b ∈ ℤ，且 z = a + bⅈ。','z ∈ ℤ[ⅈ]。',
],[
  'Recognizing a Gaussian integer',
  'A complex number with integer real and imaginary parts is a Gaussian integer.',
  'a,b ∈ ℤ and z = a + bⅈ.','z ∈ ℤ[ⅈ].',
]);
card('coordZero',constants,[
  '零元 0 的坐标','按定义，复数 0 对应复平面的原点。','把复数写成实部和虚部组成的数对。','0 = 0 + 0ⅈ，坐标为 (0,0)。',
],[
  'Coordinates of zero','The additive identity is the origin.','Use real and imaginary coordinates.','0 = 0 + 0ⅈ, with coordinates (0,0).',
]);
card('coordOne',constants,[
  '单位元 1 的坐标','按定义，复数 1 位于实轴上，实部为 1。','把复数写成实部和虚部组成的数对。','1 = 1 + 0ⅈ，坐标为 (1,0)。',
],[
  'Coordinates of one','The multiplicative identity lies on the real axis.','Use real and imaginary coordinates.','1 = 1 + 0ⅈ, with coordinates (1,0).',
]);
card('coordAdd',coords,[
  '复数加法公式','实部与实部相加，虚部与虚部相加。',complex,'z + w = (a + c) + (b + d)ⅈ。',
],[
  'Complex addition','Add the real parts and the imaginary parts separately.',complexEn,'z + w = (a + c) + (b + d)ⅈ.',
]);
card('coordSub',coords,[
  '复数减法公式','两个坐标都按被减数减去减数的顺序计算。',complex,'z − w = (a − c) + (b − d)ⅈ。',
],[
  'Complex subtraction','Subtract the corresponding coordinates in the same order.',complexEn,'z − w = (a − c) + (b − d)ⅈ.',
]);
card('coordNeg',coords,[
  '复数的相反数','取相反数时，实部和虚部同时变号。','z = a + bⅈ，其中 a,b ∈ ℤ。','−z = (−a) + (−b)ⅈ。',
],[
  'Additive inverse of a complex number','Negation changes the sign of both coordinates.','z = a + bⅈ with a,b ∈ ℤ.','−z = (−a) + (−b)ⅈ.',
]);
card('coordMul',coords,[
  '复数乘法公式','乘开后用 ⅈ² = −1 合并同类项。因此两个虚部的乘积对实部的贡献是 −bd。',complex,'zw = (ac − bd) + (ad + bc)ⅈ。',
],[
  'Complex multiplication','Expanding the product gives the real term −bd because ⅈ² = −1.',complexEn,'zw = (ac − bd) + (ad + bc)ⅈ.',
]);
card('Eq.symm',identities,[
  '等式的对称性','相等关系可以交换左右两边。','x 和 y 是同一类型的对象，且 x = y。','y = x。',
],[
  'Symmetry of equality','The two sides of an equality can be exchanged.','For x and y of the same type, x = y.','y = x.',
]);
for(const [name,op,zhOp,enOp] of [['Int.add_comm','+','加法','addition'],['Int.mul_comm','×','乘法','multiplication']]){
  const result='a '+op+' b = b '+op+' a';
  card(name,identities,[
    '整数'+zhOp+'交换律','交换两个整数的次序，'+(op==='+'?'和':'积')+'不变。','a,b ∈ ℤ。',result+'。',
  ],[
    'Commutativity of integer '+enOp,'Exchanging the two integers preserves the result.','a,b ∈ ℤ.',result+'.',
  ]);
}

export const gaussianLabels=Object.fromEntries(Object.entries(zh).map(([key,rule])=>[key,rule.label]));
export const gaussianRewrites=Object.fromEntries(Object.entries(gaussianLabels)
  .filter(([name])=>name.startsWith('coord') || name.startsWith('Int.')));

export function nameGaussianRules(lesson) {
  for (const [lang,translations] of Object.entries({zh,en})) {
    const page=lesson.courseText[lang];
    page.priorTheorems=lesson.priorTheorems.map(rule=>{
      const info=translations[rule.name];
      if(!info) throw new Error('Missing Gaussian theorem card for '+rule.name);
      return {...rule,...info,descriptionLang:lang};
    });
    page.ruleLabels=Object.fromEntries(page.priorTheorems.map(rule=>[rule.name,rule.label]));
    page.rewriteLabels=Object.fromEntries(Object.keys(lesson.rewriteLabels).map(name=>[name,page.ruleLabels[name]]));
  }
  const {priorTheorems,ruleLabels,rewriteLabels}=lesson.courseText.zh;
  Object.assign(lesson,{priorTheorems,ruleLabels,rewriteLabels});
}
