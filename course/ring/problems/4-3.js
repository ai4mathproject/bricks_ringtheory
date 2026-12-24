import {exercise,def,fact,move,unpack,splitOptions} from './studio.js';

const prelude=`abbrev Prime (n : Nat) := 1 < n ∧ ∀ i : Fin (n+1), i.val ∣ n → i.val = 1 ∨ i.val = n
local notation "ℚ" => Rat`;
const condition='∃ ℓ : Nat, Prime ℓ ∧ ¬ ℓ ∣ 1 ∧ ℓ ∣ 0 ∧ ℓ ∣ 2 ∧ ¬ ℓ*ℓ ∣ 2';
const formula='C a + C b * X + C c * (X * X)';
const book=[
  fact('eisenstein','('+condition+') → Irreducible p',
    'Eisenstein 判别法与 Gauss 引理','Eisenstein’s criterion and Gauss’s lemma',
    '本原整系数多项式若存在素数 ℓ 不整除首项系数、整除其他每个系数且 ℓ² 不整除常数项，则在 ℚ 上不可约。本题为首一式，两个零系数给出同一条件，整除 −2 与整除 2 等价。',
    'For a primitive integer polynomial, a prime dividing all nonleading coefficients but not the leading one, whose square does not divide the constant, proves irreducibility over ℚ.',
    'Prime ℓ, ℓ ∤ 1, ℓ ∣ 0, ℓ ∣ 2, ℓ² ∤ 2','Irreducible p'),
  fact('representative','∀ z : E, ∃ f : P, z = π f','商映射的满射性','Surjectivity of the quotient map',
    '商环的每个元素按定义都是某个多项式的剩余类。','Every element of a quotient ring is a class of a polynomial.','z ∈ E','∃ f ∈ ℚ[X], z = π(f)'),
  fact('division','∀ f : P, ∃ q r : P, f = q*p + r ∧ (r = 0 ∨ deg r < 3)',
    '多项式带余除法','Polynomial division',
    '在域上的多项式环中，除以非零多项式 p 得到商 q 与余式 r。若 r ≠ 0，则 deg r < deg p。此处 deg p = 3。',
    'Divide by the nonzero cubic p. The remainder is either zero or of smaller degree.',
    'f ∈ ℚ[X], deg p = 3','f = qp + r, r = 0 ∨ deg r < 3'),
  fact('reduceMod','∀ q r : P, π (q*p+r) = π r','模多项式的倍数在商中为零','Reduction in the quotient',
    '两个多项式之差属于理想 (p)，它们的剩余类就相等。这里差为 qp。','Two polynomials represent the same class if their difference belongs to (p). Here the difference is qp.',
    'q,r ∈ ℚ[X]','π(qp+r) = π(r)'),
  fact('coeffs','∀ r : P, (r = 0 ∨ deg r < 3) → ∃ a b c : ℚ, r = '+formula,
    '次数小于三的系数展开','Coefficients of a remainder',
    '次数小于三时，三次及以上各项系数全为零。零多项式也可取三个系数全为零。',
    'All coefficients in degrees at least three vanish. For zero, all three lower coefficients can be zero.',
    'r = 0 ∨ deg r < 3','∃ a,b,c ∈ ℚ, r = a + bX + cX²'),
];
const proof=[
  'apply eisenstein','use 2','constructor','decide','constructor','decide','constructor','decide','constructor','decide','decide',
  'intros','have hs := representative z','obtain ⟨f, hf⟩ := hs','have hd := division f','obtain ⟨q, r, he, hr⟩ := hd',
  'have hc := coeffs r hr','obtain ⟨a, b, c, h⟩ := hc','use a','use b','use c',
  'rw [hf]','rw [he]','rw [reduceMod]','rw [h]',
].join('\n');
function read(s) {
  const {key:k,like,match,fresh,vars}=s;
  const first=(label,text,zh,en,cmd)=>move('① '+label,text,zh,en,cmd);
  const second=(label,text,zh,en,cmd)=>move('② '+label,text,zh,en,cmd);
  if(k==='Irreduciblep')return first('不可约性','证明 X³ − 2 在 ℚ[X] 中不可约。',
    '各系数都是整数。考虑整除所有非首项系数的素数，并检查常数项的平方整除条件。','Look for a prime dividing all nonleading coefficients, then check the condition on its square.','apply eisenstein');
  if(k.startsWith('∃')&&k.includes('Prime'))return first('选择素数','给出满足判别法的素数 ℓ。','常数项的绝对值为 2。它有哪些素因子？','Which primes divide the absolute value of the constant coefficient?','use');
  if(k.includes('∧') && k.includes('∣')) {
    if(/^Prime\d+∧/u.test(k)&&!k.startsWith('Prime2∧'))return first('核对参数','检查所选参数是否满足全部条件。','先检查它是否是 2 的素因子。','Check that the chosen number is a prime divisor of 2.','undo');
    return first('判据的条件','分别验证素性和各项整除关系。','将第一个尚未验证的条件与其余条件分开。','Separate the first condition from the remaining ones.','constructor');
  }
  if(k.startsWith('Prime'))return first('素数','核对所选数的素性。','检查它是否大于 1 且没有非平凡正因子。','Check the number and its positive divisors.','decide');
  if(k.includes('∣')){
    if(k.includes('*'))return first('平方条件','验证 ℓ² 不整除常数项。','计算 ℓ 的平方，再检查它能否整除 2。','Check the square of the prime against the constant.','decide');
    if(k.endsWith('∣0'))return first('零系数','验证两个中间系数都能被 ℓ 整除。','任意整数都整除 0。','Every integer divides zero.','decide');
    if(k.endsWith('∣1'))return first('首项系数','验证 ℓ 不整除 1。','素数大于 1。','A prime is greater than one.','decide');
    return first('常数项','验证 ℓ 整除常数项的绝对值。','这里常数项为 −2，整除它等价于整除 2。','Dividing −2 is equivalent to dividing 2.','decide');
  }
  if(k.startsWith('∀'))return second('任意剩余类','证明 E 的每个元素都有次数小于三的代表元。','先任取商域中的元素 z。','Fix an arbitrary element of the quotient.','intros');
  if(k.startsWith('∃')) {
    const z=vars('E')[0];
    const repr=like(/^∃.*=π/u),div=like(/^∃.*∧.*deg/u),coeff=like(/^∃.*=C/u);
    const [hf,rep]=match(/^(\w+)=π(\w+)$/u);
    const [hr,small]=match(/^(\w+)=0∨deg/u);
    const [h]=match(/^(\w+)=C(\w+)\+C(\w+)\*X\+C(\w+)\*/u);
    if(h){
      const remaining=k.split(',')[0].length-1;
      const slot=3-remaining;
      return second('选择系数','给出'+['常数项','一次项','二次项'][slot]+'的系数。','比较系数展开式 '+h+' 和目标，注意三个有理数分别对应 1、X 和 X²。','Match the three coefficients to 1, X and X².','use');
    }
    if(coeff)return second('取出系数','确定余式的三个系数。','分别给三个有理数和展开等式取名。','Name the three coefficients and their equality.','obtain ⟨a, b, c, h⟩ := '+coeff);
    if(hr)return second('余式的形式','把余式写成次数至多为二的多项式。','余式为零或次数小于三。把这个条件用于系数展开定理。','Apply the coefficient expansion to the remainder, including the zero case.','have '+fresh('hc')+' := coeffs '+small[1]+' '+hr);
    if(div)return second('商与余式','取出商、余式及带余除法的两条性质。','需要保留除法等式和余式的次数限制。','Keep both the division equation and the bound on the remainder.','obtain ⟨q, r, he, hr⟩ := '+div);
    if(hf)return second('带余除法','给定代表元，求低次代表元。','用给定多项式除以 p，余式的次数满足什么条件？','Divide the representative by p. What can be said about the remainder?','have '+fresh('hd')+' := division '+rep[2]);
    if(repr)return second('取代表元','把商域元素写成多项式的剩余类。','从存在性结论中取出多项式和相应的等式。','Extract the polynomial and its equality.','obtain ⟨f, hf⟩ := '+repr);
    return second('商映射','为 '+z+' 寻找低次代表元。','先由商映射的满射性取一个任意代表元。此时不需要次数限制。','Start with any representative, before imposing the degree bound.','have '+fresh('hs')+' := representative '+z);
  }
  if(k.includes('=π')){
    const [hf]=match(/^(\w+)=π(\w+)$/u),[he,div]=match(/^(\w+)=(\w+)\*p\+(\w+)$/u),[h,cs]=match(/^(\w+)=C(\w+)\+C(\w+)\*X\+C(\w+)\*/u);
    if(cs && !k.endsWith('π(C'+cs[2]+'+C'+cs[3]+'*X+C'+cs[4]+'*(X*X))'))return second('核对系数','核对三个系数与幂次的对应关系。','对照余式的展开式，检查三项次序。','Check the order of the three coefficients.','undo');
    if(!k.startsWith('π'))return second('商映射','代入 z 的代表元。','哪一条等式把 z 写成 π(f)？','Substitute the representative of z.','rw ['+hf+']');
    if(he&&k.startsWith('π'+div[1]+'='))return second('除法等式','代入商与余式。','用带余除法的等式替换代表元。','Substitute the division equation.','rw ['+he+']');
    if(k.includes('*p+'))return second('模 p 化简','消去 p 的倍数。','在商环中，p 的倍数与 0 属于同一个剩余类。','Multiples of the modulus vanish in the quotient.','rw [reduceMod]');
    if(h)return second('系数展开','验证最后的代表元等式。','将余式替换为其系数展开式。','Substitute the expansion of the remainder.','rw ['+h+']');
  }
}
export const cubicQuotient=exercise({
  id:'4-3',title:['三次多项式与商域的代表元','A cubic and its quotient field'],
  defs:[
    def('Eisenstein 判别法','Eisenstein’s criterion','对首一整系数多项式，若素数 ℓ 整除所有非首项系数，且 ℓ² 不整除常数项，则多项式在 ℚ 上不可约。','A monic integral polynomial is irreducible over ℚ if a prime divides every nonleading coefficient but its square does not divide the constant.'),
    def('商域的代表元','Representatives','记 E = ℚ[X]/(p)，π(f) = f + (p)。若两个多项式之差是 p 的倍数，它们在 E 中相等。','The quotient identifies two polynomials differing by a multiple of p. Write π for its projection.'),
  ],
  note:'P 表示 ℚ[X]，C a 表示常数多项式 a。deg 表示次数。不可约多项式生成极大理想，故第一问完成后可知 E 是域。',
  task:['设 p(X) = X³ − 2。\n① 证明 p 在 ℚ[X] 中不可约。\n② 证明商域 ℚ[X]/(p) 中任意元素均可表示为 a + bX + cX² 的剩余类，其中 a,b,c ∈ ℚ。',
    'Let p = X³ − 2. Prove p irreducible in ℚ[X]. Prove that each class in ℚ[X]/(p) has a representative a + bX + cX² with rational coefficients.'],
  setup:'(P E : Type) [Add P] [Mul P] [OfNat P 0] (C : ℚ → P) (π : P → E) (Irreducible : P → Prop) (deg : P → Nat)',
  vars:'(p X : P)',goals:[['irreducible','① 不可约性','Irreducible p'],['residue','② 任意剩余类','∀ z : E, ∃ a b c : ℚ, z = π ('+formula+')']],
  alternatives:[proof.replace('a, b, c, h⟩ := hc','i, j, k, expansion⟩ := hc').replace('use a\nuse b\nuse c','use i\nuse j\nuse k').replace('rw [h]','rw [expansion]')],
  prelude,book,proof,witness:{numericAnswer:true},use:({name})=>name==='ℓ'?'Nat':'Rat',names:['z','f','q','r','a','b','c'],tools:['decide'],heads:['Irreducible','Prime'],apply:['eisenstein'],have:['representative','division','coeffs'],rw:['reduceMod'],exact:['reduceMod'],
  obtain:f=>splitOptions(f,(src,t)=>t.startsWith('∃')&&unpack(src,t.includes('∧')?'q r he hr':t.includes('=π')?'f hf':'a b c h')),
  explain:(n,t)=>t==='P'?(n==='p X'?'p = X³ − 2，X 是不定元':'有理系数多项式'):t==='ℚ'||t==='Rat'?'有理数系数':t.startsWith('∃')?(t.includes('deg')?'存在带余除法的商和低次余式':t.includes('=π')?'所给剩余类至少有一个代表元':'余式可展开为三个有理系数的多项式'):
    t.includes('deg')?'余式为零或次数小于三':t.includes('=π')?'所取代表元映为该剩余类':t.includes('*p+')?'带余除法等式':t.includes('=C')?'余式的系数展开':null,
  conclusion:['素数 2 满足 Eisenstein 的各项条件。除以 p 得到的余式为零或次数小于三，且与原多项式同类。',
    'The prime 2 satisfies Eisenstein’s criterion. Division by p gives a representative of degree less than three, or zero.'],read,
});
