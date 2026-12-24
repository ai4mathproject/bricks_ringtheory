import {nameRules,addReference,cards,conjunction,logic} from './reference-cards.js';

export function productCards(level) {
  addReference(level,'firstCoord','∀ n : Nat, n • ((1,0) : R) = (0,0) → n = 0');
  addReference(level,'pair_zero','∀ (n : Nat) (a : Int) (b : Fin 6), n • ((a,b) : R) = (0,0) ↔ (n = 0 ∨ a = 0 ∧ n • b = 0)');
  nameRules(level,cards(['直积环的加法','Addition in the product'],{
    zero_iff_dvd:[
      ['回到零与整除等价','Returning to zero and divisibility'],
      ['第一坐标始终为零。第二坐标按模 6 相加，等于零恰好说明整数 2j 是 6 的倍数。','The first coordinate stays zero. The second vanishes precisely when the integer 2j is a multiple of 6.'],
      'j ∈ ℕ','j • (0,2) = (0,0) ↔ 6 ∣ 2j'],
    belowModulus:[
      ['用不等式排除提前返回','Exclude an earlier return by a bound'],
      ['对每个 0 < j < k，都有 0 < 2j < 2k ≤ 6。严格位于 0 与 6 之间的整数不是 6 的倍数。','For 0 < j < k we get 0 < 2j < 2k ≤ 6. No positive integer below 6 is divisible by 6.'],
      'k ∈ ℕ, 2k ≤ 6','∀ j ∈ ℕ, 0 < j < k → j • (0,2) ≠ (0,0)'],
    positive:[
      ['正整数不为零','Positive numbers are nonzero'],
      ['若 n 等于零，0 < n 会变成 0 < 0。','Substituting zero for n would give 0 < 0.'],'0 < n','n ≠ 0'],
    firstCoord:[
      ['比较数对的第一坐标','Compare first coordinates'],
      ['第一坐标在 ℤ 中计算。把 1 相加 n 次得到 n。','The first coordinate is computed in ℤ. Adding n copies of 1 gives n.'],
      'n • (1,0) = (0,0)','n = 0'],
    pair_zero:[
      ['数对的倍数为零','When a multiple of a pair is zero'],
      ['按坐标比较。若 n 不是零，整数等式 na = 0 迫使 a 为零，还要检查第二坐标在模 6 意义下为零。这是本关登记的化简规则。','Compare coordinates. For nonzero n the integer na can vanish only when a = 0. The second coordinate is computed modulo 6. This is a simplification rule.'],
      'n ∈ ℕ, a ∈ ℤ, b ∈ ℤ/6ℤ','n • (a,b) = (0,0) ↔ n = 0 ∨ (a = 0 ∧ n • b = 0)'],
    'And.intro':conjunction,
  }));
}

export function normCards(level) {
  addReference(level,'Or.inl','P → P ∨ Q');
  addReference(level,'Or.inr','Q → P ∨ Q');
  nameRules(level,cards(['高斯范数与素数','Gaussian norm and primes'],{
    normMul:[
      ['乘积的范数','Norm of a product'],
      ['展开 (ac − bd)² + (ad + bc)²，交叉项相消，得到 (a² + b²)(c² + d²)。','Expand the sum of the two squared coordinates. The cross terms cancel and the remaining terms factor.'],
      'x,y ∈ ℤ[ⅈ]','N(xy) = N(x)N(y)'],
    normUnit:[
      ['可逆与范数为 1 等价','Units and norm one'],
      ['可逆时，元素和逆元的范数相乘为 1。反过来，z 和共轭的乘积等于 N(z)，所以 N(z) = 1 时共轭就是逆元。','For a unit the two norms multiply to 1. Conversely, the product with the conjugate is the norm, so a norm-one element has its conjugate as inverse.'],
      'z ∈ ℤ[ⅈ]',['z 可逆 ↔ N(z) = 1','z is a unit ↔ N(z) = 1']],
    zero_not_prime:[
      ['0 不是素数','Zero is not prime'],['素数按定义大于 1，因此不可能等于 0。','A prime is greater than 1, which rules out zero.'],
      ['自然数的素数定义','Definition of a prime natural number'],'¬prime 0'],
    one_not_prime:[
      ['1 不是素数','One is not prime'],['素数必须严格大于 1。自然数 1 只有一个正因子。','A prime is strictly greater than 1. The number 1 has only one positive divisor.'],
      ['自然数的素数定义','Definition of a prime natural number'],'¬prime 1'],
    primeFactors:[
      ['素数的乘积分解','Factors of a prime'],
      ['若两个自然数的乘积是素数，则两个因子都为正。素数的正因子只有 1 和它本身。','A product which is prime has two positive factors. The only positive divisors of a prime are 1 and the prime itself.'],
      'm,n ∈ ℕ, prime (m · n)','m = 1 ∨ n = 1'],
    'Or.inl':[['证明左边','Left alternative'],['已知左边成立就能证明“或”命题。','The left alternative suffices to prove a disjunction.'],'P','P ∨ Q',logic],
    'Or.inr':[['证明右边','Right alternative'],['已知右边成立就能证明“或”命题。','The right alternative suffices to prove a disjunction.'],'Q','P ∨ Q',logic],
  }));
}

export function dyadicCards(level) {
  addReference(level,'And.intro','P → Q → P ∧ Q');
  const sub=['子环判据','Subring criteria'];
  const result=['S 是 ℚ 的含幺子环','S is a unital subring of ℚ'];
  const terms='a,b ∈ ℤ, k,l ∈ ℕ';
  const one='m ∈ ℤ, k ∈ ℕ';
  nameRules(level,cards(['分母为二的幂','Dyadic fractions'],{
    subringTest:[
      ['子环 · 0、1、差、积','Subring · zero, one, differences, products'],
      ['由减法得到相反数，再用减去相反数得到加法。其余环运算律从 ℚ 继承。','Differences give negatives and then sums. The ring laws are inherited from ℚ.'],
      ['S 含 0、1，对减法和乘法封闭','S contains 0 and 1 and is closed under subtraction and multiplication'],result,sub],
    subringSubMul:[
      ['子环 · 1、差、积','Subring · one, differences, products'],
      ['由 1 − 1 = 0 得到零元，减法封闭还保证可以取负和相加。','Subtract 1 from itself for zero. Differences also give negatives and sums.'],
      ['1 ∈ S，S 对减法和乘法封闭','S contains 1 and is closed under subtraction and multiplication'],result,sub],
    subringAddNegMul:[
      ['子环 · 1、和、相反数、积','Subring · one, sums, negatives, products'],
      ['由 x − y = x + (−y) 可知 S 对减法封闭，再用 1 − 1 得到 0。','Use x − y = x + (−y) and then 1 − 1 = 0.'],
      ['1 ∈ S，S 对加法、取负、乘法封闭','S contains 1 and is closed under sums, negatives and products'],result,sub],
    subringAddGroup:[
      ['子环 · 加法子群、1、积','Subring · additive subgroup, one, products'],
      ['加法子群要求含 0、对加法及取负封闭。同时核对乘法和单位元。','The additive subgroup supplies zero, sums and negatives. Also check products and one.'],
      ['S 是 ℚ 的加法子群，含 1 且对乘法封闭','S is an additive subgroup containing 1 and closed under products'],result,sub],
    zeroD:[['零的表示','Represent zero'],['2⁰ = 1，所以 0/2⁰ = 0。','Since 2⁰ = 1, zero divided by it is zero.'],'2⁰ = 1','0 = D 0 0'],
    oneD:[['分数等于 1 的判据','A fraction equal to one'],['分母 2ᵏ 非零，分子与分母相等恰好给出 1。','The denominator is nonzero, so the numerator must equal it.'],one,'1 = D m k ↔ m = 2ᵏ'],
    sumD:[['通分相加','Adding dyadic fractions'],['通分到 2ᵏ⁺ˡ。两个分子分别乘以另一个分数的分母，再相加。','Pass to the common denominator 2ᵏ⁺ˡ and add the rescaled numerators.'],terms,'D a k + D b l = D (a·2ˡ + b·2ᵏ) (k+l)'],
    negD:[['分数取负','Negating a fraction'],['分母不变，只将分子换成它的相反数。','Keep the denominator and negate the numerator.'],one,'−D m k = D (−m) k'],
    diff:[['通分相减','Subtracting dyadic fractions'],['通分到 2ᵏ⁺ˡ，再将两个分子按原顺序相减。','Rescale to the common denominator 2ᵏ⁺ˡ, keeping the order of subtraction.'],terms,'D a k − D b l = D (a·2ˡ − b·2ᵏ) (k+l)'],
    prodD:[['分数相乘','Multiplying dyadic fractions'],['分子相乘。分母相乘后利用同底数幂的乘法法则把指数相加。','Multiply numerators and add exponents of the powers of two.'],terms,'D a k · D b l = D (a·b) (k+l)'],
    clearDen:[['消去分母','Clear the denominator'],['等式两边同乘非零数 2ᵏ，得到整数等式。','Multiply both sides by the nonzero power of two to obtain an integer equation.'],one,'3·D m k = 1 ↔ 3m = 2ᵏ'],
    coprime:[['3 不整除 2 的幂','Three does not divide a power of two'],['2 模 3 等于 −1。任意非负整数次幂模 3 都是 1 或 −1，不能为零。','Modulo 3 the powers of 2 are powers of −1 and hence never zero.'],one,'3m ≠ 2ᵏ'],
    integer:[['分母为 1','Denominator one'],['2 的零次幂为 1，整数除以 1 不变。','Since 2⁰ = 1, every integer has such a representation.'],'m ∈ ℤ','D m 0 = Z m'],
    rational:[['有理数的整数商表示','A rational is an integer quotient'],['有理数按定义是两个整数的比，分母不能为零。','A rational is by definition a ratio of integers with nonzero denominator.'],'q ∈ ℚ','∃ a,b ∈ ℤ, b ≠ 0 ∧ q = a/b'],
    zeroMem:[['零属于 S','Zero belongs to S'],['0 = 0/2⁰，给出了整数分子和自然数指数。','The expression 0/2⁰ supplies an integer numerator and a natural exponent.'],'0 = D 0 0','0 ∈ S'],
    viaIntegers:[['通过包含所有整数证明覆盖','Cover the rationals using integers'],['分别为 a 和 b 取在 S 中的表示。与 b 相等的分母仍不为零。','Represent a and b separately in S. A denominator equal to b stays nonzero.'],
      'ℤ ⊆ S, a,b ∈ ℤ, b ≠ 0','∃ x,y ∈ S, y ≠ 0 ∧ a/b = x/y'],
    'Int.mul_comm':[['整数乘法交换律','Integer multiplication commutes'],['交换分子因子的次序不改变乘积。','Interchanging factors of the numerator preserves the product.'],'a,b ∈ ℤ','ab = ba'],
    'Nat.add_comm':[['指数加法交换律','Natural addition commutes'],['交换两个指数不改变指数之和。','Exchanging the exponents preserves their sum.'],'k,l ∈ ℕ','k + l = l + k'],
    'And.intro':conjunction,
  }));
}
