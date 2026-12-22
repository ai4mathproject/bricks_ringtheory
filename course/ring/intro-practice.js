// Follow the core sequence with short exercises using the remaining World 1 tactics.
export const practice=[
  {
    unlock:'symm',title:['交换等号两边','Swap the sides'],
    concept:['等式的对称性','如果 a = b，那么 b = a。','Symmetry','If a = b, then b = a.'],
    example:'把 2 + 1 = 3 反过来写成 3 = 2 + 1，两句话表达同一件事。',
    task:['已知 a = b。试着先交换目标的左右两边，再引用已知条件。','Given a = b, prove b = a by first swapping the sides of the goal.'],
    vars:'(a b : Nat) (h : a = b)',goal:'b = a',proof:'symm\nexact h',others:['symm\nassumption','rw [h]'],
  },{
    unlock:'intros',title:['一次引入变量和条件','Introduce everything at once'],
    concept:['连续引入','∀ 后面的字母是任意给定的变量。连续几个箭头依次列出前提，最后才是结论。',
      'Multiple introductions','The universal quantifier binds variables. The arrows list the premises before the conclusion.'],
    example:'甲和乙一样高，乙比丙矮。要比较甲和丙，可以先把甲的身高换成乙的身高。',
    task:['设 a、b、c 是自然数。证明如果 a = b 且 b < c，那么 a < c。试着一次引入三个变量和两个条件。',
      'Prove that if a = b and b < c then a < c. Introduce the three numbers and both hypotheses together.'],
    display:'∀ a b c : Nat, a = b → b < c → a < c',goal:'∀ (a b c : Nat) (h1 : a = b) (h2 : b < c), a < c',
    proof:'intros\nrw [h1]\nexact h2',
    others:['intros\nrw [← h1] at h2\nassumption','intro x\nintro y\nintro z\nintro same\nintro lt\nrw [same]\nexact lt'],
  },{
    unlock:'have',title:['给中间结论取名','Name an intermediate result'],
    concept:['代入','f k 是把 k 输入函数 f 得到的数。h 对任意 k 成立，所以可以选一个具体的数代入。','Specialization','A statement about every input can be used at a particular input.'],
    example:'例如，代入 5 就得到 f 5 = 5 + 1。给这条等式取个名字，之后就可以用它改写。',
    task:['已知每个自然数 k 都满足 f k = k + 1。先得到关于 f 2 的等式，再证明 f 2 + f 2 = 6。','Given f k = k + 1 for every natural number k, derive an equality for f 2 and prove f 2 + f 2 = 6.'],
    vars:'(f : Nat → Nat) (h : ∀ k, f k = k + 1)',goal:'f 2 + f 2 = 6',
    proof:'have h1 := h 2\nrw [h1]',others:['have twice := h 2\nrw [twice]','rw [h]'],
  },{
    unlock:'constructor',title:['证明条件和它的推论','Prove a fact and its consequence'],
    concept:['并且','P ∧ Q 表示 P 和 Q 都成立。要证明它，需要分别给出 P 和 Q 的证明。',
      'Conjunction','To prove P ∧ Q, supply both a proof of P and a proof of Q.'],
    example:'例如，已知一个四边形是正方形，还知道正方形都是矩形。我们可以同时断言它是正方形，并且是矩形。',
    task:['已知 P 和 P → Q，证明 P ∧ Q。拆开后，哪一项能直接引用条件，哪一项还需要推理？',
      'Given P and P → Q, prove P ∧ Q. Which part is given, and which needs a rule?'],
    vars:'(P Q : Prop) (hp : P) (h : P → Q)',goal:'P ∧ Q',apply:['h'],
    proof:'constructor\nexact hp\napply h\nexact hp',others:['constructor\nassumption\napply h\nassumption','constructor\nassumption\napply h at hp\nexact hp'],
  },{
    unlock:'contradiction',title:['从矛盾结束证明','Close a contradiction'],
    concept:['矛盾','False 表示不可能成立的命题。要证明这些条件不能同时成立，可以从中找出矛盾。','Contradiction','False represents an impossibility. Find a conflict in the assumptions.'],
    example:'一个数不可能严格小于它自己。例如，3 < 3 不成立。',
    task:['证明没有一个自然数既大于 0 又等于 0。先让两条条件中的数写成同一个值。','Show that a natural number cannot be both positive and equal to zero.'],
    display:'∀ n : Nat, 0 < n → n = 0 → False',goal:'∀ (n : Nat) (hp : 0 < n) (hz : n = 0), False',
    proof:'intros\nrw [hz] at hp\ncontradiction',
    others:['intro x\nintro pos\nintro zeroEq\nrw [zeroEq] at pos\ncontradiction'],
  },{
    unlock:'decide',title:['用余数判断整除','Test divisibility'],
    concept:['余数与计算判定','a % b 表示自然数 a 除以正整数 b 的余数。余数非零，说明不能整除。decide 可以计算并验证这样的具体命题。',
      'Remainders and decidability','For positive b, a % b is the remainder after division. A nonzero remainder rules out divisibility. Use decide to check a concrete claim.'],
    example:'例如 8 = 3 × 2 + 2，所以 8 % 3 = 2。余数是 2，说明 3 不能整除 8。',
    task:['证明 3 不能整除 7。先算出 7 除以 3 的余数，再用 decide 核对。','Check that 3 does not divide 7 using decide.'],
    goal:'7 % 3 ≠ 0',proof:'decide',others:['simp'],
    takeaway:['decide 按命题的判定方法算出真假。这里 simp 也能通过化简规则完成证明。下一关还有变量，先把它的可能取值分开。',
      'Here decide computes the truth of the claim, and simp can also solve it by rewriting. Next, separate the possible values of a variable.'],
  },{
    unlock:'interval_cases',title:['枚举平方的余数','Enumerate square remainders'],
    concept:['严格上下界','0 < j 且 j < 3 表示 j 严格介于 0 和 3 之间。两个端点都不包括。',
      'Strict bounds','The inequalities 0 < j and j < 3 exclude both endpoints.'],
    example:'含有变量时，先找出所有可能的取值。只有逐一检查并且没有遗漏，才能证明每个取值都满足条件。',
    task:['证明对每个满足 0 < j < 3 的自然数 j，j 的平方除以 3 都余 1。Lean 用 j * j 表示平方。',
      'For each natural number strictly between 0 and 3, prove that its square leaves remainder 1 upon division by 3.'],
    display:'∀ j : Nat, 0 < j → j < 3 → (j * j) % 3 = 1',goal:'∀ (j : Nat) (lo : 0 < j) (hi : j < 3), (j * j) % 3 = 1',
    proof:'intros\ninterval_cases j\ndecide\ndecide',
    others:['intro t\nintro lower\nintro upper\ninterval_cases t\ndecide\ndecide'],
  },{
    unlock:'unfold',title:['展开偶数的定义','Unfold the definition of even'],
    concept:['偶数','Even n 表示 n 是偶数。按定义，存在自然数 k，使 n = k + k。','Even numbers','Even n means there is a natural number k with n = k + k.'],
    example:'例如，6 可以写成 3 + 3，所以 6 是偶数。',
    task:['证明 4 是偶数。展开定义后，自己选一个自然数并核对等式。','Prove that 4 is even. Unfold the definition, supply a natural number and verify the equality.'],
    goal:'Even 4',proof:'unfold Even\nuse 2\nrfl',others:['unfold Even\nuse 2\ndecide'],
  },{
    practice:'focus',title:['simp · 只化简选中的式子','simp · Simplify one occurrence'],
    concept:['局部化简','同一条等式里可以只计算选中的一部分，把其余部分保留下来。','Focused simplification','Simplify one selected expression while keeping the rest of the equality intact.'],
    example:'例如在 (0 + 2) + (0 + 3) 中只化简第一个括号，得到 2 + (0 + 3)。',
    task:['已知 0 + n = 0 + m。只化简条件 h 左边的 0 + n，再用这条等式证明 n = 0 + m。','Given 0 + n = 0 + m, simplify only the left side of h and then use it to prove n = 0 + m.'],
    vars:'(n m : Nat) (h : 0 + n = 0 + m)',goal:'n = 0 + m',
    proof:'conv at h in (0 + n) => simp\nexact h',others:['simp at h\nsimp\nassumption'],
    expressions:['0 + n','0 + m'],
  },
];

// Match live targets, including user-chosen names and partial introductions.
export function practiceStep(topic,{key,step,find,facts,invalid}) {
  const intro=key.startsWith('∀')||key.includes('→');
  switch(topic) {
    case 'intros': {
      if(intro) return step('证明把一个数换成相等的数后，严格不等式仍成立。',
        '先分清哪些是变量，哪两条是可以使用的条件。','Separate the variables, the hypotheses and the conclusion.','intros');
      const known=find(key);
      if(known) return step('证明 '+key.split('<').join(' 小于 ')+'。','比较小于号两边，哪条条件与目标完全一致？',
        'Which inequality matches the goal exactly?','exact '+known);
      const [a,c]=key.split('<');
      const same=[...facts].find(([,type])=>type.startsWith(a+' = '));
      if(!same) return invalid();
      return step('证明 '+a+' 小于 '+c+'。','已知哪个数和 '+a+' 相等？把它换进目标后，会得到哪条已知不等式？',
        'Which number can replace '+a+' to give a known inequality?','rw ['+same[0]+']');
    }
    case 'symm':
      if(find(key)) return step('目标的方向已和条件一致。','现在可以直接引用已知的等式。',
        'The given equality has exactly this orientation.','exact '+find(key));
      return step('证明反过来的等式。','把目标的左右两边交换后，能否认出一条已有的等式？',
        'Which known equality would you get by exchanging the two sides?','symm');
    case 'have': {
      const local=find('f2=2+1') || find('f2=3');
      if(local) return step('核对两个相同函数值的和。','条件 '+local+' 说明了 f 2 的值。等号左边两次出现的 f 2 都能替换。',
        'The equality '+local+' gives the value of both occurrences of f 2.','rw ['+local+']');
      if(!key.includes('f')) return step('核对自然数加法。','两边可以直接算出具体的值。','Compute both sides.','rfl');
      let i=1;
      while(facts.has('h'+i)) i++;
      return step('证明把 f 2 加两次会得到 6。','h 对每个输入都成立。要算 f 2，应该把哪个数代入 h？',
        'Which input to h gives the value of f 2?','have h'+i+' := h 2');
    }
    case 'constructor':
      if(key==='P∧Q') return step('证明 P 和 Q 同时成立。','“并且”要求你交出几份证明？',
        'How many proofs does “and” require?','constructor');
      if(key==='P') return step('证明 P。','哪条条件本身已经证明了 P？','Which fact already proves P?','exact hp','① 证明 P');
      if(find('Q')) return step('证明 Q。','条件中已有 Q 的证明。','One of the hypotheses now proves Q.','assumption','② 证明 Q');
      return step('证明 Q。','哪条规则的结论是 Q？','Which rule concludes Q?','apply h','② 证明 Q');
    case 'contradiction': {
      if(intro) return step('证明这两个条件不可能同时成立。','假设同一个自然数大于 0，又等于 0。它能同时满足这两个条件吗？',
        'Suppose one number is both positive and zero. Can these conditions hold together?','intros');
      const n=[...facts].find(([,type])=>type==='Nat')?.[0];
      if(find('0<0')||find(n+'<'+n)) return step('从不可能成立的不等式推出矛盾。',
        '任何数都不可能严格小于自己。','No number is strictly smaller than itself.','contradiction');
      const positive=find('0<'+n), zero=find(n+'=0');
      if(!positive||!zero) return invalid();
      return step('从现有条件推出矛盾。','把 '+n+' 的值代入表示正数的条件，得到的不等式可能成立吗？',
        'Substitute the value of '+n+' into the positivity assumption. Is that inequality possible?','rw ['+zero+'] at '+positive);
    }
    case 'decide':return step('证明 7 除以 3 余数不为零。','从 7 中去掉尽可能多组 3，还剩多少？',
      'How much is left after removing as many groups of three as possible?','decide');
    case 'interval_cases': {
      if(intro) return step('对区间内每个自然数，证明平方除以 3 余 1。','上下界都很重要。特别注意两个端点都不能取。',
        'Use both strict bounds. Neither endpoint is allowed.','intros');
      const variable=key.replace(/^\(/u,'').split('*')[0];
      if(/^\d+$/u.test(variable)) return step('检查 '+variable+' 的平方除以 3 的余数。','先平方，再求余数。',
        'The numbers in this case are concrete. Compare the two sides.','decide','取值 '+variable);
      return step('证明 '+variable+' 的平方除以 3 余 1。','哪些自然数严格介于 0 和 3 之间？每一种可能都要核对。',
        'Which natural numbers are strictly between zero and three? Check each one.','interval_cases '+variable);
    }
    case 'unfold':
      if(key==='Even4') return step('证明 4 是偶数。','按定义，偶数是两个相同自然数的和。先把“偶数”这个说法换成它的定义。',
        'An even number is the sum of two equal natural numbers. Start from this definition.','unfold Even');
      if(key.startsWith('∃')) return step('找一个自然数，使它与自己相加等于 4。','想想怎样把 4 平均分成两份。',
        'How could you divide four into two equal parts?','use');
      if(/^4=\d+\+\d+$/u.test(key) && key!=='4=2+2') return invalid();
      return step('验证你选的数满足偶数的定义。','把右边的两个数相加，再与 4 比较。','Evaluate the sum and compare it with four.','rfl');
    case 'focus':
      if(find(key)) return step('目标已经与条件 h 一致。','比较条件和目标的两边，它们现在相同。','The statement now agrees with h.','exact h');
      if(key==='n=m') return step('核对两个自然数是否相等。','比较目标与化简后的等式。','Compare the goal with the simplified equality.',find('n=m')?'assumption':'simp at h');
      if(find('n=m')) return step('把目标的右边也整理一下。','0 加上 m 仍然是 m。','Zero plus m is m.','simp');
      return step('用条件 h 证明 n = 0 + m。','比较条件 h 和目标。右边已经一样，左边还多了什么？',
        'The right sides already agree. What is different on the left?','conv at h in (0 + n) => simp');
  }
  return null;
}
