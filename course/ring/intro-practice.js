// Follow the core sequence with short exercises using the remaining World 1 tactics.
export const practice=[
  {
    unlock:'symm',title:['等式的对称性','Symmetry of equality'],
    concept:['对称性','对任意 x 和 y，若 x = y，则 y = x。','Symmetry','An equality remains true when its two sides are exchanged.'],
    example:'等式的对称性允许交换等号两边的表达式。',
    task:['设 a, b ∈ ℕ。已知 a = b，证明 b = a。','Let a, b ∈ ℕ. Given a = b, prove b = a.'],
    vars:'(a b : Nat) (h : a = b)',goal:'b = a',proof:'symm\nexact h',others:['symm\nassumption','rw [h]'],
  },{
    unlock:'intros',title:['不等式中的等量代换','Substitution in an inequality'],
    concept:['连续引入','∀ 后面的字母是任意给定的变量。连续几个箭头依次列出前提，最后才是结论。',
      'Multiple introductions','The universal quantifier binds variables. The arrows list the premises before the conclusion.'],
    example:'a = b → b < c → a < c 表示在 a = b 和 b < c 两个前提下证明 a < c。',
    task:['设 a, b, c ∈ ℕ。若 a = b 且 b < c，证明 a < c。','Let a, b, c ∈ ℕ. If a = b and b < c, prove a < c.'],
    display:'∀ a b c : Nat, a = b → b < c → a < c',goal:'∀ (a b c : Nat) (h1 : a = b) (h2 : b < c), a < c',
    proof:'intros\nrw [h1]\nexact h2',
    others:['intros\nrw [← h1] at h2\nassumption','intro x\nintro y\nintro z\nintro same\nintro lt\nrw [same]\nexact lt'],
  },{
    unlock:'have',title:['由函数的定义求值','Evaluating a function'],
    concept:['全称命题的特例','若对任意 k ∈ ℕ 都有 A(k)，则对每个给定的 m ∈ ℕ，都有 A(m)。','Specialization','An equality that holds for all natural numbers also holds at any particular natural number.'],
    example:'Lean 把函数值 f(k) 写作 f k。',
    task:['设 f : ℕ → ℕ。已知对任意 k ∈ ℕ，都有 f(k) = k + 1。证明 f(2) + f(2) = 6。','Let f : ℕ → ℕ satisfy f(k) = k + 1 for every k ∈ ℕ. Prove f(2) + f(2) = 6.'],
    vars:'(f : Nat → Nat) (h : ∀ k, f k = k + 1)',goal:'f 2 + f 2 = 6',
    proof:'have h1 := h 2\nrw [h1]',others:['have twice := h 2\nrw [twice]','rw [h]'],
  },{
    unlock:'constructor',title:['证明合取命题','Proving a conjunction'],
    concept:['合取','P ∧ Q 读作“P 且 Q”，表示两个命题同时成立。','Conjunction','P ∧ Q means that P and Q are both true.'],
    example:'证明 P ∧ Q 需要分别证明 P 和 Q。',
    task:['设 P、Q 为命题。已知 P 和 P → Q，证明 P ∧ Q。','Let P and Q be propositions. Given P and P → Q, prove P ∧ Q.'],
    vars:'(P Q : Prop) (hp : P) (h : P → Q)',goal:'P ∧ Q',apply:['h'],
    proof:'constructor\nexact hp\napply h\nexact hp',others:['constructor\nassumption\napply h\nassumption','constructor\nassumption\napply h at hp\nexact hp'],
  },{
    unlock:'contradiction',title:['正数不等于零','Deriving a contradiction'],
    concept:['矛盾','False 表示不可能成立的命题。要证明这些条件不能同时成立，可以从中找出矛盾。','Contradiction','False represents an impossibility. Find a conflict in the assumptions.'],
    example:'对任意自然数 n，不等式 n < n 都不成立。',
    task:['证明不存在同时满足 0 < n 和 n = 0 的自然数 n。','Prove that no natural number n satisfies both 0 < n and n = 0.'],
    display:'∀ n : Nat, 0 < n → n = 0 → False',goal:'∀ (n : Nat) (hp : 0 < n) (hz : n = 0), False',
    proof:'intros\nrw [hz] at hp\ncontradiction',
    others:['intro x\nintro pos\nintro zeroEq\nrw [zeroEq] at pos\ncontradiction'],
  },{
    unlock:'decide',title:['用余数判断整除','Test divisibility'],
    concept:['余数与整除','设 a, b ∈ ℕ 且 b > 0。a % b 表示 a 除以 b 的余数。b 整除 a 当且仅当 a % b = 0。','Remainders and divisibility','For a, b ∈ ℕ with b > 0, a % b is the remainder of a upon division by b. Thus b divides a exactly when a % b = 0.'],
    example:'若 a = bq + r 且 0 ≤ r < b，则 a % b = r。',
    task:['证明 3 不能整除 7，即 7 % 3 ≠ 0。','Prove that 3 does not divide 7, equivalently 7 % 3 ≠ 0.'],
    goal:'7 % 3 ≠ 0',proof:'decide',others:['simp'],
    takeaway:['7 = 3 × 2 + 1，所以 7 % 3 = 1 ≠ 0。decide 可以判定这个具体命题的真假。','Since 7 = 3 × 2 + 1, the remainder is 1, which is nonzero.'],
  },{
    unlock:'interval_cases',title:['平方除以 3 的余数','The remainder of a square modulo 3'],
    concept:['严格上下界','0 < j 且 j < 3 表示 j 严格介于 0 和 3 之间。两个端点都不包括。',
      'Strict bounds','The inequalities 0 < j and j < 3 exclude both endpoints.'],
    example:'Lean 把 j² 写作 j * j，把 j² 除以 3 的余数写作 (j * j) % 3。',
    task:['设 j ∈ ℕ 且 0 < j < 3。证明 j² 除以 3 的余数为 1。','Let j ∈ ℕ satisfy 0 < j < 3. Prove that j² leaves remainder 1 upon division by 3.'],
    display:'∀ j : Nat, 0 < j → j < 3 → (j * j) % 3 = 1',goal:'∀ (j : Nat) (lo : 0 < j) (hi : j < 3), (j * j) % 3 = 1',
    proof:'intros\ninterval_cases j\ndecide\ndecide',
    others:['intro t\nintro lower\nintro upper\ninterval_cases t\ndecide\ndecide'],
  },{
    unlock:'unfold',title:['偶数的定义','The definition of evenness'],
    concept:['偶数','若存在 k ∈ ℕ 使 n = k + k，则称自然数 n 为偶数。','Even numbers','A natural number n is even if n = k + k for some k ∈ ℕ.'],
    example:'Lean 中的 Even n 表示“n 是偶数”。',
    task:['证明 4 是偶数。','Prove that 4 is even.'],
    goal:'Even 4',proof:'unfold Even\nuse 2\nrfl',others:['unfold Even\nuse 2\ndecide'],
  },{
    practice:'focus',title:['simp · 等式的局部化简','simp · Simplifying part of an equality'],
    concept:['局部化简','可以只化简等式中的一个子式，保留其余部分的形式。','Local simplification','A subexpression may be simplified while leaving the rest of the equality unchanged.'],
    example:'对任意自然数 x，都有 0 + x = x。',
    task:['设 n, m ∈ ℕ。已知 0 + n = 0 + m，证明 n = 0 + m。','Let n, m ∈ ℕ. Given 0 + n = 0 + m, prove n = 0 + m.'],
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
      if(intro) return step('证明等量代换保持严格不等式。',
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
      return step('证明 b = a。','把目标的左右两边交换后，能否认出一条已有的等式？',
        'Which known equality would you get by exchanging the two sides?','symm');
    case 'have': {
      const local=find('f2=2+1') || find('f2=3');
      if(local) return step('证明 f(2) + f(2) = 6。','将条件 '+local+' 给出的 f(2) 的值代入左边，结果是多少？',
        'The equality '+local+' gives the value of both occurrences of f 2.','rw ['+local+']');
      if(!key.includes('f')) return step('核对自然数加法。','两边可以直接算出具体的值。','Compute both sides.','rfl');
      let i=1;
      while(facts.has('h'+i)) i++;
      return step('证明 f(2) + f(2) = 6。','已知 f(k) = k + 1。求 f(2) 时应取哪个 k？',
        'Which input to h gives the value of f 2?','have h'+i+' := h 2');
    }
    case 'constructor':
      if(key==='P∧Q') return step('证明 P 和 Q 同时成立。','根据合取的定义，需要分别证明哪些命题？',
        'How many proofs does “and” require?','constructor');
      if(key==='P') return step('证明 P。','哪条条件本身已经证明了 P？','Which fact already proves P?','exact hp','① 证明 P');
      if(find('Q')) return step('证明 Q。','条件中已有 Q 的证明。','One of the hypotheses now proves Q.','assumption','② 证明 Q');
      return step('证明 Q。','哪条规则的结论是 Q？','Which rule concludes Q?','apply h','② 证明 Q');
    case 'contradiction': {
      if(intro) return step('证明同一个自然数不可能既大于 0 又等于 0。','假设同一个自然数大于 0，又等于 0。它能同时满足这两个条件吗？',
        'Suppose one number is both positive and zero. Can these conditions hold together?','intros');
      const n=[...facts].find(([,type])=>type==='Nat')?.[0];
      if(find('0<0')||find(n+'<'+n)) return step('从不可能成立的不等式推出矛盾。',
        '任何数都不可能严格小于自己。','No number is strictly smaller than itself.','contradiction');
      const positive=find('0<'+n), zero=find(n+'=0');
      if(!positive||!zero) return invalid();
      return step('从现有条件推出矛盾。','把 '+n+' 的值代入表示正数的条件，得到的不等式可能成立吗？',
        'Substitute the value of '+n+' into the positivity assumption. Is that inequality possible?','rw ['+zero+'] at '+positive);
    }
    case 'decide':return step('证明 7 除以 3 的余数非零。','将 7 写成 3q + r，其中 0 ≤ r < 3。余数 r 是多少？',
      'Write 7 = 3q + r with 0 ≤ r < 3. What is r?','decide');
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
      if(key==='Even4') return step('证明 4 是偶数。','按偶数的定义，4 应满足怎样的存在命题？',
        'An even number is the sum of two equal natural numbers. Start from this definition.','unfold Even');
      if(key.startsWith('∃')) return step('求满足 4 = k + k 的自然数 k。','哪个自然数的两倍等于 4？',
        'Which natural number doubles to 4?','use');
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
