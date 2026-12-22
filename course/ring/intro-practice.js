// Short natural-number exercises for the rest of the World 1 toolbox.
// Append these after the original sequence so saved level numbers stay valid.
export const practice=[
  {
    unlock:'exact',title:['指定一条已知条件','Cite a fact'],
    concept:['条件的名字','h1 : n = 2 表示有一条叫 h1 的已知等式。','Named facts','h1 : n = 2 names a proof of this equality.'],
    example:'例如已知 hx : x = 1，目标也是 x = 1，就可以直接引用 hx。',
    task:['已知 n = 2 且 n 大于 0。请自己选出能直接证明 n = 2 的条件。','Given n = 2 and 0 < n, choose the fact that proves n = 2 directly.'],
    vars:'(n : Nat) (h1 : n = 2) (h2 : 0 < n)',goal:'n = 2',proof:'exact h1',others:['rw [h1]'],
  },{
    unlock:'assumption',title:['让 Lean 找到匹配的条件','Match a hypothesis'],
    concept:['匹配假设','目标已经在已知条件中时，可以让 Lean 自动找到它。','Matching','Lean can find a local hypothesis that already proves the goal.'],
    example:'上一关由你选出条件。这次先自己找一遍，再让 Lean 匹配，看看结果是否一样。',
    task:['已知 n 大于 0 且小于 5。证明 n < 5。','Given that n lies strictly between 0 and 5, prove n < 5.'],
    vars:'(n : Nat) (h1 : 0 < n) (h2 : n < 5)',goal:'n < 5',proof:'assumption',others:['exact h2'],
  },{
    unlock:'symm',title:['交换等号两边','Swap the sides'],
    concept:['等式的对称性','如果 a = b，那么 b = a。','Symmetry','If a = b, then b = a.'],
    example:'把 2 + 1 = 3 反过来写成 3 = 2 + 1，两句话表达同一件事。',
    task:['已知 a = b。试着先交换目标的左右两边，再引用已知条件。','Given a = b, prove b = a by first swapping the sides of the goal.'],
    vars:'(a b : Nat) (h : a = b)',goal:'b = a',proof:'symm\nexact h',others:['symm\nassumption','rw [h]'],
  },{
    unlock:'intros',title:['一次引入变量和条件','Introduce everything at once'],
    concept:['连续引入','∀ a b 表示任取两个数。后面箭头左边的等式是可以假设的条件。','Introducing in bulk','Introduce the two arbitrary numbers and then assume the premise.'],
    example:'上一关已经给出了两个数和一条等式。这一关它们都写在目标里，需要先引入。',
    task:['证明对任意自然数 a、b，如果 a = b，那么 b = a。','Prove for all natural numbers a and b that a = b implies b = a.'],
    display:'∀ a b : Nat, a = b → b = a',goal:'∀ (a b : Nat) (h : a = b), b = a',proof:'intros\nsymm\nassumption',
    others:['intro m\nintro n\nintro h1\nsymm\nexact h1'],
  },{
    unlock:'have',title:['给中间结论取名','Name an intermediate result'],
    concept:['代入','f k 是把 k 输入函数 f 得到的数。h 对任意 k 成立，所以可以选一个具体的数代入。','Specialization','A statement about every input can be used at a particular input.'],
    example:'例如，代入 5 就得到 f 5 = 5 + 1。给这条等式取个名字，之后就可以用它改写。',
    task:['已知每个自然数 k 都满足 f k = k + 1。先得到关于 f 2 的等式，再证明 f 2 + f 2 = 6。','Given f k = k + 1 for every natural number k, derive an equality for f 2 and prove f 2 + f 2 = 6.'],
    vars:'(f : Nat → Nat) (h : ∀ k, f k = k + 1)',goal:'f 2 + f 2 = 6',
    proof:'have h1 := h 2\nrw [h1]',others:['have twice := h 2\nrw [twice]','rw [h]'],
  },{
    unlock:'constructor',title:['分别证明两件事','Prove both parts'],
    concept:['并且','P ∧ Q 表示 P 和 Q 都成立。','Conjunction','P ∧ Q requires proofs of both P and Q.'],
    example:'要证明“两个数分别是 2 和 3”，可以先核对第一个数，再核对第二个数。',
    task:['已知 m = 2 和 n = 3，把这两条等式合在一起，证明 m = 2 ∧ n = 3。','Combine the two given equalities into m = 2 ∧ n = 3.'],
    vars:'(m n : Nat) (h1 : m = 2) (h2 : n = 3)',goal:'m = 2 ∧ n = 3',
    proof:'constructor\nexact h1\nassumption',others:['constructor\nassumption\nexact h2'],
  },{
    unlock:'contradiction',title:['从矛盾结束证明','Close a contradiction'],
    concept:['矛盾','False 表示不可能成立的命题。要证明这些条件不能同时成立，可以从中找出矛盾。','Contradiction','False represents an impossibility. Find a conflict in the assumptions.'],
    example:'一个数不可能严格小于它自己。例如，3 < 3 不成立。',
    task:['证明没有一个自然数既大于 0 又等于 0。先让两条条件中的数写成同一个值。','Show that a natural number cannot be both positive and equal to zero.'],
    display:'∀ n : Nat, 0 < n → n = 0 → False',goal:'∀ (n : Nat) (hp : 0 < n) (hz : n = 0), False',
    proof:'intros\nrw [hz] at hp\ncontradiction',
    others:['intro x\nintro pos\nintro zeroEq\nrw [zeroEq] at pos\ncontradiction'],
  },{
    unlock:'decide',title:['核对具体的不等式','Check a concrete inequality'],
    concept:['计算判定','当数字都已确定时，可以直接算出一个等式或不等式是真是假。','Decidable propositions','A concrete comparison can be settled by computation.'],
    example:'例如，比较 1 + 2 和 4 时，先求和，再判断大小。',
    task:['先在心里算一算，再让 Lean 核对 2 + 1 < 5。','Evaluate the sum, then ask Lean to check 2 + 1 < 5.'],
    goal:'2 + 1 < 5',proof:'decide',
  },{
    unlock:'interval_cases',title:['列出区间内的自然数','List the possible numbers'],
    concept:['严格上下界','0 < j 且 j < 3，表示 j 在 0 和 3 之间，两个端点都不包括。','Strict bounds','The two endpoints in 0 < j and j < 3 are excluded.'],
    example:'例如，严格介于 4 和 7 之间的自然数只有 5 和 6。要证明它们都满足条件，就要逐个检查。',
    task:['对任意满足 0 < j < 3 的自然数 j，证明 j + 1 ≤ 3。','Prove j + 1 ≤ 3 for every natural number j strictly between 0 and 3.'],
    display:'∀ j : Nat, 0 < j → j < 3 → j + 1 ≤ 3',goal:'∀ (j : Nat) (lo : 0 < j) (hi : j < 3), j + 1 ≤ 3',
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
    case 'exact':
      return step('证明 n = 2。','比较两条已知条件。哪一条和要证明的等式完全一样？',
        'Which of the two facts states exactly the desired equality?','exact h1');
    case 'assumption':
      return step('证明 n 小于 5。','结论已经在条件里。看看哪一个不等式与目标完全相同。',
        'The conclusion is already one of the inequalities in the context.','assumption');
    case 'intros':
    case 'symm':
      if(intro) return step('任取两个自然数，证明相等关系可以反过来。',
        '先把任意给定的两个数和它们相等的条件放在一起考虑。','Start with two arbitrary numbers and the premise that they are equal.','intros');
      if(find(key)) return step('目标的方向已和条件一致。','现在可以直接引用已知的等式。',
        'The given equality has exactly this orientation.',topic==='symm'?'exact '+find(key):'assumption');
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
      if(key.includes('∧')) return step('证明两个等式同时成立。','∧ 两边的等式都要成立。先分别看它们各自的依据。',
        'Both equalities must hold. Which fact proves each one?','constructor');
      return key.startsWith('m=')?
        step('先证明 m = 2。','找一条关于 m 的已知等式。','Look for an equality about m.','exact h1','① m 的值'):
        step('再证明 n = 3。','第二个等式也已经在条件里。','The second equality is also given.','assumption','② n 的值');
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
    case 'decide':return step('判断左边的和是否小于 5。','先算出 2 加 1，再和 5 比较。',
      'Add two and one before comparing the result with five.','decide');
    case 'interval_cases': {
      if(intro) return step('任取一个满足上下界的自然数，再证明不等式。','上下界都很重要。特别注意两个端点都不能取。',
        'Use both strict bounds. Neither endpoint is allowed.','intros');
      const variable=key.split('+')[0];
      if(/^\d+$/u.test(variable)) return step('检查 '+variable+' 加 1 是否不超过 3。','这个分支中的数已经确定，直接比较大小。',
        'The numbers in this case are concrete. Compare the two sides.','decide','取值 '+variable);
      return step('证明 '+variable+' + 1 ≤ 3。','哪些自然数严格介于 0 和 3 之间？每一种可能都要核对。',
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
