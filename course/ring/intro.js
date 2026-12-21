import {lesson, induction} from './lesson.js';

export const intro = [
lesson('0-1','看懂目标','Reading goals',
'完成三次小检查。先确认 (0,2) 的第一坐标是 0，再用已知条件 h 证明 P，最后检查 3×2 除以 6 的余数是 0。用 apply And.intro 分开任务，再分别试试 rfl、exact 和 decide。',
'Check that (0,2) starts with 0, use the given proof h of P, and verify that 3×2 is divisible by 6. Split each pair with apply And.intro, then try rfl, exact and decide.',
'先用 apply And.intro 把并列任务拆开。每做完左边就会进入右边。','Use apply And.intro to split each pair of goals.',
'(P : Prop) (h : P)', '',
'((0,2) : Nat × Nat).1 = 0 ∧ P ∧ (3 * 2) % 6 = 0',
`apply And.intro
rfl
apply And.intro
exact h
decide`),
lesson('0-2','等式改写','Rewriting',
'已知 a+b=1。证明 x=x·(a+b) 和 x·1=x·(a+b)。试着一次把 a+b 换成 1，另一次用 ← 把 1 换回 a+b。',
'Given a+b=1, prove x=x·(a+b) and x·1=x·(a+b). Rewrite in opposite directions.',
'用 apply And.intro 分开两个目标。rw [← h] 将 1 换回 a + b。','Split the goals. Use rw [← h] to replace one by the sum.',
'(R : Type) [Add R] [Mul R] [OfNat R 1] (x a b : R) (h : a + b = 1)',
'mulOne : ∀ y : R, y * 1 = y # 乘法右单位律',
'x = x * (a + b) ∧ x * 1 = x * (a + b)',
`apply And.intro
rw [h]
rw [mulOne]
rw [← h]`, '', {rfl:[''],apply:['Eq.symm'],exact:['mulOne x','h']}),
lesson('0-3','用 intro 引入变量和假设','Introducing variables and hypotheses',
'设 I 是环 R 的理想。证明对任意 s、t，若 s∈I 且 t∈I，则 s+t∈I。先用同一块 intro 引入两个变量和两条假设，再用 apply 应用加法封闭性，最后用 exact 引用假设。',
'For any s and t in a ring R, show that if both belong to an ideal I, then so does s+t. Use intro twice for variables and twice for hypotheses. Then use apply and exact.',
'先读 ∀ s t，依次用 intro s、intro t。再读两个箭头的前提，依次用 intro hs、intro ht。','Use intro s and intro t for the variables, then intro hs and intro ht for the hypotheses.',
'(R : Type) [Add R] (I : R → Prop)',
'addMem : ∀ {a b : R}, I a → I b → I (a + b) # 理想对加法封闭',
'∀ s t : R, I s → I t → I (s + t)',
`intro s
intro t
intro hs
intro ht
apply addMem
exact hs
exact ht`),
lesson('0-4','逻辑连接词与排中律','Connectives and excluded middle',
'证明“Q 成立，且 P 和 ¬P 中至少一个成立”等价于“Q 成立”。用 Iff.intro 分开两个方向。需要分类时用 by_cases，选择证明哪一边时用 Or.inl 或 Or.inr。',
'Prove that Q ∧ (P ∨ ¬P) is equivalent to Q. Use Iff.intro for both directions, by_cases to split on P, and Or.inl or Or.inr to choose a side.',
'正向只需从合取取出第一项。反向引入 h，再按 P 分情况。','Project the first component, then split on P in the reverse direction.',
'(P Q : Prop)', '',
'(Q ∧ (P ∨ ¬ P)) ↔ Q',
`apply Iff.intro
intro pair
exact pair.1
intro h
apply And.intro
exact h
by_cases hp : P
apply Or.inl
exact hp
apply Or.inr
exact hp`),
lesson('0-5','有限和归纳','Induction on partial sums',
'数列 t 的每一项都在理想 I 中。证明对任意自然数 n，前 n 项的和 S(n) 也在 I 中。用 induction 把任务分成空和与再加一项两步。',
'Every term of t belongs to an ideal I. Use induction to prove that the sum S(n) of the first n terms belongs to I for every natural number n.',
'零支改写 S 0。后继支改写 S (k+1)，再用加法封闭。','Rewrite each defining equation and use closure in the successor case.',
'(R : Type) [Add R] [OfNat R 0] (I : R → Prop) (S t : Nat → R) (n : Nat) (terms : ∀ k, I (t k))',
`emptySum : S 0 = 0 # 空和为零
nextSum : ∀ k, S (k+1) = S k + t k # 前缀和递推
zeroMem : I 0 # 理想含零
addMem : ∀ {a b : R}, I a → I b → I (a+b) # 理想对加法封闭`,
'I (S n)',
`induction n with k ih
rw [emptySum]
exact zeroMem
rw [nextSum]
apply addMem
exact ih
exact terms k`,induction),
];

// The original 0-3 header bound s and t for the player. Restore each known
// nonempty prefix with those two introductions in the proof instead.
const closure = intro.find(level=>level.id==='ring-0-3');
const closureSteps = closure.fixtures.valid[0].split('\n');
closure.draftUpdates = Object.fromEntries(closureSteps.slice(2).map((_,i)=>[
  closureSteps.slice(2,i+3).join('\n'), closureSteps.slice(0,i+3).join('\n'),
]));

const rewriting=intro.find(l=>l.id==='ring-0-2');
rewriting.priorTheorems.push({name:'Eq.symm',signature:'Eq.symm : a = b → b = a',
  declaration:'Eq.symm : a = b → b = a',description:'交换等式的左右两边。'});
rewriting.fixtures.valid.push('apply And.intro\nrw [h]\napply Eq.symm\nexact mulOne x\nrw [h]');
