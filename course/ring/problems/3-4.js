import {exercise,def,fact,move,unpack,either,testCase,splitOptions} from './studio.js';

const prelude=`variable {M N : Type} [Zero M] [Zero N]
local instance : OfNat (M → N) 0 := ⟨fun _ => 0⟩
instance : Membership M (M → Prop) := ⟨fun S x => S x⟩
def ker (f : M → N) (x : M) := f x = 0
def image (f : M → N) (y : N) := ∃ z, f z = y
theorem memImage (f : M → N) (y : N) : y ∈ image f ↔ ∃ z, f z = y := Iff.rfl
theorem zeroByValues {f : M → N} (h : ∀ x, f x = 0) : f = 0 := funext h`;
const book=[
  fact('kernelSub','SubmoduleM (ker f)','核是子模','The kernel is a submodule','模同态的核对加法、取负和数乘封闭，且含零元。','The kernel contains zero and is closed under the module operations.',['f 是从 M 到 N 的模同态','f is a module map from M to N'],['ker f 是 M 的子模','ker f is a submodule of M']),
  fact('rangeSub','SubmoduleN (image f)','像是子模','The image is a submodule','像含 f(0) = 0。两个像的差是原像之差的像，像的数乘也是原像数乘的像，所以它对减法与数乘封闭。','The image contains f(0) = 0. Both differences and scalar multiples of outputs are outputs again.',['f 是从 M 到 N 的模同态','f is a module map from M to N'],['im f 是 N 的子模','im f is a submodule of N']),
  fact('simpleM','∀ {U : M → Prop}, SubmoduleM U → (∀ x, x ∈ U → x = 0) ∨ (∀ x, x ∈ U)',
    '定义域的单性','Simplicity of M','M 的每个子模都是零子模或 M 本身。','Every submodule of M is zero or all of M.',['M 是单模，U 是 M 的子模','M is simple and U is a submodule of M'],'U = {0} ∨ U = M'),
  fact('simpleN','∀ {V : N → Prop}, SubmoduleN V → (∀ y, y ∈ V → y = 0) ∨ (∀ y, y ∈ V)',
    '陪域的单性','Simplicity of N','N 的每个子模都是零子模或 N 本身。','Every submodule of N is zero or all of N.',['N 是单模，V 是 N 的子模','N is simple and V is a submodule of N'],'V = {0} ∨ V = N'),
  fact('inject','(∀ x, x ∈ ker f → x = 0) → ∀ x y, f x = f y → x = y',
    '零核推出单射','Trivial kernel implies injectivity','若 f(x) = f(y)，则 x − y 在核中。核为零时 x = y。','Equal images put x − y in the kernel.','ker f = {0}',['f 为单射','f is injective']),
  fact('bijective','(∀ x y, f x = f y → x = y) → (∀ y, y ∈ image f) → IsIso f',
    '双射模同态是同构','A bijective module map is an isomorphism','分别证明单射与满射。逆映射由双射性确定并保持模运算。','The inverse of a bijective module map preserves the module operations.',
    ['f 为单射且满射','f injective and surjective'],'IsIso f'),
  fact('zeroByValues','∀ {g : M → N}, (∀ x, g x = 0) → g = 0',
    '零映射的逐点判据','Pointwise test for a zero map','两个函数相等只需它们在每个输入上的值相等。','Function extensionality reduces equality to pointwise equality.','∀ x, g(x) = 0','g = 0',{proved:true}),
  fact('memImage','∀ (g : M → N) (y : N), y ∈ image g ↔ ∃ z, g z = y',
    '像的定义','Image membership','要说明 y 在像中，需要给出它的一个原像。','A preimage witnesses membership in the image.','y ∈ N','y ∈ im g ↔ ∃ x, g(x) = y',{proved:true}),
];
const proof=[
  'by_cases h : f = 0','left','assumption','right','apply bijective','apply inject',
  'have hk := simpleM kernelSub','rcases hk with hKer0 | hKerM','assumption',
  'exfalso','apply h','apply zeroByValues','exact hKerM',
  'have hi := simpleN rangeSub','rcases hi with hIm0 | hImN','exfalso','apply h','apply zeroByValues',
  'intros','apply hIm0','rw [memImage]','use x','rfl','assumption',
].join('\n');
const read=s=>{
  const {key:k,find,has,like,fresh}=s;
  const nz=find('¬f=0') || find('f≠0');
  const whole=like(/^∀[^,]+,[^→]*∈kerf$/u);
  const empty=like(/^∀[^,]+,.*∈imagef→.*=0$/u);
  const full=like(/^∀[^,]+,[^→]*∈imagef$/u);
  const trivial=like(/^∀[^,]+,.*∈kerf→.*=0$/u);
  const split=like(/∨/u);
  const part=whole?'核为全模':empty?'像为零模':'零映射';
  if(k==='f=0∨IsIsof'){
    if(has('f=0'))return move('零映射','证明 f 为零映射或同构。','已知的等式是析取的哪一项？','Which disjunct is given?','left');
    if(nz)return move('非零映射','在 f ≠ 0 时证明析取。','左侧已被排除，需要证明右侧。','The left alternative is excluded.','right');
    return move('Schur 引理','证明 f 为零映射或同构。','先对 f 是否为零映射分类。非零时再研究核与像。','Consider the zero and nonzero cases of f.','by_cases h : f = 0');
  }
  if(k==='IsIsof')return move('非零同态','证明 f 为模同构。','对模同态，双射性足以推出同构。双射包含哪两个要求？','Which two properties make a function bijective?','apply bijective');
  if(k.includes('fx=fy'))return move('① 单射','证明 f 为单射。','若两个元素的像相等，它们的差属于哪个子模？','Where does the difference of two elements with equal images lie?','apply inject');
  if(k.includes('kerf')||k.startsWith('∀')&&k.includes('imagef')){
    const kernel=k.includes('kerf');
    if(split)return move(kernel?'① 核的分类':'② 像的分类',kernel?'证明核只含零元。':'证明像等于整个陪域。',
      '单性给出两个可能的子模。现在要分别判断两个分支。','Simplicity gives two alternatives to examine.','rcases '+split+' with '+(kernel?'hKer0 | hKerM':'hIm0 | hImN'));
    if(kernel && trivial || !kernel && full) return move(kernel?'① 零核':'② 满射','核对当前子模的性质。','这个分支恰好给出了要证明的条件。','This branch already states the required property.','assumption');
    if(whole || empty) return move(part,whole?'在核等于 M 的条件下证明零核。':'在像为零的条件下证明满射。',
      '这个分支会推出 f = 0，与非零假设冲突。先把当前目标转为矛盾。','This case forces the zero map, contrary to the nonzero hypothesis.','exfalso');
    const sub=find(kernel?'SubmoduleM(kerf)':'SubmoduleN(imagef)');
    if(sub)return move(kernel?'① 核的单性分类':'② 像的单性分类',kernel?'证明核只含零元。':'证明像等于 N。','已知它是子模，将对应的单性条件用于这个子模。','Apply the simplicity criterion to the submodule.',(kernel?'apply simpleM at ':'apply simpleN at ')+sub);
    return kernel?move('① 零核','证明核只含零元。','核是 M 的子模。把定义域的单性用于核。','The kernel is a submodule of M. Invoke simplicity of M.','have '+fresh('hk')+' := simpleM kernelSub'):
      move('② 满射','证明每个 y ∈ N 都在像中。','像是 N 的子模。把陪域的单性用于像。','The image is a submodule of N. Invoke simplicity of N.','have '+fresh('hi')+' := simpleN rangeSub');
  }
  if(k==='False')return move(part,'推出矛盾。','已知 f ≠ 0，只需推出 f = 0。','Contradict the nonzero hypothesis by proving f = 0.','apply '+nz);
  if(k==='f=0')return has(k)?move('零映射','证明 f 为零映射。','当前的分类条件就是所需等式。','This case supplies the equality.','assumption'):
    move(part,'证明 f 为零映射。','证明两个映射相等可以逐个比较函数值。','Prove that every value of f is zero.','apply zeroByValues');
  if(k.startsWith('∀')&&k.endsWith('=0'))return whole?
    move('核为全模','证明每个 x ∈ M 都满足 f(x) = 0。','在核的定义中，x ∈ ker f 就是 f(x) = 0。当前条件说明每个 x 都在核中。','By definition, every element of the kernel maps to zero.','exact '+whole):
    move('像为零模','证明任意 x 的像为零。','先任取一个 x，再证明它的像满足零子模的条件。','Fix x and consider its image.','intros');
  if(k.startsWith('∃'))return move('像的见证','给出 f(x) 的一个原像。','哪个已知元素在 f 下的像正是 f(x)？','Which input maps to this very value?','use');
  if(k.includes('∈imagef'))return move('像的归属','证明 f(x) 属于像。','把归属关系写成存在原像的命题。','Express membership by the existence of a preimage.','rw [memImage]');
  if(k.startsWith('f')&&k.endsWith('=0'))return move('像为零模','证明 f(x) = 0。','像中的每个元素都等于零。把这个性质用于 f(x)。','Every element of the image is zero. Specialize to f(x).','apply '+empty);
  if(k.includes('='))return move('核对原像','核对代入后两边的像。','比较等号两侧的函数值。','Compare the two values.','rfl');
};
export const schur=exercise({
  id:'3-4',title:['Schur 引理','Schur’s lemma'],
  task:['设 R 是含幺环，M、N 是单 R-模。若 f : M → N 是模同态，证明 f 是零映射或模同构。',
    'Let M and N be simple modules over a unital ring R. Prove every module homomorphism f : M → N is either zero or an isomorphism.'],
  defs:[
    def('模同态','Module homomorphism','映射 f 保持加法与数乘，即 f(x + y) = f(x) + f(y)，f(rx) = rf(x)。','A module homomorphism preserves addition and scalar multiplication.'),
    def('单模','Simple module','单模非零，且子模只有零子模和全模。','A simple module is nonzero and has no nonzero proper submodule.'),
    def('核与像','Kernel and image','ker f = {x ∈ M | f(x) = 0}，im f = {y ∈ N | ∃ x ∈ M, f(x) = y}。','The kernel consists of inputs mapped to zero. The image consists of values with a preimage.'),
  ],
  note:'f = 0 表示 f 为零映射，image f 表示像，IsIso f 表示 f 是模同构。单射与满射分别用逐元素命题表示。',
  setup:'(M N : Type) [Zero M] [Zero N] (SubmoduleM : (M → Prop) → Prop) (SubmoduleN : (N → Prop) → Prop) (IsIso : (M → N) → Prop)',
  vars:'(f : M → N)',goals:[['schur','Schur 引理','f = 0 ∨ IsIso f']],statement:'f = 0 ∨ IsIso f',
  alternatives:[proof.replace('have hk := simpleM kernelSub','have hk := kernelSub\napply simpleM at hk').replace('by_cases h : f = 0','by_cases zero : f = 0').replaceAll('apply h\n','apply zero\n')],
  prelude,book,proof,names:['h','x','hk','hi'],use:'ModuleElement',tools:['left','right','exfalso','contradiction'],
  rw:['memImage'],apply:['bijective','inject','simpleM','simpleN','zeroByValues'],exact:['kernelSub','rangeSub'],have:['simpleM','simpleN','kernelSub','rangeSub'],
  heads:['SubmoduleM','SubmoduleN','IsIso'],
  by_cases:()=>[testCase('f = 0'),testCase('IsIso f')],
  rcases:f=>splitOptions(f,(src,t)=>t.includes('∨')&&either(src,t.includes('kerf')?'hKer0 hKerM':'hIm0 hImN')),
  explain:(n,t)=>t==='M→N'?'给定的模同态':t==='M'?'定义域中的元素':t==='N'?'陪域中的元素':t==='f=0'?'f 为零映射':
    t==='¬f=0'?'f 非零':t.includes('kerf')?t.includes('∨')?'核为零或全模':t.includes('→')?'核只含零元':'核等于 M':
    t.includes('imagef')?t.includes('∨')?'像为零或全模':t.includes('→')?'像只含零元':'像等于 N':null,
  conclusion:['若 f 非零，则核不可能等于 M，像不可能为零。由单性得到零核和满射，故 f 是同构。',
    'If f is nonzero, its kernel cannot be all of M and its image cannot be zero. Simplicity forces injectivity and surjectivity.'],read,
});
