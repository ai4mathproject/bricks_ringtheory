import {enableApplyAt} from '../../runtime/apply-at.js';
import {enableIntros} from '../../runtime/intros.js';
import {useTactic} from '../../runtime/use.js';
import {worldGraph} from './graph.js';
import {createWitnessEditor} from './witness-editor.js';
import {buildWorld} from '../world.js';
import {makeGuide} from './guide.js';

const chapters = [
  ['ITP introduction','ITP introduction','读目标、选择定理、分类讨论与归纳。','Read goals, select rules, split cases and use induction.'],
  ['环与整环','Rings and integral domains','从坐标运算到分式域。','From coordinates to fractions.'],
  ['理想与商环','Ideals and quotients','用商环理解极大性与求值。','Maximality, evaluation and quotients.'],
  ['同态与模','Homomorphisms and modules','从核与像理解单模。','Study simple modules using kernels and images.'],
  ['多项式与有限域','Polynomials and finite fields','从根判据到有限域上的分解。','Roots, quotients and finite fields.'],
  ['域扩张与自同构','Extensions and automorphisms','使用次数、基与代入映射。','Degrees, bases and substitution.'],
];

const logic = [
  ['And.intro', 'P → Q → P ∧ Q', '合取引入，依次证明左右两项。'],
  ['Iff.intro', '(P → Q) → (Q → P) → (P ↔ Q)', '等价引入，先证明正向，再证明反向。'],
  ['Or.inl', 'P → P ∨ Q', '析取引入，选择证明左项。'],
  ['Or.inr', 'Q → P ∨ Q', '析取引入，选择证明右项。'],
  ['False.elim', 'False → P', '从矛盾推出目标。'],
  ['funext', '(∀ x, f x = g x) → f = g', '函数外延性，逐点证明函数相等。'],
  ['establish', '∀ A : Prop, A → (A → B) → B', '先证中间命题 A，再用 intro 为结果命名。'],
];

export function lesson(id, title, english, intro, en, hint, hintEn, variables, book, goal, proof, prelude='', options={}) {
  const [world, number] = id.split('-').map(Number);
  const {definesUse=false,...paletteOptions}=options;
  const [zhWorld,enWorld,...description] = chapters[world];
  const rules = book.trim().split('\n').filter(Boolean).map(line => {
    const [declaration, description] = line.trim().split(' # ');
    return {name:declaration.split(' ')[0], declaration, signature:declaration, description, descriptionLang:'zh',
      origin:({'2-3:criterion':'ring-2-2','3-1:maxTest':'ring-2-2',
        '5-3:cubic':'ring-4-3','5-3:primeExtension':'ring-5-2'})[id+':'+declaration.split(' ')[0]]};
  });
  const binders = [variables, ...rules.map(r=>'('+r.declaration+')')].join(' ');
  for (const [name,type,description] of logic) {
    if (!proof.includes(name)) continue;
    const signature = name+' : '+type;
    rules.push({name,signature,declaration:signature,description,descriptionLang:'zh'});
  }
  const steps = proof.trim().split('\n').map(s=>s.trimEnd());
  const [level] = buildWorld({
    id:'ring-'+world, title:[world+' · '+zhWorld, world+' · '+enWorld], description,
    lessons:[{number, title:[title,english], intro:[intro,en], hint:[hint,hintEn],
      takeaway:['已完成「'+title+'」。试着合上提示，复述关键推理。','Proof complete. Explain the key step without hints.'],
      binders, prelude, goal, steps, options:paletteOptions}],
  });
  if (world===1) {
    enableIntros(level);
    enableApplyAt(level);
  }
  const courseTitle = 'Ring Theory';
  for (const text of Object.values(level.courseText)) text.courseTitle = courseTitle;
  for (const block of level.blocks) {
    const op = block.code.split(' ')[0];
    if (block.code==='rw {arg}') block.selectLocation = true;
    if (op==='use') {
      // A witness is always entered by the player. Never seed a menu or a
      // hint from the solution. Keep the input format specific to the lesson.
      if(!definesUse) level.prelude = useTactic+'\n\n'+level.prelude;
      Object.assign(block,{argumentKind:'witness',args:[],label:'给出',labels:{zh:'给出',en:'Supply'}});
      if (id==='1-1') Object.assign(block,{id:'ring-product-witness',pairInput:true});
      if (id==='1-2') Object.assign(block,{id:'ring-gaussian-coordinate',coordinate:true});
    }
    if (op==='have') {
      block.argumentKind='have';
      block.pairInput=id==='1-1';
    }
    if (op==='intro') {
      block.label = '引入';
      block.labels = {zh:block.label,en:'Introduce'};
      block.argumentKind = 'name';
      block.args = [...new Set([...steps.filter(s=>s.startsWith('intro ')).map(s=>s.slice(6)),...block.args])];
    }
    block.label = ({constructor:'拆分目标',by_cases:'按排中律分类',induction:'数学归纳',cases:'拆分条件',clear:'移除已用条件'})[op] ?? block.label;
  }
  // The blank input is shown only on the matching existential goal.
  const witness=level.blocks.findIndex(b=>b.argumentKind==='witness');
  if (witness>0) level.blocks.unshift(...level.blocks.splice(witness,1));
  return {...level,worldGraph,gameId:'ring',gameTitle:courseTitle,courseTitle,
    priorTheorems:rules, librarySource:[prelude,...rules.map(r=>r.name+' · '+r.description)].filter(Boolean).join('\n'),
    guidedPractice:true, teachTactics:world===0, composable:true, createWitnessEditor,
    guide:makeGuide(id,goal), brickBudget:id==='5-4' ? 50 : 25};
}

export const induction = `open Lean Lean.Parser.Tactic in
macro (priority := high) "induction " n:elimTarget " with " d:binderIdent ih:binderIdent : tactic =>
  \u0060(tactic| focus
    induction $n:elimTarget
    rotate_left
    rename_i $d:binderIdent $ih:binderIdent
    rotate_left)`;
