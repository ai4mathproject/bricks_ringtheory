import {withTacticBricks} from './tactics.js';
import {enableIntros} from '../../runtime/intros.js';
import {useTactic} from '../../runtime/use.js';
import {worldGraph} from './graph.js';
import {createWitnessEditor} from './witness-editor.js';
import {buildWorld} from '../world.js';
import {makeGuide} from './guide.js';

// The four coordinate-based exercises in World 1 share this builder.
// Later worlds build their own mathematical goals in problems/studio.js.
const chapter=['环与整环','Rings and integral domains','从坐标运算到分式域。','From coordinates to fractions.'];

export function lesson(id, title, english, intro, en, hint, hintEn, variables, book, goal, proof, prelude='', options={}) {
  const [world, number] = id.split('-').map(Number);
  const {definesUse=false,witnessType,...paletteOptions}=options;
  const [zhWorld,enWorld,...description] = chapter;
  const rules = book.trim().split('\n').filter(Boolean).map(line => {
    const [declaration, description] = line.trim().split(' # ');
    return {name:declaration.split(' ')[0], declaration, signature:declaration, description, descriptionLang:'zh'};
  });
  const binders = [variables, ...rules.map(r=>'('+r.declaration+')')].join(' ');
  if (proof.includes('And.intro')) {
    const signature='And.intro : P → Q → P ∧ Q';
    rules.push({name:'And.intro',signature,declaration:signature,description:'依次证明合取命题的两项。',descriptionLang:'zh'});
  }
  const steps = proof.trim().split('\n').map(s=>s.trimEnd());
  const [level] = buildWorld({
    id:'ring-'+world, title:[world+' · '+zhWorld, world+' · '+enWorld], description,
    lessons:[{number, title:[title,english], intro:[intro,en], hint:[hint,hintEn],
      takeaway:['已完成「'+title+'」。试着合上提示，复述关键推理。','Proof complete. Explain the key step without hints.'],
      binders, prelude, goal, steps, options:paletteOptions}],
  });
  enableIntros(level);
  const courseTitle = 'Ring Theory';
  for (const text of Object.values(level.courseText)) text.courseTitle = courseTitle;
  for (const block of level.blocks) {
    const op = block.code.split(' ')[0];
    if (op==='use') {
      // A witness is always entered by the player. Never seed a menu or a
      // hint from the solution. Keep the input format specific to the lesson.
      block.witnessType=witnessType;
      if(!definesUse) level.prelude = useTactic+'\n\n'+level.prelude;
      if (id==='1-1') Object.assign(block,{id:'ring-product-witness',pairInput:true});
      if (id==='1-2') Object.assign(block,{id:'ring-gaussian-coordinate',coordinate:true});
    }
    if (op==='have' && id==='1-1') block.pairInput=true;
    if (op==='intro') {
      block.args = [...new Set([...steps.filter(s=>s.startsWith('intro ')).map(s=>s.slice(6)),...block.args])];
    }
  }
  // The blank input is shown only on the matching existential goal.
  const witness=level.blocks.findIndex(b=>b.code==='use {arg}');
  if (witness>0) level.blocks.unshift(...level.blocks.splice(witness,1));
  return withTacticBricks({...level,worldGraph,gameId:'ring',gameTitle:courseTitle,courseTitle,
    priorTheorems:rules, librarySource:[prelude,...rules.map(r=>r.name+' · '+r.description)].filter(Boolean).join('\n'),
    guidedPractice:true, teachTactics:false, composable:true, createWitnessEditor,
    guide:makeGuide(id), brickBudget:25});
}

export const induction = `open Lean Lean.Parser.Tactic in
macro (priority := high) "induction " n:elimTarget " with " d:binderIdent ih:binderIdent : tactic =>
  \u0060(tactic| focus
    induction $n:elimTarget
    rotate_left
    rename_i $d:binderIdent $ih:binderIdent
    rotate_left)`;
