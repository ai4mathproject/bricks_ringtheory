import assert from 'node:assert/strict';
import test from 'node:test';
import {allRingLevels} from '../course/ring/index.js';
import {recoverSimpSteps} from '../course/ring/tactics.js';
import {tacticLabel,tacticNames} from '../ui/tactic-labels.js';
import {restoreDraft,blocksFromSource,serializeSteps} from '../ui/model.js';
import {simpSpans,parseFocusedSimp} from '../ui/focused-simp.js';

test('Ring Theory gives each tactic one bilingual name and one editor across its 46 lessons',()=>{
  const expected={simp:'化简',use:'给出',rfl:'自反',decide:'核对计算',exact:'恰好是',unfold:'展开定义'};
  const seen=new Map();
  for (const level of allRingLevels) for(const b of level.blocks) {
    const op=b.code.split(' ')[0];
    assert.equal(b.labels,tacticNames[op]);
    assert.equal(b.label,tacticLabel(op));
    for(const lang of ['zh','en']) assert.equal(b.labels[lang],tacticLabel(op,lang));
    if(seen.has(op)) assert.deepEqual(b.labels,seen.get(op));
    seen.set(op,b.labels);
    if(op==='simp') assert.equal(b.argumentKind,'location');
    if(op==='rw') assert.equal(b.selectLocation,true);
    if(op==='apply') assert.equal(b.applyAt,true);
    if(op==='exact') assert.equal(b.liveFacts,true);
    if(op==='have') assert.equal(b.argumentKind,'have');
    if(op==='intro') assert.equal(b.argumentKind,'name');
    if(op==='use') assert.equal(b.argumentKind,'witness');
  }
  for(const [op,caption] of Object.entries(expected)) assert.equal(seen.get(op).zh,caption);
});

test('all lessons that teach simp round-trip a goal, a student-named hypothesis and a chosen expression',()=>{
  const lessons=allRingLevels.filter(l=>l.blocks.some(b=>b.code.startsWith('simp')));
  assert.deepEqual(lessons.filter(l=>!l.examPractice).map(l=>l.id),[...Array.from({length:22},(_,i)=>'ring-0-'+(i+5)),'ring-1-1','ring-1-2','ring-1-3']);
  for(const l of lessons) {
    const b=l.blocks.find(b=>b.argumentKind==='location');
    assert.equal(l.tacticSamples.simp,['ring-0-5','ring-0-7'].includes(l.id)?'simp':'simp at h');
    assert.match(l.tacticNotes.simp[0],/作用于.*目标.*假设/);
    const basic=blocksFromSource('simp\nsimp at 结果',l.blocks);
    assert.ok(basic.every(s=>s.id===b.id));
    if(!b.simpExpressions) continue;
    const expression=b.simpExpressions[0];
    const [choice]=simpSpans(b,expression,'结果');
    assert.equal(parseFocusedSimp(b,choice.command).location,'结果');
    const source=['simp','simp at 结果',choice.command].join('\n');
    const steps=blocksFromSource(source,l.blocks);
    assert.ok(steps.every(step=>step.kind==='brick' && step.id===b.id));
    assert.equal(serializeSteps(steps),source);
    assert.equal(parseFocusedSimp(b,'conv at h in (other) => simp'),null);
  }
});

test('old 1-2 free-code saves regain the simp picker without touching other steps or the proof text',()=>{
  const id='ring-1-2';
  const source='intros\nhave h1 := coordSub a b c d\nsimp at h1';
  const old={source,steps:[{kind:'code',text:source}],passed:false};
  const saved={drafts:{[id]:old,'ring-1-1':old},current:id};
  const upgraded=recoverSimpSteps(saved,allRingLevels);
  assert.equal(upgraded.drafts['ring-1-1'],old);
  assert.equal(old.steps[0].kind,'code');
  const draft=restoreDraft(upgraded.drafts[id],allRingLevels.find(l=>l.id===id));
  assert.equal(draft.source,source);
  assert.ok(draft.steps.every(step=>step.kind==='brick'));
  assert.equal(draft.steps.at(-1).argument,'h1');
  assert.equal(recoverSimpSteps(upgraded,allRingLevels),upgraded);
  const comment='-- preserve this\n'+source;
  const noted={drafts:{[id]:{source:comment,steps:[{kind:'code',text:comment}]}}};
  assert.equal(recoverSimpSteps(noted,allRingLevels),noted);
});

test('lessons with use describe types independently of the exercise',async()=>{
  const {witnessField}=await import('../ui/witness-types.js');
  const cases=[
    ['1-1','∃ k : Nat, 0 < k','自然数 k'],
    ['1-1','∃ x y : R, x ≠ y','数对 x'],
    ['1-1','∃ y, x ≠ y','数对 y'],
    ['1-2','1 ∈ ℤ[ⅈ]','两个整数'],
    ['1-2','∃ r s, 0 = r + s ⅈ','两个整数'],
    ['1-2','∃ s, 1 = 1 + s ⅈ','整数 s'],
    ['1-4','∃ m k, 1 = D m k','整数 m'],
    ['1-4','∃ n, D a k - D b l = D m n','自然数 n'],
    ['1-4','∃ n l, D n l ≠ 0 ∧ Z a / Z b = D m k / D n l','整数 n'],
    ['4-2','∃ i j k : E, 1*i=1','域元素 i'],
    ['4-3','∃ a b c, cl f = cl (C a+C b*X+C c*(X*X))','有理数 a'],
    ['5-1','∃ q, f=m*q','多项式 q'],
    ['5-4','∃ a b, (a = 1 ∨ a = -1) ∧ σ = S a b','两个整数'],
    ['5-4','∃ b, (a = 1 ∨ a = -1) ∧ σ = S a b','整数 b'],
  ];
  for(const [id,target,caption] of cases) {
    const block=allRingLevels.find(l=>l.id==='ring-'+id).blocks.find(b=>b.code==='use {arg}');
    assert.equal(block.label,'给出');
    assert.equal(witnessField(target,block).caption,caption);
  }
});

test('a computed number must be entered as a number, while witnesses in other types stay editable',async()=>{
  const {witnessStep,witnessKind}=await import('../course/ring/witness-editor.js');
  const block=id=>allRingLevels.find(l=>l.id==='ring-'+id).blocks.find(b=>b.code==='use {arg}');
  const size=block('4-2');
  const kind=witnessKind('∃ n, size = n',size);
  assert.equal(witnessStep(size,kind,'size'),null);
  assert.equal(witnessStep(size,kind,'02').text,'use 2');
  const inverse=witnessKind('∃ j, u * j = 1',size);
  assert.equal(witnessStep(size,inverse,'u+1').text,'use (u+1)');
  const coefficient=block('4-3');
  assert.equal(witnessKind('∃ a b c, z = π f',coefficient),'term');
});

test('successive integer parameters accept a joint or separate entry without suggesting coefficients',async()=>{
  const {witnessStep,witnessKind}=await import('../course/ring/witness-editor.js');
  const block=allRingLevels.find(l=>l.id==='ring-5-4').blocks.find(b=>b.argumentKind==='witness');
  const kind=witnessKind('∃ c d, S a b ∘ S c d = id ∧ S c d ∘ S a b = id',block);
  assert.equal(kind,'integers');
  assert.equal(witnessStep(block,kind,'a，−ab').text,'use a, (-(a*b))');
  assert.equal(witnessStep(block,kind,'a*c,a*d+b').text,'use (a*c), (a*d+b)');
  assert.equal(witnessStep(block,kind,'a').text,'use a');
  for(const inp of ['',',','a,','a,b,c','_,b','?,d'])assert.equal(witnessStep(block,kind,inp),null);
});
