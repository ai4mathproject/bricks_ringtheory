import assert from 'node:assert/strict';
import test from 'node:test';
import {levels,visibleURL} from '../course/levels.js';
import {allRingLevels} from '../course/ring/index.js';
import {graphFor} from '../course/ring/graph.js';
import {appliesCourseHint,localizeLevel} from '../i18n/courses/index.js';
import {levelReference} from '../ui/reference/index.js';
import {restoreDraft,builtInStep,blocksFromSource} from '../ui/model.js';
import {createSimpLocation} from '../ui/simp-location.js';
import {studyHints} from '../ui/study-hints.js';
import {buildCatalog} from '../ui/catalog.js';
import {courseMapData} from '../ui/world-map.js';
import {makeProofChecker} from '../proof.js';

const ring = levels.filter(level=>level.gameId==='ring');
test('Ring Theory has 26 interactive tutorials followed by 20 exam challenges',()=>{
  const map = courseMapData({catalog:buildCatalog(levels),levels,drafts:new Map(),
    lastVisits:new Map(),index:levels.indexOf(ring[0])});
  assert.equal(map.title,'Ring Theory');
  assert.equal(levels.length,46);
  assert.equal(allRingLevels.length,46);
  assert.equal(levels[0].id,'ring-0-1');
  assert.equal(levels[26].id,'ring-1-1');
  assert.deepEqual([...buildCatalog(levels).keys()],['ring']);
  assert.deepEqual(map.worlds.map(w=>w.entries.length),[26,4,4,4,4,4]);
  assert.equal(map.total,46);
  assert.deepEqual(map.graph.nodes['ring-0'],[240,0]);
  assert.deepEqual(map.graph.edges[0],['ring-0','ring-1']);
  assert.doesNotMatch(JSON.stringify(graphFor(false)),/ring-0/);
  assert.equal(Object.keys(graphFor(true).nodes).length,6);
  const old=new URL(visibleURL('https://example.test/game/?level=ring-0-4&lang=zh&map=1&world=ring-0&ref=tactics:intro'));
  assert.equal(old.searchParams.get('level'),'ring-0-4');
  assert.equal(old.searchParams.get('world'),'ring-0');
  assert.equal(old.searchParams.get('ref'),'tactics:intro');
  assert.equal(old.searchParams.get('map'),'1');
  assert.deepEqual(map.worlds.map(w=>w.id),Object.keys(map.graph.nodes));
  assert.equal(new Set(ring.map(l=>l.title)).size,46);
  for(const level of ring){
    assert.ok(!level.original && !level.originalUrl);
    assert.doesNotMatch(JSON.stringify([level.courseText,level.guide,level.priorTheorems]),
      /原题|题源|LaTeX|HW\d|期末|试卷|作业|\\item|\\begin|exam paper/i);
  }

});

test('the local rules, hints and step palettes agree with both lesson languages',()=>{
  for (const level of ring) {
    assert.doesNotMatch(level.prelude,/\b(?:sorry|admit|axiom)\b/);
    const cards = levelReference(level,levels,undefined,'zh',{structure:{}}).theorems;
    if(!level.id.startsWith('ring-0-')) assert.ok(cards.length>0);
    for(const card of cards) {
      assert.ok(card.description && card.signature && card.name);
      if(card.origin) assert.ok(ring.findIndex(l=>l.id===card.origin)>=0);
    }
    const solution = level.fixtures.valid[0].split('\n');
    for(const lang of ['zh','en']) {
      const local=localizeLevel(level,null,lang);
      assert.ok(local.intro && local.title);
      let prefix='';
      for(const step of solution) {
        const hints=local.hints.filter(h=>h.kind==='example' && appliesCourseHint(h,prefix));
        const privateInput=level.blocks.some(b=>b.argumentKind==='witness') && step.startsWith('use ');
        assert.deepEqual(hints.map(h=>h.text),level.stepHelp||privateInput?[]:[step],level.id);
        prefix=[prefix,step].filter(Boolean).join('\n');
      }
    }
  }
  const intro=levels.filter(l=>l.id.startsWith('ring-0-'));
  const order=['rfl','rw','simp','intro','exact','assumption','apply',
    'use','obtain','induction','symm','intros','have','constructor','contradiction','decide','interval_cases','unfold'];
  let previous=[];
  for(const level of intro) {
    const ops=level.blocks.map(b=>b.code.split(' ')[0]);
    assert.deepEqual(ops,order.slice(0,ops.length),level.id);
    assert.deepEqual(ops.slice(0,previous.length),previous);
    assert.ok(ops.length<=previous.length+1);
    assert.ok(level.fixtures.valid[0].split('\n').length<=6);
    previous=ops;
  }
  assert.deepEqual(previous,order);
});

test('World 0 states each problem in mathematical terms in both languages',()=>{
  const lessons=levels.filter(l=>l.id.startsWith('ring-0-'));
  assert.equal(lessons.length,26);
  for(const level of lessons) {
    const {courseText,guide,definitionsEn}=level;
    assert.doesNotMatch(JSON.stringify([courseText,guide,definitionsEn]),
      /棋子|计数器|身高|这张牌|四边形|正方形|矩形|对角线|在例子中|每组|平分|quadrilateral|diagonal|rectangle|playing card|counters?\b|height\b/iu,level.id);
    assert.match(courseText.zh.intro,/证明|求方程/u,level.id);
    for(const {intro} of Object.values(courseText)) {
      assert.doesNotMatch(intro,/积木|点击|先把|试着|试用|先假设|再用|下拉框|Lean|\b(?:simp|decide|intro|apply|exact|assumption|use)\b/iu,level.id);
    }
  }
});

test('every World 1 tactic has its own first-use exercise in the introduction',()=>{
  const lessons=world=>levels.filter(l=>l.id.startsWith('ring-'+world+'-'));
  const head=source=>source.split(/\s/u,1)[0];
  const needed=new Set(lessons(1).flatMap(l=>[
    ...l.blocks.map(b=>head(b.code)),
    ...l.fixtures.valid.flatMap(p=>p.split('\n').map(head)),
  ]));
  const taught=new Set();
  for(const level of lessons(0)) {
    for(const {code} of level.blocks) {
      const op=head(code);
      if(taught.has(op)) continue;
      assert.ok(level.title.startsWith(op+' · '),level.id+' lacks an introduction for '+op);
      assert.ok(level.fixtures.valid[0].split('\n').some(s=>head(s)===op),level.id+' does not practise '+op);
      taught.add(op);
    }
  }
  // conv is generated by clicking a subexpression on the simp brick.
  const focused=lessons(0).find(l=>l.fixtures.valid[0].includes('conv at '));
  assert.ok(focused.blocks.some(b=>b.code.startsWith('simp ') && b.simpExpressions?.length));
  taught.add('conv');
  assert.deepEqual([...needed].filter(op=>!taught.has(op)),[]);
});

test('Ring Theory restricts automated tactics even in code mode',async()=>{
  const check=makeProofChecker(()=>assert.fail('restricted tactics should not reach the compiler'));
  for(const level of ring){
    for(const body of ['grind','simp_all','exact by aesop','ring_nf','norm_num','native_decide','apply?','rw [h] <;> omega']){
      const result=await check(level,body);
      assert.equal(result.ok,false);
      assert.equal(result.diagnostics[0].sourceLine,1);
    }
  }
});

test('ring lessons introduce concepts before tasks and fit the agreed brick budgets',()=>{
  for(const level of ring){
    const {guide,brickBudget}=level;
    assert.equal(brickBudget,level.id==='ring-5-4'?50:25);
    for(const proof of level.fixtures.valid)assert.ok(proof.split('\n').length<=brickBudget,level.id);
    if(level.examPractice)assert.ok(level.fixtures.valid.length>=2,level.id+' needs an alternative route or names');
    const ref=levelReference(level,levels,undefined,'zh',{structure:{}});
    assert.ok(guide.example && ref.definitions.length && ref.definitions.every(d=>d.signature && d.description));
    assert.ok(guide.describe(level.statement)?.text);
    assert.equal(guide.describe('unknown alternative Lean target'),null);
  }
});

test('the product lesson explains each question, assumptions and alternate witnesses',()=>{
  const l=ring.find(level=>level.id==='ring-1-1');
  const {describe}=l.guide;
  const intro=describe(l.statement);
  assert.match(l.intro,/①.*\n②.*\n③/);
  assert.doesNotMatch(intro.text,/scale6|False|∃|∀/);
  const ctx='n : Nat\nhn : 0 < n\nhall : ∀ (x : R), n • x = (0, 0)';
  const contradiction=describe('False',ctx);
  assert.deepEqual(ctx.split('\n').map(l.guide.explainBinding),
    ['自然数','n 是正整数','每个元素加 n 次都得到零']);
  assert.match(contradiction.text,/不能同时成立/);
  assert.match(describe('3 • (1, 1) = 3 • (1, 3)').text,/3 • \(1,1\)/);
});

test('the proof panel follows the selected question and resets when moving to the next lesson',async t=>{
  const {renderGoalStage}=await import('../ui/goal-view.js');
  // Minimal node contract for the stage renderer. No desktop or browser session.
  const create=()=>({
    options:[],dataset:{},textContent:'',
    querySelector(){return this.detail??=create();},
    replaceChildren(...children){this.options=children;},
    append(...children){this.options.push(...children);},
  });
  const doc=globalThis.document;
  globalThis.document={createElement:create};
  t.after(()=>{if(doc) globalThis.document=doc;else delete globalThis.document;});
  const nodes=new Map();
  const get=key=>{
    if (!nodes.has(key)) nodes.set(key,create());
    return nodes.get(key);
  };
  const root={querySelector:get};
  const level=ring.find(l=>l.id==='ring-1-1');
  renderGoalStage(root,level,null);
  assert.equal(get('[data-context-wrap]').hidden,true);
  assert.match(get('[data-goal-meaning]').textContent,/每个元素/);
  assert.match(get('[data-goals]').textContent,/n • x/);
  assert.equal(get('[data-branch]').options.length,3);
  assert.deepEqual(get('[data-branch]').options.map(o=>o.textContent[0]),['①','②','③']);
  renderGoalStage(root,level,null,1);
  assert.match(get('[data-goal-meaning]').textContent,/回到零/);
  renderGoalStage(root,level,null,2);
  assert.match(get('[data-goals]').textContent,/3 • x = 3 • y/);
  const goalStates=[
    {name:'left',context:['n : Nat','hn : 0 < n','h : ∀ (x : R), n • x = (0, 0)'],target:'False'},
    {name:'right',context:[],target:'∃ x y, x ≠ y ∧ 3 • x = 3 • y'},
  ];
  renderGoalStage(root,level,{goalStates});
  const rows=get('[data-facts]').options.map(row=>row.options.map(n=>n.textContent));
  assert.deepEqual(rows,[
    ['n : Nat','自然数'],['hn : 0 < n','n 是正整数'],
    ['h : ∀ (x : R), n • x = (0, 0)','每个元素加 n 次都得到零'],
  ]);
  assert.equal(get('[data-goals]').textContent,'False');
  assert.match(get('[data-goal-meaning]').textContent,/不能同时成立/);
  assert.equal(get('[data-goal-reading]').hidden,true);
  assert.equal(get('[data-goal-reading]').textContent,'');
  assert.doesNotMatch(get('[data-goal-meaning]').textContent,/have|simp|rw |intro/);
  assert.equal(restoreDraft({source:'intro n',helpCount:2},level).helpCount,0);
  renderGoalStage(root,level,{goalStates},1);
  assert.equal(get('[data-facts]').hidden,true);
  assert.match(get('[data-goal-meaning]').textContent,/不同的元素/);
  assert.match(get('[data-goals]').textContent,/^∃ x y/);
  const next=levels.find(l=>l.id==='ring-1-2');
  renderGoalStage(root,next,null);
  assert.equal(get('[data-goal-meaning]').textContent,next.guide.describe(next.statement).text);
  assert.equal(get('[data-goals]').textContent,next.statement);
});

test('three independent product tasks use standard scalar notation and preserve old brick progress',()=>{
  const level=ring.find(l=>l.id==='ring-1-1');
  assert.doesNotMatch(JSON.stringify(level),/scale6|② 和 ③/);
  assert.deepEqual(level.initialGoals.map(s=>s.name),['common','period','pair']);
  const previous='apply And.intro\nintro n hn h\napply positive hn\napply firstCoord\nexact h (1,0)\napply And.intro';
  const backward=level.fixtures.valid.find(body=>body.includes('apply firstCoord'));
  const current=backward.split('\n');
  assert.equal(restoreDraft({source:previous},level).source,current.slice(0,6).join('\n'));
  const alternative='intro n\nintro pos';
  assert.equal(restoreDraft({source:alternative},level).source,alternative);
  const oldPair=current.slice(current.findIndex(line=>line.startsWith('use (')))
    .map(line=>line.replace(/^use /u,'apply Exists.intro '));
  const oldSolution=[previous,'apply And.intro','decide','apply And.intro','decide','decide',...oldPair].join('\n');
  const passed=restoreDraft({source:oldSolution,passed:true},level);
  assert.ok(passed.passed);
  assert.equal(passed.source,backward);
  const bound=level.fixtures.valid.find(body=>body.includes('apply belowModulus'));
  const oldBound=bound.replace('apply And.intro\ndecide\napply And.intro','apply FirstReturn.intro\ndecide');
  const restored=restoreDraft({source:oldBound,passed:true,savedProofs:[oldBound]},level);
  assert.equal(restored.source,bound);
  assert.deepEqual(restored.savedProofs,[bound]);
  assert.ok(restored.steps.every(s=>s.kind==='brick'));
  const partial='apply Exists.intro 6\napply FirstReturn.intro';
  assert.equal(restoreDraft({source:partial},level).source,'use 6\napply And.intro');
});

test('intro teaches variable and hypothesis introduction through the same brick',()=>{
  for (const level of ring) {
    const blocks=level.blocks.filter(b=>b.code.startsWith('intro '));
    if (!blocks.length) continue;
    assert.equal(blocks.length,1);
    assert.equal(blocks[0].label,'引入');
    assert.equal(blocks[0].argumentKind,'name');
    assert.ok(blocks[0].args.every(name=>!name.includes('intro')));
    const guide=levelReference(level,levels,undefined,'zh',{structure:{}}).tactics.find(t=>t.name==='intro');
    assert.match(guide.description,/∀.*intro x.*→.*intro h/);
  }
  const lesson=levels.find(l=>l.id==='ring-0-7');
  const source='intro x\nintro hx\nrw [← undoAdd n a]\nrw [hx]\nrw [undoAdd]';
  const draft=restoreDraft({source,passed:true},lesson);
  assert.equal(draft.source,source);
  assert.equal(draft.passed,true);
  assert.equal(new Set(draft.steps.slice(0,2).map(s=>s.id)).size,1);
});

test('simp accepts the goal and a single named hypothesis in the product lesson',async()=>{
  const level=ring.find(l=>l.id==='ring-1-1');
  const simp=level.blocks.find(b=>b.code==='simp at {arg}');
  assert.equal(simp.argumentKind,'location');
  assert.equal(builtInStep(simp).text,'simp');
  const source='simp\nsimp at myFact';
  const steps=blocksFromSource(source,level.blocks);
  assert.deepEqual(steps.map(s=>s.argument),['⊢','myFact']);
  assert.deepEqual(restoreDraft({source,steps},level).steps,steps);
  assert.ok(level.blocks.some(b=>b.code==='have {arg}'));
  const check=makeProofChecker(()=>assert.fail('unexpected invocation of Lean'));
  for(const body of ['simp [h]','simp at *','simp_all','simp at h1 h2','simp at hx <;> grind']){
    assert.equal((await check(level,body)).ok,false);
  }
  assert.equal((await check(allRingLevels[0],'simp at h1')).ok,false);
});

test('simp menus follow the active context and preserve a saved row while Lean rechecks it',()=>{
  const level=ring.find(l=>l.id==='ring-1-1');
  const block=level.blocks.find(b=>b.argumentKind==='location');
  const doc={createElement(){
    return Object.assign(new EventTarget(),{children:[],append(...xs){this.children.push(...xs);},
      setAttribute(){},replaceChildren(...xs){this.children=xs;}});
  }};
  let current;
  const menu=createSimpLocation(doc,block,'⊢',true,step=>{current=step;});
  const select=menu.node.children[1];
  const names=()=>select.children.map(o=>o.value);
  const choose=name=>{select.value=name;select.dispatchEvent(new Event('change'));};
  menu.update([]);
  assert.deepEqual(names(),['⊢']);
  const context=['n : Nat','hp : 0 < n','hall : ∀ (x : R), n • x = (0,0)','myFact : n • (1,0) = (0,0)'];
  menu.update(context);
  assert.deepEqual(names(),['⊢','hp','hall','myFact']);
  choose('myFact');
  assert.equal(current.text,'simp at myFact');
  choose('⊢');
  assert.equal(current.text,'simp');
  choose('hp');
  assert.equal(current.text,'simp at hp');
  menu.update(undefined);
  assert.equal(select.value,'hp');
  menu.update([]);
  assert.equal(select.value,'⊢');
  assert.equal(current.text,'simp');
  const saved=createSimpLocation(doc,block,'myFact',false,()=>assert.fail('do not edit saved rows on refresh'));
  saved.update(undefined);
  saved.update(context);
  assert.equal(saved.node.children[1].value,'myFact');
});

test('product help follows selected branches, renamed assumptions and alternative witnesses',()=>{
  const level=ring.find(l=>l.id==='ring-1-1');
  const second=studyHints(level,'',null,1,'zh');
  const third=studyHints(level,'',null,2,'zh');
  assert.match(second[0].text,/第一次/);
  assert.doesNotMatch(second[0].text,/第三步|周期是 3/);
  assert.match(third[0].text,/三倍/);
  assert.ok([...second,...third].every(h=>h.kind!=='example'));
  function hints(target,context=[]) {
    return studyHints(level,'custom prefix',{incomplete:true,goalStates:[{target,context}]},0,'zh');
  }
  const ctx=['m : Nat','pos : 0 < m','all : ∀ (x : R), m • x = (0,0)'];
  assert.doesNotMatch(hints('False',ctx).at(-1).text,/\(1,0\)/);
  assert.equal(hints('False',[...ctx,'q : m • (1,0) = (0,0)'])[0].operation.command,'simp at q');
  assert.equal(hints('False',[...ctx,'q : m = 0'])[0].operation.command,'rw [q] at pos');
  assert.equal(hints('False',[...ctx,'absurd : m < m'])[0].operation.command,'contradiction');
  const yHelp=hints('∃ y, (1, 1) ≠ y ∧ 3 • (1, 1) = 3 • y');
  assert.ok(yHelp.every(h=>h.kind!=='example' && !h.text.includes('(1,3)')));
  assert.match(yHelp[0].text,/第二项/);
  const impossible=hints('(1, 1) ≠ (1, 1) ∧ 3 • (1, 1) = 3 • (1, 1)');
  assert.match(impossible[0].text,/同一个元素/);
  assert.ok(!impossible.some(h=>h.kind==='example'));
});

test('have builds and restores student-named facts independently of the source and argument',async()=>{
  const {parseHave,haveStep}=await import('../ui/have-editor.js');
  const level=ring.find(l=>l.id==='ring-1-1');
  const block=level.blocks.find(b=>b.argumentKind==='have');
  const first=haveStep(block,'hx','hall','2，3');
  assert.equal(first.text,'have hx := hall (2,3)');
  assert.equal(haveStep(block,'例子','hyp','(0,2)').text,'have 例子 := hyp (0,2)');
  assert.equal(haveStep(block,'copy','pos','').text,'have copy := pos');
  assert.equal(haveStep(block,'bad name','hall','(1,0)'),null);
  assert.equal(haveStep(block,'hx','hall','a\nb'),null);
  const draft=restoreDraft({source:first.text,steps:[first]},level);
  assert.deepEqual(parseHave(draft.steps[0].argument),{name:'hx',source:'hall',argument:'(2,3)'});
  for(const lesson of ring)for(const item of lesson.blocks.filter(b=>b.argumentKind==='have')){
    for(const argument of item.args) {
      const fields=parseHave(argument);
      assert.equal(haveStep(item,fields.name,fields.source,fields.argument).argument,argument);
    }
  }
});

test('every witness brick uses use with no preset or suggested solution',()=>{
  const lessons=levels.filter(l=>l.fixtures.valid[0].split('\n').some(line=>line.startsWith('use ')));
  assert.ok(lessons.length>=11);
  for(const l of ring.filter(l=>l.blocks.some(b=>b.argumentKind==='witness'))) {
    assert.deepEqual(l.blocks.find(b=>b.argumentKind==='witness').args,[],l.id);
  }
  for(const level of lessons){
    const pick=level.blocks.filter(block=>block.argumentKind==='witness');
    assert.equal(pick.length,1,level.id);
    assert.equal(pick[0].code,'use {arg}');
    assert.deepEqual(pick[0].args,[]);
    assert.doesNotMatch(JSON.stringify([level.blocks,level.priorTheorems,level.courseText]),/Exists\.intro/);
    for(const lang of ['zh','en']){
      const refs=levelReference(level,levels,null,lang,{structure:{}});
      assert.equal(refs.tactics.find(t=>t.name==='use').example,'use w');
      assert.ok(!level.courseText[lang].hints.some(h=>/^use /u.test(h.text)));
    }
    // Legacy drafts could supply only one witness per line. Preserve pairs
    // such as (0,2) as single terms and expand new successive integer inputs.
    const body=level.fixtures.valid[0].replace(/^use ([\p{L}\p{N}_']+|\([^,]+\)), ([\p{L}\p{N}_']+|\([^,]+\))$/gmu,'use $1\nuse $2');
    const old=body.replace(/^use /gmu,'apply Exists.intro ');
    const restored=restoreDraft({source:old,passed:true,savedProofs:[old]},level);
    assert.equal(restored.source,body);
    assert.deepEqual(restored.savedProofs,[body]);
    assert.ok(restored.steps.every(s=>s.kind==='brick'));
  }
});
