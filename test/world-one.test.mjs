import assert from 'node:assert/strict';
import test from 'node:test';
import {rings} from '../course/ring/rings.js';
import {practiceContext,rewriteScope} from '../ui/rewrite-scope.js';
import {restoreDraft} from '../ui/model.js';
import {studyHints} from '../ui/study-hints.js';
import {witnessKind} from '../course/ring/witness-editor.js';

const [,gaussian,norm,dyadic]=rings;
test('World 1 keeps named intro and bare intros, with bounded proof lengths',()=>{
  for(const l of rings){
    assert.equal(l.blocks.filter(b=>b.code==='intros').length,1);
    assert.equal(l.blocks.filter(b=>b.code==='intro {arg}').length,1);
    assert.ok(l.fixtures.valid.some(p=>p.includes('intros')));
    assert.ok(l.fixtures.valid.some(p=>p.includes('intro ')));
    for(const p of l.fixtures.valid) assert.ok(p.split('\n').length<=25,l.id);
    const labels=l.initialGoals.map(g=>l.guide.describe(g.target,g.context.join('\n')).label);
    assert.equal(new Set(labels).size,labels.length);
  }
});

test('World 1 asks for mathematical choices without storing assignments as menu options',()=>{
  for(const l of [gaussian,norm,dyadic]){
    const presets=l.blocks.flatMap(b=>b.args||[]);
    assert.doesNotMatch(presets.join('\n'),/⟨| at |:=|\.mp[r]? |\*|\^/u);
    assert.ok(l.simpleByDefault);
    for (const goal of l.initialGoals){
      const rows=practiceContext(l,goal.context);
      assert.doesNotMatch(rows.join('\n'),/Type|OfNat|coordMul|prodD|normMul|clearDen/);
      for(const row of rows) assert.ok(l.guide.explainBinding(row),row);
    }
  }
});

test('rewrites and optional help follow user names even away from a sample prefix',()=>{
  const context=['z : G','hp : prime (N z)','myUnit : unit z','h1 : ¬prime 1'];
  const {locations}=rewriteScope(norm,context);
  assert.ok(locations.has('myUnit') && locations.has('hp') && !locations.has('z'));
  const help=studyHints(norm,'intro myUnit',{incomplete:true,goalStates:[{target:'False',context}]},0,'zh');
  assert.equal(help.length,1);
  assert.equal(help[0].operation.command,'rw [normUnit] at myUnit');
  assert.match(help[0].operation.steps.join(' '),/可逆与范数为 1 等价.*作用于.*myUnit/);
  const target='∃ r_1 s_1, (r + s ⅈ) * (u + v ⅈ) = r_1 + s_1 ⅈ';
  assert.equal(witnessKind(target,gaussian.blocks.find(b=>b.coordinate)),'real');
  assert.match(gaussian.guide.describe(target).text,/实部/);
  assert.equal(dyadic.stepHelp({target:'Z p ≠ 0',context:['nonzero : Z p ≠ 0']},'zh').example,'exact nonzero');
});

test('converted earlier drafts stop before unfinished choices',()=>{
  const restore=(level,source)=>restoreDraft({source},level).source;
  const old='apply subringTest\nuse 0\nuse 0\nexact coordZero\nuse 1\nuse 0\nexact coordOne\nintro x y hx hy\nobtain ⟨a,b,ha⟩ := hx';
  assert.ok(restore(gaussian,old).endsWith('decide\nintros'));
  assert.equal(restore(norm,'apply And.intro\nintro h\napply notZero hp'),'intro h');
  const subring='apply And.intro\napply test\nexact ⟨1,0,oneD⟩';
  assert.equal(restore(dyadic,subring),'apply subringSubMul\nuse 1\nuse 0\nrw [oneD]\ndecide');
  const other=subring+'\n-- student note';
  assert.equal(restore(dyadic,other),other);
});

test('Gaussian integers use pair notation and primality rules live in the book',()=>{
  assert.equal(gaussian.statement,'subring ℤ[ⅈ]');
  assert.ok(gaussian.prelude.includes('Int × Int'));
  assert.ok(norm.prelude.includes('Int × Int'));
  for(const level of [gaussian,norm]){
    assert.doesNotMatch(JSON.stringify([level.courseText,level.priorTheorems,level.initialGoals,level.guide]),/Gaussian g|g a b|normZero/u);
  }
  assert.ok(norm.priorTheorems.some(r=>r.name==='zero_not_prime'));
  assert.ok(norm.priorTheorems.some(r=>r.name==='one_not_prime'));
  assert.doesNotMatch(norm.theoremHeader,/¬prime [01]|(?:zero|one)_not_prime/u);
  const src='intro hz\nrw [hz] at hp\nrw [normZero] at hp\ncontradiction';
  const stack=restoreDraft({source:src},norm);
  assert.equal(stack.source,'intro hz\nrw [hz] at hp\nconv at hp in (N 0) => simp\nsimp at hp');
  assert.ok(stack.steps.every(s=>s.kind==='brick'));
});

test('1-3 explains the negation first and gives a named, optional route through the fact picker',()=>{
  for(const number of ['0','1']){
    const context=['hp : prime '+number];
    const hint=(target='False')=>studyHints(norm,'a noncanonical prefix',{incomplete:true,goalStates:[{target,context}]},0,'zh')[0];
    const first=hint();
    assert.doesNotMatch(first.text,/点|积木|依据|not_prime/);
    assert.equal(first.operation.op,'have');
    const guide=first.operation.steps.join(' ');
    assert.ok(guide.includes('「'+number+' 不是素数」'));
    assert.match(guide,/取名.*h1.*依据.*自动匹配假设.*化简/);
    assert.equal(hint('prime '+number).operation.op,'assumption');
    context.push('h1 : True');
    assert.match(hint().operation.steps[0],/h2/);
    context.push('myFact : ¬prime '+number);
    assert.match(hint().text,/myFact/);
    assert.equal(hint().operation.op,'contradiction');
  }
});

test('reloading an unsuccessful new contradiction does not fix it on the student’s behalf',()=>{
  const source='intro hz\nrw [hz] at hp\nconv at hp in (N 0) => simp\ncontradiction';
  assert.equal(restoreDraft({source},norm).source,source);
});

test('all four subring tests are accessible from apply in both subring exercises',()=>{
  for (const lesson of [gaussian,dyadic]) {
    const menu=lesson.blocks.find(b=>b.code==='apply {arg}');
    for(const rule of ['subringTest','subringSubMul','subringAddNegMul','subringAddGroup']){
      assert.ok(menu.args.includes(rule));
      assert.ok(lesson.priorTheorems.some(t=>t.name===rule));
      assert.ok(lesson.fixtures.valid.some(body=>body.startsWith('apply '+rule+'\n')));
    }
    assert.equal(lesson.blocks.find(b=>b.argumentKind==='witness').args.length,0);
  }
});

test('the old dyadic proof keeps its chosen representation when subring choices are introduced',()=>{
  const old='use 2\nuse 1\nrw [oneD]\ndecide\nuse (a*2^l-b*2^k)\nuse (k+l)\napply diff';
  const now=restoreDraft({source:old},dyadic);
  assert.equal(now.source,'apply subringSubMul\n'+old.replace('decide\n','decide\nintros\n'));
  assert.ok(now.steps.every(s=>s.kind==='brick'));
});

test('all Gaussian proof routes are selectable without typing a hidden rule',()=>{
  const apply=gaussian.blocks.find(b=>b.code==='apply {arg}');
  assert.ok(apply.applyAt);
  const proofs=gaussian.fixtures.valid;
  for (const line of proofs.flatMap(body=>body.split('\n'))) {
    if (!line.startsWith('apply ')) continue;
    const term=line.slice(6).split(' at ')[0];
    assert.ok(apply.args.includes(term),'missing theorem in menu: '+term);
  }
  assert.ok(proofs.some(p=>p.includes('apply mem_of_coords at hd')));
  assert.ok(proofs.some(p=>p.includes('use (a-c)') && p.includes('use (a*c-b*d)')));
  const lhs='(r + s ⅈ) * (u + v ⅈ)';
  const target=lhs+' ∈ ℤ[ⅈ]';
  const before=['myEq : '+lhs+' = (r * u - s * v) + (r * v + s * u) ⅈ'];
  assert.equal(gaussian.stepHelp({target,context:before},'zh').example,'apply mem_of_coords at myEq');
  const done=gaussian.stepHelp({target,context:['myEq : '+target]},'zh');
  assert.equal(done.example,'assumption');
  assert.match(done.operation.steps.join(' '),/自动匹配假设.*myEq.*恰好是.*myEq/u);
});

test('1-2 gives every book choice a localized mathematical statement, independent of the proof route',()=>{
  for (const lang of ['zh','en']) {
    const page=gaussian.courseText[lang];
    const entries=page.priorTheorems;
    assert.equal(entries.length,12);
    assert.equal(new Set(entries.map(t=>t.label)).size,12);
    for(const [i,rule] of entries.entries()){
      const {name,label,description,group,given,conclusion,signature}=rule;
      assert.ok(label && label!==name && group && description && given && conclusion,name);
      assert.equal(page.ruleLabels[name],label);
      assert.equal(signature,gaussian.priorTheorems[i].signature);
      assert.doesNotMatch([description,given,conclusion].join(' '),/\b(apply|rw|exact|have|intros)\b|下一步|本关|点击/u);
    }
    const tests=entries.filter(t=>t.name.startsWith('subring'));
    assert.equal(new Set(tests.map(t=>t.given)).size,4);
    assert.equal(new Set(tests.map(t=>t.conclusion)).size,1);
    assert.equal(page.rewriteLabels.coordMul, page.ruleLabels.coordMul);
    assert.match(entries.find(t=>t.name==='coordMul').conclusion,/ac − bd.*ad \+ bc/u);
    assert.match(entries.find(t=>t.name==='mem_of_coords').conclusion,/z ∈ ℤ\[ⅈ\]/u);
  }
});

test('1-2 explains whose identity 1 is, then why membership needs a proof, before asking for coordinates',()=>{
  const target='1 ∈ ℤ[ⅈ]';
  const hints=studyHints(gaussian,'apply subringSubMul',{incomplete:true,goalStates:[{target,context:[]}]},0,'zh');
  assert.match(gaussian.intro,/共用乘法单位元.*1·z = z·1 = z/u);
  assert.match(gaussian.guide.describe(target).text,/复数环的乘法单位元 1/);
  assert.equal(hints.length,1);
  assert.match(hints[0].text,/2ℤ.*不含 1/);
  assert.doesNotMatch(hints[0].text,/展开定义|策略|1 = r/);
  assert.match(hints[0].operation.steps.join(' '),/策略.*展开定义.*1 = r \+ sⅈ/u);
  assert.equal(hints[0].operation.op,'unfold');
  assert.doesNotMatch(hints.map(h=>h.text).join(' '),/1, ?0|coordOne|rfl/u);
  const opened=gaussian.stepHelp({target:'∃ r s, 1 = r + s ⅈ',context:[]},'zh');
  assert.match(opened.reason,/实轴/);
  assert.match(opened.operation.steps.join(' '),/给出.*实部, 虚部.*存在/);
  assert.equal(opened.operation.op,'use');
  assert.equal(gaussian.stepHelp({target:'(1, 0) = (1, 0)',context:[]},'zh').example,'decide');
  assert.doesNotMatch(JSON.stringify([gaussian.blocks,gaussian.priorTheorems,gaussian.prelude]),/coordOne|coordZero/);
  assert.match(gaussian.guide.definitions[0].signature,/⊆ ℂ.*实部和虚部都是整数/);
  assert.match(gaussian.guide.definitions[1].signature,/∈.*⇔.*存在整数/);
});

test('1-4 names the actual input field and directs the zero equality to an available fact',()=>{
  const help=target=>dyadic.stepHelp({target,context:[]},'zh');
  const equation=help('0 = D 0 0').operation;
  assert.equal(equation.op,'exact');
  assert.match(equation.steps.join(' '),/恰好是.*零的表示/);
  assert.ok(dyadic.blocks.find(b=>b.code==='exact {arg}').args.includes('zeroD'));
  for (const [names,caption] of [['m k n l','整数 m'],['k n l','自然数 k'],['n l','整数 n'],['l','自然数 l']]) {
    const op=help('∃ '+names+', D n l ≠ 0 ∧ Z a / Z b = D m k / D n l').operation;
    assert.equal(op.op,'use');
    assert.ok(op.steps[0].includes(caption));
    assert.equal(op.command,null);
  }
  assert.equal(help('∃ k, D a k - D b l = D (a - b) k').operation.op,'undo');
});

test('1-1 cites an existing equality by name and reserves typing for a compound term',()=>{
  const instructions=(target,context)=>rings[0].stepHelp({target,context:['n : Nat',...context]},'zh').operation.steps.join(' ');
  const target='n • (1, 0) = (0, 0)';
  for(const guide of [instructions('n = 0',['myZero : n = 0']),instructions(target,['atOne : '+target])]) {
    assert.match(guide,/恰好是.*选「(?:myZero|atOne)」/);
    assert.doesNotMatch(guide,/输入|确认参数/);
  }
  assert.match(instructions(target,['hall : ∀ x : R, n • x = (0,0)']),/输入 Lean 表达式….*hall \(1,0\)/);
});
