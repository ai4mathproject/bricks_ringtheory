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
  assert.equal(help.at(-1).text,'rw [normUnit] at myUnit');
  const target='∃ r_1 s_1, (r + s ⅈ) * (u + v ⅈ) = r_1 + s_1 ⅈ';
  assert.equal(witnessKind(target,gaussian.blocks.find(b=>b.coordinate)),'real');
  assert.match(gaussian.guide.describe(target).text,/实部/);
  assert.equal(dyadic.stepHelp({target:'Z p ≠ 0',context:['nonzero : Z p ≠ 0']},'zh').example,'exact nonzero');
});

test('converted earlier drafts stop before unfinished choices',()=>{
  const restore=(level,source)=>restoreDraft({source},level).source;
  const old='apply subringTest\nuse 0\nuse 0\nexact coordZero\nuse 1\nuse 0\nexact coordOne\nintro x y hx hy\nobtain ⟨a,b,ha⟩ := hx';
  assert.ok(restore(gaussian,old).endsWith('exact coordOne\nintros'));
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
  assert.ok(norm.priorTheorems.some(r=>r.name==='notPrimeZero'));
  assert.ok(norm.priorTheorems.some(r=>r.name==='notPrimeOne'));
  assert.doesNotMatch(norm.theoremHeader,/¬prime [01]|notPrime(One|Zero)/u);
  const src='intro hz\nrw [hz] at hp\nrw [normZero] at hp\ncontradiction';
  const stack=restoreDraft({source:src},norm);
  assert.equal(stack.source,'intro hz\nrw [hz] at hp\nconv at hp in (N 0) => simp\nsimp at hp');
  assert.ok(stack.steps.every(s=>s.kind==='brick'));
});
