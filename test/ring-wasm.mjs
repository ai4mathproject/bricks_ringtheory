import assert from 'node:assert/strict';
import {checkIntervalCases} from './interval-cases-wasm.mjs';
import {intervalVariables} from '../ui/interval-variable.js';
import {checkTermSlots} from './typed-probe-wasm.mjs';
import {allRingLevels as ringLevels} from '../course/ring/index.js';
import {makeTermProbe} from '../ui/term-probe.js';
import {witnessField} from '../ui/witness-types.js';
import {makeProofChecker} from '../proof.js';
import {witnessStep,witnessKind} from '../course/ring/witness-editor.js';
import {haveStep} from '../ui/have-editor.js';
import {application,ref,value,termText} from '../ui/term-bricks.js';
import {studyHints} from '../ui/study-hints.js';
import {makeApplicationMatchChecker} from '../ui/application-matches.js';
import {makeRewriteMatchChecker} from '../ui/rewrite-matches.js';
import {createNodeChecker} from '../scripts/lean-node.mjs';
import {atLocation,rewriteScope,practiceContext} from '../ui/rewrite-scope.js';
import {rewriteRules} from '../ui/rewrite-direction.js';
import {blocksFromSource,serializeSteps} from '../ui/model.js';

function inspectPractice(level,states,next) {
  if(!level.examPractice)return;
  const fallback=/^(已知等式|两边不相等|已知的蕴含关系|存在满足这些条件的元素|各项同时成立|对所有指定的变量成立|至少有一项成立|该命题不成立|两个命题等价)$/u;
  for(const [index,state] of states.entries()){
    const message=level.id+' '+state.target;
    const rows=practiceContext(level,state.context);
    for(const row of rows){
      assert.doesNotMatch(row,/inst✝| : Type\b|^.+\s:\s*$/u,message+' '+row);
      const text=level.guide.explainBinding(row);
      assert.ok(text && !fallback.test(text),level.id+' unexplained '+row);
    }
    const reading=level.guide.describe(state.target,rows.join('\n'),state.name);
    assert.ok(reading?.label && reading.text,message);
    assert.doesNotMatch(reading.text,/下拉框|积木|点「|选「|\b(?:rw|intros|intro|exact|simp|have|apply|use)\b/u,message);
    for(const lang of ['zh','en']){
      const hint=level.stepHelp(state,lang);
      assert.ok(hint?.reason && hint.operation?.steps?.length,message);
      assert.doesNotMatch(hint.reason,/下拉框|积木|点「|选「|\b(?:rw|intros|intro|exact|simp|have|apply|use)\b/u,message);
      assert.doesNotMatch(hint.operation.steps.join(' '),/\b(undefined|NaN|null)\b/u,message);
      // A legal alternate move need not be the one suggested by the course.
      if(!index&&next){
        assert.equal(hint.operation.op,next.split(' ')[0],message);
        if(hint.operation.command)assert.equal(hint.operation.command,next,message);
      }
    }
  }
}

const runtime = await createNodeChecker();
const check = makeProofChecker(runtime.check);
const probe=makeTermProbe(runtime.check);
const mathematicalTypes={'ℚ':'Rat',Rat:'Rat',Cubic:'Triple',M:'ModuleElement',Nat:'Nat',Int:'Int','ℤ':'Int',R:'Prod',P:'Polynomial',Q:'Rat',E:'FieldElement'};
async function verifyField(level,block,target,prefix) {
  const response=await probe(level,prefix,{mode:'witness',text:'?brickSlot0',partial:true});
  const lean=response?.outer.get('root');
  const field=witnessField(target,block);
  const expected=Array.isArray(field.type)?field.type[0]:field.type;
  assert.ok(lean && mathematicalTypes[lean],level.id+' missing Lean type at '+target);
  const type=lean==='R' && level.examPractice ? 'RingElement' : mathematicalTypes[lean];
  assert.equal(expected,type,level.id+' '+field.caption+' at '+target);
}
assert.equal(ringLevels.length,46);
let failed = 0;
try {
  await checkIntervalCases(check);
  await checkTermSlots(runtime.check);
  for (const level of ringLevels) {
    const body = level.fixtures.valid[0];
    const stack = blocksFromSource(body,level.blocks);
    assert.ok(stack.every(s=>s.kind==='brick'),level.id);
    assert.equal(serializeSteps(stack),body);
    const result = await check(level,body,undefined,{steps:stack.map(s=>s.text)});
    if (!result.ok) {
      console.error(level.id,JSON.stringify(result.diagnostics).slice(0,1200),result.message);
      failed++;
    } else {
      assert.equal(result.stepGoals.length,stack.length+1);
      const initial = level.initialGoals ?? [{target:level.statement,context:level.context}];
      assert.equal(result.stepGoals[0].length,initial.length,level.id);
      if(level.id==='ring-0-5') {
        // The learner-facing explanation names the actual rewrite trace,
        // including the logical simplification of the final equality.
        const trace=await runtime.check('set_option trace.Meta.Tactic.simp.rewrite true in\n'+level.theoremHeader+'\n  simp',
          {levelId:level.id,trustedPreludeLength:0});
        const rules=trace.diagnostics.flatMap(d=>[...d.message.matchAll(/\[Meta\.Tactic\.simp\.rewrite\] (\S+?):/gu)].map(m=>m[1]));
        assert.deepEqual(rules,level.priorTheorems.map(t=>t.name));
      }
      if(level.id==='ring-0-7') {
        for(const shortcut of ['simp','intro b\nsimp','intro b\nintro h\nsimp at h']) {
          const attempt=await check(level,shortcut);
          assert.ok(attempt.diagnostics.some(d=>d.message.includes('made no progress')),shortcut);
        }
      }
      if(/^ring-0-(?:8|9|10|11|12|13|16|17|19|21)$/u.test(level.id)) {
        assert.equal((await check(level,'simp')).ok,false,level.id+' skipped the main reasoning');
      }
      if(level.id==='ring-0-8') {
        assert.deepEqual(result.stepGoals.map(gs=>gs.map(g=>g.target)),[['P'],[]]);
        assert.equal((await check(level,'exact id')).ok,false,'id alone cannot prove an arbitrary P');
        const identity={...level,id:'identity-control',statement:'P → P',context:['P : Prop'],
          theoremHeader:'theorem brickChallenge (P : Prop) : P → P := by'};
        assert.ok((await check(identity,'exact id')).ok,'P → P requires no prior proof of P');
      }
      if(level.id==='ring-0-10') {
        assert.equal((await check(level,'assumption')).ok,false,'matching alone should not chain implications');
        assert.deepEqual(result.stepGoals.map(gs=>gs.map(g=>g.target)),[['R'],['Q'],['P'],[]]);
      }
      if(level.id==='ring-0-11') {
        const working=result.stepGoals.slice(1,4).map(gs=>gs[0]);
        assert.ok(working.every(s=>s.target==='R'));
        assert.deepEqual(working.map(s=>s.context.find(c=>c.startsWith('hp : '))),['hp : P','hp : Q','hp : R']);
      }
      if (level.id==='ring-1-1') {
        const branches = i=>result.stepGoals[i].map(s=>s.name);
        const suggestions=makeApplicationMatchChecker(runtime.check);
        const split=stack.findIndex(s=>s.text.startsWith('interval_cases '));
        const pairStart=stack.findIndex(s=>s.text.startsWith('use ('));
        for (const i of [7,13,pairStart,pairStart+1]) {
          const matches=await suggestions(level,stack.slice(0,i).map(s=>s.text).join('\n'),'apply');
          assert.ok(matches.available);
          assert.ok(!matches.matches.some(m=>/Exists\.intro|checkEarlier/.test(m.tactic)));
        }
        const variant=body.replace('h (1,0)','h (-2,4)').replace('use (0,0)','use (7,1)').replace('use (0,2)','use (7,5)');
        assert.ok((await check(level,variant)).ok,'noncanonical but valid choices');
        for (const wrong of [
          body.replace('use 3','use 2'),
          body.replace('use 3','use 6'),
          body.replace('interval_cases j','interval_cases hj'),
          body.replace('interval_cases j\ndecide\ndecide','interval_cases j\ndecide'),
          body.replace('use (0,2)','use (0,0)'),
          body.replace('use (0,2)','use (0,1)'),
        ]) assert.equal((await check(level,wrong)).ok,false,wrong);
        assert.deepEqual(branches(0),['common','period','pair']);
        const before = result.stepGoals[4][0].context;
        const after = result.stepGoals[5][0].context;
        assert.equal(before.at(-1),'h1 : n • (1, 0) = (0, 0)');
        assert.equal(after.at(-1),'h1 : n = 0');
        assert.deepEqual(before.slice(0,-1),after.slice(0,-1));
        assert.match(level.guide.describe('False',before.join('\n')).hint,/simp at h1/);
        assert.match(level.guide.describe('False',after.join('\n')).hint,/rw \[h1\] at hn/);
        const impossible = result.stepGoals[6][0];
        assert.ok(impossible.context.includes('hn : 0 < 0'));
        assert.match(level.guide.describe(impossible.target,impossible.context.join('\n')).hint,/contradiction/);
        const probe = makeRewriteMatchChecker(runtime.check);
        const page = await probe(level,stack.slice(0,5).map(s=>s.text).join('\n'),'rw [h1] at hn');
        assert.ok(page.matches.some(m=>m.location==='hn' && m.after==='0 < 0'),JSON.stringify(page));
        const have=level.blocks.find(b=>b.argumentKind==='have');
        const custom=haveStep(have,'myFact','hall','2,3');
        const checkPair=await check(level,'intro n hp hall\n'+custom.text);
        assert.ok(checkPair.incomplete);
        assert.ok(checkPair.goalStates[0].context.includes('myFact : n • (2, 3) = (0, 0)'));
        const example=haveStep(have,'special','hall','(1,0)');
        const solution=['intro n hp hall',example.text,'simp at special','rw [special] at hp','contradiction',...stack.slice(7).map(s=>s.text)];
        assert.ok((await check(level,solution.join('\n'),undefined,{steps:solution})).ok);
        const renamed=body.replaceAll('h1','hx');
        const renamedCheck=await check(level,renamed,undefined,{steps:renamed.split('\n')});
        assert.ok(renamedCheck.ok);
        for (const i of [4,5]) {
          const prefix=renamed.split('\n').slice(0,i).join('\n');
          const hints=studyHints(level,prefix,{incomplete:true,goalStates:renamedCheck.stepGoals[i]},0,'zh');
          assert.equal(hints[0].operation.command,renamed.split('\n')[i]);
        }
        const bare=await check(level,'intro n hn h\napply positive hn\napply firstCoord\nsimp');
        assert.ok(bare.incomplete);
        assert.equal(bare.goalStates[0].target,'n = 0');
        const nonstandard=body.replace('have h1 := h (1,0)','simp at h\nhave h1 := h 1 0');
        assert.ok((await check(level,nonstandard)).ok);
        assert.deepEqual(branches(7),['period','pair']);
        assert.deepEqual([...intervalVariables(result.stepGoals[split][0].context)],[['j','0 < j < 3']]);
        assert.deepEqual(result.stepGoals[split+1].slice(0,-1).map(s=>s.target),
          ['1 • (0, 2) ≠ (0, 0)','2 • (0, 2) ≠ (0, 0)']);
        assert.deepEqual(branches(pairStart),['pair']);
        const customInterval=body.replace('intro j\nintro hj\nintro hjk\ninterval_cases j',
          'intro t\nintro pos\nintro bound\ninterval_cases t');
        const other=await check(level,customInterval,undefined,{steps:customInterval.split('\n')});
        assert.ok(other.ok);
        assert.deepEqual([...intervalVariables(other.stepGoals[split][0].context)],[['t','0 < t < 3']]);
        assert.equal(level.stepHelp(other.stepGoals[split][0],'zh').example,'interval_cases t');
        for (const i of [split-2,split-1,split]) {
          const state=other.stepGoals[i][0];
          assert.match(level.guide.describe(state.target,state.context.join('\n'),state.name).text,/t/);
        }
        assert.ok(blocksFromSource(customInterval,level.blocks).every(s=>s.kind==='brick'));
        assert.deepEqual(branches(stack.length),[]);
      }
      for (const alternate of level.fixtures.valid.slice(1)) {
        const steps=alternate.split('\n');
        const run=await check(level,alternate,undefined,{steps});
        assert.ok(run.ok,level.id+' '+JSON.stringify(run.diagnostics));
        assert.ok(blocksFromSource(alternate,level.blocks).every(s=>s.kind==='brick'));
        for (const [index,states] of run.stepGoals.entries()) {
          inspectPractice(level,states);
          for(const state of states) {
            assert.ok(level.guide.describe(state.target,state.context.join('\n'),state.name),state.target);
            if(level.examPractice || /^ring-(?:1-[234]|0-\d+)$/u.test(level.id)) {
              for(const lang of ['zh','en']) {
                const help=level.stepHelp(state,lang);
                const message=level.id+' '+lang+' '+index+' '+state.target;
                assert.ok(help?.reason && help.operation?.steps?.length,message);
                const op=help.operation.op;
                const block=level.blocks.find(b=>b.code.split(' ')[0]===op);
                assert.ok(block && (!level.showBlock || level.showBlock(block,state)),message);
                assert.doesNotMatch(help.reason,/下拉框|积木|点「|选「|\b(?:rw|intros|intro|exact|simp|have|apply|use)\b/u,message);
              }
            }
          }
          if(steps[index]?.startsWith('use ')) assert.ok(witnessKind(states[0].target,level.blocks.find(b=>b.argumentKind==='witness')),states[0].target);
        }
      }
      if (level.id==='ring-1-3') {
        const states=result.stepGoals;
        assert.ok(states[0].every(goal=>goal.context.every(row=>!/¬prime [01]/u.test(row))));
        assert.ok(states[2][0].context.includes('hp : prime (N 0)'));
        assert.deepEqual(states[3][0].context,states[2][0].context.map(row=>
          row==='hp : prime (N 0)' ? 'hp : prime 0' : row));
        assert.equal(states[3].length,3);
        assert.equal(states[4].length,3);
        assert.ok(states[4][0].context.some(row=>/^h0 : ¬prime 0$/u.test(row)));
        assert.equal(states[5].length,2);
        const i=stack.findIndex(s=>s.text==='apply primeFactors at hp');
        assert.ok(i>0);
        const beforeApply=states[i][0],afterApply=states[i+1][0];
        assert.equal(beforeApply.target,afterApply.target);
        assert.equal(afterApply.context.filter(row=>row.startsWith('hp')).length,1);
        assert.ok(afterApply.context.includes('hp : N a = 1 ∨ N b = 1'));
        assert.ok(afterApply.context.includes('hab : z = a * b'));
        const premature=await check(level,stack.slice(0,3).map(s=>s.text).join('\n')+'\ncontradiction');
        assert.ok(!premature.ok && !premature.incomplete);
        const repeated={...level,theoremHeader:'theorem brickChallenge (h : N 0 = N 0) : N 0 = N 0 := by'};
        const focused=await check(repeated,'conv at h in (occs := 2) (N 0) => simp');
        assert.deepEqual(focused.goalStates[0].context,['h : N 0 = 0']);
        assert.equal(focused.goalStates[0].target,'N 0 = N 0');
        const targetOnly=await check(repeated,'conv in (N 0) => simp');
        assert.equal(targetOnly.goalStates[0].target,'0 = N 0');
        assert.deepEqual(targetOnly.goalStates[0].context,['h : N 0 = N 0']);
        assert.equal((await check(level,'intro hz\nrw [hz] at hp\nrw [normZero] at hp')).incomplete,false);
      }
      if (level.id==='ring-1-2') {
        assert.equal(result.stepGoals[1][0].target,'1 ∈ ℤ[ⅈ]');
        assert.equal(result.stepGoals[2][0].target,'∃ r s, 1 = r + s ⅈ');
        assert.equal(result.stepGoals[3][0].target,'(1, 0) = (1, 0)');
        assert.ok(result.stepGoals[1][0].context.every(row=>!/^coord(?:Zero|One) :/u.test(row)));
        const reversed=await check(level,'apply subringSubMul\nunfold Gaussian\nuse 0, 1\ndecide');
        assert.ok(!reversed.ok && !reversed.incomplete,'the imaginary unit is not 1');
        const forward=level.fixtures.valid.find(proof=>proof.includes('apply mem_of_coords at hd'));
        const steps=forward.split('\n');
        const trace=await check(level,forward,undefined,{steps});
        assert.ok(trace.ok);
        const i=steps.indexOf('apply mem_of_coords at hd');
        assert.ok(i>0);
        const from=trace.stepGoals[i][0];
        const to=trace.stepGoals[i+1][0];
        assert.equal(to.target,from.target);
        assert.ok(from.context.some(row=>row.startsWith('hd : ') && row.includes(' = ')));
        assert.equal(to.context.filter(row=>row.startsWith('hd')).length,1);
        assert.ok(to.context.includes('hd : '+to.target));
        const invalid=body.replace('a*c-b*d','a*c+b*d');
        assert.equal((await check(level,invalid)).ok,false,'reject the wrong sign in the real coordinate');
      }
      if (level.id==='ring-2-3') {
        const block=level.blocks.find(b=>b.argumentKind==='have');
        const quotient=application(ref('iso'),['L','evalAdd','evalMul','evalOne','surj','ker'].map(ref));
        const maximal=application(value('(criterion L).mpr'),[quotient]);
        const step=haveStep(block,'hMax',':term',termText(maximal));
        const start=stack.findIndex(s=>s.text==='rw [criterion]');
        const end=stack.findIndex(s=>s.text==='exact ker')+1;
        assert.ok(start>0 && end>start);
        const composed=[...stack.slice(0,start),step,...blocksFromSource('exact hMax',level.blocks),...stack.slice(end)];
        const result=await check(level,serializeSteps(composed),undefined,{steps:composed.map(s=>s.text)});
        assert.ok(result.ok,JSON.stringify(result.diagnostics));
      }
      const rw=level.blocks.find(b=>b.selectLocation);
      for (const [i,states] of result.stepGoals.entries()) {
        if (stack[i]?.text.startsWith('rw ')) {
          assert.ok(rw,level.id);
          const {locations,rules}=rewriteScope(level,states[0].context,rw.args.map(a=>'rw '+a));
          const command=stack[i].text;
          const {location}=rewriteRules(command);
          assert.ok(rules.includes(atLocation(command)),level.id+' rule missing for '+command);
          if (location) assert.ok(locations.has(location),level.id+' location missing for '+command);
        }
        assert.ok(states,level.id+' missing trace at '+i);
        inspectPractice(level,states,stack[i]?.text);
        if (stack[i]) {
          const prefix=stack.slice(0,i).map(s=>s.text).join('\n');
          for(const language of ['zh','en']) {
            const hints=studyHints(level,prefix,{incomplete:true,goalStates:states},0,language);
            assert.ok(hints[0]?.text && hints[0].kind==='text',level.id+' missing explanation '+i);
            const action=level.blocks.find(b=>b.id===stack[i].id);
            if(level.stepHelp) {
              assert.equal(hints.length,1);
              assert.ok(hints[0].operation?.steps?.length,'missing operation at '+i);
              const tactic=hints[0].operation.op;
              const caption=level.blocks.find(b=>b.code.split(' ')[0]===tactic)?.labels?.[language];
              const instructions=hints[0].operation.steps.join(' ');
              assert.ok(caption && instructions.includes(caption),level.id+' '+language+' missing '+caption+' at '+i+': '+instructions);
              assert.doesNotMatch(instructions,/\{[a-z_]+\}/u);
              if(action.argumentKind!=='witness') continue;
            }
            if(action.argumentKind==='witness') {
              assert.ok(hints.every(h=>h.kind!=='example'),'student must choose the inputs');
              if(language==='zh') await verifyField(level,action,states[0].target,prefix);
              const kind=witnessKind(states[0].target,action);
              assert.equal(witnessStep(action,kind,stack[i].argument).text,stack[i].text);
              continue;
            }
            assert.deepEqual(hints.filter(h=>h.kind==='example').map(h=>h.text),[stack[i].text],level.id+' incorrect hint '+i);
          }
        }
        for (const [index,state] of states.entries()) {
          const note = level.guide.describe(state.target,state.context.join('\n'),state.name);
          assert.ok(note?.text,level.id+' untranslated '+state.target);
          if (i===0) assert.equal(note.text,
            level.guide.describe(initial[index].target,initial[index].context.join('\n')).text,level.id);
        }
      }
      const prefix = stack.slice(0,-1).map(s=>s.text);
      const open = await check(level,prefix.join('\n'),undefined,{steps:prefix});
      assert.equal(open.ok,false,level.id);
      if(prefix.length) assert.ok(open.goalStates?.length,level.id+' must still have a pending last goal');
      else assert.deepEqual(open.goals,[level.statement],level.id+' starts at its statement');
      console.log(level.id,'✓');
    }
  }
} finally { await runtime.dispose(); }
assert.equal(failed,0);
