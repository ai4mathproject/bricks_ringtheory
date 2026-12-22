// A two-premise application for testing dependent slots independently of
// the public tutorial curriculum.
import {withTacticBricks} from '../course/ring/tactics.js';

export const addMemFixture=withTacticBricks({
  id:'test-ideal-closure',prelude:'',
  theoremHeader:'theorem brickChallenge (R : Type) [Add R] (I : R → Prop) (addMem : ∀ {a b : R}, I a → I b → I (a + b)) : ∀ s t : R, I s → I t → I (s + t) := by',
  blocks:['exact','apply'].map(op=>({id:op,code:op+' {arg}',args:['addMem']})),
  priorTheorems:[{name:'addMem',declaration:'addMem : ∀ {a b : R}, I a → I b → I (a + b)'}],
});
