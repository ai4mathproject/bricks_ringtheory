// The two World 1 coordinate models use the same ring laws. A criterion
// always proves the full shared-identity definition; the choice determines
// which coordinate obligations the player sees.
export const subringLaws=`def subring {R : Type} [Sub R] [Mul R] [OfNat R 0] [OfNat R 1] (S : R → Prop) : Prop :=
  S 0 ∧ S 1 ∧ (∀ x y, S x → S y → S (x-y)) ∧ (∀ x y, S x → S y → S (x*y))

class SubtractionLaws (R : Type) [Sub R] [Add R] [Neg R] [OfNat R 0] : Prop where
  self : ∀ x : R, x-x = 0
  addNeg : ∀ x y : R, x-y = x + (-y)`;

const tests=[
  ['subringTest','0、1、差、积','含 0 和 1，对减法和乘法封闭。',['zero','one','sub','mul']],
  ['subringSubMul','1、差、积','含 1，对减法和乘法封闭。由 1 − 1 = 0 得到零元。',['one','sub','mul']],
  ['subringAddNegMul','1、和、相反数、积','含 1，对加法、取相反数和乘法封闭。由 x − y = x + (−y) 得到减法封闭。',['one','add','neg','mul']],
  ['subringAddGroup','加法子群、1、积','验证 0、和与相反数得到加法子群，再验证含 1 和乘法封闭。',['zero','add','neg','one','mul']],
];

export function criteria({member,binary,unary,conclusion}){
  const formulas={
    zero:member('0'),one:member('1'),neg:unary,
    add:binary('+'),sub:binary('-'),mul:binary('*'),
  };
  const bySub=`  refine subringTest ?_ one sub mul
  obtain ⟨a,b,_⟩ := one
  have h := sub a b a b
  rw [SubtractionLaws.self] at h
  exact h`;
  const byAdd=full=>`  refine ${full?'subringTest zero':'subringSubMul'} one ?_ mul
  intro a b c d
  obtain ⟨u,v,h⟩ := neg c d
  rw [SubtractionLaws.addNeg, h]
  exact add a b u v`;
  const proofs={
    subringTest:`  refine ⟨zero, one, ?_, ?_⟩
  · rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact sub a b c d
  · rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact mul a b c d`,
    subringSubMul:bySub, subringAddNegMul:byAdd(false),subringAddGroup:byAdd(true),
  };
  const cards=tests.map(([name,label,description,parts])=>{
    const args=parts.map(part=>'('+part+' : '+formulas[part]+')').join('\n    ');
    const type=[...parts.map(part=>'('+formulas[part]+')'),conclusion].join(' → ');
    return {name,label,description,descriptionLang:'zh',signature:name+' : '+type,
      declaration:name+' : '+type,proof:`theorem ${name}
    ${args} : ${conclusion} := by
${proofs[name]}`};
  });
  return {
    source:cards.map(c=>c.proof).join('\n\n'),
    attach(level,first='subringTest') {
      const apply=level.blocks.find(b=>b.code==='apply {arg}');
      apply.args=[...new Set([first,...cards.map(c=>c.name),...apply.args])];
      level.priorTheorems.unshift(...cards.map(({name,description,descriptionLang,signature,declaration})=>
        ({name,description,descriptionLang,signature,declaration})));
      level.ruleLabels={...level.ruleLabels,...Object.fromEntries(cards.map(c=>[c.name,'子环 · '+c.label]))};
      level.guide.definitions.push({id:'subring-convention',label:'两种子环约定',referenceOnly:true,
        signature:'本课要求子环含有原环的 1。若不要求同一单位元，则只需非空且对差、积封闭。',
        description:'例如 2ℤ 对差和积封闭，但不含 1。按本课约定，它不满足含幺子环的要求。'});
    },
  };
}
