// The exercises use only the ideal laws stated here. This also gives Lean
// ordinary membership notation for an ideal, rather than a function call.
export const idealLaws = [
'structure Ideal (R : Type) [Add R] [Mul R] [Sub R] [OfNat R 0] where',
'  carrier : R → Prop',
'  zero : carrier 0',
'  add : ∀ {x y}, carrier x → carrier y → carrier (x+y)',
'  sub : ∀ {x y}, carrier x → carrier y → carrier (x-y)',
'  mul : ∀ {x}, carrier x → ∀ y, carrier (x*y)',
'variable {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 0] [OfNat R 1]',
'instance : Membership R (Ideal R) := ⟨fun I x => I.carrier x⟩',
'theorem absorb {J : Ideal R} {a : R} (ha : a ∈ J) (b : R) : a*b ∈ J := J.mul ha b',
'theorem sumMem {J : Ideal R} {a b : R} (ha : a ∈ J) (hb : b ∈ J) : a+b ∈ J := J.add ha hb',
'theorem zeroMem {J : Ideal R} : 0 ∈ J := J.zero',
].join('\n');

export const ringSetup='(R : Type) [Add R] [Mul R] [Sub R] [OfNat R 0] [OfNat R 1]';
