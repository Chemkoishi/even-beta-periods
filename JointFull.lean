/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Full build target for the joint family and the two-map criterion.
-/
import Joint
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

theorem joint_all :
    AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ ℕ) =>
      o.elim (Real.pi : ℂ) (Sum.elim values (fun n : ℕ => riemannZeta (2*n+3)))) :=
  pi_odd_even Hoffman.FreeGenerators.assembled DirichletOverOne.assembled

theorem stable_all :
    Orbit.Stable ↥qbar (fun n : ℕ => 2*n+2) (2 * (Real.pi : ℂ)) values :=
  period_stable Hoffman.FreeGenerators.assembled DirichletOverOne.assembled

end EvenBeta

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled
#print axioms EvenBeta.joint_all
#print axioms EvenBeta.stable_all
