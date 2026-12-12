/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
An alternative full target using the two primitive fourth roots.
-/
import AtI
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields

open OAI.NumberTheory.Transcendence.MixedTate
namespace EvenBeta

theorem direct_all_even (s : ℕ) (hs : 0 < s) (he : Even s) :
    Transcendental ℚ (beta s) :=
  direct_transcendence PolylogVelocityTheorem.assembled s hs he

theorem direct_all_independent :
    AlgebraicIndependent ↥(F1 ⊔ mzvField) (fun n => (family n : ℂ)) :=
  direct_independence PolylogVelocityTheorem.assembled

end EvenBeta

#print axioms OAI.NumberTheory.Transcendence.MixedTate.PolylogVelocityTheorem.assembled
#print axioms EvenBeta.direct_all_even
#print axioms EvenBeta.direct_all_independent
