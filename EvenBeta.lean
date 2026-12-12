/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Full target. Requires the proof of DirichletOverOne in OpenAI/math.
-/
import EvenBetaOne
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

theorem algebraic_independence : AlgebraicIndependent ℚ family :=
  bridge DirichletOverOne.assembled

theorem algebraic_independence_qbar :
    AlgebraicIndependent ↥qbar (fun n => (family n : ℂ)) :=
  bridge_qbar DirichletOverOne.assembled

theorem algebraic_independence_mzv :
    AlgebraicIndependent ↥(F1 ⊔ mzvField) (fun n => (family n : ℂ)) :=
  bridge_mzv DirichletOverOne.assembled

theorem transcendental_beta (s : ℕ) (hs : 0 < s) (he : Even s) :
    Transcendental ℚ (beta s) :=
  bridge_all_even DirichletOverOne.assembled s hs he

theorem transcendental_even (n : ℕ) :
    Transcendental ℚ (∑' m : ℕ, (-1 : ℝ)^m / (2*m+1)^(2*n+2)) :=
  bridge_series DirichletOverOne.assembled n

end EvenBeta

#print axioms OAI.NumberTheory.Transcendence.MixedTate.DirichletOverOne.assembled
#print axioms EvenBeta.algebraic_independence
#print axioms EvenBeta.algebraic_independence_qbar
#print axioms EvenBeta.algebraic_independence_mzv
#print axioms EvenBeta.transcendental_beta
#print axioms EvenBeta.transcendental_even
