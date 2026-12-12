/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
The exact upstream statement is the sole explicit premise in this file.
-/
import EvenBetaOver
import OAI.NumberTheory.Transcendence.MixedTate.OverOne

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

theorem bridge (h : DirichletOverOne) : AlgebraicIndependent ℚ family :=
  independent_of_dirichlet (F := F1) h

theorem bridge_qbar (h : DirichletOverOne) :
    AlgebraicIndependent ↥qbar (fun n => (family n : ℂ)) :=
  over_qbar_of_dirichlet (F := F1) h

theorem bridge_mzv (h : DirichletOverOne) :
    AlgebraicIndependent ↥(F1 ⊔ mzvField) (fun n => (family n : ℂ)) :=
  over_mzv_of_dirichlet (F := F1) h

theorem bridge_all_even (h : DirichletOverOne)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  all_even_of_independent (bridge h) s hs he

theorem bridge_series (h : DirichletOverOne) (n : ℕ) :
    Transcendental ℚ (∑' m : ℕ, (-1 : ℝ)^m / (2*m+1)^(2*n+2)) :=
  (bridge h).transcendental n

end EvenBeta

#print axioms EvenBeta.bridge
#print axioms EvenBeta.bridge_qbar
#print axioms EvenBeta.bridge_mzv
#print axioms EvenBeta.bridge_all_even
#print axioms EvenBeta.bridge_series
