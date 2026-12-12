/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
This target bypasses the general Dirichlet independence theorem.
-/
import TwoRoots
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

theorem path_series : SeriesLaw pathLi :=
  fun _ h d hd => hasSum_pathLi h d hd

theorem path_law (h : PolylogVelocityTheorem) : EvenLaw pathLi F1 mzvField := by
  intro n
  obtain ⟨V, v⟩ := h (2*n+2) (by omega)
  exact ⟨V, v.one, v.mzv, fun σ d ξ η e hq ho => v.formula σ d e hq ho⟩

theorem direct_independence (h : PolylogVelocityTheorem) :
    AlgebraicIndependent ↥(F1 ⊔ mzvField) (fun n => (family n : ℂ)) :=
  independent_of_twoPoint (twoPoint_of_evenLaw path_series (path_law h))

theorem direct_transcendence (h : PolylogVelocityTheorem)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  all_even_of_evenLaw path_series (path_law h) s hs he

end EvenBeta

#print axioms EvenBeta.path_series
#print axioms EvenBeta.path_law
#print axioms EvenBeta.direct_independence
#print axioms EvenBeta.direct_transcendence
