/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
This stage assumes the polylogarithm velocity theorem, not its conclusion for L-values.
-/
import EvenBetaOne
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Proof

open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

theorem independent_of_velocity (v : PolylogVelocityTheorem) :
    AlgebraicIndependent ℚ family :=
  bridge (DirichletOverOne.assemblyStep v)

theorem all_even_of_velocity (v : PolylogVelocityTheorem) (s : ℕ)
    (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  bridge_all_even (DirichletOverOne.assemblyStep v) s hs he

end EvenBeta

#print axioms EvenBeta.independent_of_velocity
#print axioms EvenBeta.all_even_of_velocity
