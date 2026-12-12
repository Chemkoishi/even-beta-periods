/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Actual path values at the two primitive fourth roots. No velocity input for the identities.
-/
import TwoRoots
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open scoped ComplexConjugate
namespace EvenBeta

theorem path_series : SeriesLaw pathLi :=
  fun _ h d hd => hasSum_pathLi h d hd

theorem path_im (n : ℕ) :
    (pathLi (2*n+1) ip).im = family n := by
  rw [eval_ip path_series]
  exact polyI_im _ (by omega)

theorem path_difference (n : ℕ) :
    pathLi (2*n+1) ip - pathLi (2*n+1) iminus = 2 * Complex.I * (family n : ℂ) := by
  rw [eval_ip path_series, eval_iminus path_series, quarter_difference]

theorem path_derivative (D : CDer) (n : ℕ) :
    D (pathLi (2*n+1) ip) - D (pathLi (2*n+1) iminus) =
    2 * Complex.I * D (family n : ℂ) := by
  rw [eval_ip path_series, eval_iminus path_series, derivative_difference]

theorem path_even (h : EvenLaw pathLi F1 mzvField)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  all_even_of_evenLaw path_series h s hs he

end EvenBeta

#print axioms EvenBeta.path_series
#print axioms EvenBeta.path_im
#print axioms EvenBeta.path_difference
#print axioms EvenBeta.path_derivative
#print axioms EvenBeta.path_even
