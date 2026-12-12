/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Specialization to the original DirichletOver structure, including its second field.
-/
import EvenBetaCore
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Over

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

def nontrivIndex (n : ℕ) : DLIndex.Nontriv := ⟨idx n, DLIndex.four_ne_one⟩

theorem nontriv_injective : Function.Injective nontrivIndex := by
  intro a b hab
  exact idx_injective (congrArg (fun z : DLIndex.Nontriv => z.val) hab)

variable {F : IntermediateField qbar ℂ}

theorem over_mzv_of_dirichlet (h : DirichletOver F) :
    AlgebraicIndependent ↥(F ⊔ mzvField) (fun n => (family n : ℂ)) := by
  have e : (fun n => (family n : ℂ)) =
      (fun i : DLIndex.Nontriv => i.1.val) ∘ nontrivIndex :=
    funext fun n => (beta_eq n).symm
  rw [e]
  exact h.nontriv.comp nontrivIndex nontriv_injective

theorem over_qbar_of_dirichlet (h : DirichletOver F) :
    AlgebraicIndependent ↥qbar (fun n => (family n : ℂ)) := by
  have e : (fun n => (family n : ℂ)) = DLIndex.val ∘ idx :=
    funext fun n => (beta_eq n).symm
  rw [e]
  exact (h.all.restrictScalars (algebraMap ↥qbar ↥F).injective).comp idx idx_injective

theorem independent_of_dirichlet (h : DirichletOver F) :
    AlgebraicIndependent ℚ family :=
  from_field (K := ↥F) h.all

theorem transcendental_of_dirichlet (h : DirichletOver F)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  all_even_of_independent (independent_of_dirichlet h) s hs he

end EvenBeta

#print axioms EvenBeta.over_mzv_of_dirichlet
#print axioms EvenBeta.over_qbar_of_dirichlet
#print axioms EvenBeta.independent_of_dirichlet
#print axioms EvenBeta.transcendental_of_dirichlet
