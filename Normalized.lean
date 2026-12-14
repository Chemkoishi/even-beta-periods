/-
Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Rescaling the two-root criterion and normalizing by powers of pi.
-/
import BetaDirect
import JointFull

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open scoped ComplexConjugate
noncomputable section
namespace EvenBeta

theorem independent_div {K : IntermediateField qbar ℂ} (h : Separated K)
    (d : ℕ → ℂ) (hd : ∀ j, d j ∈ K) (hn : ∀ j, d j ≠ 0) :
    AlgebraicIndependent ↥K (fun j => (family j : ℂ) / d j) := by
  apply CDer.algebraicIndependent_of_triangular (fun j : ℕ => j)
  intro i
  obtain ⟨D, hc, hdiag, hprev⟩ := h i
  have scale (j : ℕ) :
      D (family j : ℂ) = d j * D ((family j : ℂ) / d j) := by
    have dz : D (d j) = 0 := CDer.mem_constField.mp (hc (hd j))
    calc
      _ = D ((family j : ℂ) / d j * d j) :=
        congrArg D (div_mul_cancel₀ _ (hn j)).symm
      _ = _ := by rw [D.leibniz, dz, smul_zero, zero_add, smul_eq_mul]
  refine ⟨D, hc, ?_, ?_⟩
  · intro e
    apply hdiag
    apply sub_eq_zero.mp
    rw [derivative_difference, scale, e, mul_zero, mul_zero]
  · intro j hji hle
    have e := derivative_difference D j
    rw [hprev j (lt_of_le_of_ne hle hji), sub_self, scale] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero))).resolve_left (hn j)

private lemma generator_mem (i : Option (ℕ ⊕ Multi)) :
    generators i ∈ (F1 ⊔ mzvField : IntermediateField qbar ℂ) := by
  have h := FreeGenerators.assembled
  have hm : mzvAlgebra qbar ≤ mzvField.toSubalgebra := mzvField_le_iff_algebra.mp le_rfl
  rw [h.2.2.1, Algebra.adjoin_le_iff] at hm
  have hi : mzvField ≤ F1 ⊔ mzvField := le_sup_right
  exact hi (hm (Set.mem_range_self i))

def normalized (n : ℕ) : ℂ := (family n : ℂ) / (Real.pi : ℂ)^(2*n+2)

theorem normalized_independent : AlgebraicIndependent ↥(F1 ⊔ mzvField) normalized := by
  have h := separated_of_twoPoint (twoPoint_of_evenLaw path_series
    (path_law PolylogVelocityTheorem.assembled))
  refine independent_div h (fun n => (Real.pi : ℂ)^(2*n+2)) ?_ ?_
  · intro n
    rw [show 2*n+2 = 2*(n+1) by omega, pow_mul]
    exact pow_mem (generator_mem none) _
  · exact fun n => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem normalized_transcendental (n : ℕ) :
    Transcendental ↥(F1 ⊔ mzvField) ((family n : ℂ) / (Real.pi : ℂ)^(2*n+2)) :=
  normalized_independent.transcendental n

theorem normalized_joint :
    AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ ℕ) =>
      o.elim (Real.pi : ℂ) (Sum.elim normalized (fun n : ℕ => riemannZeta (2*n+3)))) := by
  have hi : Set.range generators ⊆ Set.range (algebraMap ↥(F1 ⊔ mzvField) ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨generators i, generator_mem i⟩, rfl⟩
  have hs := FreeGenerators.assembled.2.1.sumElim_of_tower hi normalized_independent
  let f : Option (ℕ ⊕ ℕ) → ℕ ⊕ Option (ℕ ⊕ Multi)
    | none => .inr none
    | some (.inl n) => .inl n
    | some (.inr n) => .inr (some (.inl n))
  have hf : Function.Injective f := by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [f]
  have hsq : AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ ℕ) =>
      o.elim ((Real.pi : ℂ)^2) (Sum.elim normalized (fun n : ℕ => riemannZeta (2*n+3)))) := by
    convert hs.comp f hf using 1
    funext i
    rcases i with _|(_|_) <;> rfl
  obtain ⟨h, ht⟩ := AlgebraicIndependent.option_iff.mp hsq
  exact AlgebraicIndependent.option_iff.mpr ⟨h, fun e => ht (e.pow 2)⟩

end EvenBeta

#print axioms EvenBeta.independent_div
#print axioms EvenBeta.normalized_independent
#print axioms EvenBeta.normalized_transcendental
#print axioms EvenBeta.normalized_joint
