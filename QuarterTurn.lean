/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
A two-point criterion at i and -i, independent of the full character family.
-/
import RankTwo
import OAI.NumberTheory.Transcendence.Shared.CDer

open OAI.NumberTheory.Transcendence
open scoped ComplexConjugate
noncomputable section

namespace EvenBeta

def z (m : ℕ) : ℂ := polyI (2*m+2)

theorem quarter_difference (m : ℕ) :
    z m - conj (z m) = 2 * Complex.I * (family m : ℂ) := by
  have h : (z m).im = family m := polyI_im _ (by omega)
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, h]
  ring

theorem derivative_I (D : CDer) : D Complex.I = 0 := by
  have h := D.leibniz Complex.I Complex.I
  rw [Complex.I_mul_I, map_neg, D.map_one_eq_zero, neg_zero,
      smul_eq_mul, ← two_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))).resolve_left
    Complex.I_ne_zero

theorem derivative_difference (D : CDer) (m : ℕ) :
    D (z m) - D (conj (z m)) = 2 * Complex.I * D (family m : ℂ) := by
  have ht : D 2 = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, map_add, D.map_one_eq_zero, add_zero]
  rw [← map_sub, quarter_difference, D.leibniz, D.leibniz, derivative_I, ht]
  simp [smul_eq_mul]

/-- For weight n, only the earlier weights and the two fourth roots are needed. -/
def Separated (K : IntermediateField qbar ℂ) : Prop :=
  ∀ n : ℕ, ∃ D : CDer, K ≤ D.constField ∧
    D (z n) ≠ D (conj (z n)) ∧ ∀ m < n, D (z m) = D (conj (z m))

theorem independent_of_separated {K : IntermediateField qbar ℂ} (h : Separated K) :
    AlgebraicIndependent K (fun n => (family n : ℂ)) := by
  apply CDer.algebraicIndependent_of_triangular (fun i : ℕ => i)
  intro i
  obtain ⟨D, hc, hn, hp⟩ := h i
  refine ⟨D, hc, ?_, ?_⟩
  · intro e
    apply hn
    apply sub_eq_zero.mp
    rw [derivative_difference, e, mul_zero]
  · intro j hji hle
    have e := derivative_difference D j
    rw [hp j (lt_of_le_of_ne hle hji), sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

theorem transcendental_of_separated {K : IntermediateField qbar ℂ} (h : Separated K)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) := by
  apply all_even_of_independent _ s hs he
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  exact (independent_of_separated h).restrictScalars (algebraMap ℚ K).injective

/-- The predicted response at the fourth root i, restricted below the diagonal. -/
def response (n m : ℕ) : ℂ :=
  if m = n then 2 * (2*(m : ℂ)+2) * (z m - conj (z m)) else 0

theorem response_ne_zero (n : ℕ) : response n n ≠ 0 := by
  have hk : (2*(n : ℂ)+2) ≠ 0 := by
    exact_mod_cast (show 2*n+2 ≠ 0 by omega)
  have hb : (family n : ℂ) ≠ 0 := by exact_mod_cast family_ne_zero n
  rw [response, ite_eq_left rfl, quarter_difference]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hk)
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hb)

/-- Just two embeddings, the pair i,-i, and even weights up to the current one. -/
def TwoPoint (F E : IntermediateField qbar ℂ) : Prop :=
  ∀ n : ℕ, ∃ A B : CDer, F ≤ A.constField ∧ F ≤ B.constField ∧
    E ≤ (A-B).constField ∧ ∀ m ≤ n,
      A (z m) = response n m ∧ A (conj (z m)) = -response n m ∧
      B (z m) = -response n m ∧ B (conj (z m)) = response n m

theorem separated_of_twoPoint {F E : IntermediateField qbar ℂ} (h : TwoPoint F E) :
    Separated (F ⊔ E) := by
  intro n
  obtain ⟨A,B,ha,hb,he,values⟩ := h n
  refine ⟨A-B, sup_le ?_ he, ?_, ?_⟩
  · intro x hx
    change A x - B x = 0
    rw [CDer.mem_constField.mp (ha hx), CDer.mem_constField.mp (hb hx), sub_self]
  · obtain ⟨a,b,c,d⟩ := values n le_rfl
    change A (z n) - B (z n) ≠ A (conj (z n)) - B (conj (z n))
    rw [a,b,c,d, ← sub_ne_zero]
    convert mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) (response_ne_zero n) using 1
    ring
  · intro m hmn
    obtain ⟨a,b,c,d⟩ := values m hmn.le
    change A (z m) - B (z m) = A (conj (z m)) - B (conj (z m))
    rw [a,b,c,d, response, ite_eq_right hmn.ne]
    simp

theorem independent_of_twoPoint {F E : IntermediateField qbar ℂ} (h : TwoPoint F E) :
    AlgebraicIndependent ↥(F ⊔ E) (fun n => (family n : ℂ)) :=
  independent_of_separated (separated_of_twoPoint h)

theorem all_even_of_twoPoint {F E : IntermediateField qbar ℂ} (h : TwoPoint F E)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) :=
  transcendental_of_separated (separated_of_twoPoint h) s hs he

end EvenBeta

#print axioms EvenBeta.quarter_difference
#print axioms EvenBeta.derivative_difference
#print axioms EvenBeta.independent_of_separated
#print axioms EvenBeta.transcendental_of_separated
#print axioms EvenBeta.separated_of_twoPoint
#print axioms EvenBeta.independent_of_twoPoint
#print axioms EvenBeta.all_even_of_twoPoint
