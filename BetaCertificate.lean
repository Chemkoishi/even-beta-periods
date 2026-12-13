/-
Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Generic soundness for short modular certificates.
The analytic enclosures and concrete matrices are separate inputs.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open Finset
namespace EvenBeta

theorem short_vector_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : ℤ) (hQ : 0 < Q) (W B : ι → ι → ℤ) (x C : ι → ℤ)
    (hrec : ∀ i j, ∑ k, B i k * W k j = if j = i then Q else 0)
    (hx : ∀ j, |x j| ≤ C j)
    (hcost : ∀ i, ∑ j, |W i j| * C j < Q)
    (hmod : ∀ i, Q ∣ ∑ j, W i j * x j) :
    ∀ i, x i = 0 := by
  have hz (i : ι) : ∑ j, W i j * x j = 0 := by
    have hsmall : |∑ j, W i j * x j| < Q := by
      refine lt_of_le_of_lt ?_ (hcost i)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    by_contra hne
    exact (not_le.mpr hsmall) (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (hmod i)))
  intro i
  have he : Q * x i = 0 := by
    calc
      Q * x i = ∑ j, (∑ k, B i k * W k j) * x j := by
        simp [hrec, ite_mul]
      _ = ∑ k, B i k * ∑ j, W k j * x j := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hz]
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hQ)

theorem no_bounded_relation {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q H : ℤ) (hQ : 0 < Q) (u : ι → ℝ) (q : ι → ℤ)
    (hq : ∀ j, |(q j : ℝ) - (Q : ℝ) * u j| ≤ 1)
    (W B : Option ι → Option ι → ℤ)
    (hrec : ∀ i j, ∑ k, B i k * W k j = if j = i then Q else 0)
    (hw : ∀ i j, Q ∣ W i none * q j + W i (some j))
    (hcost : ∀ i, ∑ j : Option ι, |W i j| *
      (if j = none then (Fintype.card ι : ℤ) * H else H) < Q)
    (a₀ : ℤ) (a : ι → ℤ) (ha : ∀ j, |a j| ≤ H)
    (hrel : (a₀ : ℝ) + ∑ j, u j * (a j : ℝ) = 0) :
    a₀ = 0 ∧ ∀ j, a j = 0 := by
  let R : ℤ := Q * a₀ + ∑ j, q j * a j
  have hr : |R| ≤ (Fintype.card ι : ℤ) * H := by
    have he : (R : ℝ) = ∑ j, ((q j : ℝ) - (Q : ℝ) * u j) * (a j : ℝ) := by
      have hz : (Q : ℝ) * ((a₀ : ℝ) + ∑ j, u j * (a j : ℝ)) = (Q : ℝ) * 0 := by rw [hrel]
      rw [mul_add, Finset.mul_sum, mul_zero] at hz
      unfold R
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
      linarith only [hz]
    have hb : |(R : ℝ)| ≤ (Fintype.card ι : ℝ) * (H : ℝ) := by
      rw [he]
      calc
        _ ≤ ∑ j, |((q j : ℝ) - (Q : ℝ) * u j) * (a j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (H : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          have hc : |(a j : ℝ)| ≤ (H : ℝ) := by exact_mod_cast ha j
          exact (mul_le_mul_of_nonneg_right (hq j) (abs_nonneg _)).trans
            (by simpa only [one_mul] using hc)
        _ = _ := by simp [nsmul_eq_mul]
    exact_mod_cast hb
  let x : Option ι → ℤ := fun j => Option.elim j R a
  let C : Option ι → ℤ := fun j => if j = none then (Fintype.card ι : ℤ) * H else H
  have hx (j : Option ι) : |x j| ≤ C j := by
    cases j with
    | none => simpa [x, C] using hr
    | some j => simpa [x, C] using ha j
  have hm (i : Option ι) : Q ∣ ∑ j, W i j * x j := by
    rw [Fintype.sum_option]
    change Q ∣ W i none * (Q*a₀ + ∑ j, q j * a j) + ∑ j, W i (some j) * a j
    have ht : Q ∣ ∑ j, (W i none * q j + W i (some j)) * a j :=
      Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hw i j) _)
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib] at ht
    rw [mul_add, Finset.mul_sum, add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right Q a₀) _) ht
  have hz := short_vector_zero Q hQ W B x C hrec hx hcost hm
  have ha0 : ∀ j, a j = 0 := fun j => hz (some j)
  have hR : R = 0 := hz none
  have he : Q * a₀ = 0 := by simpa [R, ha0] using hR
  exact ⟨(mul_eq_zero.mp he).resolve_left (ne_of_gt hQ), ha0⟩

end EvenBeta
#print axioms EvenBeta.short_vector_zero
#print axioms EvenBeta.no_bounded_relation
