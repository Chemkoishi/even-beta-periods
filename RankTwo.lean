/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Algebraic lemmas for the rank-two argument in the research note.
-/
import EvenBetaCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset Polynomial
namespace EvenBeta

/-- Series on the unit circle at i, with the zero summand interpreted as 0. -/
def polyI (s : ℕ) : ℂ := ∑' k : ℕ, Complex.I^k / (k : ℂ)^s

theorem polyI_im (s : ℕ) (hs : 1 < s) : (polyI s).im = beta s := by
  have h : Summable (fun k : ℕ => Complex.I^k / (k : ℂ)^s) := by
    apply Summable.of_norm
    simpa [norm_div, norm_pow] using (Real.summable_one_div_nat_pow.mpr hs)
  have hg : Function.Injective (fun m : ℕ => 2*m+1) := by
    intro a b e
    dsimp at e
    omega
  have hi (k : ℕ) : (Complex.I^k / (k : ℂ)^s).im = (Complex.I^k).im / (k : ℝ)^s := by
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, div_eq_mul_inv]
  unfold polyI beta
  rw [Complex.im_tsum h, ← hg.tsum_eq]
  · apply tsum_congr
    intro m
    rw [hi, pow_succ, pow_mul, Complex.I_sq]
    rw [show (-1 : ℂ)^m = ((-1 : ℝ)^m : ℝ) by simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  · intro m hm
    by_contra hn
    have hm' : 2*(m/2)+1 ≠ m := fun e => hn ⟨_, e⟩
    apply hm
    change (Complex.I^m / (m : ℂ)^s).im = 0
    rw [hi, show m = 2*(m/2) by omega, pow_mul, Complex.I_sq]
    rw [show (-1 : ℂ)^(m/2) = ((-1 : ℝ)^(m/2) : ℝ) by simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]]
    rw [Complex.ofReal_im, zero_div]

/-- One upper-unipotent translation acting on the real off-diagonal coordinate. -/
def OneStep (x : ℝ) : Prop :=
  ∀ p : ℚ[X], aeval x p = 0 → aeval (x+1) p = 0

theorem iterate_step {x : ℝ} (h : OneStep x) (p : ℚ[X]) (hp : aeval x p = 0)
    (m : ℕ) : aeval (x + (m : ℝ)) p = 0 := by
  induction m generalizing p with
  | zero => simpa using hp
  | succ m ih =>
    have hq : aeval x (p.comp (X + 1)) = 0 := by
      rw [aeval_comp, map_add, aeval_X, map_one]
      exact h p hp
    have hh := ih (p.comp (X + 1)) hq
    rw [aeval_comp, map_add, aeval_X, map_one] at hh
    simpa only [Nat.cast_succ, add_assoc] using hh

/-- No transcendence input is used in this equivalence. -/
theorem oneStep_iff (x : ℝ) : OneStep x ↔ Transcendental ℚ x := by
  constructor
  · intro h
    rintro ⟨p, hp, hz⟩
    let f : ℕ → ℝ := fun m => x + m
    have hi : Function.Injective f := by
      intro a b hab
      exact Nat.cast_injective (add_left_cancel (show x + (a : ℝ) = x + (b : ℝ) from hab))
    have hzero : p.map (algebraMap ℚ ℝ) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective hi).mono
      rintro _ ⟨m, rfl⟩
      change (p.map (algebraMap ℚ ℝ)).eval (x + (m : ℝ)) = 0
      rw [eval_map_algebraMap]
      exact iterate_step h p hz m
    exact hp ((Polynomial.map_eq_zero_iff (algebraMap ℚ ℝ).injective).mp hzero)
  · intro ht p hp
    by_cases he : p = 0
    · rw [he, map_zero]
    · exact (ht ⟨p, he, hp⟩).elim


/-- Coefficient at distance n above the diagonal in exp(-a S) exp(a S). -/
theorem lower_block (a : ℚ) (n : ℕ) :
    (∑ k ∈ range (n+1), ((-a)^k / (k.factorial : ℚ)) *
      (a^(n-k) / ((n-k).factorial : ℚ))) = if n = 0 then 1 else 0 := by
  calc
    _ = ((-a + a)^n / (n.factorial : ℚ)) := by
      rw [add_pow, Finset.sum_div]
      apply sum_congr rfl
      intro k hk
      have e : (n.choose k : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
      have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hk' : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have hd : ((n-k).factorial : ℚ) ≠ 0 := by exact_mod_cast (n-k).factorial_ne_zero
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk' hd) hn, ← e]
      ring
    _ = _ := by
      cases n <;> simp

def block (z t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, z; 0, t]

theorem shear (b z t : ℂ) :
    block b 1 * block z t = block (z + b*t) t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem remove_real (q : ℚ) (x : ℝ) (t : ℂ) :
    block (-(q : ℂ)) 1 * block (q*t + Complex.I*x) t = block (Complex.I*x) t := by
  rw [shear]
  congr 1
  ring

theorem translate (x : ℝ) (t : ℂ) (ht : t ≠ 0) :
    block (Complex.I/t) 1 * block (Complex.I*x) t = block (Complex.I*((x+1 : ℝ) : ℂ)) t := by
  rw [shear, div_mul_cancel₀ _ ht]
  push_cast
  rw [mul_add, mul_one]

theorem nonsplit (n : ℕ) (q : ℚ) (t : ℝ) :
    Complex.I * (family n : ℂ) ≠ (q : ℂ) * t := by
  intro e
  have h := congrArg Complex.im e
  apply family_ne_zero n
  simpa [Complex.mul_im] using h

/-- A stable subspace with nonzero projection to every distinct weight is full. -/
theorem weight_space {ι : Type} [Fintype ι] (w : ι → ℚ) (hw : Function.Injective w)
    (W : Submodule ℚ (ι → ℚ))
    (stable : ∀ v ∈ W, (fun j => w j * v j) ∈ W)
    (hits : ∀ i, ∃ v ∈ W, v i ≠ 0) : W = ⊤ := by
  classical
  have isolate (i : ι) (s : Finset ι) :
      ∃ v ∈ W, v i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → v j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv, hi⟩ := hits i
      exact ⟨v, hv, hi, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨v, hv, hi, hz⟩ := ih
      by_cases ha : a = i
      · subst a
        exact ⟨v, hv, hi, fun j hj hji => hz j ((mem_insert.mp hj).resolve_left hji) hji⟩
      refine ⟨_, W.sub_mem (stable v hv) (W.smul_mem (w a) hv), ?_, ?_⟩
      · change w i * v i - w a * v i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hw.ne (Ne.symm ha))) hi
      · intro j hj hji
        change w j * v j - w a * v j = 0
        rcases mem_insert.mp hj with rfl | hjs
        · exact sub_self _
        · rw [hz j hjs hji, mul_zero, mul_zero, sub_self]
  choose v hv hn hz using fun i => isolate i univ
  refine top_unique ?_
  intro x _
  have e : x = ∑ i, (x i / v i i) • v i := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · exact (div_mul_cancel₀ _ (hn j)).symm
    · intro i _ hij
      simp [hz i j (mem_univ j) hij.symm]
    · simp
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (hv i)

theorem dimension {ι : Type} [Fintype ι] (w : ι → ℚ) (hw : Function.Injective w)
    (W : Submodule ℚ (ι → ℚ))
    (stable : ∀ v ∈ W, (fun j => w j * v j) ∈ W)
    (hits : ∀ i, ∃ v ∈ W, v i ≠ 0) :
    Module.finrank ℚ W + 1 = Fintype.card ι + 1 := by
  rw [weight_space w hw W stable hits]
  simp

end EvenBeta

#print axioms EvenBeta.polyI_im
#print axioms EvenBeta.oneStep_iff
#print axioms EvenBeta.lower_block
#print axioms EvenBeta.remove_real
#print axioms EvenBeta.translate
#print axioms EvenBeta.nonsplit
#print axioms EvenBeta.weight_space
#print axioms EvenBeta.dimension
