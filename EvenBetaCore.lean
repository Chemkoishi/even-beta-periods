/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
The reindexing proof generalizes OpenAI's DLIndex.catalan_hasSum from
MixedTate/Dirichlet/Index.lean (Apache-2.0, commit 0a7d702ba75db81ba09de7600adeefcd637588c1).
-/
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Analysis.Complex.Basic

noncomputable section
open OAI.NumberTheory.Transcendence.MixedTate

namespace EvenBeta

/-- The classical alternating series, used below only at positive even s. -/
def beta (s : ℕ) : ℝ := ∑' m : ℕ, (-1 : ℝ)^m / (2*m+1)^s

def family (n : ℕ) : ℝ := beta (2*n+2)

def idx (n : ℕ) : DLIndex where
  n := 2*n+2
  N := 4
  χ := DLIndex.four
  two_le := by omega
  positive := by decide
  prim := DLIndex.four_isPrimitive
  parity := by
    rw [DLIndex.four_neg_one, show 2*n+2-1 = 2*n+1 by omega, pow_succ, pow_mul]
    norm_num

theorem idx_injective : Function.Injective idx := by
  intro a b he
  have e : 2*a+2 = 2*b+2 := congrArg DLIndex.n he
  omega

theorem beta_hasSum (n : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℂ)^m / (2*m+1)^(2*n+2)) (idx n).val := by
  have hg : Function.Injective (fun m : ℕ => 2*m+1) := by
    intro a b e
    dsimp at e
    omega
  have h : HasSum (fun m : ℕ => ((ZMod.χ₄ m : ℤ) : ℂ) / (m : ℂ)^(2*n+2))
      (idx n).val := (idx n).hasSum
  rw [← hg.hasSum_iff] at h
  · convert h using 1
    ext m : 1
    rw [Function.comp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
      show (2*m+1)/2 = m by omega]
    push_cast
    rfl
  · intro m hm
    have hm' : 2*(m/2)+1 ≠ m := fun e => hm ⟨_, e⟩
    have he : m%2=0 := by omega
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left he, Int.cast_zero, zero_div]

theorem beta_eq (n : ℕ) : (idx n).val = (family n : ℂ) := by
  rw [← (beta_hasSum n).tsum_eq, family, beta, Complex.ofReal_tsum]
  push_cast
  rfl

theorem family_ne_zero (n : ℕ) : family n ≠ 0 := by
  intro h
  apply (idx n).val_ne_zero
  rw [beta_eq, h, Complex.ofReal_zero]

/-- Only the full upstream build supplies the input h. -/
theorem specializeFour (h : AlgebraicIndependent ℚ DLIndex.val) :
    AlgebraicIndependent ℚ family := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  change AlgebraicIndependent ℚ (fun n => (family n : ℂ))
  have he : (fun n => (family n : ℂ)) = DLIndex.val ∘ idx :=
    funext fun n => (beta_eq n).symm
  rw [he]
  exact h.comp idx idx_injective

theorem from_field {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    (h : AlgebraicIndependent K DLIndex.val) : AlgebraicIndependent ℚ family :=
  specializeFour (h.restrictScalars (algebraMap ℚ K).injective)

theorem all_even_of_independent (h : AlgebraicIndependent ℚ family)
    (s : ℕ) (hs : 0 < s) (he : Even s) : Transcendental ℚ (beta s) := by
  obtain ⟨a, ha⟩ := he
  have eq : beta s = family (a-1) := by
    unfold family
    rw [show 2*(a-1)+2 = s by omega]
  rw [eq]
  exact h.transcendental _

theorem reduction {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    (h : AlgebraicIndependent K DLIndex.val) (s : ℕ) (hs : 0 < s) (he : Even s) :
    Transcendental ℚ (beta s) :=
  all_even_of_independent (from_field h) s hs he

end EvenBeta

#print axioms EvenBeta.reduction

#print axioms EvenBeta.from_field
#print axioms EvenBeta.beta_eq
#print axioms EvenBeta.specializeFour
#print axioms EvenBeta.all_even_of_independent
