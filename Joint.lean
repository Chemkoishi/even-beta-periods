/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Joint independence and the orbit condition from two explicit OpenAI/math inputs.
-/
import EvenBetaOne
import Orbit
import Mathlib.RingTheory.Algebraic.Integral

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace EvenBeta

def values : ℕ → ℂ := fun n => (family n : ℂ)
def combined : ℕ ⊕ (ℕ ⊕ Multi) → ℂ := Sum.elim values genS

private theorem gen_mem (hg : FreeGenerators) :
    Set.range generators ⊆ Set.range (algebraMap ↥(F1 ⊔ mzvField) ℂ) := by
  have hm : mzvAlgebra qbar ≤ mzvField.toSubalgebra := mzvField_le_iff_algebra.mp le_rfl
  rw [hg.2.2.1, Algebra.adjoin_le_iff] at hm
  intro z hz
  have hz' : z ∈ mzvField := hm hz
  have hi : mzvField ≤ F1 ⊔ mzvField := le_sup_right
  exact ⟨⟨z, hi hz'⟩, rfl⟩

theorem joint_square (hg : FreeGenerators)
    (hb : AlgebraicIndependent ↥(F1 ⊔ mzvField) values) :
    AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ (ℕ ⊕ Multi)) =>
      o.elim ((Real.pi : ℂ)^2) combined) := by
  let f : Option (ℕ ⊕ (ℕ ⊕ Multi)) → ℕ ⊕ Option (ℕ ⊕ Multi)
    | none => .inr none
    | some (.inl n) => .inl n
    | some (.inr j) => .inr (some j)
  have hi : Function.Injective f := by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [f]
  convert (hg.2.1.sumElim_of_tower (gen_mem hg) hb).comp f hi using 1
  funext i
  rcases i with _|(_|_) <;> rfl

theorem joint_pi (hg : FreeGenerators)
    (hb : AlgebraicIndependent ↥(F1 ⊔ mzvField) values) :
    AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ (ℕ ⊕ Multi)) =>
      o.elim (Real.pi : ℂ) combined) := by
  obtain ⟨h, ht⟩ := AlgebraicIndependent.option_iff.mp (joint_square hg hb)
  exact AlgebraicIndependent.option_iff.mpr ⟨h, fun e => ht (e.pow 2)⟩

theorem pi_odd_even (hg : FreeGenerators) (hd : DirichletOverOne) :
    AlgebraicIndependent ↥qbar (fun o : Option (ℕ ⊕ ℕ) =>
      o.elim (Real.pi : ℂ) (Sum.elim values (fun n : ℕ => riemannZeta (2*n+3)))) := by
  let f : Option (ℕ ⊕ ℕ) → Option (ℕ ⊕ (ℕ ⊕ Multi))
    | none => none
    | some (.inl n) => some (.inl n)
    | some (.inr n) => some (.inr (.inl n))
  have hi : Function.Injective f := by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [f]
  convert (joint_pi hg (bridge_mzv hd)).comp f hi using 1
  funext i
  rcases i with _|(_|_) <;> rfl

theorem two_pi_beta (hg : FreeGenerators) (hd : DirichletOverOne) :
    AlgebraicIndependent ↥qbar (Orbit.point (2 * (Real.pi : ℂ)) values) := by
  have h : AlgebraicIndependent ↥qbar
      (fun o : Option ℕ => o.elim (Real.pi : ℂ) values) := by
    convert (pi_odd_even hg hd).comp (Option.map Sum.inl)
      (Option.map_injective Sum.inl_injective) using 1
    funext i
    cases i <;> rfl
  obtain ⟨ha, ht⟩ := AlgebraicIndependent.option_iff.mp h
  have hn : Transcendental (Algebra.adjoin ↥qbar (Set.range values))
      (2 * (Real.pi : ℂ)) := by
    intro e
    apply ht
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)) _ e
    simpa using (isAlgebraic_natCast (R := Algebra.adjoin ↥qbar (Set.range values))
      (A := ℂ) 2)
  convert (ha.option_iff_transcendental _).mpr hn using 1
  funext i
  cases i <;> rfl

theorem period_stable (hg : FreeGenerators) (hd : DirichletOverOne) :
    Orbit.Stable ↥qbar (fun n : ℕ => 2*n+2) (2 * (Real.pi : ℂ)) values := by
  have ht : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (Orbit.even_beta_stable_iff ↥qbar ht).mpr (two_pi_beta hg hd)

end EvenBeta

#print axioms EvenBeta.joint_square
#print axioms EvenBeta.joint_pi
#print axioms EvenBeta.pi_odd_even
#print axioms EvenBeta.two_pi_beta
#print axioms EvenBeta.period_stable
