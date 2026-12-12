/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Direct passage from the depth-one formula to the two-point criterion.
-/
import QuarterTurn
import Mathlib.Analysis.Complex.IsIntegral

open OAI.NumberTheory.Transcendence
open scoped ComplexConjugate
noncomputable section
namespace EvenBeta

def ip : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
def iminus : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)

theorem ip_alg : ip.val ∈ qbar :=
  mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic

theorem iminus_alg : iminus.val ∈ qbar :=
  mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic.neg

theorem fourth_order (u : ℂˣ) (hu : u = ip ∨ u = iminus) : IsOfFinOrder u := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨4, by decide, Units.ext ?_⟩
  rcases hu with rfl | rfl
  · change Complex.I ^ 4 = 1
    rw [show 4 = 2*2 by decide, pow_mul, Complex.I_sq]
    norm_num
  · change (-Complex.I)^4 = 1
    rw [show 4 = 2*2 by decide, pow_mul, neg_sq, Complex.I_sq]
    norm_num

def SeriesLaw (L : ℕ → ℂˣ → ℂ) : Prop :=
  ∀ (x : ℂˣ), ‖(x : ℂ)‖ ≤ 1 → ∀ d : ℕ, 0 < d →
    HasSum (fun k : ℕ => (x : ℂ)^k / (k : ℂ)^(d+1)) (L d x)

theorem eval_ip {L : ℕ → ℂˣ → ℂ} (s : SeriesLaw L) (m : ℕ) :
    L (2*m+1) ip = z m :=
  (s ip (by change ‖Complex.I‖ ≤ 1; simp) (2*m+1) (by omega)).tsum_eq.symm

theorem eval_iminus {L : ℕ → ℂˣ → ℂ} (s : SeriesLaw L) (m : ℕ) :
    L (2*m+1) iminus = conj (z m) := by
  have h := s ip (by change ‖Complex.I‖ ≤ 1; simp) (2*m+1) (by omega)
  rw [eval_ip s] at h
  apply (s iminus (by change ‖-Complex.I‖ ≤ 1; simp) (2*m+1) (by omega)).unique
  simpa [ip, iminus, star_div₀, star_pow] using h.star

/-- Only the even weights of the velocity formula are used. -/
def EvenLaw (L : ℕ → ℂˣ → ℂ) (F E : IntermediateField qbar ℂ) : Prop :=
  ∀ n : ℕ, ∃ V : (ℂ ≃+* ℂ) → CDer,
    (∀ σ, F ≤ (V σ).constField) ∧ (∀ σ τ, E ≤ (V σ - V τ).constField) ∧
    ∀ (σ : ℂ ≃+* ℂ) (d : ℕ) (ξ η : ℂˣ), σ (ξ : ℂ) = (η : ℂ) →
      ξ.val ∈ qbar → IsOfFinOrder ξ →
      V σ (L d ξ) = if d+1 = 2*n+2 then
        2 * (d+1 : ℂ) * (L d η - (-1 : ℂ)^(d+1) * conj (L d η)) else 0

theorem twoPoint_of_evenLaw {L : ℕ → ℂˣ → ℂ} {F E : IntermediateField qbar ℂ}
    (s : SeriesLaw L) (h : EvenLaw L F E) : TwoPoint F E := by
  intro n
  obtain ⟨V, hone, hmzv, hv⟩ := h n
  let c : ℂ ≃+* ℂ := starRingAut
  have hp : c (ip : ℂ) = (iminus : ℂ) := Complex.conj_I
  have hm : c (iminus : ℂ) = (ip : ℂ) := by
    change conj (-Complex.I) = Complex.I
    simp
  refine ⟨V 1, V c, hone _, hone _, hmzv _ _, ?_⟩
  intro m _
  have a := hv 1 (2*m+1) ip ip rfl ip_alg (fourth_order _ (.inl rfl))
  have b := hv 1 (2*m+1) iminus iminus rfl iminus_alg (fourth_order _ (.inr rfl))
  have u := hv c (2*m+1) ip iminus hp ip_alg (fourth_order _ (.inl rfl))
  have v := hv c (2*m+1) iminus ip hm iminus_alg (fourth_order _ (.inr rfl))
  have eq : (2*m+1+1 = 2*n+2) ↔ m=n := by omega
  have pw : (-1 : ℂ)^(2*m+1+1) = 1 := by
    rw [show 2*m+1+1 = 2*(m+1) by omega, pow_mul]
    norm_num
  have ec : ((2*m+1 : ℕ) : ℂ)+1 = 2*(m : ℂ)+2 := by push_cast; ring
  simp only [eval_ip s, eval_iminus s, eq, pw, one_mul, ec, starRingEnd_self_apply] at a b u v
  have rev : (if m=n then 2 * (2*(m : ℂ)+2) * (conj (z m) - z m) else 0) =
      -response n m := by
    unfold response
    split <;> ring
  exact ⟨a, b.trans rev, u.trans rev, v⟩

theorem all_even_of_evenLaw {L : ℕ → ℂˣ → ℂ} {F E : IntermediateField qbar ℂ}
    (s : SeriesLaw L) (h : EvenLaw L F E) (k : ℕ) (hk : 0 < k) (he : Even k) :
    Transcendental ℚ (beta k) :=
  all_even_of_twoPoint (twoPoint_of_evenLaw s h) k hk he

end EvenBeta

#print axioms EvenBeta.eval_ip
#print axioms EvenBeta.eval_iminus
#print axioms EvenBeta.twoPoint_of_evenLaw
#print axioms EvenBeta.all_even_of_evenLaw
