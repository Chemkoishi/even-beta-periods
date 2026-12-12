/-
Research: Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
A two-map criterion for finite or infinite families. Only finitely many coordinates
need to be separated in each polynomial relation.
-/
import EvenBetaCore
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

noncomputable section
open MvPolynomial
namespace EvenBeta.Orbit

variable {ι : Type} {K : Type} [Field K] [Algebra K ℂ]

def point {R : Type} (t : R) (x : ι → R) : Option ι → R
  | none => t
  | some i => x i

/-- Every polynomial relation at u holds at v. -/
def preserves (K : Type) [Field K] [Algebra K ℂ] (u v : Option ι → ℂ) : Prop :=
  ∀ p : MvPolynomial (Option ι) K, aeval u p = 0 → aeval v p = 0

def Stable (K : Type) [Field K] [Algebra K ℂ] (s : ι → ℕ) (t : ℂ) (x : ι → ℂ) : Prop :=
  preserves K (point t x) (point (2*t) x) ∧
  preserves K (point t x) (point t (fun j => x j + t ^ s j))

variable {s : ι → ℕ} {t : ℂ} {x : ι → ℂ}

private theorem transport {u v : Option ι → ℂ} (h : preserves K u v)
    (f : Option ι → MvPolynomial (Option ι) K) :
    preserves K (fun i => aeval u (f i)) (fun i => aeval v (f i)) := by
  intro p hp
  rw [← comp_aeval_apply] at hp ⊢
  exact h _ hp

private theorem propagate (h : Stable K s t x) {b : ℂ} {y : ι → ℂ}
    (g : preserves K (point t x) (point b y)) :
    preserves K (point t x) (point (2*b) y) ∧
    preserves K (point t x) (point b (fun i => y i + b ^ s i)) := by
  have A (c : ℂ) (z : ι → ℂ) :
      (fun i => aeval (point c z) (point (2 * X none)
        (fun j => X (some j)) i : MvPolynomial (Option ι) K)) = point (2*c) z := by
    funext i
    cases i <;> simp [point]
  have B (c : ℂ) (z : ι → ℂ) :
      (fun i => aeval (point c z) (point (X none)
        (fun j => X (some j) + X none ^ s j) i : MvPolynomial (Option ι) K)) =
        point c (fun j => z j + c ^ s j) := by
    funext i
    cases i <;> simp [point]
  have ga := transport g (point (2 * X none) (fun j => X (some j)))
  have gb := transport g (point (X none) (fun j => X (some j) + X none ^ s j))
  rw [A, A] at ga
  rw [B, B] at gb
  exact ⟨fun p hp => ga p (h.1 p hp), fun p hp => gb p (h.2 p hp)⟩

private theorem interpolate {u : Option ι → ℂ} (f : Option ι → Polynomial ℂ)
    (v : ℂ → Option ι → ℂ) (ev : ∀ c i, (f i).eval c = v c i)
    (a : ℕ → ℂ) (ha : Function.Injective a)
    (h : ∀ n, preserves K u (v (a n))) : ∀ c, preserves K u (v c) := by
  intro c p hp
  let q : Polynomial ℂ := aeval f p
  have e (z : ℂ) : q.eval z = aeval (v z) p := by
    let g : Polynomial ℂ →ₐ[K] ℂ := (Polynomial.aeval z).restrictScalars K
    have e' : (fun i => g (f i)) = v z := by
      funext i
      change Polynomial.aeval z (f i) = _
      exact ev z i
    rw [← e', ← comp_aeval_apply]
    rfl
  have eq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective ha).mono
    rintro _ ⟨n, rfl⟩
    change q.eval (a n) = 0
    rw [e]
    exact h n p hp
  rw [← e, eq, Polynomial.eval_zero]

private theorem vary_base (h : Stable K s t x) {b : ℂ} (hb : b ≠ 0) {y : ι → ℂ}
    (g : preserves K (point t x) (point b y)) :
    ∀ c, preserves K (point t x) (point c y) := by
  apply interpolate (point Polynomial.X (fun j => Polynomial.C (y j))) _
    (by intro c i; cases i <;> simp [point]) (fun n => (2:ℂ)^n * b)
  · intro m n e
    have hp := mul_right_cancel₀ hb e
    have hr : (2:ℝ)^m = 2^n := by exact_mod_cast hp
    exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective hr
  · intro n
    induction n with
    | zero => simpa using g
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (propagate h ih).1

private theorem vary_shift (h : Stable K s t x) {b : ℂ} {y : ι → ℂ}
    (g : preserves K (point t x) (point b y)) :
    ∀ a : ℂ, preserves K (point t x) (point b (fun j => y j + a * b ^ s j)) := by
  apply interpolate (point (Polynomial.C b)
    (fun j => Polynomial.C (y j) + Polynomial.X * Polynomial.C (b ^ s j))) _
    (by intro a i; cases i <;> simp [point]) (fun n => (n : ℂ)) Nat.cast_injective
  intro n
  induction n with
  | zero => simpa using g
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (propagate h ih).2

private def Good (K : Type) [Field K] [Algebra K ℂ] (t : ℂ) (x y : ι → ℂ) : Prop :=
  ∀ b, preserves K (point t x) (point b y)

private def Direction (s : ι → ℕ) (G : (ι → ℂ) → Prop) (v : ι → ℂ) : Prop :=
  ∀ y, G y → ∀ (a b : ℂ), b ≠ 0 → G (fun j => y j + a * b ^ s j * v j)

private theorem isolate (hs : Function.Injective s) {G : (ι → ℂ) → Prop}
    (start : Direction s G (fun _ => 1)) (i : ι) (S : Finset ι) :
    ∃ v, Direction s G v ∧ v i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → v j = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_, start, one_ne_zero, by simp⟩
  | @insert k S _ ih =>
    obtain ⟨v, hv, hi, hz⟩ := ih
    by_cases hk : k = i
    · subst k
      exact ⟨v, hv, hi, fun j hj hji => hz j ((Finset.mem_insert.mp hj).resolve_left hji) hji⟩
    refine ⟨fun j => ((2:ℂ) ^ s j - 2 ^ s k) * v j, ?_, ?_, ?_⟩
    · intro y hy a b hb
      have h := hv _ (hv y hy a (2*b) (mul_ne_zero (by norm_num) hb)) (-a * 2 ^ s k) b hb
      convert h using 1
      funext j
      rw [mul_pow]
      ring
    · apply mul_ne_zero _ hi
      apply sub_ne_zero.mpr
      intro he
      have hr : (2:ℝ)^s i = 2^s k := by exact_mod_cast he
      exact hk (hs ((pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective hr)).symm
    · intro j hj hji
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simp
      · simp [hz j hj' hji]

private theorem match_finite (hs : Function.Injective s) (h : Stable K s t x)
    (ht : t ≠ 0) (z : ι → ℂ) (S : Finset ι) :
    ∃ y, Good K t x y ∧ ∀ j ∈ S, y j = z j := by
  classical
  have start : Direction s (Good K t x) (fun _ => 1) := by
    intro y hy a b hb
    simp only [mul_one]
    exact vary_base h hb (vary_shift h (hy b) a)
  induction S using Finset.induction_on with
  | empty => exact ⟨x, vary_base h ht (fun _ hp => hp), by simp⟩
  | @insert k S hk ih =>
    obtain ⟨y, hy, hyz⟩ := ih
    obtain ⟨v, hv, hn, hz⟩ := isolate hs start k S
    refine ⟨_, hv y hy ((z k - y k) / v k) 1 one_ne_zero, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [one_pow, mul_one, div_mul_cancel₀ _ hn]
      ring
    · have ne : j ≠ k := fun e => hk (e ▸ hj')
      simp [hz j hj' ne, hyz j hj']

/-- Two maps suffice even when the index type is infinite. This is an equivalence,
not a proof of stability for any specified period point. -/
theorem stable_iff (K : Type) [Field K] [Algebra K ℂ] (hs : Function.Injective s)
    (ht : t ≠ 0) (x : ι → ℂ) :
    Stable K s t x ↔ AlgebraicIndependent K (point t x) := by
  classical
  rw [algebraicIndependent_iff]
  constructor
  · intro h p hp
    apply MvPolynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
    apply MvPolynomial.funext
    intro z
    rw [map_zero, map_zero, eval_map]
    obtain ⟨y, hy, e⟩ := match_finite hs h ht (fun j => z (some j)) (Finset.eraseNone p.vars)
    have hz : aeval z p = aeval (point (z none) y) p := by
      apply eval₂Hom_congr' rfl _ rfl
      intro i hi _
      cases i with
      | none => rfl
      | some j => exact (e j (by simpa using hi)).symm
    exact hz.trans (hy _ _ hp)
  · intro h
    constructor <;> intro p hp <;> rw [h p hp, map_zero]

/-- The criterion for the full family, with the base coordinate left free. -/
theorem even_beta_stable_iff (K : Type) [Field K] [Algebra K ℂ] (ht : t ≠ 0) :
    Stable K (fun n : ℕ => 2*n+2) t (fun n => (family n : ℂ)) ↔
    AlgebraicIndependent K (point t (fun n => (family n : ℂ))) := by
  apply stable_iff _ _ ht
  intro i j he
  dsimp at he
  omega

end EvenBeta.Orbit

#print axioms EvenBeta.Orbit.stable_iff
#print axioms EvenBeta.Orbit.even_beta_stable_iff
