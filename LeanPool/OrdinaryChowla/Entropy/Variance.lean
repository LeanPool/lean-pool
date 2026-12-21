/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the information estimates over incidences

We prove the quadratic estimate by testing against a nonnegative scalar.
This gives the square root in the off-diagonal bound even for zero total
information, without dividing by any conditional probability.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

variable {B D V Ω : Type*} [Fintype D] [Fintype Ω] [Fintype V] [Fintype B]

/-- Weighted mass of all incidences. Public labels have unnormalized
conditional weights, so their probability is the sum over their fibre. -/
def totalWeight (p : B → Ω → ℝ) (w : B → V → D → ℝ) : ℝ :=
  ∑ b, ∑ v, rowMass (w b v) * ∑ i, p b i

/-- Integrated squared error of a single prediction per position. -/
def mse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x y : B → V → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * rowMass (w b v) * (x b v i - y b v i) ^ 2

/-- Integrated squared error before averaging the predictions of incident rows. -/
def rowMse (p : B → Ω → ℝ) (w : B → V → D → ℝ) (x : B → V → Ω → ℝ)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ i, p b i * ∑ d, w b v d * (x b v i - a b v d i) ^ 2

/-- Posterior average, at each public label, position and sample. -/
def predict (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) (b : B) (v : V) (i : Ω) : ℝ :=
  blend (w b v) fun d => a b v d i

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}

theorem mse_triangle (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x y z : B → V → Ω → ℝ) :
    √(mse p w x z) ≤ √(mse p w x y) + √(mse p w y z) := by
  let u (s : B × V × Ω) := p s.1 s.2.2 * rowMass (w s.1 s.2.1)
  have hu (s : B × V × Ω) : 0 ≤ u s := mul_nonneg (hp _ _) (rowMass_nonneg (hw _ _))
  simpa only [u, Fintype.sum_prod_type, mse] using
    (sqrt_weighted_triangle hu (fun s => x s.1 s.2.1 s.2.2) (fun s => y s.1 s.2.1 s.2.2)
      (fun s => z s.1 s.2.1 s.2.2))

theorem mse_predict_le (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (x : B → V → Ω → ℝ) (a : B → V → D → Ω → ℝ) :
    mse p w x (predict w a) ≤ rowMse p w x a := by
  refine sum_le_sum fun b _ => sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rowMass_mul_blend_sq_le (hw b v) (fun d => a b v d i) (x b v i)) (hp b i)

omit [Fintype B] [Fintype V] in
private theorem row_product_expansion (p : Ω → ℝ) {w : D → ℝ}
    (hw : ∀ d, 0 ≤ w d) (a c : D → Ω → ℝ) (t : ℝ) :
    2 * t * (∑ i, p i * rowMass w *
         (blend w (fun d => a d i) - blend w (fun d => c d i)) ^ 2) =
      ∑ d, ∑ e, w d * post w e * (2 * t * ∑ i, p i * (a d i - c d i) * (a e i - c e i)) := by
  calc
    _ = ∑ i, ∑ d, ∑ e, w d * post w e *
        (2 * t * (p i * (a d i - c d i) * (a e i - c e i))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc (p i), rowMass_mul_blend_sub_sq hw]
      simp only [mul_sum]
      exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      simp only [mul_sum]

omit [Fintype B] [Fintype V] [Fintype Ω] in
theorem sum_pair_mass {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (∑ d, ∑ e, w d * post w e) = rowMass w := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  change (∑ e, rowMass w * post w e) = _
  simp only [rowMass_mul_post hw]
  rfl

/-- One ordered pair of rows. Only a distinct pair incurs an information
loss, and only a coincident pair incurs a posterior loss. -/
private theorem pair_bound [DecidableEq D] {w : V → D → ℝ} {β μ I σ τ : ℝ}
    (d e : D) (u : V → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v, post (w v) e ≤ β)
    (hμ : 0 ≤ μ) (hover : d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ)
    (hI : 0 ≤ I) (hτ : 0 ≤ τ)
    (hdiag : d = e → ∀ v, u v ≤ σ + τ)
    (hoff : d ≠ e → ∀ v, u v ≤ σ + 2 * I) :
    (∑ v, w v d * post (w v) e * u v) ≤
      2 * (μ * I) + (if e = d then β * τ * ∑ v, w v d else 0) +
        σ * (∑ v, w v d * post (w v) e) := by
  let W := ∑ v, w v d * post (w v) e
  have hbound (s : ℝ) (hs : ∀ v, u v ≤ σ + s) :
      (∑ v, w v d * post (w v) e * u v) ≤ (σ + s) * W := by
    unfold W
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_comm (σ + s)]
    exact mul_le_mul_of_nonneg_left (hs v) (mul_nonneg (hw _ _) (post_nonneg (hw _) _))
  by_cases h : d = e
  · rw [ite_eq_left h.symm]
    have hW : W ≤ β * ∑ v, w v d := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [mul_comm β]
      exact mul_le_mul_of_nonneg_left (hβ v) (hw v d)
    apply le_trans (hbound τ (hdiag h))
    unfold W at *
    linarith only [mul_le_mul_of_nonneg_left hW hτ, mul_nonneg hμ hI]
  · rw [ite_eq_right (Ne.symm h), add_zero]
    apply le_trans (hbound (2 * I) (hoff h))
    unfold W
    linarith only [mul_le_mul_of_nonneg_right (hover h) hI]

private theorem sum_pairs_bound {w : V → D → ℝ} {μ : D → ℝ} {I : D → D → ℝ}
    {β σ τ : ℝ} (u : V → D → D → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (hτ : 0 ≤ τ)
    (hdiag : ∀ v d, u v d d ≤ σ + τ)
    (hoff : ∀ d e, d ≠ e → ∀ v, u v d e ≤ σ + 2 * I d e) :
    (∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e) ≤
      2 * (∑ d, ∑ e, μ d * I d e) + (σ + β * τ) * (∑ v, rowMass (w v)) := by
  classical
  have hs (d e : D) := pair_bound d e (fun v => u v d e)
    hw (fun v => hβ v e) (hμ d) (hover d e) (hI d e) hτ
    (fun h v => by subst e; exact hdiag v d) (hoff d e)
  have hswap (f : V → D → D → ℝ) :
      (∑ v, ∑ d, ∑ e, f v d e) = ∑ d, ∑ e, ∑ v, f v d e := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  have hM : (∑ d, ∑ e, ∑ v, w v d * post (w v) e) = ∑ v, rowMass (w v) := by
    rw [← hswap (fun v d e => w v d * post (w v) e)]
    exact sum_congr rfl fun v _ => sum_pair_mass (hw v)
  have hW : (∑ d, ∑ v, w v d) = ∑ v, rowMass (w v) := sum_comm
  rw [hswap (fun v d e => w v d * post (w v) e * u v d e)]
  refine le_trans (sum_le_sum fun d _ => sum_le_sum fun e _ => hs d e) ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rw [hM, hW]
  exact le_of_eq (by ring)

private theorem local_bound {p : Ω → ℝ} {w : V → D → ℝ} {a c : V → D → Ω → ℝ}
    {μ : D → ℝ} {I : D → D → ℝ} {β t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ v j, 0 ≤ w v j) (hβ : ∀ v e, post (w v) e ≤ β)
    (hμ : ∀ d, 0 ≤ μ d)
    (hover : ∀ d e, d ≠ e → (∑ v, w v d * post (w v) e) ≤ μ d)
    (hI : ∀ d e, 0 ≤ I d e) (ht : 0 ≤ t)
    (hdiag : ∀ v d i, |a v d i - c v d i| ≤ 2)
    (hoff : ∀ d e, d ≠ e → ∀ v,
      2 * t * (∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)) ≤
        4 * t ^ 2 * (∑ i, p i) + 2 * I d e) :
    2 * t * (∑ v, ∑ i, p i * rowMass (w v) *
      (blend (w v) (fun d => a v d i) - blend (w v) (fun d => c v d i)) ^ 2) ≤
        2 * (∑ d, ∑ e, μ d * I d e) +
          (4 * t ^ 2 + 8 * t * β) * (∑ v, rowMass (w v) * ∑ i, p i) := by
  let u (v : V) (d e : D) := 2 * t * ∑ i, p i * (a v d i - c v d i) * (a v e i - c v e i)
  have hm : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp i
  have hD (v : V) (d : D) : u v d d ≤ 4 * t ^ 2 * (∑ i, p i) + 8 * t * ∑ i, p i := by
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hm))
    unfold u
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hs : (a v d i - c v d i) ^ 2 ≤ 2 ^ 2 :=
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdiag v d i) 2
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ht (hp i))]
  rw [mul_sum]
  calc
    _ = ∑ v, ∑ d, ∑ e, w v d * post (w v) e * u v d e :=
      sum_congr rfl fun v _ => row_product_expansion p (hw v) (a v) (c v) t
    _ ≤ _ := by
      refine le_trans (sum_pairs_bound u hw hβ hμ hover hI
        (mul_nonneg (by positivity) hm) hD hoff) ?_
      rw [← sum_mul]
      exact le_of_eq (by ring)

/-- Optimizing the auxiliary scalar yields a variance bound with a
square-root information term. Taking one more root gives the error bound. -/
private theorem sqrt_variance_bound {E β J : ℝ} (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 ≤ t → 2 * t * E ≤ 2 * J + (4 * t ^ 2 + 8 * t * β)) :
    √E ≤ 2 * √β + √(√(8 * J)) := by
  have hvar : E ≤ 4 * β + √(8 * J) := by
    by_cases hm : E ≤ 4 * β
    · exact hm.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have ht := h ((E - 4 * β) / 4) (div_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (by norm_num))
    have hs : (E - 4 * β) ^ 2 ≤ 8 * J := by linarith only [ht]
    linarith only [Real.le_sqrt_of_sq_le hs]
  rw [Real.sqrt_le_left (by positivity), add_sq, mul_pow, Real.sq_sqrt hβ,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith only [hvar, mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg (√(8 * J)))]

/-- A contraction from the conditional covariance bounds. No independence of the
messages or of the target is required. -/
theorem contraction_of_pairs {x : B → V → Ω → ℝ} {a c : B → V → D → Ω → ℝ}
    {μ : B → D → ℝ} {I : B → D → D → ℝ} {β J : ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : totalWeight p w ≤ 1) (hb : 0 ≤ β)
    (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hI : ∀ b d e, 0 ≤ I b d e)
    (hJ : (∑ b, ∑ d, ∑ e, μ b d * I b d e) ≤ J)
    (hdiag : ∀ b v d i, |a b v d i - c b v d i| ≤ 2)
    (hoff : ∀ b d e, d ≠ e → ∀ v t, 0 ≤ t →
        2 * t * (∑ i, p b i * (a b v d i - c b v d i) * (a b v e i - c b v e i)) ≤
          4 * t ^ 2 * (∑ i, p b i) + 2 * I b d e) :
    √(mse p w x (predict w c)) ≤ √(rowMse p w x a) + 2*√β + √(√(8 * J)) := by
  rw [add_assoc]
  refine le_trans (mse_triangle hp hw x (predict w a) (predict w c))
    (add_le_add (Real.sqrt_le_sqrt (mse_predict_le hp hw x a)) (sqrt_variance_bound hb ?_))
  intro t ht
  unfold mse predict
  rw [mul_sum]
  have hl (b : B) := local_bound (hp b) (hw b) (hβ b) (hμ b) (hover b) (hI b) ht
    (hdiag b) (fun d e h v => hoff b d e h v t ht)
  refine le_trans (sum_le_sum fun b _ => hl b) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num))
    (mul_le_of_le_one_right (by positivity) hmass)

end Chowla.Entropy
