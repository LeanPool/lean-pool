/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.ContinuumStress
public import LeanPool.SchrodingerPoissonConvergence.Consistency

/-! # The slow current rate at both endpoints of a native C19 bond -/

@[expose] public section

namespace C19Madelung

open Complex C19SchrodingerPoisson LeanDirac C19Core.CoarseGraining
open Stage1Native.SharedAction
open LeanGauge.Matter (cross)
open scoped ComplexConjugate
noncomputable section

/-- The action matter force after removing the carrier term and converting
the leading acceleration into a slow envelope rate. -/
def normalizedNativeRate (e : ℝ) (A : Profile CubicSite)
    (V : CubicSite → ℝ) (i : CubicSite) : ℂ :=
  I * (psiForce infiniteC19 (matter e A) (regulator e V) i + 361 * e * A i) /
    (38 * (e : ℂ) ^ 2)

theorem normalizedNativeRate_eq {e : ℝ} (he : e ≠ 0) (A : Profile CubicSite)
    (V : CubicSite → ℝ) (i : CubicSite) (lap K P : ℂ)
    (hK : stencil infiniteC19 A i = (e : ℂ) * K)
    (hP : stencil infiniteC19 (fun j => V j * A j) i = (e : ℂ) * P) :
    normalizedNativeRate e A V i = envelopeRate (A i) lap (V i) +
      (I / 38) * (K - 12 * lap + (e : ℂ) * psiTail e (V i) (A i) K P) := by
  have he' : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  unfold normalizedNativeRate envelopeRate kinetic
  rw [psi_force_expansion _ _ _ _ _ _ _ hK hP]
  push_cast
  field_simp [he']
  ring

/-- The reciprocal χ row produces the Poisson source from the same matter
amplitude. This is the native force, including its nonlinear tail. -/
theorem live_regulator_residual (e : ℝ) (A : Profile CubicSite)
    (V : CubicSite → ℝ) (i : CubicSite) (lap K P U : ℂ)
    (hK : stencil infiniteC19 A i = (e : ℂ) * K)
    (hP : stencil infiniteC19 (fun j => V j * A j) i = (e : ℂ) * P)
    (hU : stencil infiniteC19 (fun j => (V j : ℂ)) i = (e : ℂ) * U) :
    chiForce infiniteC19 (matter e A) (regulator e V) i =
      (e : ℂ) ^ 2 * ((12 * lap - 19 * (normSq (A i) : ℂ)) +
        (U - 12 * lap) + (e : ℂ) * chiTail e (V i) (A i) K P) := by
  rw [chi_force_expansion _ _ _ _ _ _ _ _ hK hP hU]
  ring

theorem normalizedNativeRate_sample {ε : ℝ} (hε : ε ≠ 0) (A : Profile CubicSite)
    (V : CubicSite → ℝ) (sA : SpatialSample infiniteC19 ε A) (i : CubicSite) :
    let e := ε ^ 2
    let K := scaledStencil infiniteC19 e A i
    let P := scaledStencil infiniteC19 e (fun j => V j * A j) i
    ‖normalizedNativeRate e A V i - envelopeRate (A i) (sA.lap i) (V i)‖ ≤
      e / 38 * (sA.error + ‖psiTail e (V i) (A i) K P‖) := by
  intro e K P
  have he : e ≠ 0 := pow_ne_zero 2 hε
  have he₀ : 0 ≤ e := sq_nonneg ε
  rw [normalizedNativeRate_eq he _ _ _ _ K P (stencil_eq_scaled _ he _ _) (stencil_eq_scaled _ he
    _ _),
    add_sub_cancel_left, norm_mul, norm_div, norm_I]
  have ht : ‖K - 12 * sA.lap i‖ ≤ sA.error * e := sA.scaled_bound hε i
  have hsum := norm_add_le (K - 12 * sA.lap i) ((e : ℂ) * psiTail e (V i) (A i) K P)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg he₀] at hsum
  have hf : ‖(38 : ℂ)‖ = 38 := by norm_num
  rw [hf]
  calc
    _ ≤ (1 / 38) * (‖K - 12 * sA.lap i‖ + e * ‖psiTail e (V i) (A i) K P‖) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (1 / 38) * (sA.error * e + e * ‖psiTail e (V i) (A i) K P‖) :=
      mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (by norm_num)
    _ = _ := by ring

/-- At the carrier-normalized leading order, both endpoint rates enter.
The remainder uses the phase pairing of the same current as Stage 1. -/
theorem bondRate_add (x y dx dy rx ry : ℂ) :
    bondRate x y (dx + rx) (dy + ry) =
      bondRate x y dx dy + bondRate x y rx ry := by
  simp [bondRate, cross, Complex.mul_im]
  ring

theorem scaled_area_current (w : Profile CubicSite) (k : ℝ) (i : CubicSite) (d : C19Neighbor) :
    areaCurrent (fun j => (k : ℂ) * w j) i d = k ^ 2 * areaCurrent w i d := by
  simp [areaCurrent, cross, Complex.mul_re, Complex.mul_im]
  ring

/-- Slow directional current on an area-normalized profile. The two-endpoint
rate is the linear part of the same bond expansion as the exact native balance. -/
def directionalRate (a : Fin 3) (x dx : ℂ) (y dy : C19Neighbor → ℂ) : ℝ :=
  (∑ d, c19Weight d * (c19Coord a d : ℝ) * bondRate x (y d) dx (dy d)) / 12

/-- Exact linear and quadratic pieces of the same directional momentum used
by the live centered balance. -/
theorem directionalMomentum_increment (a : Fin 3) (w b : Profile CubicSite) (i : CubicSite) :
    361 * (directionalMomentum a (fun j => w j + b j) i - directionalMomentum a w i) =
      directionalRate a (w i) (b i)
          (fun d => w (infiniteC19.neighbor i d)) (fun d => b (infiniteC19.neighbor i d)) +
        361 * directionalMomentum a b i := by
  have hd (d : C19Neighbor) :
      (c19Coord a d : ℝ) * currentIncrement w b i d =
        (2 / 361) * (c19Weight d * (c19Coord a d : ℝ) *
          bondRate (w i) (w (infiniteC19.neighbor i d)) (b i) (b (infiniteC19.neighbor i d))) +
        (c19Coord a d : ℝ) * areaCurrent b i d := by
    unfold currentIncrement bondRate areaCurrent
    ring
  unfold directionalMomentum directionalRate
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, areaCurrent_add_sub, hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The exact live step uses this slow-current functional for the linear
part of the force correction. The quadratic term is retained explicitly. -/
theorem Launch.live_directionalRate_balance (u : Launch) (n : ℕ)
    (a : Fin 3) (i : CubicSite) :
    let w := u.driftArea n
    let b := u.forceAreaShift n
    361 * (directionalMomentum a (u.area (n + 2)) i - directionalMomentum a w i) =
      directionalRate a (w i) (b i)
        (fun d => w (infiniteC19.neighbor i d)) (fun d => b (infiniteC19.neighbor i d)) +
      361 * directionalMomentum a b i := by
  dsimp only
  rw [funext (u.area_next_eq_drift_add_force n)]
  exact directionalMomentum_increment a _ _ i

theorem c19_directional_average (a : Fin 3) (g : Fin 3 → ℝ) :
    (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) *
      (∑ b, (c19Coord b d : ℝ) * g b)) / 12 = g a := by
  have hm (b : Fin 3) :
      ∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * (c19Coord b d : ℝ) =
        if a = b then 12 else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (c19_second_moment_isotropic a b)
    simp only [c19SecondMoment, Int.cast_sum, Int.cast_mul, ← c19_weight_is_integer_weight] at h
    by_cases hab : a = b <;> simpa [hab] using h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hm, ite_mul, zero_mul]
  simp

end
end C19Madelung
