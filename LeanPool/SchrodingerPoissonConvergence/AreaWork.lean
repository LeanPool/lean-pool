/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.BondEstimates

/-! # The reciprocal C19 area contribution to native relative work -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset LeanDirac Stage1Native.SharedAction
noncomputable section

/-- Exact exterior-area contributions to the two error rows. The matter
    row has already put the free stiffness in its linear propagator. -/
def areaForceDifference (p b u v : Profile CubicSite) : Profile CubicSite × Profile CubicSite :=
  let c := fun i => 19 + b i
  let q := fun i => p i + u i
  let d := fun i => c i + v i
  let old := stencil infiniteC19 (fun i => c i * p i)
  let new := stencil infiniteC19 (fun i => d i * q i)
  (fun i => star (d i) * new i / 361 - star (c i) * old i / 361 - stencil infiniteC19 u i,
   fun i => star (q i) * new i / 361 - star (p i) * old i / 361)

private def productCorrection (p b u v : Profile CubicSite) : Profile CubicSite :=
  stencil infiniteC19 (fun i => b i * u i) +
  stencil infiniteC19 (fun i => p i * v i) +
  stencil infiniteC19 (fun i => u i * v i)

/-- This split is an identity on the native nonlinear sources, via the
    exact action-derived force formulas for both fields. -/
theorem native_source_difference_area_split (p b u v : Profile CubicSite) (i : CubicSite) :
    let c := fun j => 19 + b j
    let q := fun j => p j + u j
    let d := fun j => c j + v j
    let localψ := fun (a e : ℂ) =>
      -((Complex.normSq a + Complex.normSq e : ℝ) : ℂ) * a + 361 * a
    let localχ := fun (a e : ℂ) =>
      -((Complex.normSq a + C19Core.CoarseGraining.calibrationWell (Complex.normSq e) : ℝ) : ℂ) * e
    matterSource q d i - matterSource p c i =
      localψ (q i) (d i) - localψ (p i) (c i) + (areaForceDifference p b u v).1 i ∧
    regulatorSource q d i - regulatorSource p c i =
      localχ (q i) (d i) - localχ (p i) (c i) + (areaForceDifference p b u v).2 i := by
  dsimp only
  constructor
  · rw [matterSource, matterSource, psiForce_explicit, psiForce_explicit, matterFree, matterFree]
    have he := stencil_add infiniteC19 p u i
    unfold areaForceDifference
    dsimp only
    rw [he]
    ring
  · rw [regulatorSource, regulatorSource, chiForce_explicit, chiForce_explicit]
    unfold areaForceDifference
    dsimp only
    ring

private theorem areaForceDifference_rows (p b u v : Profile CubicSite) :
    let W := productCorrection p b u v
    let S := stencil infiniteC19 (fun i => (19 + b i) * p i)
    let Du := stencil infiniteC19 u
    (areaForceDifference p b u v).1 =
      (fun i => star (b i + v i) * Du i / 19) +
      (fun i => star (19 + b i + v i) * W i / 361) +
      (fun i => star (v i) * S i / 361) ∧
    (areaForceDifference p b u v).2 =
      (fun i => star (p i + u i) * (19 * Du i + W i) / 361) +
      (fun i => star (u i) * S i / 361) := by
  let c := fun i : CubicSite => (19 : ℂ) + b i
  have hexp : (fun i => (c i + v i) * (p i + u i)) =
      fun i => ((((c i * p i + 19 * u i) + b i * u i) + p i * v i) + u i * v i) := by
    funext i
    dsimp [c]
    ring
  have hd (i : CubicSite) :
      stencil infiniteC19 (fun j => (c j + v j) * (p j + u j)) i =
      stencil infiniteC19 (fun j => c j * p j) i + 19 * stencil infiniteC19 u i +
        productCorrection p b u v i := by
    rw [hexp, stencil_add, stencil_add, stencil_add, stencil_add, stencil_scale]
    simp only [productCorrection, Pi.add_apply]
    ring
  dsimp only
  constructor
  · funext i
    change star (c i + v i) * stencil infiniteC19 (fun j => (c j + v j) * (p j + u j)) i / 361 -
      star (c i) * stencil infiniteC19 (fun j => c j * p j) i / 361 - stencil infiniteC19 u i = _
    rw [hd]
    simp only [Pi.add_apply, c, star_add, star_ofNat]
    ring
  · funext i
    change star (p i + u i) * stencil infiniteC19 (fun j => (c j + v j) * (p j + u j)) i / 361 -
      star (p i) * stencil infiniteC19 (fun j => c j * p j) i / 361 = _
    rw [hd]
    simp only [Pi.add_apply, c, star_add]
    ring

/-- All nonlinear C19 exterior-area force differences are of order
    weak-field amplitude times error norm. Both rows use the same
    live area, including the product of the two errors. -/
theorem reciprocal_area_force_bounds (p b u v : Profile CubicSite) {P K : ℝ}
    (hP : 0 < P) (hP₁ : P ≤ 1) (hK : 0 < K)
    (hp : ∀ i, ‖p i‖ ≤ P) (hb : ∀ i, ‖b i‖ ≤ P)
    (hu : ∀ i, ‖u i‖ ≤ P) (hv : ∀ i, ‖v i‖ ≤ P)
    (hdp : BondBound 3 p P) (hdb : BondBound 3 b P)
    (hdu : BondBound 2 u K) (hdv : BondBound 2 v K)
    (hu₆ : SpatialBound 6 u K) (hv₆ : SpatialBound 6 v K)
    (hS : SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) P) :
    SpatialBound 2 (areaForceDifference p b u v).1 (22 * P * K) ∧
    SpatialBound 2 (areaForceDifference p b u v).2 (7 * P * K) := by
  let W := productCorrection p b u v
  let S := stencil infiniteC19 (fun i => (19 + b i) * p i)
  let Du := stencil infiniteC19 u
  have bx := stencil_bound_of_bonds (bond_product_mixed hP hK hb hdb hdu hu₆)
  have px := stencil_bound_of_bonds (bond_product_mixed hP hK hp hdp hdv hv₆)
  have vx := stencil_bound_of_bonds (bond_product_bounded hP.le hu hv hdu hdv)
  have hW : SpatialBound 2 W (288 * P * K) :=
    ((bx.add_sq px).add_sq vx).mono (by
      rw [show 48 * (2 * P * K) + 48 * (2 * P * K) + 48 * (2 * P * K) = 288 * P * K by ring])
  have hDu : SpatialBound 2 Du (48 * K) := stencil_bound_of_bonds hdu
  have hmul (f : Profile CubicSite) (h : SpatialBound 6 f K) :
      SpatialBound 2 (fun i => star (f i) * S i / 361) (P * K / 361) := by
    have hf : SpatialBound 6 (fun i => star (f i)) K := by
      simpa only [SpatialBound, norm_star] using h
    have hh := (hS.mul_three_six hP hK hf).div_real (show 0 < (361 : ℝ) by norm_num)
    have hcast : ((361 : ℝ) : ℂ) = 361 := by norm_num
    rw [hcast] at hh
    change SpatialBound 2 (fun i => S i * star (f i) / 361) _ at hh
    simp only [mul_comm (S _) (star (f _))] at hh
    exact hh
  have hψ₁ := (SpatialBound.mul_bounded_left (show 0 ≤ 2 * P by positivity)
    (f := fun i => star (b i + v i)) (fun i => by
      rw [norm_star, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hb i) (hv i))) hDu).div_real
      (show 0 < (19 : ℝ) by norm_num)
  have hψ₂ := (SpatialBound.mul_bounded_left (show 0 ≤ 19 + 2 * P by positivity)
    (f := fun i => star (19 + b i + v i)) (fun i => by
      rw [norm_star, two_mul]
      have hh := norm_add_le (19 + b i) (v i)
      have hg := norm_add_le (19 : ℂ) (b i)
      rw [show ‖(19 : ℂ)‖ = 19 by norm_num] at hg
      linarith only [hh, hg, hb i, hv i]) hW).div_real (show 0 < (361 : ℝ) by norm_num)
  have hχ₁ := (SpatialBound.mul_bounded_left (show 0 ≤ 2 * P by positivity)
    (f := fun i => star (p i + u i)) (fun i => by
      rw [norm_star, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hp i) (hu i)))
    ((hDu.mul_const 19).add_sq hW)).div_real (show 0 < (361 : ℝ) by norm_num)
  obtain ⟨hψ, hχ⟩ := areaForceDifference_rows p b u v
  have hPK : 0 ≤ P * K := mul_nonneg hP.le hK.le
  have hsmall := mul_nonneg (sub_nonneg.mpr hP₁) hPK
  constructor
  · rw [hψ]
    exact ((hψ₁.add_sq hψ₂).add_sq (hmul v hv₆)).mono (by nlinarith only [hsmall, hPK])
  · rw [hχ]
    have hh := hχ₁.add_sq (hmul u hu₆)
    rw [show ‖(19 : ℂ)‖ = 19 by norm_num] at hh
    exact hh.mono (by nlinarith only [hsmall, hPK])

/-- The error norms used in the exterior-area test follow from the same
    native bond energies and quiet far-field limits, without an ℓ²
    hypothesis on either error. -/
theorem reciprocal_area_force_from_energy (p b u v : Profile CubicSite) {P K : ℝ}
    (hP : 0 < P) (hP₁ : P ≤ 1) (hK : 0 < K) (hKP : K ≤ P)
    (hp : ∀ i, ‖p i‖ ≤ P) (hb : ∀ i, ‖b i‖ ≤ P)
    (hdp : BondBound 3 p P) (hdb : BondBound 3 b P)
    (hS : SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) P)
    (hfaru : Filter.Tendsto u Filter.cofinite (nhds 0))
    (hfarv : Filter.Tendsto v Filter.cofinite (nhds 0))
    (hu : Summable (fun i => bondPair infiniteC19 u u i))
    (hv : Summable (fun i => bondPair infiniteC19 v v i))
    (hU : (∑' i, bondPair infiniteC19 u u i) ≤ (K / 3) ^ 2)
    (hV : (∑' i, bondPair infiniteC19 v v i) ≤ (K / 3) ^ 2) :
    SpatialBound 2 (areaForceDifference p b u v).1 (22 * P * K) ∧
    SpatialBound 2 (areaForceDifference p b u v).2 (7 * P * K) := by
  have hK₃ : 0 ≤ K / 3 := by positivity
  have hK₁ : K / 3 ≤ K := by linarith only [hK]
  have hu₆ : SpatialBound 6 u K := (sixth_bound_from_energy hK₃ hfaru hu hU).mono (by linarith)
  have hv₆ : SpatialBound 6 v K := (sixth_bound_from_energy hK₃ hfarv hv hV).mono (by linarith)
  apply reciprocal_area_force_bounds p b u v hP hP₁ hK hp hb
    (fun i => (hu₆.site_le (by decide) i).trans hKP)
    (fun i => (hv₆.site_le (by decide) i).trans hKP) hdp hdb
    (fun d => (bond_bound_from_energy hK₃ hu hU d).mono hK₁)
    (fun d => (bond_bound_from_energy hK₃ hv hV d).mono hK₁) hu₆ hv₆ hS

/-- The test direction in the exact link-energy identity uses the
    preceding and following adjusted increments. -/
theorem rotating_work_test_bound (z : ℂ) (hz : Complex.normSq z = 1)
    (old now next : Profile CubicSite) {J : ℝ}
    (hb : SpatialBound 2 (fun i => now i - z * old i) J)
    (hf : SpatialBound 2 (fun i => next i - z * now i) J) :
    SpatialBound 2 (rotatingTest z old now next) (2 * J) := by
  rw [two_mul]
  exact SpatialBound.sq_of_norm_add hf hb (rotating_test_norm z hz old now next)

/-- The exterior-area contribution in the two-row energy law is summed
    in absolute value over the entire lattice and slow-time interval. -/
theorem reciprocal_area_work_slow_time (p b u v testψ testχ : ℕ → Profile CubicSite)
    {h eps M K T : ℝ} {N : ℕ}
    (hM : 0 ≤ M)
    (hT : (N : ℝ) * h * eps ^ 2 ≤ T)
    (hbound : ∀ n < N,
      SpatialBound 2 (areaForceDifference (p n) (b n) (u n) (v n)).1 (22 * (eps ^ 2 * M) * K) ∧
      SpatialBound 2 (areaForceDifference (p n) (b n) (u n) (v n)).2 (7 * (eps ^ 2 * M) * K))
    (htest : ∀ n < N, SpatialBound 2 (testψ n) (2 * h * K) ∧
      SpatialBound 2 (testχ n) (2 * h * K)) :
    let work := fun n i =>
      realPair (testψ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).1 i) +
      realPair (testχ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).2 i)
    (∀ n < N, Summable (fun i => |work n i|)) ∧
      (∑ n ∈ range N, ∑' i, |work n i|) ≤ 58 * M * T * K ^ 2 := by
  let work := fun n i =>
    realPair (testψ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).1 i) +
    realPair (testχ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).2 i)
  have hs (n : ℕ) (hn : n < N) :
      Summable (fun i => |work n i|) ∧ (∑' i, |work n i|) ≤ 58 * h * eps ^ 2 * M * K ^ 2 := by
    have hψ := (htest n hn).1.abs_pair_sum (hbound n hn).1
    have hχ := (htest n hn).2.abs_pair_sum (hbound n hn).2
    have h (s : Finset CubicSite) : ∑ i ∈ s, |work n i| ≤ 58 * h * eps ^ 2 * M * K ^ 2 := by
      have hs := sum_le_sum (s := s) fun i _ => abs_add_le
        (realPair (testψ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).1 i))
        (realPair (testχ n i) ((areaForceDifference (p n) (b n) (u n) (v n)).2 i))
      simp only [sum_add_distrib] at hs
      refine hs.trans ?_
      calc
        _ ≤ (2 * h * K) * (22 * (eps ^ 2 * M) * K) + (2 * h * K) * (7 * (eps ^ 2 * M) * K) :=
          add_le_add ((hψ.1.sum_le_tsum s fun _ _ => abs_nonneg _).trans hψ.2)
            ((hχ.1.sum_le_tsum s fun _ _ => abs_nonneg _).trans hχ.2)
        _ = _ := by ring
    exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h, Real.tsum_le_of_sum_le (fun _ =>
      abs_nonneg _) h⟩
  refine ⟨fun n hn => (hs n hn).1, ?_⟩
  change (∑ n ∈ range N, ∑' i, |work n i|) ≤ _
  calc
    _ ≤ ∑ _ ∈ range N, 58 * h * eps ^ 2 * M * K ^ 2 :=
      sum_le_sum fun n hn => (hs n (mem_range.mp hn)).2
    _ = ((N : ℝ) * h * eps ^ 2) * (58 * M * K ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ T * (58 * M * K ^ 2) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by ring

end
end C19SchrodingerPoisson
