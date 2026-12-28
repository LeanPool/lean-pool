/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ForceCentering
public import LeanPool.SchrodingerPoissonConvergence.GlobalWork

/-! # Summation by parts and spatial bounds for a live link -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native.SharedAction
noncomputable section

namespace SpatialBound

theorem of_site_norm_le {p : ℕ} {f g : Profile CubicSite} {A : ℝ}
    (hg : SpatialBound p g A) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : SpatialBound p f A :=
  ⟨hg.1, fun s => (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) p).trans (hg.2 s)⟩

theorem scale_real {p : ℕ} {f : Profile CubicSite} {A c : ℝ}
    (hf : SpatialBound p f A) (hc : 0 ≤ c) :
    SpatialBound p (fun i => (c : ℂ) * f i) (c * A) := by
  simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hc] using hf.mul_const (c : ℂ)

theorem neighbor {p : ℕ} {f : Profile CubicSite} {A : ℝ}
    (hf : SpatialBound p f A) (d : C19Neighbor) :
    SpatialBound p (fun i => f (infiniteC19.neighbor i d)) A := by
  let e : CubicSite ≃ CubicSite :=
    ⟨fun i => infiniteC19.neighbor i d, fun i => infiniteC19.neighbor i (c19Reverse d),
      fun i => infiniteC19.neighbor_reverse i d, fun i => by
        simpa only [c19_reverse_involutive] using infiniteC19.neighbor_reverse i (c19Reverse d)⟩
  refine ⟨hf.1, fun s => ?_⟩
  have h := hf.2 (s.map e.toEmbedding)
  rw [Finset.sum_map] at h
  exact h

theorem sq_to_three {f : Profile CubicSite} {A : ℝ} (hf : SpatialBound 6 f A) :
    SpatialBound 3 (fun i => ((‖f i‖ ^ 2 : ℝ) : ℂ)) (A ^ 2) := by
  refine ⟨sq_nonneg _, fun s => ?_⟩
  have hz (i : CubicSite) : ‖((‖f i‖ ^ 2 : ℝ) : ℂ)‖ = ‖f i‖ ^ 2 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f i‖)]
  simpa only [hz, ← pow_mul] using hf.2 s

end SpatialBound

/-- The boundary work is absolutely summable from the square-summable
    work direction and bond norm, even for a Coulomb-tail field. -/
theorem pair_flux_summable_of_bonds (p q : Profile CubicSite) {J K : ℝ}
    (hp : SpatialBound 2 p J) (hq : BondBound 2 q K) :
    Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 p q e.1 e.2) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  let f (e : CubicSite × C19Neighbor) := |pairFlux infiniteC19 p q e.1 e.2|
  let swap : (CubicSite × C19Neighbor) ≃ (C19Neighbor × CubicSite) := Equiv.prodComm _ _
  have hfixed (d : C19Neighbor) : Summable (fun i => f (i, d)) := by
    have ht := (hp.add_sq (hp.neighbor d)).abs_pair_sum (hq d)
    have h := ht.1.mul_left (c19Weight d)
    simpa only [f, pairFlux, abs_mul, abs_of_nonneg (c19_weight_positive d).le,
      Pi.add_apply] using h
  have hs : Summable (fun e : C19Neighbor × CubicSite => f (e.2, e.1)) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
      ⟨hfixed, (hasSum_fintype _).summable⟩
  exact (swap.symm.summable_iff).1 hs

/-- Infinite-lattice summation by parts with an explicit work bound.
    No square-summability condition is imposed on the paired field q. -/
theorem stencil_work_sbp_of_bonds (p q : Profile CubicSite) {J K : ℝ}
    (hp : SpatialBound 2 p J) (hq : BondBound 2 q K) :
    Summable (fun i => realPair (p i) (stencil infiniteC19 q i)) ∧
      (∑' i, realPair (p i) (stencil infiniteC19 q i)) =
        -(∑' i, bondPair infiniteC19 p q i) ∧
      (∑' i, |realPair (p i) (stencil infiniteC19 q i)|) ≤ 48 * J * K := by
  have ht := hp.abs_pair_sum (stencil_bound_of_bonds hq)
  have hs : Summable (fun i => realPair (p i) (stencil infiniteC19 q i)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using ht.1)
  have hf := pair_flux_summable_of_bonds p q hp hq
  have hF : Summable (fun i => ∑ d : C19Neighbor, pairFlux infiniteC19 p q i d) := by
    simpa only [tsum_fintype] using hf.prod
  have hB : Summable (bondPair infiniteC19 p q) := by
    convert hF.sub hs using 1
    funext i
    have he := pair_stencil_flux infiniteC19 p q i
    change bondPair infiniteC19 p q i = _ - _
    linarith only [he]
  refine ⟨hs, ?_, ht.2.trans_eq (by ring)⟩
  have he := hs.tsum_add hB
  simp_rw [pair_stencil_flux] at he
  have hz := total_pair_flux_zero infiniteC19 p q hf
  linarith only [he, hz]

/-- Apply the signed work identity to an unrestricted native step.
    Its boundary assumptions follow from square-summable work directions
    and the two bond energies. -/
theorem live_compensated_work_sbp (h eps : ℝ) (hh : h ≠ 0) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ)
    {Jp Jc U Kp Kc : ℝ} :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    RelativeLinkSummable h z live ref n → RelativeLinkSummable h z live ref (n + 1) →
    SpatialBound 2 (rotatingTest z (P n) (P (n + 1)) (P (n + 2))) Jp →
    SpatialBound 2 (rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))) Jc →
    SpatialBound 2 (P (n + 1)) U → BondBound 2 (P (n + 1)) Kp → BondBound 2 (C (n + 1)) Kc →
    liveRelativeEnergy h eps z live ref (n + 1) - liveRelativeEnergy h eps z live ref n =
      (∑' i, compensatedWorkDensity h z live ref n i) +
      (4 * eps ^ 2 / z.im) * ∑' i, LeanGauge.Matter.cross (P (n + 1) i) (matterErrorInput h live
        ref n i) := by
  intro live P C hold hnext hWp hWc hU hKp hKc
  have hIU : SpatialBound 2 (fun i => I * P (n + 1) i) U := by
    simpa only [norm_I, one_mul] using hU.mul_const I
  exact live_total_compensated_work h eps hh z mu carrier p0 c0 p1 c1 ref n hold hnext
    (pair_flux_summable_of_bonds _ _ hWp hKp) (pair_flux_summable_of_bonds _ _ hWc hKc)
    (pair_flux_summable_of_bonds _ _ hIU hKp)

private theorem density_offset_bound (x : ℂ) (hx : ‖x‖ ≤ 2) :
    |normSq (19 + x) - 19 ^ 2| ≤ 40 * ‖x‖ := by
  have he : normSq (19 + x) - 19 ^ 2 = 38 * x.re + ‖x‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp [normSq_apply]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 38), abs_of_nonneg (sq_nonneg ‖x‖)]
  have h₁ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm x) (by norm_num : (0 : ℝ) ≤ 38)
  have h₂ := mul_le_mul_of_nonneg_right hx (norm_nonneg x)
  nlinarith only [h₁, h₂]

private theorem flat_well_pointwise_weak (b v : ℂ) {P : ℝ} (hP : P ≤ 1)
    (hb : ‖b‖ ≤ P) (hv : ‖v‖ ≤ P) :
    ‖(↑(C19Core.CoarseGraining.calibrationWell (normSq (19 + b + v))) : ℂ) * (19 + b + v) -
      (↑(C19Core.CoarseGraining.calibrationWell (normSq (19 + b))) : ℂ) * (19 + b)‖ ≤
    20 * P ^ 2 * (‖b‖ ^ 2 + ‖v‖ ^ 2) * ‖v‖ := by
  have hP₀ := (norm_nonneg b).trans hb
  let M := 40 * (‖b‖ + ‖v‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMb : M ≤ 80 * P := by dsimp only [M]; linarith only [hb, hv]
  have hM₈₀ : M ≤ 80 := hMb.trans (by linarith only [hP])
  have hb₂ : ‖b‖ ≤ 2 := by linarith only [hb, hP]
  have hbv : ‖b + v‖ ≤ ‖b‖ + ‖v‖ := norm_add_le _ _
  have hbv₂ : ‖b + v‖ ≤ 2 := hbv.trans (by linarith only [hb, hv, hP])
  have hc : ‖(19 : ℂ) + b‖ ≤ 21 := (norm_add_le _ _).trans (by
    rw [show ‖(19 : ℂ)‖ = 19 by norm_num]; linarith only [hb₂])
  have hn : ‖(19 : ℂ) + b + v‖ ≤ 21 := by
    rw [add_assoc]
    exact (norm_add_le _ _).trans (by rw [show ‖(19 : ℂ)‖ = 19 by norm_num]; linarith only [hbv₂])
  have ha : |normSq (19 + b + v) - 19 ^ 2| ≤ M := by
    rw [add_assoc]
    exact (density_offset_bound (b + v) hbv₂).trans (mul_le_mul_of_nonneg_left hbv (by norm_num))
  have ht : |normSq (19 + b) - 19 ^ 2| ≤ M := (density_offset_bound b hb₂).trans (by
    dsimp only [M]; linarith only [norm_nonneg v])
  have hprod : M ^ 4 ≤ (80 * P) ^ 2 * (2 * 40 ^ 2 * (‖b‖ ^ 2 + ‖v‖ ^ 2)) := by
    have hs := pow_le_pow_left₀ hM hMb 2
    have hr : M ^ 2 ≤ 2 * 40 ^ 2 * (‖b‖ ^ 2 + ‖v‖ ^ 2) := by
      dsimp only [M]; nlinarith only [sq_nonneg (‖b‖ - ‖v‖)]
    rw [show M ^ 4 = M ^ 2 * M ^ 2 by ring]
    exact mul_le_mul hs hr (sq_nonneg _) (sq_nonneg _)
  refine (flat_well_force_difference (19 + b) v hc hn ha ht).trans ?_
  have hm : M + 10 * 21 ^ 2 ≤ 4490 := by linarith only [hM₈₀]
  calc
    _ ≤ (3 / 19 ^ 8) * 4490 * ((80 * P) ^ 2 * (2 * 40 ^ 2 * (‖b‖ ^ 2 + ‖v‖ ^ 2))) * ‖v‖ := by
      gcongr
    _ ≤ _ := by
      have hn := mul_nonneg (sq_nonneg P) (mul_nonneg
        (add_nonneg (sq_nonneg ‖b‖) (sq_nonneg ‖v‖)) (norm_nonneg v))
      nlinarith only [hn]

/-- Integrated flat-well force control on a live χ error. The two
    amplitude squares use ℓ³ and the χ error uses ℓ⁶. -/
theorem flat_well_spatial_weak (b v : Profile CubicSite) {P B K : ℝ}
    (hP₁ : P ≤ 1) (hB : 0 < B) (hK : 0 < K)
    (hb : ∀ i, ‖b i‖ ≤ P) (hv : ∀ i, ‖v i‖ ≤ P)
    (hb₆ : SpatialBound 6 b B) (hv₆ : SpatialBound 6 v K) :
    SpatialBound 2 (fun i =>
      (↑(C19Core.CoarseGraining.calibrationWell (normSq (19 + b i + v i))) : ℂ) * (19 + b i + v i) -
      (↑(C19Core.CoarseGraining.calibrationWell (normSq (19 + b i))) : ℂ) * (19 + b i))
      (20 * P ^ 2 * (B ^ 2 * K + K ^ 2 * K)) := by
  have hbv := SpatialBound.mul_three_six (sq_pos_of_pos hB) hK hb₆.sq_to_three hv₆
  have hvv := SpatialBound.mul_three_six (sq_pos_of_pos hK) hK hv₆.sq_to_three hv₆
  rw [mul_add]
  refine SpatialBound.sq_of_norm_add (hbv.scale_real (by positivity : 0 ≤ 20 * P ^ 2))
    (hvv.scale_real (by positivity : 0 ≤ 20 * P ^ 2)) ?_
  intro i
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg P),
    abs_of_nonneg (sq_nonneg ‖b i‖), abs_of_nonneg (sq_nonneg ‖v i‖)]
  refine (flat_well_pointwise_weak (b i) (v i) hP₁ (hb i) (hv i)).trans_eq ?_
  ring

end
end C19SchrodingerPoisson
