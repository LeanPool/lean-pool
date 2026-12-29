/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothGate
public import LeanPool.BeurlingHelson.FourierNearUnitExpansion

/-! # Robust full-square estimates from mesh error -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierRobustSquare
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierSmoothGate
    WeakVarianceCore WeakMeasureCore
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {τ : Type*} [Fintype τ]

theorem reverse_floor_goodness_error (θ : ℝ → ℂ) (x : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (δ r q e₁ e₂ V e₃ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p s y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) V)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hg₁ : ‖pairTest ν θ x (fun xy => diffProxy U xy *
      (pairProd (floorPow w δ r) xy - diffProxy (floorPow w (δ * δ) r) xy) *
      pairProd (floorPow z δ q) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ x (fun xy => diffProxy U xy * diffProxy (floorPow w (δ * δ) r) xy *
      (pairProd (floorPow z δ q) xy - diffProxy (floorPow z (δ * δ) q) xy))‖ ≤ e₂)
    (hcmp : ‖pairTest ν θ x (fun xy => U (difference xy) *
      floorPow w (δ * δ) r (difference xy) * floorPow z (δ * δ) q (difference xy)) - 1‖ ≤ e₃) :
    |‖maskedFourier ν θ (fun y => (U y*floorPow w δ r y*floorPow z δ q y:ℝ)) x‖^2-1|≤e₁+e₂+V+e₃ :=
        by
  have hδ20 : 0≤δ*δ := mul_nonneg hδ hδ
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ]
  let A := pairProd U
  let B := diffProxy U
  let a := pairProd (floorPow w δ r)
  let b := diffProxy (floorPow w (δ*δ) r)
  let c := pairProd (floorPow z δ q)
  let d := diffProxy (floorPow z (δ*δ) q)
  let g : ℝ→ℝ := fun y => floorPow w δ r y*floorPow z δ q y
  have hgm : Measurable g :=
      (floorPow_measurable w δ r hwm hr).mul (floorPow_measurable z δ q hzm hq)
  have hg : unitBound g := unitBound_mul _ _ (floorPow_bounds w δ r hw hδ hδ1 hr)
    (floorPow_bounds z δ q hz hδ hδ1 hq)
  have hb3 := separable_base_weak_bound ν θ g U p s x V hθm hθ hgm hg hUm hU hUmean hp hp1 hweak
  have he3 : (fun xy => (A xy-B xy)*(a xy*c xy)) =
      fun xy => (pairProd U xy-diffProxy U xy)*pairProd g xy := by
    funext xy
    unfold A B a c g pairProd
    ring
  have he := reverse_pair_telescope ν θ x A B a b c d hθm hθ
    (pairProd_measurable U hUm) (diffProxy_measurable U hUm)
    (pairProd_measurable _ (floorPow_measurable w δ r hwm hr))
    (diffProxy_measurable _ (floorPow_measurable w (δ*δ) r hwm hr))
    (pairProd_measurable _ (floorPow_measurable z δ q hzm hq))
    (diffProxy_measurable _ (floorPow_measurable z (δ*δ) q hzm hq))
    (pairProd_bounds _ hU) (diffProxy_bounds _ hU)
    (pairProd_bounds _ (floorPow_bounds w δ r hw hδ hδ1 hr))
    (diffProxy_bounds _ (floorPow_bounds w (δ*δ) r hw hδ20 hδ21 hr))
    (pairProd_bounds _ (floorPow_bounds z δ q hz hδ hδ1 hq))
    (diffProxy_bounds _ (floorPow_bounds z (δ*δ) q hz hδ20 hδ21 hq))
  have h : ‖pairTest ν θ x (fun xy => A xy*a xy*c xy) -
      pairTest ν θ x (fun xy => B xy*b xy*d xy)‖≤e₁+e₂+V := by
    rw [he,he3]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hg₁ hg₂)) hb3)
  let m : ℝ→ℝ := fun y => U y*floorPow w δ r y*floorPow z δ q y
  let M : ℝ→ℝ := fun y => U y*floorPow w (δ*δ) r y*floorPow z (δ*δ) q y
  have heL : (fun xy => A xy*a xy*c xy) = fun xy => m xy.1*m xy.2 := by
    funext xy
    unfold A a c m pairProd
    ring
  have heR : (fun xy => B xy*b xy*d xy) = fun xy => M (difference xy) := rfl
  rw [heL,heR,pairTest_square ν θ x m] at h
  have hcmp' : ‖pairTest ν θ x (fun xy=>M (difference xy))-1‖≤e₃ := hcmp
  have htotal : ‖((‖maskedFourier ν θ (fun y=>(m y:ℂ)) x‖^2:ℝ):ℂ)-1‖≤e₁+e₂+V+e₃ := by
    calc
      _=‖(((‖maskedFourier ν θ (fun y=>(m y:ℂ)) x‖^2:ℝ):ℂ)-pairTest ν θ x
          (fun xy=>M (difference xy)))+
        (pairTest ν θ x (fun xy=>M (difference xy))-1)‖:=by congr 1;ring
      _≤_ := (norm_add_le _ _).trans (add_le_add h hcmp')
  change ‖((‖maskedFourier ν θ (fun y => (m y:ℂ)) x‖^2:ℝ):ℂ)-1‖≤_ at htotal
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at htotal
  exact htotal

theorem smoothFullSquare_from_mesh_error (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (shift : τ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hd : 0 < δ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hcmp : ‖pairTest ν θ t (fun xy => U (difference xy) *
      smoothPow w δ (min r 1) (difference xy) *
        smoothPow z δ (min s 1) (difference xy)) - 1‖ ≤ 1 / 1000)
    (hTest1 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M (smoothEps δ) + 1)),
      ‖pairTest ν θ t (smoothGate U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x=>(U x*smoothPath w δ r x*smoothPath z δ s x:ℝ)) t‖ := by
  have hr' : 0≤min r 1 := le_min hr0 (by norm_num)
  have hs' : 0≤min s 1 := le_min hs0 (by norm_num)
  let e := smoothEps δ
  have he2 : e*e≤e := by
    dsimp [e]
    simpa using mul_le_mul_of_nonneg_right (smoothEps_le_one δ hd) (smoothEps_pos δ hd).le
  have h1 := smoothMesh_transfer ν θ t U w z δ M (min r 1) (min s 1) false
    hM hν hθm hθ hUm hwm hzm hU hw hz hd hr' (min_le_right _ _) hs' (min_le_right _ _) hTest1
  have h2 := smoothMesh_transfer ν θ t U z w δ M (min s 1) (min r 1) true
    hM hν hθm hθ hUm hzm hwm hU hz hw hd hs' (min_le_right _ _) hr' (min_le_right _ _) hTest2
  have h1' : ‖pairTest ν θ t (fun xy => diffProxy U xy *
      (pairProd (floorPow (smoothBase w δ) e (min r 1)) xy-diffProxy
          (floorPow (smoothBase w δ) (e*e) (min r 1)) xy) *
      pairProd (floorPow (smoothBase z δ) e (min s 1)) xy)‖≤2/100 := by
    rw [floorPow_smooth w δ e _ hw hd le_rfl,floorPow_smooth w δ _ _ hw hd he2,
      floorPow_smooth z δ e _ hz hd le_rfl]
    exact h1
  have h2' : ‖pairTest ν θ t
      (fun xy => diffProxy U xy*diffProxy (floorPow (smoothBase w δ) (e*e) (min r 1)) xy*
      (pairProd (floorPow (smoothBase z δ) e (min s 1)) xy-diffProxy
          (floorPow (smoothBase z δ) (e*e) (min s 1)) xy))‖≤2/100 := by
    rw [floorPow_smooth w δ _ _ hw hd he2,floorPow_smooth z δ e _ hz hd le_rfl,
        floorPow_smooth z δ _ _ hz hd he2]
    have hh : smoothGate U z w δ (min s 1) (min r 1) true =
        fun xy => diffProxy U xy * diffProxy (smoothPow w δ (min r 1)) xy *
          (pairProd (smoothPow z δ (min s 1)) xy-diffProxy (smoothPow z δ (min s 1)) xy) := by
      funext xy
      unfold smoothGate
      simp only [ite_true]
      ring
    rwa [hh] at h2
  have hcmp' : ‖pairTest ν θ t
      (fun xy=>U (difference xy)*floorPow (smoothBase w δ) (e*e) (min r 1) (difference xy)*
      floorPow (smoothBase z δ) (e*e) (min s 1) (difference xy))-1‖≤1/1000 := by
    rw [floorPow_smooth w δ _ _ hw hd he2,floorPow_smooth z δ _ _ hz hd he2]
    exact hcmp
  have hgood := reverse_floor_goodness_error ν θ t U (smoothBase w δ) (smoothBase z δ) p shift e
    (min r 1) (min s 1) (2/100) (2/100) (1/1000) (1/1000) hθm hθ hUm
      (smoothBase_measurable w δ hwm) (smoothBase_measurable z δ hzm) hU
      (smoothBase_bound w δ hw hd) (smoothBase_bound z δ hz hd) hUmean hp hp1 hweak
      (smoothEps_pos δ hd).le (smoothEps_le_one δ hd) hr' hs' h1' h2' hcmp'
  rw [floorPow_smooth w δ e _ hw hd le_rfl,floorPow_smooth z δ e _ hz hd le_rfl] at hgood
  let v : ℝ→ℝ := fun x=>U x*smoothPow w δ (min r 1) x*smoothPow z δ (min s 1) x
  let V : ℝ→ℝ := fun x=>U x*smoothPath w δ r x*smoothPath z δ s x
  have hv : unitBound v :=
      unitBound_mul _ _ (unitBound_mul _ _ hU (smoothPow_bounds w δ _ hw hd hr'))
    (smoothPow_bounds z δ _ hz hd hs')
  have hV : unitBound V :=
      unitBound_mul _ _ (unitBound_mul _ _ hU (smoothPath_bounds w δ r hw hd hr0 hr2))
    (smoothPath_bounds z δ s hz hd hs0 hs2)
  have hvm : Measurable v := (hUm.mul (smoothPow_measurable w δ _ hwm hw hd hr')).mul
    (smoothPow_measurable z δ _ hzm hz hd hs')
  have hVm : Measurable V := (hUm.mul (smoothPath_measurable w δ r hwm hw hd hr0)).mul
    (smoothPath_measurable z δ s hzm hz hd hs0)
  have hpoint (x : ℝ) : |V x-v x|≤2*δ := by
    unfold V v
    have h := unit_product_distance (U x) (smoothPath w δ r x) (smoothPath z δ s x)
      (smoothPow w δ (min r 1) x) (smoothPow z δ (min s 1) x)
      (hU x) (smoothPath_bounds w δ r hw hd hr0 hr2 x)
      (smoothPath_bounds z δ s hz hd hs0 hs2 x)
      (smoothPow_bounds w δ _ hw hd hr' x) (smoothPow_bounds z δ _ hz hd hs' x)
    exact h.trans (by linarith [(smoothPath_properties w δ r hw hd hr0 hr2 x).2.2,
      (smoothPath_properties z δ s hz hd hs0 hs2 x).2.2])
  have hdiff := fourier_mask_uniform_difference ν θ t V v M (2*δ) hν (by positivity) hθm hθ hVm hvm
      hV hv hpoint
  change |‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖^2-1|≤_ at hgood
  have hn := abs_le.mp hgood
  have hstart : 94/100 < ‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖ := by
    by_contra hh
    push Not at hh
    nlinarith [norm_nonneg (maskedFourier ν θ (fun x => (v x:ℂ)) t)]
  have hD : ‖maskedFourier ν θ (fun x => (V x:ℂ)) t -
      maskedFourier ν θ (fun x => (v x:ℂ)) t‖≤1/50 := hdiff.trans (by linarith)
  have htri := norm_sub_norm_le (maskedFourier ν θ (fun x => (v x:ℂ)) t)
    (maskedFourier ν θ (fun x => (V x:ℂ)) t)
  rw [norm_sub_rev] at htri
  change 9/10 < ‖maskedFourier ν θ (fun x => (V x:ℂ)) t‖
  linarith

end FourierRobustSquare

end
end FourierBank
