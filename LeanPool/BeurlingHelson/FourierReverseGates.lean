/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMeasureGates

/-! # Reversed gate kernels and separable-base variance bounds -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierReverseGates
open MeasureTheory FourierMeasureTransfer FourierMeasureGates WeakVarianceCore WeakMeasureCore
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {τ : Type*} [Fintype τ]

/-- The pair test of a complex kernel `H`, its integral against `pairCoef θ t` over the product
measure. -/
def complexPairTest (θ : ℝ → ℂ) (t : ℝ) (H : ℝ × ℝ → ℂ) : ℂ :=
  ∫ xy,pairCoef θ t xy*H xy ∂ν.prod ν

theorem pairTest_mean (θ : ℝ → ℂ) (t : ℝ) (H : ℝ × ℝ → ℝ) (p : τ → ℝ) (s : τ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ 1) :
    cmean p (fun j => pairTest ν θ (t+s j) H) =
      complexPairTest ν θ t (fun xy => (H xy:ℂ)*witnessMean p s (difference xy)) := by
  have hI (j : τ) : Integrable (fun xy => (p j:ℂ)* (pairCoef θ (t+s j) xy*(H xy:ℂ))) (ν.prod ν) :=
    (pairTest_integrable ν θ (t+s j) H 1 hθm hθ hHm hH).const_mul _
  unfold cmean pairTest complexPairTest
  have he (j : τ) : (p j:ℂ)*(∫ xy,pairWeight θ xy*χ (t+s j) (difference xy)*(H xy:ℂ) ∂ν.prod ν) =
      ∫ xy,(p j:ℂ)*(pairCoef θ (t+s j) xy*(H xy:ℂ)) ∂ν.prod ν :=
    (integral_const_mul _ _).symm
  simp_rw [he]
  rw [←integral_finsetSum _ (fun j _ => hI j)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun xy => by
    change (∑ j,(p j:ℂ)*(pairCoef θ (t+s j) xy*(H xy:ℂ))) =
      pairCoef θ t xy*((H xy:ℂ)*witnessMean p s (difference xy))
    unfold pairCoef witnessMean vecMean cmean
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [χ_add_time]
    ring)

theorem masked_witness_product_mean (θ : ℝ → ℂ) (g : ℝ → ℝ) (p : τ → ℝ) (s : τ → ℝ) (x : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hgm : Measurable g) (hg : unitBound g) :
    maskedFourier ν θ (fun y => (g y:ℂ)*witnessMean p s y) x =
      cmean p (fun t => maskedFourier ν θ (fun y => (g y:ℂ)) (x+s t)) := by
  let θg : ℝ→ℂ := fun y => θ y*(g y:ℂ)
  have hθgm : Measurable θg := hθm.mul (Complex.measurable_ofReal.comp hgm)
  have hθg : ∀ y,‖θg y‖≤1 := fun y => by
    unfold θg
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (hθ y) (unitBound_abs g hg y) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h := masked_witness_mean ν θg p s x hθgm hθg
  have hL : maskedFourier ν θg (witnessMean p s) x =
      maskedFourier ν θ (fun y => (g y:ℂ)*witnessMean p s y) x := by
    unfold maskedFourier θg
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring)
  have hR (t : τ) : maskedFourier ν θg (fun _ => 1) (x+s t) =
      maskedFourier ν θ (fun y => (g y:ℂ)) (x+s t) := by
    unfold maskedFourier θg
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring)
  rw [hL] at h
  exact h.trans (congrArg (cmean p) (funext hR))

theorem separable_base_signed_variance (θ : ℝ → ℂ) (g U : ℝ → ℝ) (p : τ → ℝ) (s : τ → ℝ) (x : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hgm : Measurable g) (hg : unitBound g)
    (hUm : Measurable U) (hU : unitBound U)
    (hUmean : ∀ y, witnessMean p s y = (U y : ℂ))
    (hp1 : ∑ t, p t = 1) :
    pairTest ν θ x (fun xy => (pairProd U xy-diffProxy U xy)*pairProd g xy) =
      -((variance p (fun t => maskedFourier ν θ (fun y => (g y:ℂ)) (x+s t)):ℝ):ℂ) := by
  let F : τ→ℂ := fun t => maskedFourier ν θ (fun y => (g y:ℂ)) (x+s t)
  have hA : pairTest ν θ x (fun xy => pairProd U xy*pairProd g xy) =
      ((‖cmean p F‖^2:ℝ):ℂ) := by
    have he : (fun xy : ℝ×ℝ => pairProd U xy*pairProd g xy) =
      fun xy => (U xy.1*g xy.1)*(U xy.2*g xy.2) := by funext xy; unfold pairProd;ring
    rw [he,pairTest_square ν θ x (fun y => U y*g y)]
    have h := masked_witness_product_mean ν θ g p s x hθm hθ hgm hg
    simp only [hUmean] at h
    have hmask : (fun y => ((U y*g y:ℝ):ℂ)) = fun y => (g y:ℂ)*(U y:ℂ) := by
      funext y
      push_cast
      ring
    rw [hmask,h]
  have hB : pairTest ν θ x (fun xy => diffProxy U xy*pairProd g xy) =
      ((∑ j,p j*‖F j‖^2:ℝ):ℂ) := by
    have h := pairTest_mean ν θ x (pairProd g) p s hθm hθ
      (pairProd_measurable g hgm) (unitBound_abs _ (pairProd_bounds g hg))
    have he : complexPairTest ν θ x (fun xy => (pairProd g xy:ℂ)*witnessMean p s (difference xy)) =
        pairTest ν θ x (fun xy => diffProxy U xy*pairProd g xy) := by
      unfold complexPairTest pairTest
      change (∫ xy,pairCoef θ x xy*((pairProd g xy:ℂ)*witnessMean p s (difference xy)) ∂ν.prod ν) =
        ∫ xy,pairCoef θ x xy*((diffProxy U xy*pairProd g xy:ℝ):ℂ) ∂ν.prod ν
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xy => by
        change pairCoef θ x xy*((pairProd g xy:ℂ)*witnessMean p s (difference xy)) =
          pairCoef θ x xy*((diffProxy U xy*pairProd g xy:ℝ):ℂ)
        rw [hUmean]
        unfold diffProxy
        push_cast
        ring)
    rw [he] at h
    rw [←h]
    unfold cmean
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    change (p j:ℂ)*pairTest ν θ (x+s j) (fun xy => g xy.1*g xy.2) = (p j:ℂ)*((‖F j‖:ℝ):ℂ)^2
    rw [pairTest_square ν θ (x+s j) g]
    push_cast
    rfl
  have he : (fun xy : ℝ×ℝ => (pairProd U xy-diffProxy U xy)*pairProd g xy) =
      fun xy => pairProd U xy*pairProd g xy-diffProxy U xy*pairProd g xy := by funext xy;ring
  rw [he,pairTest_sub ν θ x (fun xy => pairProd U xy*pairProd g xy)
    (fun xy => diffProxy U xy*pairProd g xy) 1 1 hθm hθ
    ((pairProd_measurable U hUm).mul (pairProd_measurable g hgm))
    (unitBound_abs _ (unitBound_mul _ _ (pairProd_bounds U hU) (pairProd_bounds g hg)))
    ((diffProxy_measurable U hUm).mul (pairProd_measurable g hgm))
    (unitBound_abs _ (unitBound_mul _ _ (diffProxy_bounds U hU) (pairProd_bounds g hg))),hA,hB]
  change ((‖cmean p F‖^2:ℝ):ℂ)-((∑ j,p j*‖F j‖^2:ℝ):ℂ) = -((variance p F:ℝ):ℂ)
  rw [variance_second_moment p F hp1]
  simp only [Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem separable_base_weak_bound (θ : ℝ → ℂ) (g U : ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (x V : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hgm : Measurable g) (hg : unitBound g)
    (hUm : Measurable U) (hU : unitBound U) (hUmean : ∀ y, witnessMean p s y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) V) :
    ‖pairTest ν θ x (fun xy => (pairProd U xy-diffProxy U xy)*pairProd g xy)‖≤V := by
  let F : τ→ℂ := fun t => maskedFourier ν θ (fun y => (g y:ℂ)) (x+s t)
  let h : ℝ→ℂ := fun y => θ y*(g y:ℂ)*χ x y
  have hm : Measurable h := (hθm.mul (Complex.measurable_ofReal.comp hgm)).mul (χ_measurable x)
  have hb (y : ℝ) : ‖h y‖≤1 := by
    unfold h
    rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (hθ y) (unitBound_abs g hg y) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hvar := (mweak_iff_variance ν p (fun t => χ (s t)) V
    (fun _ => χ_measurable _) (fun _ _ => (χ_norm _ _).le) hp hp1).1 hweak h hm hb
  have he : (fun t => mlin ν h (χ (s t)))=F := by
    funext t
    unfold mlin F h maskedFourier
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      change θ y*(g y:ℂ)*χ x y*χ (s t) y=θ y*χ (x+s t) y*(g y:ℂ)
      rw [χ_add_time]
      ring)
  rw [he] at hvar
  rw [separable_base_signed_variance ν θ g U p s x hθm hθ hgm hg hUm hU hUmean hp1,
    norm_neg,Complex.norm_real,Real.norm_eq_abs]
  change |variance p F|≤V
  have h0 : 0≤variance p F := by
    unfold variance
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (Complex.normSq_nonneg _))
  rw [abs_of_nonneg h0]
  exact hvar

theorem reverse_pair_telescope (θ : ℝ → ℂ) (t : ℝ) (U W a b c d : ℝ × ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hWm : Measurable W) (ham : Measurable a)
    (hbm : Measurable b) (hcm : Measurable c) (hdm : Measurable d)
    (hU : unitBound U) (hW : unitBound W) (ha : unitBound a)
    (hb : unitBound b) (hc : unitBound c) (hd : unitBound d) :
    pairTest ν θ t (fun xy => U xy*a xy*c xy) -
      pairTest ν θ t (fun xy => W xy*b xy*d xy) =
        pairTest ν θ t (fun xy => W xy*(a xy-b xy)*c xy) +
        pairTest ν θ t (fun xy => W xy*b xy*(c xy-d xy)) +
        pairTest ν θ t (fun xy => (U xy-W xy)*(a xy*c xy)) := by
  let L : ℝ×ℝ→ℝ := fun xy => U xy*a xy*c xy
  let Y : ℝ×ℝ→ℝ := fun xy => W xy*a xy*c xy
  let R : ℝ×ℝ→ℝ := fun xy => W xy*b xy*d xy
  have hLm : Measurable L := (hUm.mul ham).mul hcm
  have hYm : Measurable Y := (hWm.mul ham).mul hcm
  have hL : unitBound L := unitBound_mul _ _ (unitBound_mul _ _ hU ha) hc
  have hY : unitBound Y := unitBound_mul _ _ (unitBound_mul _ _ hW ha) hc
  have h1 : pairTest ν θ t L-pairTest ν θ t Y =
      pairTest ν θ t (fun xy => (U xy-W xy)*(a xy*c xy)) := by
    rw [←pairTest_sub ν θ t L Y 1 1 hθm hθ hLm (unitBound_abs _ hL) hYm (unitBound_abs _ hY)]
    congr 1
    funext xy
    unfold L Y
    ring
  have h2 := full_pair_telescope ν θ t W W a b c d hθm hθ hWm hWm ham hbm hcm hdm hW hW ha hb hc hd
  have he : (fun xy => (W xy-W xy)*b xy*d xy) = fun _ => 0 := by funext xy;ring
  rw [he] at h2
  have hz : pairTest ν θ t (fun _ => 0)=0 := by simp [pairTest]
  rw [hz,add_zero] at h2
  change pairTest ν θ t Y-pairTest ν θ t R = _ at h2
  change pairTest ν θ t L-pairTest ν θ t R = _
  calc
    _ = (pairTest ν θ t Y-pairTest ν θ t R)+(pairTest ν θ t L-pairTest ν θ t Y) := by ring
    _ = _ := by rw [h1,h2]

theorem reverse_floor_goodness (θ : ℝ → ℂ) (x : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (δ r q e₁ e₂ V : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p s y = (U y : ℂ))
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) V)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hg₁ : ‖pairTest ν θ x (fun xy => diffProxy U xy *
      (pairProd (floorPow w δ r) xy - diffProxy (floorPow w (δ * δ) r) xy) *
      pairProd (floorPow z δ q) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ x (fun xy => diffProxy U xy * diffProxy (floorPow w (δ * δ) r) xy *
      (pairProd (floorPow z δ q) xy - diffProxy (floorPow z (δ * δ) q) xy))‖ ≤ e₂) :
    |‖maskedFourier ν θ (fun y => (U y*floorPow w δ r y*floorPow z δ q y:ℝ)) x‖^2-1|≤e₁+e₂+V := by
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
  have hM : unitBound M := unitBound_mul _ _
    (unitBound_mul _ _ hU (floorPow_bounds w (δ*δ) r hw hδ20 hδ21 hr))
      (floorPow_bounds z (δ*δ) q hz hδ20 hδ21 hq)
  have hMm : Measurable M := (hUm.mul (floorPow_measurable w (δ*δ) r hwm hr)).mul
    (floorPow_measurable z (δ*δ) q hzm hq)
  have hM0 : M 0=1 := by
      unfold M floorPow; rw [hU0,hw0,hz0,max_eq_left hδ21,Real.one_rpow,Real.one_rpow]; norm_num
  rw [heL,heR,pairTest_square ν θ x m,
    pairTest_comparison ν θ x M hθm hθ hunit hMm (unitBound_abs _ hM) hM0] at h
  change ‖((‖maskedFourier ν θ (fun y => (m y:ℂ)) x‖^2:ℝ):ℂ)-1‖≤_ at h
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem reverse_full_path_square (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (p : τ → ℝ) (shift : τ → ℝ) (δ r s M e₁ e₂ e₃ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) e₃)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hM : ν.real Set.univ ≤ M) (hseam : 2 * M * δ ≤ 1 / 50) (herrors : e₁ + e₂ + e₃ ≤ 1 / 10)
    (hg₁ : ‖pairTest ν θ t (fun xy => diffProxy U xy *
        (pairProd (floorPow w δ (min r 1)) xy - diffProxy (floorPow w (δ * δ) (min r 1)) xy) *
        pairProd (floorPow z δ (min s 1)) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ t (fun xy => diffProxy U xy * diffProxy (floorPow w (δ * δ) (min r 1)) xy *
        (pairProd (floorPow z δ (min s 1)) xy -
          diffProxy (floorPow z (δ * δ) (min s 1)) xy))‖ ≤ e₂) :
    9/10 < ‖maskedFourier ν θ (fun x => (U x*floorPath w δ r x*floorPath z δ s x:ℝ)) t‖ := by
  have hr' : 0≤min r 1 := le_min hr0 (by norm_num)
  have hs' : 0≤min s 1 := le_min hs0 (by norm_num)
  let v : ℝ → ℝ := fun x => U x*floorPow w δ (min r 1) x*floorPow z δ (min s 1) x
  let V : ℝ → ℝ := fun x => U x*floorPath w δ r x*floorPath z δ s x
  have hv : unitBound v := unitBound_mul _ _
    (unitBound_mul _ _ hU (floorPow_bounds w δ (min r 1) hw hδ.le hδ1 hr'))
    (floorPow_bounds z δ (min s 1) hz hδ.le hδ1 hs')
  have hV : unitBound V := unitBound_mul _ _
    (unitBound_mul _ _ hU (floorPath_bounds w δ r hw hδ hδ1 hr0 hr2))
    (floorPath_bounds z δ s hz hδ hδ1 hs0 hs2)
  have hvm : Measurable v := (hUm.mul (floorPow_measurable w δ _ hwm hr')).mul
    (floorPow_measurable z δ _ hzm hs')
  have hVm : Measurable V := (hUm.mul (floorPath_measurable w δ r hwm hr0)).mul
    (floorPath_measurable z δ s hzm hs0)
  have hpoint (x : ℝ) : |V x-v x|≤2*δ := by
    unfold V v
    have h := unit_product_distance (U x) (floorPath w δ r x) (floorPath z δ s x)
      (floorPow w δ (min r 1) x) (floorPow z δ (min s 1) x)
      (hU x) (floorPath_bounds w δ r hw hδ hδ1 hr0 hr2 x)
      (floorPath_bounds z δ s hz hδ hδ1 hs0 hs2 x)
      (floorPow_bounds w δ (min r 1) hw hδ.le hδ1 hr' x)
      (floorPow_bounds z δ (min s 1) hz hδ.le hδ1 hs' x)
    exact h.trans (by linarith [(floorPath_properties w δ r hw hδ hδ1 hr0 hr2 x).2.2,
      (floorPath_properties z δ s hz hδ hδ1 hs0 hs2 x).2.2])
  have hdiff := fourier_mask_uniform_difference ν θ t V v M (2*δ) hM (by positivity)
    hθm hθ hVm hvm hV hv hpoint
  have hgood := reverse_floor_goodness ν θ t U w z p shift δ (min r 1) (min s 1) e₁ e₂ e₃
    hθm hθ hunit hUm hwm hzm hU hw hz hUmean hU0 hw0 hz0 hp hp1 hweak hδ.le hδ1 hr' hs' hg₁ hg₂
  change |‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖^2-1|≤_ at hgood
  have hn := abs_le.mp (hgood.trans herrors)
  have hstart : 94/100 < ‖maskedFourier ν θ (fun x => (v x:ℂ)) t‖ := by
    by_contra hh
    push Not at hh
    nlinarith [norm_nonneg (maskedFourier ν θ (fun x => (v x:ℂ)) t)]
  have hD : ‖maskedFourier ν θ (fun x => (V x:ℂ)) t -
      maskedFourier ν θ (fun x => (v x:ℂ)) t‖ ≤ 1/50 :=
    hdiff.trans (by linarith)
  have htri := norm_sub_norm_le (maskedFourier ν θ (fun x => (v x:ℂ)) t)
    (maskedFourier ν θ (fun x => (V x:ℂ)) t)
  rw [norm_sub_rev] at htri
  change 9/10 < ‖maskedFourier ν θ (fun x => (V x:ℂ)) t‖
  linarith

/-- The gate kernel of `gateKernel` with the factor from `U` evaluated at the difference instead of
as a product. -/
def reverseGateKernel (U w z : ℝ → ℝ) (δ r s : ℝ) (partnerProxy : Bool) (xy : ℝ × ℝ) : ℝ :=
  diffProxy U xy * (pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy) *
    (if partnerProxy then diffProxy (floorPow z (δ*δ) s) xy else pairProd (floorPow z δ s) xy)

theorem reverseGateKernel_measurable (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Measurable (reverseGateKernel U w z δ r s b) := by
  cases b
  · exact ((diffProxy_measurable U hUm).mul
      ((pairProd_measurable _ (floorPow_measurable w δ r hwm hr)).sub
      (diffProxy_measurable _ (floorPow_measurable w (δ*δ) r hwm hr)))).mul
      (pairProd_measurable _ (floorPow_measurable z δ s hzm hs))
  · exact ((diffProxy_measurable U hUm).mul
      ((pairProd_measurable _ (floorPow_measurable w δ r hwm hr)).sub
      (diffProxy_measurable _ (floorPow_measurable w (δ*δ) r hwm hr)))).mul
      (diffProxy_measurable _ (floorPow_measurable z (δ*δ) s hzm hs))

theorem reverseGateKernel_abs_bound (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (xy : ℝ × ℝ) : |reverseGateKernel U w z δ r s b xy|≤1 := by
  have hδ20 : 0≤δ*δ := mul_nonneg hδ hδ
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ]
  have ha := pairProd_bounds _ (floorPow_bounds w δ r hw hδ hδ1 hr)
  have hb := diffProxy_bounds _ (floorPow_bounds w (δ*δ) r hw hδ20 hδ21 hr)
  have hc := pairProd_bounds _ (floorPow_bounds z δ s hz hδ hδ1 hs)
  have hd := diffProxy_bounds _ (floorPow_bounds z (δ*δ) s hz hδ20 hδ21 hs)
  unfold reverseGateKernel
  apply abs_mul_bound
  · exact abs_mul_bound _ _ (unitBound_abs _ (diffProxy_bounds U hU) xy)
        (unitBound_abs_sub _ _ ha hb xy)
  · cases b
    · exact unitBound_abs _ hc xy
    · exact unitBound_abs _ hd xy

theorem reverseGateKernel_lipschitz (U w z : ℝ → ℝ) (δ r s r' s' : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s') (xy : ℝ × ℝ) :
    |reverseGateKernel U w z δ r s b xy-reverseGateKernel U w z δ r' s' b xy|≤
      4*(-Real.log δ)*(|r-r'|+|s-s'|) := by
  let U0 : ℝ→ℝ := fun _ => Real.sqrt (U (difference xy))
  have hU0 : unitBound U0 := fun _ => ⟨Real.sqrt_nonneg _,by
    change Real.sqrt (U (difference xy))≤1
    simpa using Real.sqrt_le_sqrt (hU (difference xy)).2⟩
  have he (r s : ℝ) : reverseGateKernel U w z δ r s b xy=gateKernel U0 w z δ r s b xy := by
    unfold reverseGateKernel gateKernel pairProd U0 diffProxy
    rw [Real.mul_self_sqrt (hU (difference xy)).1]
  rw [he r s,he r' s']
  exact gateKernel_lipschitz U0 w z δ r s r' s' b hU0 hw hz hδ hδ1 hr hs hr' hs' xy

theorem reverse_gate_mesh_transfer (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ r s r' s' M : ℝ)
    (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s')
    (hNearR : |r - r'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hNearS : |s - s'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hTest : ‖pairTest ν θ t (reverseGateKernel U w z δ r' s' b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (reverseGateKernel U w z δ r s b)‖≤2/100 := by
  let L := -Real.log δ
  have hL : 0≤L := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  let ε := 4*L*(|r-r'|+|s-s'|)
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hdiff := pairTest_diff_bound ν θ t (reverseGateKernel U w z δ r s b)
    (reverseGateKernel U w z δ r' s' b) M ε hν hε hθm hθ
    (reverseGateKernel_measurable U w z δ r s b hUm hwm hzm hr hs)
    (reverseGateKernel_measurable U w z δ r' s' b hUm hwm hzm hr' hs')
    (reverseGateKernel_abs_bound U w z δ r s b hU hw hz hδ.le hδ1 hr hs)
    (reverseGateKernel_abs_bound U w z δ r' s' b hU hw hz hδ.le hδ1 hr' hs')
    (reverseGateKernel_lipschitz U w z δ r s r' s' b hU hw hz hδ hδ1 hr hs hr' hs')
  have hMp : 0<M := by linarith
  have hNear : |r-r'|+|s-s'|≤2/(1600*M^2*(1+L)) := by
    change |r-r'|≤1/(1600*M^2*(1-Real.log δ)) at hNearR
    change |s-s'|≤1/(1600*M^2*(1-Real.log δ)) at hNearS
    dsimp [L]
    rw [show 1+-Real.log δ=1-Real.log δ by ring]
    rw [show (2:ℝ)/(1600*M^2*(1-Real.log δ)) =
        1/(1600*M^2*(1-Real.log δ))+1/(1600*M^2*(1-Real.log δ)) by ring]
    exact add_le_add hNearR hNearS
  have hεbound : M^2*ε≤1/100 := by
    dsimp [ε]
    have hm := mul_le_mul_of_nonneg_left hNear (show 0≤M^2*(4*L) by positivity)
    have hcalc : M^2*(4*L)*(2/(1600*M^2*(1+L))) = L/(200*(1+L)) := by
      field_simp; ring
    rw [hcalc] at hm
    have hsmall : L/(200*(1+L))≤(1/100:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    nlinarith only [hm,hsmall]
  have htri := norm_sub_norm_le (pairTest ν θ t (reverseGateKernel U w z δ r s b))
    (pairTest ν θ t (reverseGateKernel U w z δ r' s' b))
  linarith

theorem all_reverse_mesh_gate_transfer (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ M r s : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hTest : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (reverseGateKernel U w z δ (meshPoint _ i) (meshPoint _ j) b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (reverseGateKernel U w z δ r s b)‖≤2/100 := by
  obtain ⟨i,hi0,hi1,hi⟩ := mesh_cover M δ r hM hδ hδ1 hr0 hr1
  obtain ⟨j,hj0,hj1,hj⟩ := mesh_cover M δ s hM hδ hδ1 hs0 hs1
  exact reverse_gate_mesh_transfer ν θ t U w z δ r s _ _ M b hM hν hθm hθ hUm hwm hzm hU hw hz
    hδ hδ1 hr0 hs0 hi0 hj0 hi hj (hTest i j)

theorem reverse_full_square_from_mesh (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (p : τ → ℝ)
    (shift : τ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
        (hTest1 : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (reverseGateKernel U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (reverseGateKernel U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x => (U x*floorPath w δ r x*floorPath z δ s x:ℝ)) t‖ := by
  have hr' : 0≤min r 1 := le_min hr0 (by norm_num)
  have hs' : 0≤min s 1 := le_min hs0 (by norm_num)
  have h1 := all_reverse_mesh_gate_transfer ν θ t U w z δ M (min r 1) (min s 1) false
    hM hν hθm hθ hUm hwm hzm hU hw hz hδ hδ1 hr' (min_le_right _ _) hs' (min_le_right _ _) hTest1
  have h2 := all_reverse_mesh_gate_transfer ν θ t U z w δ M (min s 1) (min r 1) true
    hM hν hθm hθ hUm hzm hwm hU hz hw hδ hδ1 hs' (min_le_right _ _) hr' (min_le_right _ _) hTest2
  have he2 : reverseGateKernel U z w δ (min s 1) (min r 1) true =
      fun xy => diffProxy U xy * diffProxy (floorPow w (δ*δ) (min r 1)) xy *
        (pairProd (floorPow z δ (min s 1)) xy-diffProxy (floorPow z (δ*δ) (min s 1)) xy) := by
    funext xy
    unfold reverseGateKernel
    simp only [ite_true]
    ring
  rw [he2] at h2
  exact reverse_full_path_square ν θ t U w z p shift δ r s M (2/100) (2/100) (1/1000)
    hθm hθ hunit hUm hwm hzm hU hw hz hUmean hp hp1 hweak hU0 hw0 hz0 hδ hδ1 hr0 hr2 hs0 hs2 hν
        hseam
    (by norm_num) h1 h2

theorem reverse_single_edge_from_mesh (θ : ℝ → ℂ) (t : ℝ) (U w : ℝ → ℝ) (p : τ → ℝ) (shift : τ → ℝ)
    (δ M r : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w)
    (hU : unitBound U) (hw : unitBound w)
    (hUmean : ∀ y, witnessMean p shift y = (U y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hweak : mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hU0 : U 0 = 1) (hw0 : w 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
        (hTest : ∀ i : Fin (meshN M δ+1),
      ‖pairTest ν θ t (fun xy => diffProxy U xy *
        (pairProd (floorPow w δ (meshPoint _ i)) xy-diffProxy (floorPow w (δ*δ) (meshPoint _ i))
            xy))‖≤1/100) :
    9/10 < ‖maskedFourier ν θ (fun x => (U x*floorPath w δ r x:ℝ)) t‖ := by
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ.le]
  have h1 (i j : Fin (meshN M δ+1)) :
      ‖pairTest ν θ t
          (reverseGateKernel U w (fun _ => 1) δ (meshPoint _ i) (meshPoint _ j) false)‖≤1/100 := by
    have he : reverseGateKernel U w (fun _ => 1) δ (meshPoint _ i) (meshPoint _ j) false =
        fun xy => diffProxy U xy * (pairProd (floorPow w δ (meshPoint _ i)) xy-
          diffProxy (floorPow w (δ*δ) (meshPoint _ i)) xy) := by
      funext xy
      unfold reverseGateKernel
      simp [floorPow_one_mask δ _ hδ1,pairProd]
    rw [he]
    exact hTest i
  have h2 (i j : Fin (meshN M δ+1)) :
      ‖pairTest ν θ t
          (reverseGateKernel U (fun _ => 1) w δ (meshPoint _ i) (meshPoint _ j) true)‖≤1/100 := by
    have he : reverseGateKernel U (fun _ => 1) w δ (meshPoint _ i) (meshPoint _ j) true = fun _ =>
        0 := by
      funext xy
      unfold reverseGateKernel
      simp [floorPow_one_mask δ _ hδ1,floorPow_one_mask (δ*δ) _ hδ21,pairProd,diffProxy]
    rw [he]
    simp [pairTest]
  have h := reverse_full_square_from_mesh ν θ t U w (fun _ => 1) p shift δ M r 0 hM hν hθm hθ hunit
    hUm hwm measurable_const hU hw (fun _ => by norm_num) hUmean hp hp1 hweak hU0 hw0 rfl
    hδ hδ1 hr0 hr2 (by norm_num) (by norm_num) hseam h1 h2
  rw [floorPath_one_mask δ 0 hδ1] at h
  simpa only [mul_one] using h

theorem reverseKernel_le_fullResidual (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (xy : ℝ × ℝ) :
    |reverseGateKernel U w z δ r s b xy|≤
      FourierMeasureSelfCharge.fullResidual (w xy.1) (w xy.2) (w (difference xy)) δ := by
  let R := FourierMeasureSelfCharge.fullResidual (w xy.1) (w xy.2) (w (difference xy)) δ
  have hδ20 : 0≤δ*δ := mul_nonneg hδ.le hδ.le
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ.le]
  let C := if b then diffProxy (floorPow z (δ*δ) s) xy else pairProd (floorPow z δ s) xy
  have hC : |C|≤1 := by
    unfold C
    cases b
    · exact unitBound_abs _ (pairProd_bounds _ (floorPow_bounds z δ s hz hδ.le hδ1 hs)) xy
    · exact unitBound_abs _ (diffProxy_bounds _ (floorPow_bounds z (δ*δ) s hz hδ20 hδ21 hs)) xy
  have hA : |pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy|≤R := by
    unfold R FourierMeasureSelfCharge.fullResidual pairProd diffProxy floorPow
    apply le_csSup
    · use 1
      rintro _ ⟨t,ht,rfl⟩
      exact (FourierMeasureSelfCharge.floorError_bounds _ _ _ _ _ (hw _).1 (hw _).2
        (hw _).1 (hw _).2 (hw _).1 (hw _).2 hδ hδ1 ht.1).2
    · exact ⟨r,⟨hr,hr1⟩,rfl⟩
  have hB : |diffProxy U xy|≤1 := unitBound_abs _ (diffProxy_bounds U hU) xy
  change |diffProxy U xy*(pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy)*C|≤R
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |diffProxy U xy| * |pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy| * 1 :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := mul_one _
    _ ≤ |pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy| := by
      simpa using mul_le_mul_of_nonneg_right hB
          (abs_nonneg (pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy))
    _ ≤ _ := hA

theorem complexPair_integrable (θ : ℝ → ℂ) (x : ℝ) (H : ℝ × ℝ → ℂ) (C : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hHm : Measurable H)
    (hH : ∀ xy, ‖H xy‖ ≤ C) :
    Integrable (fun xy => pairCoef θ x xy*H xy) (ν.prod ν) := by
  apply (integrable_const C).mono' ((pairCoef_measurable θ x hθm).mul hHm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun xy => by
    change ‖pairCoef θ x xy*H xy‖≤C
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (pairCoef_norm θ x hθ xy) (norm_nonneg _)).trans
      (by simpa using hH xy))

theorem mean_witness_novelty (θ : ℝ → ℂ) (x : ℝ) (H R : ℝ × ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (M α g : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hHm : Measurable H) (hRm : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hHR : ∀ xy, |H xy| ≤ R xy) (hM : ν.real Set.univ ≤ M) (hα : 0 ≤ α)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) (α ^ 2))
    (havg : g ≤ ‖cmean p (fun t => pairTest ν θ (x + s t) H)‖) :
    g-M*α≤FourierMeasureSelfCharge.rootNovelty ν R (fun y => ‖witnessMean p s y‖) := by
  let m := witnessMean p s
  have hmm : Measurable m := by
    unfold m witnessMean vecMean cmean
    exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (χ_measurable _))
  have hm (y : ℝ) : ‖m y‖≤1 :=
    vecMean_bound p (fun t => χ (s t)) hp hp1 (fun _ _ => (χ_norm _ _).le) y
  have hH (xy : ℝ×ℝ) : |H xy|≤1 := (hHR xy).trans (hR1 xy)
  let A : ℝ×ℝ→ℂ := fun xy => (H xy:ℂ)*m (difference xy)
  let B : ℝ×ℝ→ℂ := fun xy => (H xy:ℂ)*(m xy.1*(starRingEnd ℂ) (m xy.2))
  let K : ℝ×ℝ→ℂ := fun xy => m (difference xy)-m xy.1*(starRingEnd ℂ) (m xy.2)
  have hAm : Measurable A :=
      (Complex.measurable_ofReal.comp hHm).mul (hmm.comp (measurable_fst.sub measurable_snd))
  have hBm : Measurable B := (Complex.measurable_ofReal.comp hHm).mul
    ((hmm.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hmm.comp measurable_snd)))
  have hA (xy : ℝ×ℝ) : ‖A xy‖≤1 := by
    unfold A
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (hH xy) (hm _) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hB (xy : ℝ×ℝ) : ‖B xy‖≤1 := by
    unfold B
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    have h : ‖m xy.1‖*‖m xy.2‖≤1 := by
      simpa using mul_le_mul (hm xy.1) (hm xy.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul (hH xy) h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by norm_num : (0:ℝ)≤1)
  have hKm : Measurable K := (hmm.comp (measurable_fst.sub measurable_snd)).sub
    ((hmm.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hmm.comp measurable_snd)))
  have hKb (xy : ℝ×ℝ) : ‖K xy‖≤2 := by
    unfold K
    have h : ‖m xy.1*(starRingEnd ℂ) (m xy.2)‖≤1 := by
      rw [norm_mul,Complex.norm_conj]
      simpa using mul_le_mul (hm xy.1) (hm xy.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    exact (norm_sub_le _ _).trans (by linarith [hm (difference xy),h])
  have hKI : Integrable (fun xy => ‖K xy‖) (ν.prod ν) :=
    (integrable_const (2:ℝ)).mono' hKm.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall
          (fun xy => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hKb xy))
  have hKbound : (∫ xy,‖K xy‖ ∂ν.prod ν)≤M*α :=
    witness_covariance_bound ν p s α M hα hM hp hp1 hweak
  have hdiff : ‖complexPairTest ν θ x A-complexPairTest ν θ x B‖≤M*α := by
    unfold complexPairTest
    rw [← integral_sub (complexPair_integrable ν θ x A 1 hθm hθ hAm hA)
      (complexPair_integrable ν θ x B 1 hθm hθ hBm hB)]
    refine (norm_integral_le_of_norm_le hKI ?_).trans hKbound
    exact Filter.Eventually.of_forall (fun xy => by
      change ‖pairCoef θ x xy*A xy-pairCoef θ x xy*B xy‖≤‖K xy‖
      rw [←mul_sub]
      have he : A xy-B xy=(H xy:ℂ)*K xy := by unfold A B K;ring
      rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _≤1*(|H xy| *‖K xy‖) := mul_le_mul_of_nonneg_right (pairCoef_norm θ x hθ xy)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        _≤_ := by simpa using mul_le_mul_of_nonneg_right (hH xy) (norm_nonneg (K xy)))
  have hRI : Integrable (fun xy : ℝ×ℝ => R xy*‖m xy.1‖*‖m xy.2‖) (ν.prod ν) := by
    apply (integrable_const (1:ℝ)).mono' ((hRm.mul (hmm.comp measurable_fst).norm).mul
      (hmm.comp measurable_snd).norm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy => by
      change ‖R xy*‖m xy.1‖*‖m xy.2‖‖≤1
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hR xy) (norm_nonneg _)) (norm_nonneg _))]
      have h : R xy*‖m xy.1‖≤1 := by
        simpa using (mul_le_mul (hR1 xy) (hm xy.1) (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
      simpa using mul_le_mul h (hm xy.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
  have hBmagn : ‖complexPairTest ν θ x B‖≤FourierMeasureSelfCharge.rootNovelty ν R
      (fun y => ‖m y‖) := by
    unfold complexPairTest FourierMeasureSelfCharge.rootNovelty
    apply norm_integral_le_of_norm_le hRI
    exact Filter.Eventually.of_forall (fun xy => by
      change ‖pairCoef θ x xy*B xy‖≤R xy*‖m xy.1‖*‖m xy.2‖
      unfold B
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
      calc
        _≤1*(|H xy| *(‖m xy.1‖*‖m xy.2‖)) := mul_le_mul_of_nonneg_right (pairCoef_norm θ x hθ xy)
            (by positivity)
        _≤R xy*(‖m xy.1‖*‖m xy.2‖) := by
          simpa using (mul_le_mul_of_nonneg_right (hHR xy)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _=_ := by ring)
  have ha := pairTest_mean ν θ x H p s hθm hθ hHm hH
  change cmean p (fun t => pairTest ν θ (x+s t) H)=complexPairTest ν θ x A at ha
  rw [ha] at havg
  have htri := norm_sub_norm_le (complexPairTest ν θ x A) (complexPairTest ν θ x B)
  linarith

theorem macro_novelty_threshold (θ : ℝ → ℂ) (x : ℝ) (H R : ℝ × ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (M α : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hHm : Measurable H) (hRm : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hHR : ∀ xy, |H xy| ≤ R xy) (hM : ν.real Set.univ ≤ M) (hα : 0 ≤ α)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) (α ^ 2))
    (havg : 9 / 1000 ≤ ‖cmean p (fun t => pairTest ν θ (x + s t) H)‖)
    (herror : M * α ≤ 1 / 1000) :
    1/125≤FourierMeasureSelfCharge.rootNovelty ν R (fun y => ‖witnessMean p s y‖) := by
  have h := mean_witness_novelty ν θ x H R p s M α (9/1000) hθm hθ hHm hRm hR hR1 hHR
    hM hα hp hp1 hweak havg
  linarith

theorem sector_mean_lower (p : τ → ℝ) (Z : τ → ℂ) (u : ℂ) (g : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hu : ‖u‖ ≤ 1)
    (hsector : ∀ t, g ≤ (u * Z t).re) :
    g≤‖cmean p Z‖ := by
  have hmean : (u*cmean p Z).re=∑ t,p t*(u*Z t).re := by
    unfold cmean
    rw [Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show u*((p t:ℂ)*Z t) = (p t:ℂ)*(u*Z t) by ring]
    simp [Complex.mul_re]
  calc
    g = ∑ t,p t*g := by rw [←Finset.sum_mul,hp1,one_mul]
    _ ≤ ∑ t,p t*(u*Z t).re :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hsector t) (hp t))
    _ = (u*cmean p Z).re := hmean.symm
    _ ≤ ‖u*cmean p Z‖ := Complex.re_le_norm _
    _ ≤ ‖cmean p Z‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg (cmean p Z))

end FourierReverseGates


end
end FourierBank
