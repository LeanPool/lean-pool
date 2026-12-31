/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMeasureTransfer
public import LeanPool.BeurlingHelson.FourierMeasureSelfCharge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Pair tests and gate kernels for measures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMeasureGates
open MeasureTheory Complex FourierMeasureTransfer
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The Fourier transform at `t`, in the difference variable, of the kernel `H` against the weighted
product measure. -/
def pairTest (θ : ℝ → ℂ) (t : ℝ) (H : ℝ × ℝ → ℝ) : ℂ :=
  ∫ xy : ℝ × ℝ, pairWeight θ xy * χ t (difference xy) * (H xy:ℂ) ∂ν.prod ν

/-- The product of the pair weight of `θ` with the character at `t` of the difference. -/
def pairCoef (θ : ℝ → ℂ) (t : ℝ) (xy : ℝ × ℝ) : ℂ :=
  pairWeight θ xy * χ t (difference xy)

theorem pairCoef_norm (θ : ℝ → ℂ) (t : ℝ) (hθ : ∀ x, ‖θ x‖ ≤ 1) (xy : ℝ × ℝ) :
    ‖pairCoef θ t xy‖ ≤ 1 := by
  unfold pairCoef pairWeight
  rw [norm_mul,norm_mul,Complex.norm_conj,χ_norm,mul_one]
  simpa using mul_le_mul (hθ xy.1) (hθ xy.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)

theorem pairCoef_measurable (θ : ℝ → ℂ) (t : ℝ) (hθ : Measurable θ) :
    Measurable (pairCoef θ t) := by
  unfold pairCoef pairWeight difference
  exact ((hθ.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hθ.comp measurable_snd))).mul
    ((χ_measurable t).comp (measurable_fst.sub measurable_snd))

theorem pairTest_integrable (θ : ℝ → ℂ) (t : ℝ) (H : ℝ × ℝ → ℝ) (C : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ C) :
    Integrable (fun xy => pairCoef θ t xy * (H xy:ℂ)) (ν.prod ν) := by
  apply (integrable_const C).mono' ((pairCoef_measurable θ t hθm).mul
    (Complex.measurable_ofReal.comp hHm)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun xy => by
    change ‖pairCoef θ t xy * (H xy:ℂ)‖≤C
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (pairCoef_norm θ t hθ xy) (abs_nonneg _)).trans
      (by simpa using hH xy))

theorem pairTest_le (θ : ℝ → ℂ) (t : ℝ) (H : ℝ × ℝ → ℝ) (C : ℝ)
    (hθ : ∀ x, ‖θ x‖ ≤ 1) (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ C) :
    ‖pairTest ν θ t H‖ ≤ ∫ xy : ℝ × ℝ, |H xy| ∂ν.prod ν := by
  have hI : Integrable (fun xy => |H xy|) (ν.prod ν) :=
    (integrable_const C).mono' (continuous_abs.measurable.comp hHm).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xy => by rw [Real.norm_eq_abs,abs_abs]; exact hH xy))
  change ‖∫ xy, pairCoef θ t xy*(H xy:ℂ) ∂ν.prod ν‖ ≤ _
  apply norm_integral_le_of_norm_le hI
  exact Filter.Eventually.of_forall (fun xy => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (pairCoef_norm θ t hθ xy) (abs_nonneg (H xy)))

theorem pairTest_add (θ : ℝ → ℂ) (t : ℝ) (H J : ℝ × ℝ → ℝ) (C D : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ C)
    (hJm : Measurable J) (hJ : ∀ xy, |J xy| ≤ D) :
    pairTest ν θ t (fun xy => H xy+J xy) = pairTest ν θ t H+pairTest ν θ t J := by
  unfold pairTest
  change (∫ xy, pairCoef θ t xy * ((H xy+J xy:ℝ):ℂ) ∂ν.prod ν) = _
  simp only [Complex.ofReal_add,mul_add]
  exact integral_add (pairTest_integrable ν θ t H C hθm hθ hHm hH)
    (pairTest_integrable ν θ t J D hθm hθ hJm hJ)

theorem pairTest_sub (θ : ℝ → ℂ) (t : ℝ) (H J : ℝ × ℝ → ℝ) (C D : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ C)
    (hJm : Measurable J) (hJ : ∀ xy, |J xy| ≤ D) :
    pairTest ν θ t (fun xy => H xy-J xy) = pairTest ν θ t H-pairTest ν θ t J := by
  unfold pairTest
  change (∫ xy, pairCoef θ t xy * ((H xy-J xy:ℝ):ℂ) ∂ν.prod ν) = _
  simp only [Complex.ofReal_sub,mul_sub]
  exact integral_sub (pairTest_integrable ν θ t H C hθm hθ hHm hH)
    (pairTest_integrable ν θ t J D hθm hθ hJm hJ)

theorem pairTest_square (θ : ℝ → ℂ) (t : ℝ) (w : ℝ → ℝ) :
    pairTest ν θ t (fun xy => w xy.1*w xy.2) =
      (‖maskedFourier ν θ (fun x => (w x:ℂ)) t‖^2:ℝ) := by
  simpa only [pairTest,Complex.conj_ofReal,Complex.ofReal_mul] using
    fourier_pair_identity ν θ (fun x => (w x:ℂ)) t

theorem pairTest_comparison (θ : ℝ → ℂ) (t : ℝ) (F : ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hFm : Measurable F) (hF : ∀ x, |F x| ≤ 1) (hF0 : F 0 = 1) :
    pairTest ν θ t (fun xy => F (difference xy)) = 1 := by
  have h := reflected_unitary_multiplier ν θ hθm hθ hunit
    (fun x => χ t x*(F x:ℂ)) 1 (by norm_num)
    ((χ_measurable t).mul (Complex.measurable_ofReal.comp hFm))
    (fun x => by rw [norm_mul,χ_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]; exact hF x)
  have he : (fun xy : ℝ × ℝ => pairWeight θ xy*χ t (difference xy)*(F (difference xy):ℂ)) =
      fun xy => pairWeight θ xy*(χ t (difference xy)*(F (difference xy):ℂ)) := by
    funext xy;ring
  unfold pairTest
  rw [he,h,hF0,Complex.ofReal_one]
  unfold χ
  simp

section Generic
variable {X : Type*}
/-- The function `a` takes values in `[0,1]` everywhere. -/
def unitBound (a : X → ℝ) : Prop := ∀ x, 0 ≤ a x ∧ a x≤1

theorem unitBound_mul (a b : X → ℝ) (ha : unitBound a) (hb : unitBound b) :
    unitBound (fun x => a x*b x) := fun x => ⟨mul_nonneg (ha x).1 (hb x).1,
      by simpa using mul_le_mul (ha x).2 (hb x).2 (hb x).1 (by norm_num : (0:ℝ) ≤ 1)⟩

theorem unitBound_abs (a : X → ℝ) (ha : unitBound a) (x : X) : |a x|≤1 := by
  rw [abs_of_nonneg (ha x).1]
  exact (ha x).2

theorem unitBound_abs_sub (a b : X → ℝ) (ha : unitBound a) (hb : unitBound b) (x : X) :
    |a x-b x|≤1 := abs_le.mpr ⟨by linarith [(ha x).1,(hb x).2],by linarith [(ha x).2,(hb x).1]⟩

theorem abs_mul_bound (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b|≤1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ)≤1)

end Generic

theorem full_pair_telescope (θ : ℝ → ℂ) (t : ℝ) (U W a b c d : ℝ × ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hWm : Measurable W) (ham : Measurable a)
    (hbm : Measurable b) (hcm : Measurable c) (hdm : Measurable d)
    (hU : unitBound U) (hW : unitBound W) (ha : unitBound a)
    (hb : unitBound b) (hc : unitBound c) (hd : unitBound d) :
    pairTest ν θ t (fun xy => U xy*a xy*c xy) -
      pairTest ν θ t (fun xy => W xy*b xy*d xy) =
        pairTest ν θ t (fun xy => U xy*(a xy-b xy)*c xy) +
        pairTest ν θ t (fun xy => U xy*b xy*(c xy-d xy)) +
        pairTest ν θ t (fun xy => (U xy-W xy)*b xy*d xy) := by
  let L : ℝ × ℝ → ℝ := fun xy => U xy*a xy*c xy
  let R : ℝ × ℝ → ℝ := fun xy => W xy*b xy*d xy
  let H₁ : ℝ × ℝ → ℝ := fun xy => U xy*(a xy-b xy)*c xy
  let H₂ : ℝ × ℝ → ℝ := fun xy => U xy*b xy*(c xy-d xy)
  let H₃ : ℝ × ℝ → ℝ := fun xy => (U xy-W xy)*b xy*d xy
  have hL : ∀ xy, |L xy|≤1 := unitBound_abs L (unitBound_mul _ _ (unitBound_mul U a hU ha) hc)
  have hR : ∀ xy, |R xy|≤1 := unitBound_abs R (unitBound_mul _ _ (unitBound_mul W b hW hb) hd)
  have hLm : Measurable L := (hUm.mul ham).mul hcm
  have hRm : Measurable R := (hWm.mul hbm).mul hdm
  have h1m : Measurable H₁ := (hUm.mul (ham.sub hbm)).mul hcm
  have h2m : Measurable H₂ := (hUm.mul hbm).mul (hcm.sub hdm)
  have h3m : Measurable H₃ := ((hUm.sub hWm).mul hbm).mul hdm
  have h1 (xy : ℝ × ℝ) : |H₁ xy|≤1 := abs_mul_bound _ _
    (abs_mul_bound _ _ (unitBound_abs U hU xy) (unitBound_abs_sub a b ha hb xy))
    (unitBound_abs c hc xy)
  have h2 (xy : ℝ × ℝ) : |H₂ xy|≤1 := abs_mul_bound _ _
    (abs_mul_bound _ _ (unitBound_abs U hU xy) (unitBound_abs b hb xy))
    (unitBound_abs_sub c d hc hd xy)
  have h3 (xy : ℝ × ℝ) : |H₃ xy|≤1 := abs_mul_bound _ _
    (abs_mul_bound _ _ (unitBound_abs_sub U W hU hW xy) (unitBound_abs b hb xy))
    (unitBound_abs d hd xy)
  have h12 (xy : ℝ × ℝ) : |H₁ xy+H₂ xy|≤2 :=
    (abs_add_le _ _).trans (by linarith [h1 xy,h2 xy])
  have he : (fun xy => L xy-R xy) = fun xy => (H₁ xy+H₂ xy)+H₃ xy := by
    funext xy
    unfold L R H₁ H₂ H₃
    ring
  change pairTest ν θ t L-pairTest ν θ t R = pairTest ν θ t H₁+pairTest ν θ t H₂+pairTest ν θ t H₃
  rw [← pairTest_sub ν θ t L R 1 1 hθm hθ hLm hL hRm hR,he,
    pairTest_add ν θ t (fun xy => H₁ xy+H₂ xy) H₃ 2 1 hθm hθ (h1m.add h2m) h12 h3m h3,
    pairTest_add ν θ t H₁ H₂ 1 1 hθm hθ h1m h1 h2m h2]

theorem gate_pair_error (θ : ℝ → ℂ) (t : ℝ) (U W a b c d : ℝ × ℝ → ℝ)
    (e₁ e₂ e₃ : ℝ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hWm : Measurable W) (ham : Measurable a)
    (hbm : Measurable b) (hcm : Measurable c) (hdm : Measurable d)
    (hU : unitBound U) (hW : unitBound W) (ha : unitBound a)
    (hb : unitBound b) (hc : unitBound c) (hd : unitBound d)
    (hg₁ : ‖pairTest ν θ t (fun xy => U xy * (a xy - b xy) * c xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ t (fun xy => U xy * b xy * (c xy - d xy))‖ ≤ e₂)
    (hbase : (∫ xy, |U xy - W xy| ∂ν.prod ν) ≤ e₃) :
    ‖pairTest ν θ t (fun xy => U xy*a xy*c xy) -
      pairTest ν θ t (fun xy => W xy*b xy*d xy)‖ ≤ e₁+e₂+e₃ := by
  let H₃ : ℝ × ℝ → ℝ := fun xy => (U xy-W xy)*b xy*d xy
  have h3m : Measurable H₃ := ((hUm.sub hWm).mul hbm).mul hdm
  have h3 (xy : ℝ × ℝ) : |H₃ xy|≤1 := abs_mul_bound _ _
    (abs_mul_bound _ _ (unitBound_abs_sub U W hU hW xy) (unitBound_abs b hb xy))
    (unitBound_abs d hd xy)
  have hpoint (xy : ℝ × ℝ) : |H₃ xy|≤|U xy-W xy| := by
    unfold H₃
    rw [abs_mul,abs_mul,abs_of_nonneg (hb xy).1,abs_of_nonneg (hd xy).1]
    calc
      _ ≤ |U xy-W xy| *b xy*1 := mul_le_mul_of_nonneg_left (hd xy).2
        (mul_nonneg (abs_nonneg _) (hb xy).1)
      _ = |U xy-W xy| *b xy := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hb xy).2 (abs_nonneg (U xy-W xy))
  have hI1 : Integrable (fun xy => |H₃ xy|) (ν.prod ν) :=
    (integrable_const (1:ℝ)).mono' (continuous_abs.measurable.comp h3m).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xy => by rw [Real.norm_eq_abs,abs_abs]; exact h3 xy))
  have hI2 : Integrable (fun xy => |U xy-W xy|) (ν.prod ν) :=
    (integrable_const (1:ℝ)).mono'
        (continuous_abs.measurable.comp (hUm.sub hWm)).aestronglyMeasurable
      (Filter.Eventually.of_forall
          (fun xy => by rw [Real.norm_eq_abs,abs_abs]; exact unitBound_abs_sub U W hU hW xy))
  have hb3 : ‖pairTest ν θ t H₃‖≤e₃ :=
    ((pairTest_le ν θ t H₃ 1 hθ h3m h3).trans (integral_mono hI1 hI2 hpoint)).trans hbase
  rw [full_pair_telescope ν θ t U W a b c d hθm hθ hUm hWm ham hbm hcm hdm hU hW ha hb hc hd]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hg₁ hg₂)) hb3)

/-- The floored power `(max (w x) δ) ^ τ`. -/
def floorPow (w : ℝ → ℝ) (δ τ : ℝ) (x : ℝ) : ℝ := (max (w x) δ)^τ

/-- The product `w x * w y` as a function of the pair. -/
def pairProd (w : ℝ → ℝ) (xy : ℝ × ℝ) : ℝ := w xy.1*w xy.2

/-- The value of `w` at the difference `x - y` of the pair. -/
def diffProxy (w : ℝ → ℝ) (xy : ℝ × ℝ) : ℝ := w (difference xy)

theorem floorPow_bounds (w : ℝ → ℝ) (δ τ : ℝ)
    (hw : unitBound w) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hτ : 0 ≤ τ) :
    unitBound (floorPow w δ τ) := fun x =>
  ⟨Real.rpow_nonneg (hδ.trans (le_max_right _ _)) _,
    Real.rpow_le_one (hδ.trans (le_max_right _ _)) (max_le (hw x).2 hδ1) hτ⟩

theorem floorPow_measurable (w : ℝ → ℝ) (δ τ : ℝ)
    (hwm : Measurable w) (hτ : 0 ≤ τ) : Measurable (floorPow w δ τ) :=
  (Real.continuous_rpow_const hτ).measurable.comp (hwm.max measurable_const)

theorem pairProd_bounds (w : ℝ → ℝ) (hw : unitBound w) : unitBound (pairProd w) :=
  unitBound_mul _ _ (fun xy => hw xy.1) (fun xy => hw xy.2)

theorem pairProd_measurable (w : ℝ → ℝ) (hwm : Measurable w) :
    Measurable (pairProd w) := (hwm.comp measurable_fst).mul (hwm.comp measurable_snd)

theorem diffProxy_bounds (w : ℝ → ℝ) (hw : unitBound w) : unitBound (diffProxy w) :=
  fun _xy => hw _

theorem diffProxy_measurable (w : ℝ → ℝ) (hwm : Measurable w) :
    Measurable (diffProxy w) := hwm.comp (measurable_fst.sub measurable_snd)

theorem full_gate_goodness (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (δ τ σ e₁ e₂ e₃ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hg₁ : ‖pairTest ν θ t (fun xy => pairProd U xy *
        (pairProd (floorPow w δ τ) xy - diffProxy (floorPow w (δ * δ) τ) xy) *
        pairProd (floorPow z δ σ) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ t (fun xy => pairProd U xy * diffProxy (floorPow w (δ * δ) τ) xy *
        (pairProd (floorPow z δ σ) xy - diffProxy (floorPow z (δ * δ) σ) xy))‖ ≤ e₂)
    (hbase : (∫ xy, |pairProd U xy - diffProxy U xy| ∂ν.prod ν) ≤ e₃) :
    |‖maskedFourier ν θ (fun x => (U x*floorPow w δ τ x*floorPow z δ σ x:ℝ)) t‖^2-1|≤
        e₁+e₂+e₃ := by
  have hδ20 : 0≤δ*δ := mul_nonneg hδ hδ
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ]
  let A := pairProd U
  let B := diffProxy U
  let a := pairProd (floorPow w δ τ)
  let b := diffProxy (floorPow w (δ*δ) τ)
  let c := pairProd (floorPow z δ σ)
  let d := diffProxy (floorPow z (δ*δ) σ)
  have h := gate_pair_error ν θ t A B a b c d e₁ e₂ e₃ hθm hθ
    (pairProd_measurable U hUm) (diffProxy_measurable U hUm)
    (pairProd_measurable _ (floorPow_measurable w δ τ hwm hτ))
    (diffProxy_measurable _ (floorPow_measurable w (δ*δ) τ hwm hτ))
    (pairProd_measurable _ (floorPow_measurable z δ σ hzm hσ))
    (diffProxy_measurable _ (floorPow_measurable z (δ*δ) σ hzm hσ))
    (pairProd_bounds _ hU) (diffProxy_bounds _ hU)
    (pairProd_bounds _ (floorPow_bounds w δ τ hw hδ hδ1 hτ))
    (diffProxy_bounds _ (floorPow_bounds w (δ*δ) τ hw hδ20 hδ21 hτ))
    (pairProd_bounds _ (floorPow_bounds z δ σ hz hδ hδ1 hσ))
    (diffProxy_bounds _ (floorPow_bounds z (δ*δ) σ hz hδ20 hδ21 hσ)) hg₁ hg₂ hbase
  let m : ℝ → ℝ := fun x => U x*floorPow w δ τ x*floorPow z δ σ x
  let M : ℝ → ℝ := fun x => U x*floorPow w (δ*δ) τ x*floorPow z (δ*δ) σ x
  have heL : (fun xy => A xy*a xy*c xy) = fun xy => m xy.1*m xy.2 := by
    funext xy
    unfold A a c m pairProd
    ring
  have heR : (fun xy => B xy*b xy*d xy) = fun xy => M (difference xy) := rfl
  have hM : unitBound M := unitBound_mul _ _
    (unitBound_mul _ _ hU (floorPow_bounds w (δ*δ) τ hw hδ20 hδ21 hτ))
      (floorPow_bounds z (δ*δ) σ hz hδ20 hδ21 hσ)
  have hMm : Measurable M := (hUm.mul (floorPow_measurable w (δ*δ) τ hwm hτ)).mul
      (floorPow_measurable z (δ*δ) σ hzm hσ)
  have hM0 : M 0=1 := by
    unfold M floorPow
    rw [hU0,hw0,hz0,max_eq_left hδ21,Real.one_rpow,Real.one_rpow]
    norm_num
  rw [heL,heR,pairTest_square ν θ t m,
    pairTest_comparison ν θ t M hθm hθ hunit hMm (unitBound_abs _ hM) hM0] at h
  change ‖((‖maskedFourier ν θ (fun x => (m x:ℂ)) t‖^2:ℝ):ℂ)-1‖≤_ at h
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

/-- The path `floorPow w δ t` for `t ≤ 1`, then linear interpolation from `max (w x) δ` to `w x`. -/
def floorPath (w : ℝ → ℝ) (δ t : ℝ) (x : ℝ) : ℝ :=
  if t≤1 then floorPow w δ t x else (2-t)*max (w x) δ+(t-1)*w x

theorem floorPath_properties (w : ℝ → ℝ) (δ t : ℝ)
    (hw : unitBound w) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (x : ℝ) :
    w x≤floorPath w δ t x ∧ floorPath w δ t x≤1 ∧
      |floorPath w δ t x-floorPow w δ (min t 1) x|≤δ := by
  have hv0 : 0<max (w x) δ := hδ.trans_le (le_max_right _ _)
  have hv1 : max (w x) δ≤1 := max_le (hw x).2 hδ1
  have hvw : w x≤max (w x) δ := le_max_left _ _
  have hdiff : max (w x) δ-w x≤δ := by
    rcases le_total (w x) δ with h | h
    · rw [max_eq_right h];linarith [(hw x).1]
    · rw [max_eq_left h];linarith [hδ]
  by_cases ht1 : t≤1
  · rw [floorPath,ite_eq_left ht1,min_eq_left ht1]
    refine ⟨?_,(floorPow_bounds w δ t hw hδ.le hδ1 ht x).2,by simp [hδ.le]⟩
    unfold floorPow
    have he := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 ht1
    rw [Real.rpow_one] at he
    exact hvw.trans he
  · have ht1' : 1≤t := le_of_not_ge ht1
    rw [floorPath,ite_eq_right ht1,min_eq_right ht1']
    unfold floorPow
    rw [Real.rpow_one]
    have hdiff2 : 0≤(2-t)*(max (w x) δ-w x) := mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hvw)
    have hdiff3 : 0≤(t-1)*(max (w x) δ-w x) := mul_nonneg (sub_nonneg.mpr ht1') (sub_nonneg.mpr hvw)
    have hdiff4 : (t-1)*(max (w x) δ-w x)≤δ := by
      exact (mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr ht1')).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (show t-1≤1 by linarith) hδ.le])
    refine ⟨by nlinarith only [hdiff2],by nlinarith only [hdiff3,hv1],?_⟩
    rw [show (2-t)*max (w x) δ+(t-1)*w x-max (w x) δ=
      -((t-1)*(max (w x) δ-w x)) by ring,abs_neg,abs_of_nonneg hdiff3]
    exact hdiff4

theorem floorPath_bounds (w : ℝ → ℝ) (δ t : ℝ)
    (hw : unitBound w) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    unitBound (floorPath w δ t) := fun x =>
  ⟨(hw x).1.trans (floorPath_properties w δ t hw hδ hδ1 ht ht2 x).1,
      (floorPath_properties w δ t hw hδ hδ1 ht ht2 x).2.1⟩

theorem floorPath_measurable (w : ℝ → ℝ) (δ t : ℝ)
    (hwm : Measurable w) (ht : 0 ≤ t) : Measurable (floorPath w δ t) := by
  by_cases h : t≤1
  · have he : floorPath w δ t = floorPow w δ t := by
      funext x
      exact ite_eq_left h
    rw [he]
    exact floorPow_measurable w δ t hwm ht
  · have he : floorPath w δ t = fun x => (2-t)*max (w x) δ+(t-1)*w x := by
      funext x
      exact ite_eq_right h
    rw [he]
    exact (measurable_const.mul (hwm.max measurable_const)).add (measurable_const.mul hwm)

theorem fourier_mask_difference (θ : ℝ → ℂ) (t : ℝ) (w z : ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hwm : Measurable w) (hzm : Measurable z) (hw : unitBound w) (hz : unitBound z) :
    ‖maskedFourier ν θ (fun x => (w x:ℂ)) t -
      maskedFourier ν θ (fun x => (z x:ℂ)) t‖ ≤ ∫ x, |w x-z x| ∂ν := by
  have hi (v : ℝ→ℝ) (hm : Measurable v) (hb : unitBound v) :
      Integrable (fun x => θ x*χ t x*(v x:ℂ)) ν := by
    apply (integrable_const (1:ℝ)).mono'
      ((hθm.mul (χ_measurable t)).mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖θ x*χ t x*(v x:ℂ)‖≤1
      rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (hθ x) (unitBound_abs v hb x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
  unfold maskedFourier
  rw [← integral_sub (hi w hwm hw) (hi z hzm hz)]
  have hI : Integrable (fun x => |w x-z x|) ν :=
    (integrable_const (1:ℝ)).mono'
        (continuous_abs.measurable.comp (hwm.sub hzm)).aestronglyMeasurable
      (Filter.Eventually.of_forall
          (fun x => by rw [Real.norm_eq_abs,abs_abs]; exact unitBound_abs_sub w z hw hz x))
  apply norm_integral_le_of_norm_le hI
  exact Filter.Eventually.of_forall (fun x => by
    change ‖θ x*χ t x*(w x:ℂ)-θ x*χ t x*(z x:ℂ)‖≤|w x-z x|
    rw [←mul_sub,
        norm_mul,norm_mul,χ_norm,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (hθ x) (abs_nonneg (w x-z x)))

theorem fourier_mask_uniform_difference (θ : ℝ → ℂ) (t : ℝ) (w z : ℝ → ℝ) (M ε : ℝ)
    (hM : ν.real Set.univ ≤ M) (hε : 0 ≤ ε)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hwm : Measurable w) (hzm : Measurable z) (hw : unitBound w) (hz : unitBound z)
    (hclose : ∀ x, |w x - z x| ≤ ε) :
    ‖maskedFourier ν θ (fun x => (w x:ℂ)) t -
      maskedFourier ν θ (fun x => (z x:ℂ)) t‖≤M*ε := by
  have hI : Integrable (fun x => |w x-z x|) ν :=
    (integrable_const ε).mono' (continuous_abs.measurable.comp (hwm.sub hzm)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_abs]; exact hclose x))
  calc
    _ ≤ ∫ x, |w x-z x| ∂ν := fourier_mask_difference ν θ t w z hθm hθ hwm hzm hw hz
    _ ≤ ∫ _ : ℝ, ε ∂ν := integral_mono hI (integrable_const _) hclose
    _ = ν.real Set.univ*ε := by simp [integral_const,smul_eq_mul]
    _ ≤ M*ε := mul_le_mul_of_nonneg_right hM hε

theorem unit_product_distance (u a b c d : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 1) (_ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (_hd : 0 ≤ d ∧ d ≤ 1) :
    |u*a*b-u*c*d|≤|a-c|+|b-d| := by
  rw [show u*a*b-u*c*d = (u*(a-c)*b)+(u*c*(b-d)) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg hu.1,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  have h1 : u*|a-c| *b≤|a-c| := by
    calc
      _ ≤ u*|a-c| *1 := mul_le_mul_of_nonneg_left hb.2 (mul_nonneg hu.1 (abs_nonneg _))
      _ = u*|a-c| := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hu.2 (abs_nonneg (a-c))
  have h2 : u*c*|b-d|≤|b-d| := by
    have hh : u*c≤1 := by simpa using mul_le_mul hu.2 hc.2 hc.1 (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (b-d))
  linarith

theorem full_path_square (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ)
    (δ r s M e₁ e₂ e₃ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hM : ν.real Set.univ ≤ M) (hseam : 2 * M * δ ≤ 1 / 50) (herrors : e₁ + e₂ + e₃ ≤ 1 / 10)
    (hg₁ : ‖pairTest ν θ t (fun xy => pairProd U xy *
        (pairProd (floorPow w δ (min r 1)) xy - diffProxy (floorPow w (δ * δ) (min r 1)) xy) *
        pairProd (floorPow z δ (min s 1)) xy)‖ ≤ e₁)
    (hg₂ : ‖pairTest ν θ t (fun xy => pairProd U xy * diffProxy (floorPow w (δ * δ) (min r 1)) xy *
        (pairProd (floorPow z δ (min s 1)) xy - diffProxy (floorPow z (δ * δ) (min s 1)) xy))‖ ≤ e₂)
    (hbase : (∫ xy, |pairProd U xy - diffProxy U xy| ∂ν.prod ν) ≤ e₃) :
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
  have hgood := full_gate_goodness ν θ t U w z δ (min r 1) (min s 1) e₁ e₂ e₃
    hθm hθ hunit hUm hwm hzm hU hw hz hU0 hw0 hz0 hδ.le hδ1 hr' hs' hg₁ hg₂ hbase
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

theorem real_power_time_lipschitz (a δ r s : ℝ)
    (hδ : 0 < δ) (ha : δ ≤ a) (ha1 : a ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |a^r-a^s|≤(-Real.log δ)*|r-s| := by
  have hap : 0<a := hδ.trans_le ha
  have hlog : |Real.log a|≤-Real.log δ := by
    rw [abs_of_nonpos (Real.log_nonpos hap.le ha1)]
    exact neg_le_neg (Real.log_le_log hδ ha)
  have hderiv (x : ℝ) (hx : x∈Set.Ici (0:ℝ)) :
      HasDerivWithinAt (fun x : ℝ => a^x) (a^x * Real.log a) (Set.Ici 0) x :=
    (Real.hasStrictDerivAt_const_rpow hap x).hasDerivAt.hasDerivWithinAt
  have hb (x : ℝ) (hx : x∈Set.Ici (0:ℝ)) : ‖a^x*Real.log a‖≤-Real.log δ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hap.le _)]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one hap.le ha1 hx) (abs_nonneg _)).trans
      (by simpa using hlog)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hb (convex_Ici _) hs hr

theorem floorPow_time_lipschitz (w : ℝ → ℝ) (δ r s : ℝ) (hw : unitBound w)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : ℝ) :
    |floorPow w δ r x-floorPow w δ s x|≤(-Real.log δ)*|r-s| :=
  real_power_time_lipschitz (max (w x) δ) δ r s hδ (le_max_right _ _)
    (max_le (hw x).2 hδ1) hr hs

theorem pair_floor_lipschitz (w : ℝ → ℝ) (δ r s : ℝ) (hw : unitBound w)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (xy : ℝ × ℝ) :
    |pairProd (floorPow w δ r) xy-pairProd (floorPow w δ s) xy|≤
      2*(-Real.log δ)*|r-s| := by
  have h := unit_product_distance 1 (floorPow w δ r xy.1) (floorPow w δ r xy.2)
    (floorPow w δ s xy.1) (floorPow w δ s xy.2) (by norm_num)
    (floorPow_bounds w δ r hw hδ.le hδ1 hr xy.1)
    (floorPow_bounds w δ r hw hδ.le hδ1 hr xy.2)
    (floorPow_bounds w δ s hw hδ.le hδ1 hs xy.1)
    (floorPow_bounds w δ s hw hδ.le hδ1 hs xy.2)
  unfold pairProd
  simp only [one_mul] at h
  linarith only [h,floorPow_time_lipschitz w δ r s hw hδ hδ1 hr hs xy.1,
    floorPow_time_lipschitz w δ r s hw hδ hδ1 hr hs xy.2]

theorem proxy_floor_lipschitz (w : ℝ → ℝ) (δ r s : ℝ) (hw : unitBound w)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (xy : ℝ × ℝ) :
    |diffProxy (floorPow w (δ*δ) r) xy-diffProxy (floorPow w (δ*δ) s) xy|≤
      2*(-Real.log δ)*|r-s| := by
  have h := floorPow_time_lipschitz w (δ*δ) r s hw (mul_pos hδ hδ)
    (by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ.le]) hr hs (difference xy)
  rw [Real.log_mul hδ.ne' hδ.ne'] at h
  unfold diffProxy
  linarith only [h]

/-- The defect of `w` and the partner from `z`, multiplied by the leading pair factor. -/
def gateKernelWith (leading : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (δ r s : ℝ)
    (partnerProxy : Bool) (xy : ℝ × ℝ) : ℝ :=
  leading xy * (pairProd (floorPow w δ r) xy - diffProxy (floorPow w (δ * δ) r) xy) *
    (if partnerProxy then diffProxy (floorPow z (δ * δ) s) xy else pairProd (floorPow z δ s) xy)

theorem gateKernelWith_measurable (leading : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hLeading : Measurable leading) (hwm : Measurable w) (hzm : Measurable z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Measurable (gateKernelWith leading w z δ r s b) := by
  cases b
  · exact (hLeading.mul
      ((pairProd_measurable _ (floorPow_measurable w δ r hwm hr)).sub
      (diffProxy_measurable _ (floorPow_measurable w (δ*δ) r hwm hr)))).mul
      (pairProd_measurable _ (floorPow_measurable z δ s hzm hs))
  · exact (hLeading.mul
      ((pairProd_measurable _ (floorPow_measurable w δ r hwm hr)).sub
      (diffProxy_measurable _ (floorPow_measurable w (δ*δ) r hwm hr)))).mul
      (diffProxy_measurable _ (floorPow_measurable z (δ*δ) s hzm hs))

theorem gateKernelWith_abs_bound (leading : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hLeadBound : ∀ xy, |leading xy| ≤ 1) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (xy : ℝ × ℝ) : |gateKernelWith leading w z δ r s b xy|≤1 := by
  have hδ20 : 0≤δ*δ := mul_nonneg hδ hδ
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ]
  have ha := pairProd_bounds _ (floorPow_bounds w δ r hw hδ hδ1 hr)
  have hb := diffProxy_bounds _ (floorPow_bounds w (δ*δ) r hw hδ20 hδ21 hr)
  have hc := pairProd_bounds _ (floorPow_bounds z δ s hz hδ hδ1 hs)
  have hd := diffProxy_bounds _ (floorPow_bounds z (δ*δ) s hz hδ20 hδ21 hs)
  unfold gateKernelWith
  apply abs_mul_bound
  · exact abs_mul_bound _ _ (hLeadBound xy)
        (unitBound_abs_sub _ _ ha hb xy)
  · cases b
    · exact unitBound_abs _ hc xy
    · exact unitBound_abs _ hd xy

theorem gateKernelWith_lipschitz (leading : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (δ r s r' s' : ℝ) (b : Bool)
    (hLeadBound : ∀ xy, |leading xy| ≤ 1) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s') (xy : ℝ × ℝ) :
    |gateKernelWith leading w z δ r s b xy-gateKernelWith leading w z δ r' s' b xy|≤
      4*(-Real.log δ)*(|r-r'|+|s-s'|) := by
  let A : ℝ → ℝ := fun t => pairProd (floorPow w δ t) xy-diffProxy (floorPow w (δ*δ) t) xy
  let B : ℝ → ℝ := fun t => if b then diffProxy (floorPow z (δ*δ) t) xy else pairProd
      (floorPow z δ t) xy
  have hδ20 : 0≤δ*δ := mul_nonneg hδ.le hδ.le
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ.le]
  have hA (t : ℝ) (ht : 0≤t) : |A t|≤1 :=
    unitBound_abs_sub _ _
      (pairProd_bounds _ (floorPow_bounds w δ t hw hδ.le hδ1 ht))
      (diffProxy_bounds _ (floorPow_bounds w (δ*δ) t hw hδ20 hδ21 ht)) xy
  have hB (t : ℝ) (ht : 0≤t) : |B t|≤1 := by
    unfold B
    cases b
    · exact unitBound_abs _ (pairProd_bounds _ (floorPow_bounds z δ t hz hδ.le hδ1 ht)) xy
    · exact unitBound_abs _ (diffProxy_bounds _ (floorPow_bounds z (δ*δ) t hz hδ20 hδ21 ht)) xy
  have hAl : |A r-A r'|≤4*(-Real.log δ)*|r-r'| := by
    unfold A
    rw [show pairProd (floorPow w δ r) xy-diffProxy (floorPow w (δ*δ) r) xy-
      (pairProd (floorPow w δ r') xy-diffProxy (floorPow w (δ*δ) r') xy) =
      (pairProd (floorPow w δ r) xy-pairProd (floorPow w δ r') xy) +
      -(diffProxy (floorPow w (δ*δ) r) xy-diffProxy (floorPow w (δ*δ) r') xy) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith only [pair_floor_lipschitz w δ r r' hw hδ hδ1 hr hr' xy,
      proxy_floor_lipschitz w δ r r' hw hδ hδ1 hr hr' xy]
  have hBl : |B s-B s'|≤2*(-Real.log δ)*|s-s'| := by
    unfold B
    cases b
    · exact pair_floor_lipschitz z δ s s' hz hδ hδ1 hs hs' xy
    · exact proxy_floor_lipschitz z δ s s' hz hδ hδ1 hs hs' xy
  have hUb : |leading xy|≤1 := hLeadBound xy
  change |leading xy*A r*B s-leading xy*A r'*B s'|≤_
  rw [show leading xy*A r*B s-leading xy*A r'*B s' =
    leading xy*(A r-A r')*B s+leading xy*A r'*(B s-B s') by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have h1 : |leading xy| * |A r-A r'| * |B s|≤|A r-A r'| := by
    calc
      _ ≤ |leading xy| * |A r-A r'| * 1 :=
        mul_le_mul_of_nonneg_left (hB s hs) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |leading xy| * |A r-A r'| := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hUb (abs_nonneg (A r-A r'))
  have h2 : |leading xy| * |A r'| * |B s-B s'|≤|B s-B s'| := by
    have hh : |leading xy| * |A r'|≤1 := by
      simpa using mul_le_mul hUb (hA r' hr') (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (B s-B s'))
  have hlog : 0≤-Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  nlinarith only [h1,h2,hAl,hBl,mul_nonneg hlog (abs_nonneg (s-s'))]

/-- The gate kernel: `U` pair product, times a product-minus-difference defect of `w`, times a
partner factor from `z`. -/
def gateKernel (U w z : ℝ → ℝ) (δ r s : ℝ) (partnerProxy : Bool) (xy : ℝ × ℝ) : ℝ :=
  gateKernelWith (pairProd U) w z δ r s partnerProxy xy

theorem gateKernel_measurable (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Measurable (gateKernel U w z δ r s b) :=
  gateKernelWith_measurable (pairProd U) w z δ r s b (pairProd_measurable U hUm)
    hwm hzm hr hs

theorem gateKernel_abs_bound (U w z : ℝ → ℝ) (δ r s : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (xy : ℝ × ℝ) : |gateKernel U w z δ r s b xy|≤1 :=
  gateKernelWith_abs_bound (pairProd U) w z δ r s b
    (unitBound_abs _ (pairProd_bounds U hU)) hw hz hδ hδ1 hr hs xy

theorem gateKernel_lipschitz (U w z : ℝ → ℝ) (δ r s r' s' : ℝ) (b : Bool)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s') (xy : ℝ × ℝ) :
    |gateKernel U w z δ r s b xy-gateKernel U w z δ r' s' b xy|≤
      4*(-Real.log δ)*(|r-r'|+|s-s'|) :=
  gateKernelWith_lipschitz (pairProd U) w z δ r s r' s' b
    (unitBound_abs _ (pairProd_bounds U hU)) hw hz hδ hδ1 hr hs hr' hs' xy

theorem pairTest_diff_bound (θ : ℝ → ℂ) (t : ℝ) (H J : ℝ × ℝ → ℝ) (M ε : ℝ)
    (hM : ν.real Set.univ ≤ M) (hε : 0 ≤ ε)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hJm : Measurable J)
    (hH : ∀ xy, |H xy| ≤ 1) (hJ : ∀ xy, |J xy| ≤ 1)
    (hclose : ∀ xy, |H xy - J xy| ≤ ε) :
    ‖pairTest ν θ t H-pairTest ν θ t J‖≤M^2*ε := by
  rw [← pairTest_sub ν θ t H J 1 1 hθm hθ hHm hH hJm hJ]
  have hIm : Measurable (fun xy => |H xy-J xy|) := continuous_abs.measurable.comp (hHm.sub hJm)
  have hI : Integrable (fun xy => |H xy-J xy|) (ν.prod ν) :=
    (integrable_const ε).mono' hIm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xy => by rw [Real.norm_eq_abs,abs_abs]; exact hclose xy))
  calc
    _ ≤ ∫ xy : ℝ×ℝ, |H xy-J xy| ∂ν.prod ν :=
      pairTest_le ν θ t _ ε hθ (hHm.sub hJm) hclose
    _ ≤ ∫ _ : ℝ×ℝ, ε ∂ν.prod ν := integral_mono hI (integrable_const _) hclose
    _ = (ν.prod ν).real Set.univ*ε := by simp [integral_const,smul_eq_mul]
    _ ≤ M^2*ε := mul_le_mul_of_nonneg_right
      (FourierMeasureSelfCharge.pairMass_bound ν M hM) hε

theorem gateKernelWith_mesh_transfer (θ : ℝ → ℂ) (t : ℝ) (leading : ℝ × ℝ → ℝ)
    (w z : ℝ → ℝ) (δ r s r' s' M : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hLeading : Measurable leading) (hwm : Measurable w) (hzm : Measurable z)
    (hLeadBound : ∀ xy, |leading xy| ≤ 1) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s')
    (hNearR : |r - r'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hNearS : |s - s'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hTest : ‖pairTest ν θ t (gateKernelWith leading w z δ r' s' b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (gateKernelWith leading w z δ r s b)‖≤2/100 := by
  let L := -Real.log δ
  have hL : 0≤L := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  let ε := 4*L*(|r-r'|+|s-s'|)
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hdiff := pairTest_diff_bound ν θ t (gateKernelWith leading w z δ r s b)
    (gateKernelWith leading w z δ r' s' b) M ε hν hε hθm hθ
    (gateKernelWith_measurable leading w z δ r s b hLeading hwm hzm hr hs)
    (gateKernelWith_measurable leading w z δ r' s' b hLeading hwm hzm hr' hs')
    (gateKernelWith_abs_bound leading w z δ r s b hLeadBound hw hz hδ.le hδ1 hr hs)
    (gateKernelWith_abs_bound leading w z δ r' s' b hLeadBound hw hz hδ.le hδ1 hr' hs')
    (gateKernelWith_lipschitz leading w z δ r s r' s' b hLeadBound hw hz hδ hδ1 hr hs hr' hs')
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
  have htri := norm_sub_norm_le (pairTest ν θ t (gateKernelWith leading w z δ r s b))
    (pairTest ν θ t (gateKernelWith leading w z δ r' s' b))
  linarith

theorem gate_mesh_transfer (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ r s r' s' M : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 0 ≤ r') (hs' : 0 ≤ s')
    (hNearR : |r - r'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hNearS : |s - s'| ≤ 1 / (1600 * M ^ 2 * (1 - Real.log δ)))
    (hTest : ‖pairTest ν θ t (gateKernel U w z δ r' s' b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (gateKernel U w z δ r s b)‖≤2/100 :=
  gateKernelWith_mesh_transfer ν θ t (pairProd U) w z δ r s r' s' M b hM hν hθm hθ
    (pairProd_measurable U hUm) hwm hzm (unitBound_abs _ (pairProd_bounds U hU))
    hw hz hδ hδ1 hr hs hr' hs' hNearR hNearS hTest

theorem χ_time_continuous (x : ℝ) : Continuous (fun t => χ t x) := by
  unfold χ
  fun_prop

theorem pairTest_continuous (θ : ℝ → ℂ) (H : ℝ × ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : Measurable H) (hH : ∀ xy, |H xy| ≤ 1) :
    Continuous (fun t => pairTest ν θ t H) := by
  unfold pairTest
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · intro t
    exact ((pairCoef_measurable θ t hθm).mul
        (Complex.measurable_ofReal.comp hHm)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (fun xy => by
      change ‖pairCoef θ t xy*(H xy:ℂ)‖≤1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (pairCoef_norm θ t hθ xy) (hH xy) (abs_nonneg _)
          (by norm_num : (0:ℝ)≤1))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun xy =>
      (continuous_const.mul (χ_time_continuous (difference xy))).mul continuous_const)

theorem gate_set_open {ι : Type*} (S : Finset ι) (θ : ℝ → ℂ) (H : ι → ℝ × ℝ → ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hHm : ∀ i, Measurable (H i)) (hH : ∀ i xy, |H i xy| ≤ 1) :
    IsOpen {t : ℝ | ∀ i∈S, ‖pairTest ν θ t (H i)‖<1/100} := by
  have he : {t : ℝ | ∀ i∈S, ‖pairTest ν θ t (H i)‖<1/100} =
      ⋂ i∈S, {t : ℝ | ‖pairTest ν θ t (H i)‖<1/100} := by ext t; simp
  rw [he]
  exact isOpen_biInter_finset (fun i _ => isOpen_lt
    (pairTest_continuous ν θ (H i) hθm hθ (hHm i) (hH i)).norm continuous_const)

/-- The integral `∫ ‖χ h x - 1‖ ∂ν` measuring the effect of a frequency shift `h`. -/
def translateControl (h : ℝ) : ℝ := ∫ x, ‖χ h x-1‖ ∂ν

theorem translateControl_continuous : Continuous (translateControl ν) := by
  unfold translateControl
  apply continuous_of_dominated (bound:=fun _ => (2:ℝ))
  · intro t
    exact ((χ_measurable t).sub measurable_const).norm.aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (fun x => by
      change ‖‖χ t x-1‖‖≤2
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by rw [χ_norm,norm_one];norm_num))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun x => ((χ_time_continuous x).sub continuous_const).norm)

omit [IsFiniteMeasure ν] in
theorem translateControl_zero : translateControl ν 0 = 0 := by
  unfold translateControl χ
  simp

theorem maskedFourier_translation_bound (θ w : ℝ → ℂ) (t s : ℝ)
    (hθm : Measurable θ) (hwm : Measurable w) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖maskedFourier ν θ w t-maskedFourier ν θ w s‖≤translateControl ν (t-s) := by
  have hI (r : ℝ) : Integrable (fun x => θ x*χ r x*w x) ν := by
    apply (integrable_const (1:ℝ)).mono'
      ((hθm.mul (χ_measurable r)).mul hwm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖θ x*χ r x*w x‖≤1
      rw [norm_mul,norm_mul,χ_norm,mul_one]
      simpa using mul_le_mul (hθ x) (hw x) (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
  unfold maskedFourier translateControl
  rw [← integral_sub (hI t) (hI s)]
  have hbI : Integrable (fun x => ‖χ (t-s) x-1‖) ν :=
    (integrable_const (2:ℝ)).mono'
        ((χ_measurable (t-s)).sub measurable_const).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by rw [χ_norm,norm_one];norm_num)))
  apply norm_integral_le_of_norm_le hbI
  exact Filter.Eventually.of_forall (fun x => by
    change ‖θ x*χ t x*w x-θ x*χ s x*w x‖≤‖χ (t-s) x-1‖
    have he : χ t x = χ (t-s) x*χ s x := by rw [← χ_add_time,sub_add_cancel]
    rw [he,show θ x*(χ (t-s) x*χ s x)*w x-θ x*χ s x*w x=
      θ x*χ s x*w x*(χ (t-s) x-1) by ring]
    simp only [norm_mul,χ_norm,mul_one]
    have hB : ‖θ x‖*‖w x‖≤1 := by
      simpa using mul_le_mul (hθ x) (hw x) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg (χ (t-s) x-1)))

theorem maskedFourier_uniformContinuous (θ w : ℝ → ℂ)
    (hθm : Measurable θ) (hwm : Measurable w) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ 1) :
    UniformContinuous (maskedFourier ν θ w) := by
  apply Metric.uniformContinuous_iff.2
  intro ε hε
  have hc := Metric.continuousAt_iff.mp (show ContinuousAt (translateControl ν) 0 from
    (translateControl_continuous ν).continuousAt)
  obtain ⟨δ,hδ,hc⟩ := hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro t s hts
  rw [dist_eq_norm]
  have hx : dist (t-s) 0<δ := by simpa [Real.dist_eq] using hts
  have hh := hc hx
  rw [translateControl_zero,Real.dist_eq,sub_zero] at hh
  exact (maskedFourier_translation_bound ν θ w t s hθm hwm hθ hw).trans_lt
    ((le_abs_self _).trans_lt hh)

theorem floorPath_continuous_time (w : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    Continuous (fun t => floorPath w δ t x) := by
  have he : (fun t => floorPath w δ t x) = fun t =>
      (max (w x) δ)^(min t 1)+max (t-1) 0*(w x-max (w x) δ) := by
    funext t
    by_cases ht : t≤1
    · rw [floorPath,ite_eq_left ht,min_eq_left ht,max_eq_right
          (sub_nonpos.mpr ht),zero_mul,add_zero]
      rfl
    · rw [floorPath,ite_eq_right ht,min_eq_right (le_of_not_ge ht),
        Real.rpow_one,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
      ring
  rw [he]
  exact ((Real.continuous_const_rpow (ne_of_gt (hδ.trans_le (le_max_right _ _)))).comp
    (continuous_id.min continuous_const)).add
    (((continuous_id.sub continuous_const).max continuous_const).mul continuous_const)

theorem full_path_continuous_square (θ : ℝ → ℂ) (U w z : ℝ → ℝ) (δ t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ContinuousOn (fun rs : ℝ×ℝ => maskedFourier ν θ
      (fun x => (U x*floorPath w δ rs.1 x*floorPath z δ rs.2 x:ℝ)) t)
      (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2) := by
  unfold maskedFourier
  apply continuousOn_of_dominated (bound:=fun _ => (1:ℝ))
  · intro rs hrs
    exact ((hθm.mul (χ_measurable t)).mul (Complex.measurable_ofReal.comp
      ((hUm.mul (floorPath_measurable w δ rs.1 hwm hrs.1.1)).mul
        (floorPath_measurable z δ rs.2 hzm hrs.2.1)))).aestronglyMeasurable
  · intro rs hrs
    have hb := unitBound_mul _ _ (unitBound_mul _ _ hU
      (floorPath_bounds w δ rs.1 hw hδ hδ1 hrs.1.1 hrs.1.2))
      (floorPath_bounds z δ rs.2 hz hδ hδ1 hrs.2.1 hrs.2.2)
    exact Filter.Eventually.of_forall (fun x => by
      change ‖θ x*χ t x*((U x*floorPath w δ rs.1 x*floorPath z δ rs.2 x:ℝ):ℂ)‖≤1
      rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (hθ x) (unitBound_abs _ hb x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun x =>
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((floorPath_continuous_time w δ hδ x).comp continuous_fst)).mul
          ((floorPath_continuous_time z δ hδ x).comp continuous_snd)))).continuousOn)

/-- The mesh size `⌈1600 M^2 (1 - log δ)⌉`. -/
def meshN (M δ : ℝ) : ℕ := ⌈1600*M^2*(1-Real.log δ)⌉₊

/-- The mesh point `k / n` in the unit interval. -/
def meshPoint (n : ℕ) (k : Fin (n + 1)) : ℝ := (k.val:ℝ)/(n:ℝ)

theorem mesh_cover (M δ r : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ k : Fin (meshN M δ+1), 0≤meshPoint (meshN M δ) k ∧
      meshPoint (meshN M δ) k≤1 ∧
      |r-meshPoint (meshN M δ) k|≤1/(1600*M^2*(1-Real.log δ)) := by
  let n := meshN M δ
  have hMp : 0<M := by linarith
  have hlog : 0≤-Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  have hpos : 0<1600*M^2*(1-Real.log δ) := by
    have : 0<1-Real.log δ := by linarith
    positivity
  have hN : 1600*M^2*(1-Real.log δ)≤(n:ℝ) := Nat.le_ceil _
  have hn : 0<(n:ℝ) := hpos.trans_le hN
  let k := ⌊r*(n:ℝ)⌋₊
  have hk0 : 0≤r*(n:ℝ) := mul_nonneg hr0 hn.le
  have hk1 : (k:ℝ)≤r*(n:ℝ) := Nat.floor_le hk0
  have hk2 : r*(n:ℝ)<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk3R : (k:ℝ)≤(n:ℝ) := hk1.trans (by simpa using mul_le_mul_of_nonneg_right hr1 hn.le)
  have hk3 : k≤n := by exact_mod_cast hk3R
  let i : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk3⟩
  use i
  change 0≤(k:ℝ)/(n:ℝ) ∧ (k:ℝ)/(n:ℝ)≤1 ∧ |r-(k:ℝ)/(n:ℝ)|≤_
  have hp0 : 0≤(k:ℝ)/(n:ℝ) := by positivity
  have hp1 : (k:ℝ)/(n:ℝ)≤1 := (div_le_one hn).mpr (by exact_mod_cast hk3)
  have hpr : (k:ℝ)/(n:ℝ)≤r := (div_le_iff₀ hn).mpr hk1
  have hdist : r-(k:ℝ)/(n:ℝ)≤1/(n:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    calc
      _ = r*(n:ℝ)-(k:ℝ) := by field_simp
      _ ≤ 1 := by linarith
  refine ⟨hp0,hp1,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hpr)]
  exact hdist.trans (one_div_le_one_div_of_le hpos hN)

theorem gateKernelWith_all_mesh_transfer (θ : ℝ → ℂ) (t : ℝ) (leading : ℝ × ℝ → ℝ)
    (w z : ℝ → ℝ) (δ M r s : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hLeading : Measurable leading) (hwm : Measurable w) (hzm : Measurable z)
    (hLeadBound : ∀ xy, |leading xy| ≤ 1) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hTest : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (gateKernelWith leading w z δ (meshPoint _ i) (meshPoint _ j) b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (gateKernelWith leading w z δ r s b)‖≤2/100 := by
  obtain ⟨i,hi0,hi1,hi⟩ := mesh_cover M δ r hM hδ hδ1 hr0 hr1
  obtain ⟨j,hj0,hj1,hj⟩ := mesh_cover M δ s hM hδ hδ1 hs0 hs1
  exact gateKernelWith_mesh_transfer ν θ t leading w z δ r s _ _ M b hM hν hθm hθ
    hLeading hwm hzm hLeadBound hw hz hδ hδ1 hr0 hs0 hi0 hj0 hi hj (hTest i j)

theorem all_mesh_gate_transfer (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ M r s : ℝ) (b : Bool)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hTest : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (gateKernel U w z δ (meshPoint _ i) (meshPoint _ j) b)‖ ≤ 1 / 100) :
    ‖pairTest ν θ t (gateKernel U w z δ r s b)‖≤2/100 :=
  gateKernelWith_all_mesh_transfer ν θ t (pairProd U) w z δ M r s b hM hν hθm hθ
    (pairProd_measurable U hUm) hwm hzm (unitBound_abs _ (pairProd_bounds U hU))
    hw hz hδ hδ1 hr0 hr1 hs0 hs1 hTest

theorem full_square_from_mesh (θ : ℝ → ℂ) (t : ℝ) (U w z : ℝ → ℝ) (δ M r s : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1) (hz0 : z 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hbase : (∫ xy, |pairProd U xy - diffProxy U xy| ∂ν.prod ν) ≤ 1 / 1000)
    (hTest1 : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (gateKernel U w z δ (meshPoint _ i) (meshPoint _ j) false)‖ ≤ 1 / 100)
    (hTest2 : ∀ (i j : Fin (meshN M δ + 1)),
      ‖pairTest ν θ t (gateKernel U z w δ (meshPoint _ i) (meshPoint _ j) true)‖ ≤ 1 / 100) :
    9/10 < ‖maskedFourier ν θ (fun x => (U x*floorPath w δ r x*floorPath z δ s x:ℝ)) t‖ := by
  have hr' : 0≤min r 1 := le_min hr0 (by norm_num)
  have hs' : 0≤min s 1 := le_min hs0 (by norm_num)
  have h1 := all_mesh_gate_transfer ν θ t U w z δ M (min r 1) (min s 1) false
    hM hν hθm hθ hUm hwm hzm hU hw hz hδ hδ1 hr' (min_le_right _ _) hs' (min_le_right _ _) hTest1
  have h2 := all_mesh_gate_transfer ν θ t U z w δ M (min s 1) (min r 1) true
    hM hν hθm hθ hUm hzm hwm hU hz hw hδ hδ1 hs' (min_le_right _ _) hr' (min_le_right _ _) hTest2
  have he2 : gateKernel U z w δ (min s 1) (min r 1) true =
      fun xy => pairProd U xy * diffProxy (floorPow w (δ*δ) (min r 1)) xy *
        (pairProd (floorPow z δ (min s 1)) xy-diffProxy (floorPow z (δ*δ) (min s 1)) xy) := by
    funext xy
    unfold gateKernel gateKernelWith
    simp only [ite_true]
    ring
  rw [he2] at h2
  exact full_path_square ν θ t U w z δ r s M (2/100) (2/100) (1/1000)
    hθm hθ hunit hUm hwm hzm hU hw hz hU0 hw0 hz0 hδ hδ1 hr0 hr2 hs0 hs2 hν hseam
    (by norm_num) h1 h2 hbase

theorem floorPow_one_mask (δ τ : ℝ) (hδ : δ ≤ 1) :
    floorPow (fun _ => 1) δ τ = fun _ => 1 := by
  funext x
  unfold floorPow
  rw [max_eq_left hδ,Real.one_rpow]

theorem floorPath_one_mask (δ t : ℝ) (hδ : δ ≤ 1) :
    floorPath (fun _ => 1) δ t = fun _ => 1 := by
  funext x
  unfold floorPath
  by_cases h : t≤1
  · rw [ite_eq_left h,floorPow_one_mask δ t hδ]
  · rw [ite_eq_right h,max_eq_left hδ]
    ring

theorem single_edge_from_mesh (θ : ℝ → ℂ) (t : ℝ) (U w : ℝ → ℝ) (δ M r : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hUm : Measurable U) (hwm : Measurable w)
    (hU : unitBound U) (hw : unitBound w)
    (hU0 : U 0 = 1) (hw0 : w 0 = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    (hseam : 2 * M * δ ≤ 1 / 50)
    (hbase : (∫ xy, |pairProd U xy - diffProxy U xy| ∂ν.prod ν) ≤ 1 / 1000)
    (hTest : ∀ i : Fin (meshN M δ+1),
      ‖pairTest ν θ t (fun xy => pairProd U xy *
        (pairProd (floorPow w δ (meshPoint _ i)) xy-diffProxy (floorPow w (δ*δ) (meshPoint _ i))
            xy))‖≤1/100) :
    9/10 < ‖maskedFourier ν θ (fun x => (U x*floorPath w δ r x:ℝ)) t‖ := by
  have hδ21 : δ*δ≤1 := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ.le]
  have h1 (i j : Fin (meshN M δ+1)) :
      ‖pairTest ν θ t
          (gateKernel U w (fun _ => 1) δ (meshPoint _ i) (meshPoint _ j) false)‖≤1/100 := by
    have he : gateKernel U w (fun _ => 1) δ (meshPoint _ i) (meshPoint _ j) false =
        fun xy => pairProd U xy * (pairProd (floorPow w δ (meshPoint _ i)) xy-
          diffProxy (floorPow w (δ*δ) (meshPoint _ i)) xy) := by
      funext xy
      unfold gateKernel gateKernelWith
      simp [floorPow_one_mask δ _ hδ1,pairProd]
    rw [he]
    exact hTest i
  have h2 (i j : Fin (meshN M δ+1)) :
      ‖pairTest ν θ t
          (gateKernel U (fun _ => 1) w δ (meshPoint _ i) (meshPoint _ j) true)‖≤1/100 := by
    have he : gateKernel U (fun _ => 1) w δ (meshPoint _ i) (meshPoint _ j) true = fun _ => 0 := by
      funext xy
      unfold gateKernel gateKernelWith
      simp [floorPow_one_mask δ _ hδ1,floorPow_one_mask (δ*δ) _ hδ21,pairProd,diffProxy]
    rw [he]
    simp [pairTest]
  have h := full_square_from_mesh ν θ t U w (fun _ => 1) δ M r 0 hM hν hθm hθ hunit
    hUm hwm measurable_const hU hw (fun _ => by norm_num) hU0 hw0 rfl
    hδ hδ1 hr0 hr2 (by norm_num) (by norm_num) hseam hbase h1 h2
  rw [floorPath_one_mask δ 0 hδ1] at h
  simpa only [mul_one] using h

theorem discarded_factor_difference (θ : ℝ → ℂ) (t : ℝ) (U V w v : ℝ → ℝ) (γ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hVm : Measurable V) (hwm : Measurable w) (hvm : Measurable v)
    (hU : unitBound U) (hV : unitBound V) (hw : unitBound w) (hv : unitBound v)
    (hvw : ∀ x, w x ≤ v x)
    (hdrop : (∫ x, U x * (1 - w x) ∂ν) ≤ γ) :
    ‖maskedFourier ν θ (fun x => (U x*V x*v x:ℝ)) t -
      maskedFourier ν θ (fun x => (U x*V x:ℝ)) t‖≤γ := by
  let A : ℝ→ℝ := fun x => U x*V x*v x
  let B : ℝ→ℝ := fun x => U x*V x
  have hA : unitBound A := unitBound_mul _ _ (unitBound_mul _ _ hU hV) hv
  have hB : unitBound B := unitBound_mul _ _ hU hV
  have hAm : Measurable A := (hUm.mul hVm).mul hvm
  have hBm : Measurable B := hUm.mul hVm
  have hI : Integrable (fun x => |A x-B x|) ν :=
    (integrable_const (1:ℝ)).mono'
        (continuous_abs.measurable.comp (hAm.sub hBm)).aestronglyMeasurable
      (Filter.Eventually.of_forall
          (fun x => by rw [Real.norm_eq_abs,abs_abs]; exact unitBound_abs_sub A B hA hB x))
  have hJ : Integrable (fun x => U x*(1-w x)) ν := by
    apply (integrable_const (1:ℝ)).mono' (hUm.mul (measurable_const.sub hwm)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖U x*(1-w x)‖≤1
      rw [Real.norm_of_nonneg (mul_nonneg (hU x).1 (sub_nonneg.mpr (hw x).2))]
      simpa using mul_le_mul (hU x).2 (show 1-w x≤1 by linarith [(hw x).1])
        (sub_nonneg.mpr (hw x).2) (by norm_num : (0:ℝ)≤1))
  have hpoint (x : ℝ) : |A x-B x|≤U x*(1-w x) := by
    unfold A B
    rw [show U x*V x*v x-U x*V x=-(U x*V x*(1-v x)) by ring,abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hU x).1 (hV x).1) (sub_nonneg.mpr (hv x).2))]
    have hq : U x*V x≤U x := by simpa using mul_le_mul_of_nonneg_left (hV x).2 (hU x).1
    exact mul_le_mul hq (by linarith [hvw x]) (sub_nonneg.mpr (hv x).2) (hU x).1
  exact ((fourier_mask_difference ν θ t A B hθm hθ hAm hBm hA hB).trans
    (integral_mono hI hJ hpoint)).trans hdrop

end FourierMeasureGates


end
end FourierBank
