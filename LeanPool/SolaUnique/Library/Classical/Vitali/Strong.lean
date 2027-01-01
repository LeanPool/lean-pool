/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.Vitali

/-!
# Vitali convergence, strong form

The first two theorems specialize Mathlib's Vitali convergence theorem
(`MeasureTheory.UniformIntegrable.memLp_of_tendstoInMeasure`,
`MeasureTheory.tendsto_Lp_finite_of_tendstoInMeasure`) to sequences indexed by `ℕ`. The coordinate
versions pass to the Hilbert realization `WithLp.toLp 2: (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)`,
whose norm is the frozen Euclidean length `len` (`norm_toLp_eq_len`), and prove uniform
integrability
from vanishing power tails (`uniformIntegrable_of_tails`, through `uniformIntegrable_iff`). The
lower-exponent version reduces to the power-tail version: on `{A < len ^ s}` one has
`len ^ s ≤ len ^ r * A ^ (-(r - s) / s)`, so a uniform `Lʳ` bound makes the tails vanish.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- A uniformly integrable sequence converging in measure has a limit of finite `Lˢ` seminorm. -/
theorem memLp_of_ui_convergence {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u : ℕ → α → E} {v : α → E} (s : ENNReal)
    (hu : UniformIntegrable u s μ) (hc : TendstoInMeasure μ u atTop v) :
    eLpNorm v s μ < ⊤ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [eLpNorm_exponent_zero (hc.aestronglyMeasurable hu.aestronglyMeasurable)]
    exact ENNReal.zero_lt_top
  · exact (hu.memLp_of_tendstoInMeasure hc hs).eLpNorm_lt_top

/-- Vitali's convergence theorem on a finite measure space. -/
theorem tendsto_eLpNorm_of_vitali {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [IsFiniteMeasure μ] {u : ℕ → α → E} {v : α → E} {s : ENNReal}
    (hs : 1 ≤ s) (hs' : s ≠ ⊤) (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : MemLp v s μ) (hui : UnifIntegrable u s μ)
    (hc : TendstoInMeasure μ u atTop v) :
    Tendsto (fun j => eLpNorm (u j - v) s μ) atTop (𝓝 0) := by
  exact tendsto_Lp_finite_of_tendstoInMeasure hs hs' hu hv hui hc

/-- Coordinate fields converging in measure on a finite-volume set, with uniformly vanishing
integrals of their Euclidean `s`-power tails, converge in `Lˢ` to an `Lˢ` limit. -/
theorem vec_vitali_of_power_tails {n m : ℕ} {D : Set (Fin n → ℝ)}
    (hD : NullMeasurableSet D volume) (hfin : volume.restrict D Set.univ < ⊤)
    (Fj : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hmeas : ∀ j, AEStronglyMeasurable (Fj j) (volume.restrict D))
    (hc : TendstoInMeasure (volume.restrict D) Fj atTop F) (s : ℝ) (hs : 1 ≤ s)
    (ht : Tendsto (fun A : ℝ => ⨆ j, ∫⁻ x in {x | A < len (Fj j x) ^ s},
      ENNReal.ofReal (len (Fj j x) ^ s) ∂volume.restrict D) atTop (𝓝 0)) :
    (∀ j, AEStronglyMeasurable (Fj j) (volume.restrict D) ∧
      MemLp (fun x => len (Fj j x)) (ENNReal.ofReal s) (volume.restrict D)) ∧
    (AEStronglyMeasurable F (volume.restrict D) ∧
      MemLp (fun x => len (F x)) (ENNReal.ofReal s) (volume.restrict D)) ∧
    Tendsto (fun j => eLpNorm (fun x => len (Fj j x - F x)) (ENNReal.ofReal s)
      (volume.restrict D)) atTop (𝓝 0) := by
  -- `hD` is not needed: the hypotheses only involve `volume.restrict D`.
  have _ := hD
  have : IsFiniteMeasure (volume.restrict D) := ⟨hfin⟩
  let G : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) := fun j x => WithLp.toLp 2 (Fj j x)
  let H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 (F x)
  have hGn : ∀ j x, ‖G j x‖ = len (Fj j x) := fun j x => norm_toLp_eq_len _
  have hHn : ∀ x, ‖H x‖ = len (F x) := fun x => norm_toLp_eq_len _
  have hdiff : ∀ j x, ‖(G j - H) x‖ = len (Fj j x - F x) := fun j x => by
    rw [Pi.sub_apply, ← WithLp.toLp_sub]
    exact norm_toLp_eq_len _
  have hGm : ∀ j, AEStronglyMeasurable (G j) (volume.restrict D) := fun j =>
    (PiLp.lipschitzWith_toLp 2 fun _ : Fin m => ℝ).continuous.comp_aestronglyMeasurable (hmeas j)
  have hGc : TendstoInMeasure (volume.restrict D) G atTop H := tendstoInMeasure_toEuclideanSpace hc
  have hUI : UniformIntegrable G (ENNReal.ofReal s) (volume.restrict D) := by
    refine uniformIntegrable_of_tails hGm s hs ?_
    simpa only [hGn] using ht
  have hp1 : 1 ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs
  have hs0 : ENNReal.ofReal s ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hHm : MemLp H (ENNReal.ofReal s) (volume.restrict D) :=
    (memLp_iff_eLpNorm_of_ne_zero hs0).2 (memLp_of_ui_convergence _ hUI hGc)
  refine ⟨fun j => ⟨hmeas j, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa only [hGn] using (hUI.memLp hs0 j).norm
  · exact (PiLp.lipschitzWith_ofLp 2 fun _ : Fin m => ℝ).continuous.comp_aestronglyMeasurable
      hHm.aestronglyMeasurable
  · simpa only [hHn] using hHm.norm
  · refine (tendsto_eLpNorm_of_vitali hp1 ENNReal.ofReal_ne_top hGm hHm hUI.unifIntegrable
      hGc).congr fun j => ?_
    rw [← eLpNorm_norm _ ((hGm j).sub hHm.aestronglyMeasurable)]
    simp only [hdiff]

/-- Under a uniform Euclidean `Lʳ` bound, `1 < r`, fields converging in measure on a
finite-volume set converge strongly in every `Lˢ`, `1 ≤ s < r`. -/
theorem vec_vitali_below_exponent {n m : ℕ} {D : Set (Fin n → ℝ)}
    (hD : NullMeasurableSet D volume) (hfin : volume.restrict D Set.univ < ⊤)
    (Fj : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hmeas : ∀ j, AEStronglyMeasurable (Fj j) (volume.restrict D))
    (hc : TendstoInMeasure (volume.restrict D) Fj atTop F) (r : ℝ) (hr : 1 < r) (C : NNReal)
    (hb : ∀ j, eLpNorm (fun x => len (Fj j x)) (ENNReal.ofReal r) (volume.restrict D) ≤
      (C : ENNReal)) :
    ∀ s : ℝ, 1 ≤ s → s < r →
      (∀ j, AEStronglyMeasurable (Fj j) (volume.restrict D) ∧
        MemLp (fun x => len (Fj j x)) (ENNReal.ofReal s) (volume.restrict D)) ∧
      (AEStronglyMeasurable F (volume.restrict D) ∧
        MemLp (fun x => len (F x)) (ENNReal.ofReal s) (volume.restrict D)) ∧
      Tendsto (fun j => eLpNorm (fun x => len (Fj j x - F x)) (ENNReal.ofReal s)
        (volume.restrict D)) atTop (𝓝 0) := by
  intro s hs hsr
  refine vec_vitali_of_power_tails hD hfin Fj F hmeas hc s hs ?_
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hlen : ∀ z : Fin m → ℝ, 0 ≤ len z := fun z => Real.sqrt_nonneg _
  -- the `r`-th power integrals are bounded by `C ^ r`
  have hI : ∀ j, ∫⁻ x, ENNReal.ofReal (len (Fj j x) ^ r) ∂volume.restrict D ≤
      (C : ENNReal) ^ r := by
    intro j
    have hm : AEStronglyMeasurable (fun x => len (Fj j x)) (volume.restrict D) :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (hb j))
    have h := hb j
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hr0.le, one_div,
      ENNReal.rpow_inv_le_iff hr0] at h
    have he : ∀ x, ‖len (Fj j x)‖ₑ ^ r = ENNReal.ofReal (len (Fj j x) ^ r) := fun x => by
      rw [Real.eNorm_eq_ofReal (hlen _), ENNReal.ofReal_rpow_of_nonneg (hlen _) hr0.le]
    simpa only [he] using h
  -- the comparison function tends to zero
  have hlim : Tendsto (fun A : ℝ => (C : ENNReal) ^ r * ENNReal.ofReal (A ^ (-((r - s) / s))))
      atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop (div_pos (by linarith) hs0 :
      0 < (r - s) / s))
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ENNReal) ^ r) h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.coe_ne_top))
    rwa [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  refine iSup_le fun j => ?_
  have hgm : AEMeasurable (fun x => ENNReal.ofReal (len (Fj j x) ^ r) *
      ENNReal.ofReal (A ^ (-((r - s) / s)))) (volume.restrict D) :=
    ((ENNReal.measurable_ofReal.comp ((continuous_len.measurable.pow_const r))).mul_const
      _).comp_aemeasurable (hmeas j).aemeasurable
  calc ∫⁻ x in {x | A < len (Fj j x) ^ s}, ENNReal.ofReal (len (Fj j x) ^ s) ∂volume.restrict D
      ≤ ∫⁻ x in {x | A < len (Fj j x) ^ s}, ENNReal.ofReal (len (Fj j x) ^ r) *
          ENNReal.ofReal (A ^ (-((r - s) / s))) ∂volume.restrict D := by
        refine setLIntegral_mono_ae hgm.restrict (ae_of_all _ fun x hx => ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hlen _) _)]
        exact ENNReal.ofReal_le_ofReal (rpow_le_of_rpow_lt hs0 hsr.le hA (hlen _) hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (len (Fj j x) ^ r) *
          ENNReal.ofReal (A ^ (-((r - s) / s))) ∂volume.restrict D :=
        setLIntegral_le_lintegral _ _
    _ = (∫⁻ x, ENNReal.ofReal (len (Fj j x) ^ r) ∂volume.restrict D) *
          ENNReal.ofReal (A ^ (-((r - s) / s))) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (C : ENNReal) ^ r * ENNReal.ofReal (A ^ (-((r - s) / s))) := by
        gcongr
        exact hI j

end PLaplace

end
