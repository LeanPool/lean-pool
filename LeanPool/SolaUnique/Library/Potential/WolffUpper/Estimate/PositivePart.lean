/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation

/-!
# Positive parts of zero-trace functions

Approximation and weak compactness give zero-trace tests from positive
parts, with the expected gradients and flux inequality.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section PositivePartTesting

open _root_.PLaplace.Positive
open scoped ENNReal NNReal ContDiff

/-- `(φ - g)₊ ∈ W^{1,p}_0(B)` for a smooth `φ` with compact support in `B` and a nonnegative
`W^{1,p}(B)` jet `(g, Dg)`, with a norm bound. -/
theorem WU2_exists_posPart_test {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {g : (Fin n → ℝ) → ℝ} {Dg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hgw : HasWeakGradient B g Dg) (hg0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ g x)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ (B : Set (Fin n → ℝ))) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max (φ x - g x - 0) 0) ∧
      ‖z‖ ≤ (eLpNorm φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1))) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (Dg x)) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal := by
  have hp : 1 ≤ p := Fact.out
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  have hDφc : Continuous Dφ :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport Dφ := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [hDφ]
    simp only
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  have hφm : MemLp φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφm : MemLp Dφ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hDφc.memLp_of_hasCompactSupport hDφs
  have hw : HasWeakGradient B (fun x => φ x - g x) (fun x => Dφ x - Dg x) :=
    PLaplace.hasWeakGradient_sub (PLaplace.hasWeakGradient_of_contDiff hφ) hgw
  have hjet : MemSobolevLoc B p hp (fun x => φ x - g x) (fun x => Dφ x - Dg x) :=
    ⟨fun V _ hVB => (hφm.sub hgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl),
      fun V _ hVB => (hDφm.sub hDgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), hw⟩
  have hpp := PLaplace.posPart_locJet hp hjet 0
  set G : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => if 0 < φ x - g x then Dφ x - Dg x else 0 with hGdef
  have hGm : AEStronglyMeasurable G (volume.restrict (B : Set (Fin n → ℝ))) :=
    PLaplace.aestronglyMeasurable_ite (hφm.aestronglyMeasurable.sub hgL.aestronglyMeasurable)
      (hDφm.aestronglyMeasurable.sub hDgL.aestronglyMeasurable) 0
  have hGle : ∀ x, len (G x) ≤ len (Dφ x) + len (Dg x) := fun x => by
    rw [hGdef]
    simp only
    split_ifs
    · calc len (Dφ x - Dg x) = len (Dφ x + -Dg x) := by rw [sub_eq_add_neg]
        _ ≤ len (Dφ x) + len (-Dg x) := PLaplace.len_add_le _ _
        _ = len (Dφ x) + len (Dg x) := by rw [PLaplace.len_neg]
    · rw [PLaplace.len_zero]
      exact add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)
  have hvle : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      ‖max (φ x - g x - 0) 0‖ ≤ ‖φ x‖ := by
    filter_upwards [ae_restrict_mem hBm] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    refine max_le ?_ (abs_nonneg _)
    linarith [le_abs_self (φ x), hg0 x hx]
  have hvm : MemLp (fun x => max (φ x - g x - 0) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    hφm.norm.mono' (((hφm.aestronglyMeasurable.sub hgL.aestronglyMeasurable).sub
      aestronglyMeasurable_const).sup aestronglyMeasurable_const) hvle
  have hlenDφ := PLaplace.memLp_len hDφm
  have hlenDg := PLaplace.memLp_len hDgL
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    (hlenDφ.add hlenDg).mono' hGm (ae_of_all _ fun x =>
      (PLaplace.norm_le_len _).trans (hGle x))
  obtain ⟨z, hzv, -, hzn⟩ := PLaplace.exists_sobolev_of_weakGradient_memLp (W := B) (p := p) hvm
      hGL hpp.2.2
  have hmem : z ∈ zeroTraceSubspace B p := by
    refine mem_zeroTraceSubspace_of_isCompact z hφc hφB ?_
    filter_upwards [hzv, ae_restrict_mem hBm] with x hx hxB hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK]
    exact max_eq_right (by linarith [hg0 x hxB])
  refine ⟨⟨z, hmem⟩, hzv, hzn.trans ?_⟩
  have h1 : (eLpNorm (fun x => max (φ x - g x - 0) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ)))).toReal ≤
      (eLpNorm φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal :=
    ENNReal.toReal_mono hφm.eLpNorm_ne_top (eLpNorm_mono_ae hvm.aestronglyMeasurable hvle)
  have h2 : (eLpNorm (fun x => len (G x)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ)))).toReal ≤
      (eLpNorm (fun x => len (Dφ x)) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (Dg x)) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal := by
    rw [← ENNReal.toReal_add hlenDφ.eLpNorm_ne_top hlenDg.eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hlenDφ.eLpNorm_ne_top,
      hlenDg.eLpNorm_ne_top⟩) ((eLpNorm_mono_real (g := fun x => len (Dφ x) + len (Dg x))
        (PLaplace.memLp_len hGL).aestronglyMeasurable fun x => ?_).trans
          (eLpNorm_add_le (f := fun x => len (Dφ x)) (g := fun x => len (Dg x))
            (by simpa using ENNReal.ofReal_le_ofReal hp)))
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    exact hGle x
  linarith

theorem WU2_posPart_approx {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {g : (Fin n → ℝ) → ℝ} {Dg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hgw : HasWeakGradient B g Dg) (hg0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ (z : ℕ → zeroTraceSubspace B p) (s : ℕ → SobolevSpace B p) (C : ℝ)
      (φ : ℕ → (Fin n → ℝ) → ℝ), (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ (B : Set (Fin n → ℝ)) ∧
        ⇑((z j : zeroTraceSubspace B p) : SobolevSpace B p).value =ᵐ[
          volume.restrict (B : Set (Fin n → ℝ))] (fun x => max (φ j x - g x - 0) 0)) ∧
      (∀ j, ‖z j‖ ≤ C) ∧
      Tendsto (fun j => (s j).value) atTop (𝓝 (w : SobolevSpace B p).value) ∧
      ∀ j, ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
        |((z j : zeroTraceSubspace B p) : SobolevSpace B p).value x -
          max ((w : SobolevSpace B p).value x - g x) 0| ≤
          |(s j).value x - (w : SobolevSpace B p).value x| := by
  have h0 : (w : SobolevSpace B p) ∈ closure ((Submodule.span ℝ {w : SobolevSpace B p |
      ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (B : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)} : Submodule ℝ (SobolevSpace B p)) :
        Set (SobolevSpace B p)) := w.2
  obtain ⟨s, hsS, hslim⟩ := mem_closure_iff_seq_limit.1 h0
  choose φ hφ hφc hφB hsv hsg using fun j => PLaplace.span_smoothTests_dense_zeroTrace (hsS j)
  choose z hzv hzn using fun j =>
    WU2_exists_posPart_test (p := p) hgL hDgL hgw hg0 (hφ j) (hφc j) (hφB j)
  set Vmap : SobolevSpace B p →L[ℝ] Lp ℝ (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule B p).subtypeL) with hVmap
  set Gmap : SobolevSpace B p →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule B p).subtypeL) with hGmap
  have hvt : Tendsto (fun j => (s j).value) atTop (𝓝 (w : SobolevSpace B p).value) :=
    (Vmap.continuous.tendsto _).comp hslim
  have hgt : Tendsto (fun j => (s j).grad) atTop (𝓝 (w : SobolevSpace B p).grad) :=
    (Gmap.continuous.tendsto _).comp hslim
  obtain ⟨Cv, hCv⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hvt)
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hgt)
  set Cd := (eLpNorm (fun x => len (Dg x)) (ENNReal.ofReal p)
    (volume.restrict (B : Set (Fin n → ℝ)))).toReal
  have hbd : ∀ j, ‖z j‖ ≤ Cv + Cg + Cd := by
    intro j
    have e1 : (eLpNorm (φ j) (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal =
        ‖(s j).value‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hsv j)]
    have e2 : (eLpNorm (fun x => len (fun i => fderiv ℝ (φ j) x (Pi.single i 1)))
        (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal = ‖(s j).grad‖ := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae ?_ (Lp.aestronglyMeasurable _) ?_
      · have hc := (PLaplace.continuous_len_sub (0 : Fin n → ℝ)).comp (continuous_pi fun i =>
          ((hφ j).continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ : Fin n → ℝ => (Pi.single i 1 : Fin n → ℝ)))
        refine (hc.congr fun x => ?_).aestronglyMeasurable
        simp only [Function.comp_apply, sub_zero]
      · filter_upwards [hsg j] with x hx
        rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), ← hx]
        exact (PLaplace.norm_symm_eq_len _).symm
    have := hzn j
    rw [e1, e2] at this
    linarith [hCv _ ⟨j, rfl⟩, hCg _ ⟨j, rfl⟩]
  refine ⟨z, s, Cv + Cg + Cd, φ, fun j => ⟨hφ j, hφc j, hφB j, hzv j⟩, hbd, hvt, fun j => ?_⟩
  filter_upwards [hzv j, hsv j] with x h3 h5
  rw [h3, h5]
  simp only [sub_zero]
  refine (abs_max_sub_max_le_abs _ _ 0).trans_eq ?_
  rw [show φ j x - g x - ((w : SobolevSpace B p).value x - g x) =
    φ j x - (w : SobolevSpace B p).value x by ring]

/-- `(w - g)₊` is the weak limit of a subsequence of `(φ_j - g)₊` with smooth `φ_j`. -/
theorem WU2_posPart_weakLimit {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {Dg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hgw : HasWeakGradient B g Dg) (hg0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ (z : ℕ → zeroTraceSubspace B p) (φ : ℕ → (Fin n → ℝ) → ℝ) (zl : zeroTraceSubspace B p)
      (k : ℕ → ℕ), (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ (B : Set (Fin n → ℝ)) ∧
        ⇑((z j : zeroTraceSubspace B p) : SobolevSpace B p).value =ᵐ[
          volume.restrict (B : Set (Fin n → ℝ))] (fun x => max (φ j x - g x - 0) 0)) ∧
      (∀ ℓ : StrongDual ℝ (zeroTraceSubspace B p),
        Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ zl))) ∧
      ⇑(zl : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x) 0) := by
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  obtain ⟨z, s, C, φ, hφ, hbd, hvt, hle⟩ := WU2_posPart_approx hgL hDgL hgw hg0 w
  obtain ⟨zl, k, hk, hconv⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace B p) _
    (zeroTraceSubspace B p).normedSpace _ (reflexive_w1pZero B p hp1) z ⟨_, hbd⟩
  have hvm : MemLp (fun x => max ((w : SobolevSpace B p).value x - g x) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) := by
    refine (Lp.memLp (w : SobolevSpace B p).value).norm.mono'
      (((Lp.aestronglyMeasurable _).sub hgL.aestronglyMeasurable).sup aestronglyMeasurable_const)
      ?_
    filter_upwards [ae_restrict_mem hBm] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    refine max_le ?_ (abs_nonneg _)
    linarith [le_abs_self ((w : SobolevSpace B p).value x), hg0 x hx]
  refine ⟨z, φ, zl, k, hφ, hconv, PLaplace.weakLimit_value_of_Lp hp1 hconv hvm ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs0 : Tendsto (fun j => ‖(s (k j)).value - (w : SobolevSpace B p).value‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hvt).comp hk.tendsto_atTop
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hs0
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub ((z (k j) : zeroTraceSubspace B p) : SobolevSpace B p).value
    (hvm.toLp _), Lp.coeFn_sub (s (k j)).value (w : SobolevSpace B p).value,
    hvm.coeFn_toLp, hle (k j)] with x h1 h2 h4 h5
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h4, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h5

theorem WU2_exists_posPart_zeroTrace {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {Dg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hgw : HasWeakGradient B g Dg) (hg0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x) 0) := by
  obtain ⟨-, -, zl, -, -, -, h⟩ := WU2_posPart_weakLimit hp1 hgL hDgL hgw hg0 w
  exact ⟨zl, h⟩

/-- `(w - g)₊ ∈ W^{1,p}_0(B)` for `w ∈ W^{1,p}_0(B)` and a nonnegative `W^{1,p}(B)` jet
`(g, Dg)`, with gradient `1_{w > g} (Dw - Dg)`. -/
theorem WU2_exists_posPart_grad {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {Dg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hgw : HasWeakGradient B g Dg) (hg0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x - 0) 0) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) =ᵐ[
        volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => if 0 < (w : SobolevSpace B p).value x - g x then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) - Dg x else 0) := by
  have hp : 1 ≤ p := Fact.out
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨z1, hz1⟩ := WU2_exists_posPart_zeroTrace hp1 hgL hDgL hgw hg0 w
  set t : SobolevSpace B p := (w : SobolevSpace B p) with ht
  have hval : ⇑(z1 : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      (fun x => max (t.value x - g x - 0) 0) := by
    filter_upwards [hz1] with x hx
    rw [hx, sub_zero]
  refine ⟨z1, hval, ?_⟩
  have hjet : MemSobolevLoc B p hp (fun x => t.value x - g x)
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (t.grad x) - Dg x) := by
    refine ⟨fun V _ hVB => ((Lp.memLp t.value).sub hgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl),
      fun V _ hVB => ((PLaplace.memLp_gradField t).sub hDgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), ?_⟩
    have h0 : HasWeakGradient B (⇑t.value) (fun x i => t.grad x i) := t.2
    exact PLaplace.hasWeakGradient_sub h0 hgw
  have J1 := PLaplace.posPart_locJet hp hjet 0
  have hθ : HasWeakGradient B (fun x => max (t.value x - g x - 0) 0)
      (fun x i => (z1 : SobolevSpace B p).grad x i) := by
    have h0 : HasWeakGradient B (⇑(z1 : SobolevSpace B p).value)
        (fun x i => (z1 : SobolevSpace B p).grad x i) := (z1 : SobolevSpace B p).2
    exact PLaplace.hasWeakGradient_congr_ae_coord h0 hval (ae_of_all _ fun _ _ => rfl)
  have hl1 : LocallyIntegrableOn (fun x i => (z1 : SobolevSpace B p).grad x i)
      (B : Set (Fin n → ℝ)) volume :=
    IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField _).integrable hp1')
  have key := PLaplace.ae_eq_of_hasWeakGradient hθ J1.2.2 hl1
    (PLaplace.locallyIntegrableOn_of_memLpLoc J1.2.1)
  simp only [inf_idem] at key
  filter_upwards [key] with x hx
  exact hx

theorem WU2_hasWeakGradient_zero {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} :
    HasWeakGradient B (fun _ => (0 : ℝ)) (fun _ => (0 : Fin n → ℝ)) := by
  refine PLaplace.hasWeakGradient_congr_ae_coord (PLaplace.hasWeakGradient_of_contDiff (Ω := B)
    (contDiff_const (c := (0 : ℝ)))) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun x i => ?_)
  simp

/-- Two elements of `W^{1,p}(B)` with a.e. equal values have a.e. equal gradients. -/
theorem WU2_grad_ae_eq_of_value {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {u₁ u₂ : SobolevSpace B p} (h : ⇑u₁.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] u₂.value) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) (u₁.grad x) = (EuclideanSpace.equiv (Fin n) ℝ) (u₂.grad
          x) := by
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (Fact.out : (1 : ℝ) ≤ p)
  have h1 : HasWeakGradient B (⇑u₂.value) (fun x i => u₁.grad x i) :=
    PLaplace.hasWeakGradient_congr_ae_coord u₁.2 h (ae_of_all _ fun _ _ => rfl)
  have key := PLaplace.ae_eq_of_hasWeakGradient h1 u₂.2
    (IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField u₁).integrable hp1'))
    (IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField u₂).integrable hp1'))
  simp only [inf_idem] at key
  filter_upwards [key] with x hx
  exact hx

/-- A flux `T ∈ L^{p'}(B)` with `∫ T · Dφ ≤ 0` for nonnegative test functions has
`∫ T · Dz ≤ 0` for every nonnegative `z ∈ W^{1,p}_0(B)`. -/
theorem WU2_flux_nonpos {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : MemLp T (ENNReal.ofReal (p / (p - 1))) (volume.restrict (B : Set (Fin n → ℝ))))
    (hTs : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (B : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      ∫ x in (B : Set (Fin n → ℝ)), dot (T x) (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0)
    (z : zeroTraceSubspace B p)
    (hz : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), 0 ≤ (z : SobolevSpace B p).value x) :
    ∫ x in (B : Set (Fin n → ℝ)),
      dot (T x) ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) ≤ 0 := by
  have hp : 1 ≤ p := Fact.out
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  obtain ⟨zs, φ, zl, k, hφ, hconv, hzl⟩ := WU2_posPart_weakLimit (g := fun _ => 0)
    (Dg := fun _ => 0) hp1 (memLp_const 0) (memLp_const 0) WU2_hasWeakGradient_zero
    (fun _ _ => le_rfl) z
  obtain ⟨ℓ, hℓ⟩ := PLaplace.exists_flux_functional (B := B) hp1 hT
    (g := fun _ => 0) (memLp_const 0)
  have hℓ' : ∀ y : zeroTraceSubspace B p, ℓ y = ∫ x in (B : Set (Fin n → ℝ)),
      dot (T x) ((EuclideanSpace.equiv (Fin n) ℝ) ((y : SobolevSpace B p).grad x)) := by
    intro y
    rw [hℓ y]
    simp
  -- each approximant satisfies the inequality
  have hstep : ∀ j, ℓ (zs j) ≤ 0 := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hφ j
    set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ (φ j) x (Pi.single i 1) with hDφ
    have hDφc : Continuous Dφ :=
      continuous_pi fun i => (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDφs : HasCompactSupport Dφ := by
      refine HasCompactSupport.intro h2 fun x hx => ?_
      funext i
      rw [hDφ]
      simp only
      rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
      simp
    have hφm : MemLp (φ j) (ENNReal.ofReal p) volume :=
      h1.continuous.memLp_of_hasCompactSupport h2
    have hDφm : MemLp Dφ (ENNReal.ofReal p) volume := hDφc.memLp_of_hasCompactSupport hDφs
    have hjet : MemSobolevLoc B p hp (φ j) Dφ :=
      ⟨fun V _ _ => hφm.restrict _, fun V _ _ => hDφm.restrict _,
        PLaplace.hasWeakGradient_of_contDiff h1⟩
    have J := PLaplace.posPart_locJet hp hjet 0
    have hΨm : MemLp (fun x => if 0 < φ j x then Dφ x else 0) (ENNReal.ofReal p) volume :=
      hDφm.norm.mono' (PLaplace.aestronglyMeasurable_ite h1.continuous.aestronglyMeasurable
        hDφm.aestronglyMeasurable 0) (ae_of_all _ fun x => by
          split_ifs
          · exact le_rfl
          · simp)
    have hK : ∀ x, x ∉ tsupport (φ j) → φ j x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport hx
    have hjl := PLaplace.integral_dot_nonpos_of_jet (Q := B) hp1 (B := T)
      (fun ψ hψ hψc hψB hψ0 => ⟨PLaplace.integrable_dot (p := ENNReal.ofReal p) hT
        ((continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply
          continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.intro hψc
            fun x hx => by
              funext i
              rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
              simp)), hTs ψ hψ hψc hψB hψ0⟩)
      (fun L _ hLB => hT.mono_measure (Measure.restrict_mono hLB le_rfl)) h2 h3
      (ψ := fun x => max (φ j x - 0) 0) (Ψ := fun x => if 0 < φ j x then Dφ x else 0)
      (fun x => le_max_right _ _) (fun x hx => by simp [hK x hx])
      (fun x hx => by simp [hK x hx])
      ((h1.continuous.sub continuous_const).max continuous_const).locallyIntegrable hΨm J.2.2
    have hval : ⇑((zs j : zeroTraceSubspace B p) : SobolevSpace B p).value =ᵐ[
        volume.restrict (B : Set (Fin n → ℝ))] (fun x => max (φ j x - 0) 0) := by
      filter_upwards [h4] with x hx
      rw [hx]
      simp
    have hgw : HasWeakGradient B (fun x => max (φ j x - 0) 0)
        (fun x i => ((zs j : zeroTraceSubspace B p) : SobolevSpace B p).grad x i) :=
      PLaplace.hasWeakGradient_congr_ae_coord ((zs j : zeroTraceSubspace B p) : SobolevSpace B
          p).2 hval
        (ae_of_all _ fun _ _ => rfl)
    have key := PLaplace.ae_eq_of_hasWeakGradient hgw J.2.2
      (IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField _).integrable hp1'))
      (PLaplace.locallyIntegrableOn_of_memLpLoc J.2.1)
    simp only [inf_idem] at key
    rw [hℓ']
    refine le_of_eq_of_le (integral_congr_ae ?_) hjl.2
    filter_upwards [key] with x hx
    change dot (T x) ((EuclideanSpace.equiv (Fin n) ℝ)
      (((zs j : zeroTraceSubspace B p) : SobolevSpace B p).grad x)) = _
    rw [← hx]
    rfl
  have hlim : ℓ zl ≤ 0 := le_of_tendsto' (hconv ℓ) fun j => hstep (k j)
  have hzz : ⇑(zl : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      (z : SobolevSpace B p).value := by
    filter_upwards [hzl, hz] with x h1 h2
    rw [h1, sub_zero, max_eq_left h2]
  have hg := WU2_grad_ae_eq_of_value hzz
  rw [← hℓ' z]
  refine le_of_eq_of_le ?_ hlim
  rw [hℓ', hℓ']
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx]

end PositivePartTesting

end PLaplace

end
