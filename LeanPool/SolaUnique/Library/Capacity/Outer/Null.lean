/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Capacity.Outer.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Thickening
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Relative and ambient polar sets

On a bounded open `D ⊆ ℝⁿ`, `n ≥ 1`, `1 < p`, a set `E ⊆ D` has zero condenser capacity
`condenser D p E` iff it is polar, `capacity p E = 0` (`condenser_eq_zero_iff`).

* `(⇒)`. By `condenser_eq_zeroTraceCap`, `condenser D p E = 0` gives open `G` with `E ⊆ G ⊆ D` and
  `w ∈ W^{1,p}_0(D)`, `w ≥ 1` a.e. on `G`, with `‖Dw‖` as small as we like. The zero extension
  `Z w ∈ W^{1,p}(ℝⁿ)` (`exists_zeroExtension`) equals `w` a.e. on `D ⊇ G`, so it is admissible for
  `capacity p E` with the same `G`, and `‖Z w‖ ^ p = ‖w‖ ^ p ≤ (C ^ p + 1) ‖Dw‖ ^ p` by the
  bounded-open Poincaré inequality (`norm_le_grad_of_memW10_boundedOpen`).
* `(⇐)`. Exhaust `D` by compacts `F i` (`IsOpen.exists_iUnion_isClosed`, closed and bounded sets
  are compact) and take smooth cutoffs `χ i`, `0 ≤ χ i`, compact support in `D`, `χ i = 1` on an
  open `U i ⊇ F i` (`Q5_exists_cutoff`). For a whole-space competitor `v` of `capacity p E`, the
  positive part `max v 0` (`lipschitz_comp_jet`), restricted to `D` (`Q5_memSobolev_restrict`) and
  multiplied by `χ i` (`exists_mul_w1infty`), vanishes off `tsupport (χ i)`, so lies in
  `W^{1,p}_0(D)` (`mem_zeroTraceSubspace_of_isCompact`), with norm at most `C i ‖v‖`
  (`Q5_exists_local`). Since `capacity p E = 0`, choose such `z i` with `‖z i‖ ≤ ε / 2 / 2 ^ i`,
  `z i ≥ 0` a.e. and `z i ≥ 1` a.e. on an open `G i ∩ U i`, `E ⊆ G i`. The series `s = ∑ z i`
  converges in the complete space `W^{1,p}_0(D)` with `‖s‖ ≤ ε`; its value dominates each `z i`
  (nonnegative terms; the order of `Lᵖ` is closed), so `s ≥ 1` a.e. on the open set
  `⋃ i, G i ∩ U i ⊇ E`, and `condenser_eq_zeroTraceCap` gives `condenser D p E ≤ ε ^ p`.
  This replaces the usual step through relative countable subadditivity (partial maxima and
  weak limits): a norm-convergent series of nonnegative competitors suffices for a null
  set, so neither maxima in `W^{1,p}_0(D)` nor weak compactness are needed.
-/

public section

section Q5Helpers

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

variable {n : ℕ}

/-- A global `W^{1,r}(ℝⁿ)` jet restricts to a `W^{1,r}(Ω)` jet: tests supported in `Ω` are tests on
`ℝⁿ`, and the test integrals over `Ω` and over `ℝⁿ` agree. -/
theorem Q5_memSobolev_restrict {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r hr u G) :
    MemSobolev Ω r hr u G := by
  obtain ⟨hu, hG, hw⟩ := h
  have htop : ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) = Set.univ :=
    TopologicalSpace.Opens.coe_top
  have hle : volume.restrict (Ω : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by rw [htop]; exact Set.subset_univ _) le_rfl
  refine ⟨hu.mono_measure hle, hG.mono_measure hle, ?_⟩
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hw i φ hφ hc (by rw [htop]; exact Set.subset_univ _)
  refine ⟨h1.mono_measure hle, h2.mono_measure hle, ?_⟩
  have z1 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → u x * fderiv ℝ φ x (Pi.single i 1) = 0 :=
    fun x hx => by
      have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hs (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport this]
  have z2 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → G x i * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  rw [htop, Measure.restrict_univ] at h3
  exact h3

/-- A smooth cutoff for a compact `K` in an open `D`: `0 ≤ χ`, compact support in `D`, and `χ = 1`
on an open `U` with `K ⊆ U ⊆ D`. -/
theorem Q5_exists_cutoff {K D : Set (Fin n → ℝ)} (hD : IsOpen D) (hK : IsCompact K)
    (hKD : K ⊆ D) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x) ∧
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hts : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening _ _
  refine ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hδD,
    fun x => (hχr (Set.mem_range_self x)).1, thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening (half_pos hδ) K, ?_,
    fun x hx => (hχ1 x).1 (thickening_subset_cthickening _ _ hx)⟩
  exact (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (half_le_self hδ.le) K).trans hδD)

/-- Localization of whole-space competitors: for a smooth `χ` with compact support in `Ω` there is
`C` such that every `v ∈ W^{1,r}(ℝⁿ)` gives `z ∈ W^{1,r}_0(Ω)` with `z = χ · max v 0` a.e. in `Ω`
and `‖z‖ ≤ C ‖v‖`. -/
theorem Q5_exists_local {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, ∀ v : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r,
      ∃ z : SobolevSpace Ω r, z ∈ zeroTraceSubspace Ω r ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), z.value x = χ x * max (v.value x) 0) ∧
        ‖z‖ ≤ C * ‖v‖ := by
  have hr : 1 ≤ r := Fact.out
  have hHc : Continuous fun x (i : Fin n) => fderiv ℝ χ x (Pi.single i 1) :=
    continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hHs : HasCompactSupport fun x (i : Fin n) => fderiv ℝ χ x (Pi.single i 1) :=
    (hc.fderiv ℝ).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1))
      (by funext i; simp)
  have hη : MemLp χ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hχ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hH : MemLp (fun x (i : Fin n) => fderiv ℝ χ x (Pi.single i 1)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hHc.memLp_of_hasCompactSupport hHs).restrict _
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := r) hη hH (hasWeakGradient_smooth_compactSupport
      hχ hc)
  refine ⟨2 * ‖M‖, fun v => ?_⟩
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have htop : ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) = Set.univ :=
    TopologicalSpace.Opens.coe_top
  have hle : volume.restrict (Ω : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by rw [htop]; exact Set.subset_univ _) le_rfl
  have hF : LipschitzWith 1 (fun t : ℝ => max t 0) := LipschitzWith.id.max_const 0
  have hFle : ∀ t : ℝ, ‖max t 0‖ ≤ ‖t‖ := fun t => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg t
  have hw : MemSobolev (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r hr (⇑v.value)
      (fun x i => v.grad x i) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp v.grad, v.property⟩
  have hv : MemLp ((fun t : ℝ => max t 0) ∘ ⇑v.value) (ENNReal.ofReal r)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
    (Lp.memLp v.value).of_le (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x => hFle _)
  have hz := Q5_memSobolev_restrict (Ω := Ω) hr (lipschitz_comp_jet hr hw hF hv)
  have hgE : MemLp
      (fun x => e.symm (deriv (fun t : ℝ => max t 0) (v.value x) • fun i => v.grad x i))
      (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' hz.2.1
  have hmem : HasWeakGradient Ω (⇑(hz.1.toLp _)) (fun x i => (hgE.toLp _) x i) := by
    refine hasWeakGradient_congr_of_aeEq hz.2.2 hz.1.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let y : SobolevSpace Ω r := ⟨WithLp.toLp _ (hz.1.toLp _, hgE.toLp _), hmem⟩
  have hyv : ‖y.value‖ ≤ ‖v.value‖ := by
    change ‖hz.1.toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    exact (eLpNorm_mono_measure _ hle).trans
      (eLpNorm_mono (hv.aestronglyMeasurable) fun x => hFle _)
  have hyg : ‖y.grad‖ ≤ ‖v.grad‖ := by
    change ‖hgE.toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    have hgT : MemLp
        (fun x => e.symm (deriv (fun t : ℝ => max t 0) (v.value x) • fun i => v.grad x i))
        (ENNReal.ofReal r)
        (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
      e.symm.toContinuousLinearMap.comp_memLp' (lipschitz_comp_jet hr hw hF hv).2.1
    refine (eLpNorm_mono_measure _ hle).trans
      (eLpNorm_mono hgT.aestronglyMeasurable fun x => ?_)
    have h1 : ‖deriv (fun t : ℝ => max t 0) (v.value x)‖ ≤ 1 := by
      simpa using norm_deriv_le_of_lipschitz (x₀ := v.value x) hF
    have h2 : e.symm (fun i => v.grad x i) = v.grad x := rfl
    rw [map_smul, h2, norm_smul]
    calc ‖deriv (fun t : ℝ => max t 0) (v.value x)‖ * ‖v.grad x‖ ≤ 1 * ‖v.grad x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖v.grad x‖ := one_mul _
  have hy : ‖y‖ ≤ 2 * ‖v‖ := by
    have h1 : ‖y‖ ≤ ‖y.value‖ + ‖y.grad‖ := withLp_norm_le_add y.val
    have h2 : ‖v.value‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v.val
    have h3 : ‖v.grad‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v.val
    linarith
  refine ⟨M y, ?_, ?_, ?_⟩
  · refine mem_zeroTraceSubspace_of_isCompact (M y) hc hs ?_
    filter_upwards [(hM y).1] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  · filter_upwards [(hM y).1, hz.1.coeFn_toLp] with x h1 h2
    rw [h1]
    change χ x * (hz.1.toLp _) x = _
    rw [h2]
    rfl
  · calc ‖M y‖ ≤ ‖M‖ * ‖y‖ := M.le_opNorm y
      _ ≤ ‖M‖ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg M)
      _ = 2 * ‖M‖ * ‖v‖ := by ring

end PLaplace.Capacity

end Q5Helpers

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

/-- On a bounded open `D`, `n ≥ 1`, a set `E ⊆ D` has zero condenser capacity iff it is polar
(zero whole-space capacity). -/
theorem condenser_eq_zero_iff {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    {E : Set (Fin n → ℝ)} (hED : E ⊆ (D : Set (Fin n → ℝ))) :
    condenser D p E = 0 ↔ IsPolar p E := by
  have hp0 : 0 < p := by linarith
  rw [condenser_eq_zeroTraceCap hn hp D hD hED]
  constructor
  · -- `(⇒)`: zero extensions of zero-trace competitors, with the Poincaré inequality
    intro h0
    change capacity p E = 0
    obtain ⟨Z, hZ⟩ := exists_zeroExtension D p
    obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p D hD
    have hPoinc : ∀ w : zeroTraceSubspace D p,
        ‖(w : SobolevSpace D p).value‖ ≤ (C : ℝ) * ‖(w : SobolevSpace D p).grad‖ := by
      intro w
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
        (hC w)
    have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hnorm : ∀ w : SobolevSpace D p, ‖w‖ ^ p = ‖w.value‖ ^ p + ‖w.grad‖ ^ p := by
      intro w
      have h := WithLp.prod_norm_eq_add (p := ENNReal.ofReal p) (by rw [hpt]; exact hp0) w.val
      rw [hpt] at h
      have h' : ‖w‖ = (‖w.value‖ ^ p + ‖w.grad‖ ^ p) ^ (1 / p) := h
      rw [h', one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
    rw [zero_add]
    set a : ℝ := (C : ℝ) ^ p + 1 with ha
    have ha0 : 0 < a := by positivity
    have hlt : (⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G)
        (_ : G ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
        (_ : ∀ᵐ x ∂(volume.restrict G), 1 ≤ (w : SobolevSpace D p).value x),
        ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ ^ p)) < ENNReal.ofReal ((δ : ℝ) / a) := by
      rw [h0]
      exact ENNReal.ofReal_pos.2 (div_pos (by exact_mod_cast hδ) ha0)
    obtain ⟨G, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hGo, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hEG, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hGD, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨w, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hwG, hlt⟩ := iInf_lt_iff.1 hlt
    have hg : ‖(w : SobolevSpace D p).grad‖ ^ p < (δ : ℝ) / a :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (by exact_mod_cast hδ) ha0)).1 hlt
    have hZG : ∀ᵐ x ∂(volume.restrict G), 1 ≤ (Z w).value x := by
      filter_upwards [ae_restrict_of_ae (hZ w).1, hwG,
        ae_restrict_mem hGo.measurableSet] with x h1 h2 hx
      rw [h1, Set.indicator_of_mem (hGD hx)]
      exact h2
    have hZn : ‖Z w‖ = ‖(w : SobolevSpace D p)‖ := Z.norm_map w
    have hval : ‖(w : SobolevSpace D p).value‖ ^ p ≤
        (C : ℝ) ^ p * ‖(w : SobolevSpace D p).grad‖ ^ p := by
      rw [← Real.mul_rpow C.coe_nonneg (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hPoinc w) hp0.le
    have hbound : ‖Z w‖ ^ p ≤ δ := by
      rw [hZn, hnorm]
      have h1 : a * ‖(w : SobolevSpace D p).grad‖ ^ p ≤ a * ((δ : ℝ) / a) :=
        mul_le_mul_of_nonneg_left hg.le ha0.le
      rw [mul_div_cancel₀ _ ha0.ne'] at h1
      have h2 : a * ‖(w : SobolevSpace D p).grad‖ ^ p =
          (C : ℝ) ^ p * ‖(w : SobolevSpace D p).grad‖ ^ p +
            ‖(w : SobolevSpace D p).grad‖ ^ p := by
        rw [ha]
        ring
      linarith
    calc capacity p E ≤ ENNReal.ofReal (‖Z w‖ ^ p) := iInf₂_le (Z w) ⟨G, hGo, hEG, hZG⟩
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hbound
      _ = δ := ENNReal.ofReal_coe_nnreal
  · -- `(⇐)`: localized nonnegative competitors summed in `W^{1,p}_0(D)`
    intro hpolar
    have hcap : capacity p E = 0 := hpolar
    obtain ⟨F, hFc, hFD, hFU, -⟩ := D.isOpen.exists_iUnion_isClosed
    have hFk : ∀ i, IsCompact (F i) := fun i =>
      Metric.isCompact_of_isClosed_isBounded (hFc i) (hD.subset (hFD i))
    choose χ hχ hχc hχs hχ0 U hUo hFU' hUD hχU using
      fun i => Q5_exists_cutoff D.isOpen (hFk i) (hFD i)
    choose C hC using fun i => Q5_exists_local (Ω := D) (r := p) (hχ i) (hχc i) (hχs i)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
    rw [zero_add]
    set ε : ℝ := (δ : ℝ) ^ p⁻¹ with hε
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by exact_mod_cast hδ) _
    have hpick : ∀ i : ℕ, ∃ v : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
        ∃ G : Set (Fin n → ℝ), IsOpen G ∧ E ⊆ G ∧ (∀ᵐ x ∂(volume.restrict G), 1 ≤ v.value x) ∧
          ‖v‖ < ε / 2 / 2 ^ i / (|C i| + 1) := by
      intro i
      have ht : 0 < ε / 2 / 2 ^ i / (|C i| + 1) := by positivity
      have hlt : capacity p E < ENNReal.ofReal ((ε / 2 / 2 ^ i / (|C i| + 1)) ^ p) := by
        rw [hcap]
        exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)
      obtain ⟨v, hv⟩ := iInf_lt_iff.1 hlt
      obtain ⟨⟨G, hGo, hEG, hG⟩, hvlt⟩ := iInf_lt_iff.1 hv
      refine ⟨v, G, hGo, hEG, hG, ?_⟩
      have h1 := (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ht _)).1 hvlt
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) ht.le hp0).1 h1
    choose v G hGo hEG hvG hvn using hpick
    choose z hz0 hzv hzn using fun i => hC i (v i)
    let zz : ℕ → zeroTraceSubspace D p := fun i => ⟨z i, hz0 i⟩
    have hzz : ∀ i, ‖zz i‖ ≤ ε / 2 / 2 ^ i := by
      intro i
      have h1 : ‖zz i‖ = ‖z i‖ := rfl
      have h2 : (|C i| + 1) * ‖v i‖ < ε / 2 / 2 ^ i := by
        have := hvn i
        rwa [lt_div_iff₀ (by positivity), mul_comm] at this
      have h3 : C i * ‖v i‖ ≤ (|C i| + 1) * ‖v i‖ :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
          (norm_nonneg _)
      rw [h1]
      linarith [hzn i]
    have hgeom : HasSum (fun i : ℕ => ε / 2 / 2 ^ i) ε := hasSum_geometric_two' ε
    have hsum : Summable zz := Summable.of_norm_bounded hgeom.summable hzz
    have hsn : ‖∑' i, zz i‖ ≤ ε := tsum_of_norm_bounded hgeom hzz
    let V : zeroTraceSubspace D p →+
        Lp ℝ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) :=
      { toFun := fun w => (w : SobolevSpace D p).value
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hVc : Continuous V :=
      ((WithLp.continuous_fst ..).comp continuous_subtypeVal).comp continuous_subtypeVal
    have hVs : HasSum (fun i => V (zz i)) (V (∑' i, zz i)) := hsum.hasSum.map V hVc
    have hnonneg : ∀ i, 0 ≤ V (zz i) := fun i => by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hzv i] with x hx
      change 0 ≤ (z i).value x
      rw [hx]
      exact mul_nonneg (hχ0 i x) (le_max_right _ _)
    have hle : ∀ i, V (zz i) ≤ V (∑' i, zz i) := fun i =>
      le_hasSum hVs i fun j _ => hnonneg j
    have hGD : (⋃ i, G i ∩ U i) ⊆ (D : Set (Fin n → ℝ)) :=
      Set.iUnion_subset fun i => Set.inter_subset_right.trans (hUD i)
    have hEG' : E ⊆ ⋃ i, G i ∩ U i := by
      intro x hx
      have hxD : x ∈ ⋃ i, F i := by rw [hFU]; exact hED hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxD
      exact Set.mem_iUnion.2 ⟨i, hEG i hx, hFU' i hi⟩
    have hae : ∀ᵐ x ∂(volume.restrict (⋃ i, G i ∩ U i)),
        1 ≤ ((∑' i, zz i : zeroTraceSubspace D p) : SobolevSpace D p).value x := by
      refine (ae_restrict_iUnion_iff _ _).2 fun i => ?_
      have hsub : G i ∩ U i ⊆ (D : Set (Fin n → ℝ)) := Set.inter_subset_right.trans (hUD i)
      have h1 := (Lp.coeFn_le _ _).2 (hle i)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
        ae_restrict_of_ae_restrict_of_subset hsub (hzv i),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hvG i),
        ae_restrict_mem ((hGo i).inter (hUo i)).measurableSet] with x h1 h2 h3 hx
      have h1' : (z i).value x ≤
          ((∑' i, zz i : zeroTraceSubspace D p) : SobolevSpace D p).value x := h1
      rw [h2, hχU i x hx.2, one_mul] at h1'
      exact h3.trans ((le_max_left _ _).trans h1')
    have hgrad : ‖((∑' i, zz i : zeroTraceSubspace D p) : SobolevSpace D p).grad‖ ≤ ε :=
      (WithLp.norm_snd_le _ ((∑' i, zz i : zeroTraceSubspace D p) : SobolevSpace D p).val).trans
        hsn
    calc (⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G)
        (_ : G ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
        (_ : ∀ᵐ x ∂(volume.restrict G), 1 ≤ (w : SobolevSpace D p).value x),
        ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ ^ p))
        ≤ ENNReal.ofReal (‖((∑' i, zz i : zeroTraceSubspace D p) : SobolevSpace D p).grad‖ ^ p) :=
          iInf_le_of_le (⋃ i, G i ∩ U i) (iInf_le_of_le (isOpen_iUnion fun i =>
            (hGo i).inter (hUo i)) (iInf_le_of_le hEG' (iInf_le_of_le hGD
              (iInf_le_of_le (∑' i, zz i) (iInf_le_of_le hae le_rfl)))))
      _ ≤ ENNReal.ofReal (ε ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hgrad hp0.le)
      _ = δ := by
          rw [hε, ← Real.rpow_mul (NNReal.coe_nonneg δ), inv_mul_cancel₀ hp0.ne', Real.rpow_one,
            ENNReal.ofReal_coe_nnreal]

end PLaplace.Capacity

end
