/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Liminf
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-!
# The condenser capacity by zero-trace tests

`condenser_eq_zeroTraceCap`: on a bounded open `D ⊆ ℝⁿ`, `n ≥ 1`, `1 < p`, the condenser capacity
`condenser D p E` of every `E ⊆ D` is the infimum of `∫_D |Dw|^p` over open `G` with
`E ⊆ G ⊆ D` and `w ∈ W^{1,p}_0(D)` with `w ≥ 1` a.e. on `G`.

Route.

* `condenser ≤ right side` (`Q4_smoothCost_le`). Truncate `w` at height one (`continuous_truncW`);
  the truncation `w₁` stays in `W^{1,p}_0(D)` (`Q4_trunc_mem`: truncations of span elements, which
  are smooth tests by `Q4_span_test`, have compact support in `D`, so lie in `W^{1,p}_0(D)` by
  `mem_zeroTraceSubspace_of_isCompact`; truncation is continuous and `W^{1,p}_0(D)` is closed),
  equals `1` and has zero gradient a.e. on `G`, and `‖Dw₁‖ ≤ ‖Dw‖`. For a compact `K ⊆ G` take a
  smooth cutoff `χ` equal to `1` near `K` with compact support in `G`
  (`exists_smooth_cutoff_eq_one`) and a
  smooth test `φ` within `δ` of `w₁`; the patched test `χ + (1 - χ) φ` is admissible for
  `smoothCost D p K` (`Q4_patch`) and its gradient is within `(1 + sup |Dχ|) δ` of `Dw₁` in `Lᵖ`.
  Let `δ → 0`.
* `right side ≤ condenser` (`Q4_exists_obstacle`). Exhaust `G` by compacts `F i`, pick admissible
  tests `φ i` for `F i` with energy below `S + 1/(i+1)`, and their graph elements `u i`
  (`exists_zeroTrace_of_smooth_compactSupport`). They are bounded in `W^{1,p}_0(D)` (bounded-open
  Poincaré), so a subsequence
  converges weakly (`exists_weakly_convergent_subseq`, reflexivity). The weak limit is `≥ 1` a.e.
  on each `F i`, by testing against `w ↦ ∫_B w` (`Q4_exists_setIntegral_dual`,
  `Q4_ae_le_of_weakLim`), and its gradient energy is at most `S` (`enorm_map_le_liminf_of_weakLim`).
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

section Q4Helpers

open Filter Topology Metric

/-- The graph norm is at most the sum of the norms of the value and of the gradient. -/
theorem Q4_norm_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (v : SobolevSpace D p) : ‖v‖ ≤ ‖v.value‖ + ‖v.grad‖ :=
  PLaplace.norm_withLp_prod_le (p := ENNReal.ofReal p) v.value v.grad

/-- `ofReal (‖x‖ ^ p) = ‖x‖ₑ ^ p` for `0 ≤ p`. -/
theorem Q4_ofReal_norm_rpow {E : Type*} [NormedAddCommGroup E] (x : E) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (‖x‖ ^ p) = ‖x‖ₑ ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

/-- The gradient energy of the graph element of a smooth test. -/
theorem Q4_ofReal_norm_grad_rpow {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (v : SobolevSpace D p) {φ : (Fin n → ℝ) → ℝ}
    (hg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    ENNReal.ofReal (‖v.grad‖ ^ p) =
      ∫⁻ x in (D : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos Fact.out
  rw [Q4_ofReal_norm_rpow _ hp0.le, Lp.eNorm_def,
    ← lintegral_ofReal_norm_rpow_eq hp0 (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [norm_ofLp_eq_len, hx]

/-- Every element of the span of the generators of `W^{1,p}_0(D)` is the class of one smooth
test. -/
theorem Q4_span_test {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {v : SobolevSpace D p}
    (hv : v ∈ Submodule.span ℝ {w : SobolevSpace D p | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) :
    ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      v.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact hw
  | zero =>
    have e1 : (0 : SobolevSpace D p).value = 0 := rfl
    have e2 : (0 : SobolevSpace D p).grad = 0 := rfl
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · rw [show (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 from rfl, tsupport_zero]
      exact Set.empty_subset _
    · rw [e1]
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
      rw [hx]
      rfl
    · rw [e2]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
      rw [hx]
      funext i
      simp
  | add w w' _ _ hw hw' =>
    obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := hw
    obtain ⟨φ', hφ', hφc', hφs', hφv', hφg'⟩ := hw'
    have e1 : (w + w').value = w.value + w'.value := rfl
    have e2 : (w + w').grad = w.grad + w'.grad := rfl
    have hsupp : tsupport (fun x => φ x + φ' x) ⊆ tsupport φ ∪ tsupport φ' :=
      closure_minimal ((Function.support_add φ φ').trans
        (Set.union_subset_union (subset_tsupport φ) (subset_tsupport φ')))
        ((isClosed_tsupport φ).union (isClosed_tsupport φ'))
    refine ⟨fun x => φ x + φ' x, hφ.add hφ',
      (hφc.isCompact.union hφc'.isCompact).of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans (Set.union_subset hφs hφs'), ?_, ?_⟩
    · rw [e1]
      filter_upwards [Lp.coeFn_add w.value w'.value, hφv, hφv'] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
    · rw [e2]
      filter_upwards [Lp.coeFn_add w.grad w'.grad, hφg, hφg'] with x h1 h2 h3
      rw [h1, Pi.add_apply, WithLp.ofLp_add, h2, h3]
      funext i
      change _ = fderiv ℝ (φ + φ') x (Pi.single i 1)
      rw [fderiv_add (hφ.differentiable (by simp) x) (hφ'.differentiable (by simp) x)]
      simp
  | smul c w _ hw =>
    obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := hw
    have e1 : (c • w).value = c • w.value := rfl
    have e2 : (c • w).grad = c • w.grad := rfl
    have hsupp : tsupport (fun x => c * φ x) ⊆ tsupport φ := tsupport_mul_subset_right
    refine ⟨fun x => c * φ x, contDiff_const.mul hφ,
      hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hφs, ?_, ?_⟩
    · rw [e1]
      filter_upwards [Lp.coeFn_smul c w.value, hφv] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · rw [e2]
      filter_upwards [Lp.coeFn_smul c w.grad, hφg] with x h1 h2
      rw [h1, Pi.smul_apply, WithLp.ofLp_smul, h2]
      funext i
      rw [fderiv_const_mul (hφ.differentiable (by simp) x) c]
      simp

/-- The truncation at height one of an element of `W^{1,p}_0(D)` stays in `W^{1,p}_0(D)`. -/
theorem Q4_trunc_mem {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {hk : (0 : ℝ) < 1} (T : SobolevSpace D p → SobolevSpace D p) (hT : Continuous T)
    (hTt : ∀ w, IsTruncationOf 1 hk w (T w)) {w : SobolevSpace D p}
    (hw : w ∈ zeroTraceSubspace D p) : T w ∈ zeroTraceSubspace D p := by
  have hw' := hw
  unfold zeroTraceSubspace at hw'
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw'
  refine (zeroTraceSubspace_isClosed D p).closure_subset (map_mem_closure hT hw' fun v hv => ?_)
  obtain ⟨φ, -, hφc, hφs, hφv, -⟩ := Q4_span_test hv
  refine mem_zeroTraceSubspace_of_isCompact (T v) hφc hφs ?_
  filter_upwards [(hTt v).1, hφv] with x h1 h2 hx
  rw [h1, h2, image_eq_zero_of_notMem_tsupport hx]
  unfold trunc
  norm_num

/-- The patched test `χ + (1 - χ) φ` is admissible for `smoothCost D p K`. -/
theorem Q4_patch {n : ℕ} {D : Set (Fin n → ℝ)} {χ φ : (Fin n → ℝ) → ℝ}
    {K U : Set (Fin n → ℝ)} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ D) (hU : IsOpen U) (hKU : K ⊆ U) (hUD : U ⊆ D)
    (hχU : ∀ x ∈ U, χ x = 1) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) :
    ContDiff ℝ ∞ (fun y => χ y + (1 - χ y) * φ y) ∧
      HasCompactSupport (fun y => χ y + (1 - χ y) * φ y) ∧
      tsupport (fun y => χ y + (1 - χ y) * φ y) ⊆ D ∧
      ∃ G' : Set (Fin n → ℝ), IsOpen G' ∧ K ⊆ G' ∧ G' ⊆ D ∧
        ∀ x ∈ G', 1 ≤ χ x + (1 - χ x) * φ x := by
  have hsupp : tsupport (fun y => χ y + (1 - χ y) * φ y) ⊆ tsupport χ ∪ tsupport φ := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    simp only [Set.mem_union, not_or] at h
    apply hy
    simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]
  refine ⟨hχ.add ((contDiff_const.sub hχ).mul hφ),
    (hχc.isCompact.union hφc.isCompact).of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (Set.union_subset hχD hφD), U, hU, hKU, hUD, fun x hx => ?_⟩
  rw [hχU x hx]
  simp

/-- The derivative of the patched test. -/
theorem Q4_fderiv_patch {n : ℕ} {χ φ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1) =
      (1 - χ x) * fderiv ℝ φ x (Pi.single i 1) + (1 - φ x) * fderiv ℝ χ x (Pi.single i 1) := by
  have hχd : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have h1 := hχd.hasFDerivAt.add
    (((hasFDerivAt_const (1 : ℝ) x).sub hχd.hasFDerivAt).mul hφd.hasFDerivAt)
  rw [show (fun y => χ y + (1 - χ y) * φ y) = χ + ((fun _ => (1 : ℝ)) - χ) * φ from rfl,
    h1.fderiv]
  simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- The gradient of a smooth compactly supported function is bounded. -/
theorem Q4_grad_bounded {n : ℕ} {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ C, ∀ x, ‖(WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
      EuclideanSpace ℝ (Fin n))‖ ≤ C := by
  have hdc : Continuous fun x i => fderiv ℝ χ x (Pi.single i 1) :=
    continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : Continuous fun x => (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
      EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hdc
  have hDs : HasCompactSupport fun x => (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
      EuclideanSpace ℝ (Fin n)) := by
    refine (hc.fderiv ℝ).mono fun x hx => ?_
    intro h0
    apply hx
    ext i
    simp [h0]
  exact hDc.bounded_above_of_compact_support hDs

/-- `condenser ≤ right side`, for one admissible pair `(G, w)` and one compact `K ⊆ G`: truncate
`w` at height one, approximate the truncation by smooth tests `φ`, and patch them to `1` near `K`
with a cutoff `χ`, `ψ = χ + (1 - χ) φ`. -/
theorem Q4_smoothCost_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {G K : Set (Fin n → ℝ)} (hG : IsOpen G) (hGD : G ⊆ (D : Set (Fin n → ℝ)))
    (hK : IsCompact K) (hKG : K ⊆ G) (w : SobolevSpace D p) (hw0 : w ∈ zeroTraceSubspace D p)
    (hw : ∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x) :
    smoothCost D p K ≤ ENNReal.ofReal (‖w.grad‖ ^ p) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp1
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  -- the truncation `T w` at height one
  obtain ⟨T, hT, hTt⟩ := continuous_truncW (Ω := D) (r := p) 1 one_pos
  have hw₁0 : T w ∈ zeroTraceSubspace D p := Q4_trunc_mem T hT hTt hw0
  have hwG : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∈ G → 1 ≤ w.value x := by
    rw [ae_restrict_iff' hG.measurableSet] at hw
    exact ae_restrict_of_ae hw
  have hv1 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∈ G → (T w).value x = 1 := by
    filter_upwards [(hTt w).1, hwG] with x h1 h2 hx
    rw [h1]
    unfold trunc
    rw [min_eq_right (h2 hx)]
    norm_num
  have hg1 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∈ G → (T w).grad x = 0 := by
    filter_upwards [(hTt w).2, hwG] with x h1 h2 hx
    rw [h1]
    simp [not_lt.2 ((h2 hx).trans (le_abs_self _))]
  have hgle : ‖(T w).grad‖ ≤ ‖w.grad‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(hTt w).2] with x h1
    rw [h1]
    split_ifs
    · exact le_rfl
    · simp
  -- the cutoff
  obtain ⟨χ, hχ, hχc, hχG, hχ01, U, hU, hKU, hUG, hχU⟩ := exists_smooth_cutoff_eq_one hG hK hKG
  obtain ⟨C, hC⟩ := Q4_grad_bounded hχ hχc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the patched tests
  have key : ∀ δ : ℝ, 0 < δ → smoothCost D p K ≤
      (‖(T w).grad‖ₑ + (1 + ENNReal.ofReal C) * ENNReal.ofReal δ) ^ p := by
    intro δ hδ
    have hcl := hw₁0
    unfold zeroTraceSubspace at hcl
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hcl
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.1 hcl δ hδ
    obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := Q4_span_test hv
    obtain ⟨a1, a2, a3, a4⟩ := Q4_patch (D := (D : Set (Fin n → ℝ))) hχ hχc (hχG.trans hGD)
      hU hKU (hUG.trans hGD) hχU hφ hφc hφs
    have h1 : smoothCost D p K ≤ ∫⁻ x in (D : Set (Fin n → ℝ)), ENNReal.ofReal
        (len (fun i => fderiv ℝ (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) ^ p) := by
      unfold smoothCost
      exact iInf_le_of_le _ (iInf_le_of_le a1 (iInf_le_of_le a2 (iInf_le_of_le a3
        (iInf_le_of_le a4 le_rfl))))
    have hψc : Continuous fun x => (WithLp.toLp 2 (fun i => fderiv ℝ
        (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) : EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i =>
        (a1.continuous_fderiv (by simp)).clm_apply continuous_const)
    have h2 : ∫⁻ x in (D : Set (Fin n → ℝ)), ENNReal.ofReal
        (len (fun i => fderiv ℝ (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) ^ p) =
        eLpNorm (fun x => (WithLp.toLp 2 (fun i => fderiv ℝ
          (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) : EuclideanSpace ℝ (Fin n)))
          (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ^ p := by
      rw [← lintegral_ofReal_norm_rpow_eq hp0 hψc.aestronglyMeasurable]
      refine lintegral_congr fun x => ?_
      rw [norm_ofLp_eq_len, WithLp.ofLp_toLp]
    have hd : ‖v - T w‖ₑ < ENNReal.ofReal δ := by
      rw [← eDist_eq_eNorm_sub, edist_lt_ofReal, dist_comm]
      exact hvd
    -- the pointwise bound
    have hpt : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
        ‖(WithLp.toLp 2 (fun i => fderiv ℝ (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) :
          EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(T w).grad x‖ + ‖(v - T w).grad x‖ + C * ‖(v - T w).value x‖ := by
      have e1 : (v - T w).value = v.value - (T w).value := rfl
      have e2 : (v - T w).grad = v.grad - (T w).grad := rfl
      filter_upwards [hv1, hg1, hφv, hφg, Lp.coeFn_sub v.value (T w).value,
        Lp.coeFn_sub v.grad (T w).grad] with x h1 h2 h3 h4 h5 h6
      rw [e1, h5, Pi.sub_apply, e2, h6, Pi.sub_apply]
      have hvg : v.grad x = WithLp.toLp 2 (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
        rw [← h4]
      have hψx : (WithLp.toLp 2 (fun i => fderiv ℝ (fun y => χ y + (1 - χ y) * φ y) x
          (Pi.single i 1)) : EuclideanSpace ℝ (Fin n)) =
          (1 - χ x) • v.grad x + (1 - v.value x) •
            (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
              EuclideanSpace ℝ (Fin n)) := by
        rw [hvg, h3]
        ext i
        simp [Q4_fderiv_patch hχ hφ x i]
      rw [hψx]
      by_cases hxG : x ∈ G
      · rw [h1 hxG, h2 hxG, sub_zero, norm_zero, zero_add]
        have b1 : ‖(1 - χ x) • v.grad x‖ ≤ ‖v.grad x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ01 x).2])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ01 x).1])
        have b2 : ‖(1 - v.value x) • (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
            EuclideanSpace ℝ (Fin n))‖ ≤ C * ‖v.value x - 1‖ := by
          rw [norm_smul, ← norm_neg (1 - v.value x), neg_sub, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
        linarith [norm_add_le ((1 - χ x) • v.grad x) ((1 - v.value x) •
          (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) : EuclideanSpace ℝ (Fin n)))]
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxG (hχG h)
        have hdχ : fderiv ℝ χ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hxG (hχG (tsupport_fderiv_subset ℝ h))
        have b5 : (WithLp.toLp 2 (fun i => fderiv ℝ χ x (Pi.single i 1)) :
            EuclideanSpace ℝ (Fin n)) = 0 := by
          rw [hdχ]
          rfl
        rw [hχx, b5, smul_zero, add_zero, sub_zero, one_smul]
        have b3 : ‖v.grad x‖ ≤ ‖(T w).grad x‖ + ‖v.grad x - (T w).grad x‖ :=
          norm_le_norm_add_norm_sub' _ _
        have b4 : 0 ≤ C * ‖v.value x - (T w).value x‖ := mul_nonneg hC0 (norm_nonneg _)
        linarith
    have h3 : eLpNorm (fun x => (WithLp.toLp 2 (fun i => fderiv ℝ
          (fun y => χ y + (1 - χ y) * φ y) x (Pi.single i 1)) : EuclideanSpace ℝ (Fin n)))
          (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ≤
        ‖(T w).grad‖ₑ + (1 + ENNReal.ofReal C) * ENNReal.ofReal δ := by
      calc _ ≤ eLpNorm (fun x => ‖(T w).grad x‖ + ‖(v - T w).grad x‖ +
              C * ‖(v - T w).value x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) :=
            eLpNorm_mono_ae_real hψc.aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun x => ‖(T w).grad x‖ + ‖(v - T w).grad x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) +
            eLpNorm (fun x => C * ‖(v - T w).value x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) :=
            eLpNorm_add_le (f := fun x => ‖(T w).grad x‖ + ‖(v - T w).grad x‖)
              (g := fun x => C * ‖(v - T w).value x‖) hP1
        _ ≤ eLpNorm (fun x => ‖(T w).grad x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) +
            eLpNorm (fun x => ‖(v - T w).grad x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) +
            eLpNorm (fun x => C * ‖(v - T w).value x‖) (ENNReal.ofReal p)
              (volume.restrict (D : Set (Fin n → ℝ))) := by
            gcongr
            exact eLpNorm_add_le (f := fun x => ‖(T w).grad x‖)
              (g := fun x => ‖(v - T w).grad x‖) hP1
        _ = ‖(T w).grad‖ₑ + ‖(v - T w).grad‖ₑ + ENNReal.ofReal C * ‖(v - T w).value‖ₑ := by
            rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _),
              eLpNorm_norm _ (Lp.aestronglyMeasurable _),
              show (fun x => C * ‖(v - T w).value x‖) = C • fun x => ‖(v - T w).value x‖ from rfl,
              eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.eNorm_def,
              Lp.eNorm_def, Lp.eNorm_def, Real.eNorm_of_nonneg hC0]
        _ ≤ ‖(T w).grad‖ₑ + ‖v - T w‖ₑ + ENNReal.ofReal C * ‖v - T w‖ₑ := by
            gcongr
            · exact WithLp.eNorm_snd_le (x := (v - T w).1)
            · exact WithLp.eNorm_fst_le (x := (v - T w).1)
        _ = ‖(T w).grad‖ₑ + (1 + ENNReal.ofReal C) * ‖v - T w‖ₑ := by ring
        _ ≤ ‖(T w).grad‖ₑ + (1 + ENNReal.ofReal C) * ENNReal.ofReal δ := by
            gcongr
    calc smoothCost D p K ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := ENNReal.rpow_le_rpow h3 hp0.le
  -- let `δ → 0`
  have hlim : Tendsto (fun δ : ℝ =>
      (‖(T w).grad‖ₑ + (1 + ENNReal.ofReal C) * ENNReal.ofReal δ) ^ p)
      (𝓝[>] 0) (𝓝 (‖(T w).grad‖ₑ ^ p)) := by
    have t1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have hc : (1 + ENNReal.ofReal C) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
    have t2 := ENNReal.Tendsto.const_mul t1 (Or.inr hc)
    have t3 := (tendsto_const_nhds (x := ‖(T w).grad‖ₑ)).add t2
    have t4 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp t3
    rw [mul_zero, add_zero] at t4
    exact t4
  have hfin := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  calc smoothCost D p K ≤ ‖(T w).grad‖ₑ ^ p := hfin
    _ ≤ ‖w.grad‖ₑ ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hgle
    _ = ENNReal.ofReal (‖w.grad‖ ^ p) := (Q4_ofReal_norm_rpow _ hp0.le).symm

/-- Below the smooth cost there is an admissible smooth test. -/
theorem Q4_exists_of_smoothCost_lt {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {K : Set (Fin n → ℝ)} {c : ℝ≥0∞} (h : smoothCost D p K < c) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      (∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ G ⊆ (D : Set (Fin n → ℝ)) ∧
        ∀ x ∈ G, 1 ≤ φ x) ∧
      ∫⁻ x in (D : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) < c := by
  unfold smoothCost at h
  simp only [iInf_lt_iff] at h
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ, h1, h2, h3, h4, h5⟩

/-- Integration of the value over a set of finite measure is a continuous linear functional on
`W^{1,p}_0(D)` (Hölder pairing with an indicator). -/
theorem Q4_exists_setIntegral_dual {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (hμB : volume.restrict (D : Set (Fin n → ℝ)) B ≠ ⊤) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace D p), ∀ w : zeroTraceSubspace D p,
      ℓ w = ∫ x in B, (w : SobolevSpace D p).value x ∂(volume.restrict (D : Set (Fin n → ℝ))) := by
  have : Fact (1 ≤ (ENNReal.ofReal p).conjExponent) :=
    ⟨by rw [ENNReal.conjExponent]; exact le_self_add⟩
  let g : Lp ℝ (ENNReal.ofReal p).conjExponent (volume.restrict (D : Set (Fin n → ℝ))) :=
    indicatorConstLp _ hB hμB (1 : ℝ)
  have hg : ⇑g =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] B.indicator fun _ => (1 : ℝ) :=
    indicatorConstLp_coeFn
  let V : zeroTraceSubspace D p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) :=
    (WithLp.fstL (ENNReal.ofReal p) ℝ _ _).comp
      ((sobolevSubmodule D p).subtypeL.comp (zeroTraceSubspace D p).subtypeL)
  have hV : ∀ w, V w = (w : SobolevSpace D p).value := fun w => rfl
  refine ⟨(((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (D : Set (Fin n → ℝ)))
    (ENNReal.ofReal p) (ENNReal.ofReal p).conjExponent).flip g).comp V, fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, hV, ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, ContinuousLinearMap.mul_apply']
  by_cases hxB : x ∈ B
  · simp [hxB]
  · simp [hxB]

/-- The obstacle `≥ 1` a.e. on a compact `K ⊆ D` passes to weak limits in `W^{1,p}_0(D)`. -/
theorem Q4_ae_le_of_weakLim {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKD : K ⊆ (D : Set (Fin n → ℝ)))
    {z : ℕ → zeroTraceSubspace D p} {w : zeroTraceSubspace D p}
    (hz : ∀ ℓ : StrongDual ℝ (zeroTraceSubspace D p),
      Tendsto (fun j => ℓ (z j)) atTop (𝓝 (ℓ w)))
    (hzK : ∀ᶠ j in atTop, ∀ᵐ x ∂(volume.restrict K), 1 ≤ (z j : SobolevSpace D p).value x) :
    ∀ᵐ x ∂(volume.restrict K), 1 ≤ (w : SobolevSpace D p).value x := by
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hKm : MeasurableSet K := hK.measurableSet
  have hsub : ∀ B : Set (Fin n → ℝ), MeasurableSet B → B ⊆ K →
      (volume.restrict (D : Set (Fin n → ℝ))).restrict B = volume.restrict B := fun B hB hBK => by
    rw [Measure.restrict_restrict hB, Set.inter_eq_left.2 (hBK.trans hKD)]
  have hint : ∀ B : Set (Fin n → ℝ), MeasurableSet B → B ⊆ K → ∀ y : zeroTraceSubspace D p,
      Integrable (fun x => (y : SobolevSpace D p).value x) (volume.restrict B) := by
    intro B hB hBK y
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBK).trans_lt hK.measure_lt_top⟩
    have h := (Lp.memLp (y : SobolevSpace D p).value).restrict B
    rw [hsub B hB hBK] at h
    exact h.integrable hP1
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hnn : 0 ≤ᵐ[volume.restrict K] fun x => (w : SobolevSpace D p).value x - 1 := by
    refine ae_nonneg_of_forall_setIntegral_nonneg ((hint K hKm le_rfl w).sub (integrable_const 1))
      fun s hs _ => ?_
    have hB : MeasurableSet (s ∩ K) := hs.inter hKm
    have hBK : s ∩ K ⊆ K := Set.inter_subset_right
    have hres : (volume.restrict K).restrict s = volume.restrict (s ∩ K) :=
      Measure.restrict_restrict hs
    have hμB : volume.restrict (D : Set (Fin n → ℝ)) (s ∩ K) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt
        ((measure_mono hBK).trans_lt hK.measure_lt_top)).ne
    have : IsFiniteMeasure (volume.restrict (s ∩ K)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBK).trans_lt hK.measure_lt_top⟩
    obtain ⟨ℓ, hℓ⟩ := Q4_exists_setIntegral_dual (p := p) hB hμB
    have hℓ' : ∀ y : zeroTraceSubspace D p,
        ℓ y = ∫ x, (y : SobolevSpace D p).value x ∂(volume.restrict (s ∩ K)) := fun y => by
      rw [hℓ y, hsub (s ∩ K) hB hBK]
    have hlow : ∀ᶠ j in atTop, ∫ _ in s ∩ K, (1 : ℝ) ≤ ℓ (z j) := by
      filter_upwards [hzK] with j hj
      rw [hℓ']
      exact integral_mono_ae (integrable_const 1) (hint _ hB hBK _)
        (ae_restrict_of_ae_restrict_of_subset hBK hj)
    have hge := ge_of_tendsto (hz ℓ) hlow
    rw [hℓ'] at hge
    rw [hres, integral_sub (hint _ hB hBK w) (integrable_const 1)]
    linarith
  filter_upwards [hnn] with x hx
  simp only [Pi.zero_apply] at hx
  linarith

/-- `right side ≤ condenser`, for one admissible `G` with `S = sup_K smoothCost D p K < ∞`: a weak
limit of near-optimal smooth tests for an exhaustion of `G` is admissible with energy `≤ S`. -/
theorem Q4_exists_obstacle {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) (hGD : G ⊆ (D : Set (Fin n → ℝ))) {S : ℝ≥0∞}
    (hS : S ≠ ⊤) (hSK : ∀ K, IsCompact K → K ⊆ G → smoothCost D p K ≤ S) :
    ∃ w : zeroTraceSubspace D p,
      (∀ᵐ x ∂(volume.restrict G), 1 ≤ (w : SobolevSpace D p).value x) ∧
      ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ ^ p) ≤ S := by
  have hp0 : 0 < p := by linarith
  -- an exhaustion of `G` by compacts
  obtain ⟨F, hFc, hFG, hFU, hFm⟩ := hG.exists_iUnion_isClosed
  have hFk : ∀ i, IsCompact (F i) := fun i =>
    Metric.isCompact_of_isClosed_isBounded (hFc i) (hD.subset ((hFG i).trans hGD))
  -- the tolerances `ε i = 1 / (i + 1)`
  set ε : ℕ → ℝ≥0∞ := fun i => (((i + 1 : ℕ) : ℝ≥0∞))⁻¹ with hεdef
  have hε0 : ∀ i, ε i ≠ 0 := fun i => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hε1 : ∀ i, ε i ≤ 1 := fun i =>
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos i)
  have hεmono : ∀ i j, i ≤ j → ε j ≤ ε i := fun i j hij =>
    ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.succ_le_succ hij)
  -- near-optimal smooth tests and their graph elements
  have hex : ∀ i, ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      (∃ G' : Set (Fin n → ℝ), IsOpen G' ∧ F i ⊆ G' ∧ G' ⊆ (D : Set (Fin n → ℝ)) ∧
        ∀ x ∈ G', 1 ≤ φ x) ∧
      ∫⁻ x in (D : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) < S + ε i := fun i =>
    Q4_exists_of_smoothCost_lt
      ((hSK (F i) (hFk i) (hFG i)).trans_lt (ENNReal.lt_add_right hS (hε0 i)))
  choose φ hφ hφc hφs hφG hφE using hex
  have hvex : ∀ i, ∃ v : SobolevSpace D p, v ∈ zeroTraceSubspace D p ∧
      v.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ i ∧
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x j => fderiv ℝ (φ i) x (Pi.single j 1) := fun i =>
    exists_zeroTrace_of_smooth_compactSupport D p (φ i) (hφ i) (hφc i) (hφs i)
  choose v hv0 hvv hvg using hvex
  let u : ℕ → zeroTraceSubspace D p := fun i => ⟨v i, hv0 i⟩
  have hE : ∀ i, ENNReal.ofReal (‖(v i).grad‖ ^ p) < S + ε i := fun i => by
    rw [Q4_ofReal_norm_grad_rpow (v i) (hvg i)]
    exact hφE i
  -- the obstacle along the sequence
  have hobs : ∀ i j, i ≤ j → ∀ᵐ x ∂(volume.restrict (F i)), 1 ≤ (v j).value x := by
    intro i j hij
    obtain ⟨G', -, hFG', -, hG'1⟩ := hφG j
    have h1 : ∀ᵐ x ∂(volume.restrict (F i)), (v j).value x = φ j x :=
      ae_restrict_of_ae_restrict_of_subset ((hFG i).trans hGD) (hvv j)
    filter_upwards [h1, ae_restrict_mem (hFc i).measurableSet] with x hx hxF
    rw [hx]
    exact hG'1 x (hFG' (hFm hij hxF))
  -- boundedness in `W^{1,p}_0(D)`
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p D hD
  have hgb : ∀ i, ‖(v i).grad‖ ≤ 1 + (S + 1).toReal := by
    intro i
    have h1 : ENNReal.ofReal (‖(v i).grad‖ ^ p) ≤ S + 1 :=
      (hE i).le.trans (add_le_add le_rfl (hε1 i))
    have h2 : ‖(v i).grad‖ ^ p ≤ (S + 1).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hS, ENNReal.one_ne_top⟩)).1 h1
    have h3 : 0 ≤ (S + 1).toReal := ENNReal.toReal_nonneg
    rcases le_total ‖(v i).grad‖ 1 with h | h
    · linarith
    · linarith [Real.self_le_rpow_of_one_le h hp.le]
  have hvb : ∀ i, ‖(v i).value‖ ≤ C * ‖(v i).grad‖ := by
    intro i
    have h := hC (u i)
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm (v i).value (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ)))).toReal
        ≤ ((C : ℝ≥0∞) * eLpNorm (v i).grad (ENNReal.ofReal p)
            (volume.restrict (D : Set (Fin n → ℝ)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h
      _ = C * (eLpNorm (v i).grad (ENNReal.ofReal p)
            (volume.restrict (D : Set (Fin n → ℝ)))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hbound : ∃ M : ℝ, ∀ i, ‖u i‖ ≤ M := by
    refine ⟨(C + 1) * (1 + (S + 1).toReal), fun i => ?_⟩
    have h1 : ‖u i‖ ≤ ‖(v i).value‖ + ‖(v i).grad‖ := Q4_norm_le (v i)
    have h2 := hvb i
    have h3 := hgb i
    have hC0 : (0 : ℝ) ≤ C := C.2
    nlinarith [norm_nonneg (v i).grad]
  -- a weakly convergent subsequence
  obtain ⟨w, k, hk, hlim⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace D p)
    inferInstance inferInstance inferInstance (reflexive_w1pZero D p hp) u hbound
  refine ⟨w, ?_, ?_⟩
  · rw [← hFU, ae_restrict_iUnion_iff]
    intro i
    refine Q4_ae_le_of_weakLim (z := fun j => u (k j)) (hFk i) ((hFG i).trans hGD) hlim ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hobs i (k j) (hj.trans (hk.id_le j))
  · let A : zeroTraceSubspace D p →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) :=
      (WithLp.sndL (ENNReal.ofReal p) ℝ _ _).comp
        ((sobolevSubmodule D p).subtypeL.comp (zeroTraceSubspace D p).subtypeL)
    have hA : ∀ y : zeroTraceSubspace D p, A y = (y : SobolevSpace D p).grad := fun y => rfl
    have h7 := @enorm_map_le_liminf_of_weakLim (zeroTraceSubspace D p)
      (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))))
      inferInstance inferInstance inferInstance inferInstance (fun j => u (k j)) w A hlim
    have hN : ∀ N, ‖A w‖ₑ ^ p ≤ S + ε N := by
      intro N
      rw [← ENNReal.le_rpow_inv_iff hp0]
      refine h7.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
      filter_upwards [eventually_ge_atTop N] with j hj
      rw [ENNReal.le_rpow_inv_iff hp0, hA, ← Q4_ofReal_norm_rpow _ hp0.le]
      exact (hE (k j)).le.trans (add_le_add le_rfl (hεmono N (k j) (hj.trans (hk.id_le j))))
    have hεlim : Tendsto (fun N => S + ε N) atTop (𝓝 (S + 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at hεlim
    rw [Q4_ofReal_norm_rpow _ hp0.le, ← hA]
    exact ge_of_tendsto' hεlim hN

end Q4Helpers

/-- On a bounded open `D`, `n ≥ 1`, the condenser capacity of every `E ⊆ D` is the infimum,
over open `G` with `E ⊆ G ⊆ D` and `w ∈ W^{1,p}_0(D)` with `w ≥ 1` a.e. on `G`, of the gradient
energy `∫_D |Dw|^p` (the spec's `zeroTraceCap`). -/
theorem condenser_eq_zeroTraceCap {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    {E : Set (Fin n → ℝ)} (hED : E ⊆ (D : Set (Fin n → ℝ))) :
    condenser D p E =
      ⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G) (_ : G ⊆ (D : Set (Fin n → ℝ)))
        (w : zeroTraceSubspace D p)
        (_ : ∀ᵐ x ∂(volume.restrict G), 1 ≤ (w : SobolevSpace D p).value x),
        ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ ^ p) := by
  -- `E ⊆ D` is not needed: both sides range over open `G` with `E ⊆ G ⊆ D`
  have _hED := hED
  unfold condenser
  apply le_antisymm
  · refine le_iInf fun G => le_iInf fun hG => le_iInf fun hEG => le_iInf fun hGD =>
      le_iInf fun w => le_iInf fun hw => ?_
    refine le_trans (iInf_le_of_le G (iInf_le_of_le hG (iInf_le_of_le hEG
      (iInf_le_of_le hGD le_rfl)))) ?_
    exact iSup_le fun K => iSup_le fun hK => iSup_le fun hKG =>
      Q4_smoothCost_le hG hGD hK hKG (w : SobolevSpace D p) w.2 hw
  · refine le_iInf fun G => le_iInf fun hG => le_iInf fun hEG => le_iInf fun hGD => ?_
    by_cases hS : (⨆ (K : Set (Fin n → ℝ)) (_ : IsCompact K) (_ : K ⊆ G), smoothCost D p K) = ⊤
    · rw [hS]
      exact le_top
    obtain ⟨w, hw, hE⟩ := Q4_exists_obstacle hn hp D hD hG hGD hS
      (fun K hK hKG => le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hKG le_rfl)))
    exact le_trans (iInf_le_of_le G (iInf_le_of_le hG (iInf_le_of_le hEG (iInf_le_of_le hGD
      (iInf_le_of_le w (iInf_le_of_le hw le_rfl)))))) hE

end PLaplace.Capacity

end
