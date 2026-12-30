/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Library.Geometry.Reflection.Defs
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
public import LeanPool.SolaUnique.Library.Geometry.Reflection.Even
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# The reflection extension operator of a bounded Lipschitz domain

`exists_reflection_extension`: a bounded open `Ω ⊆ ℝⁿ` with Lipschitz boundary has a bounded
linear extension operator `W^{1,r}(Ω) → W^{1,r}(ℝⁿ)` with one compact support, which preserves
positivity, sends `a ≤ w ≤ b` on `Ω` to `min a 0 ≤ Ew ≤ max b 0` on `ℝⁿ`, sends `w ≥ 1` on
`G ∩ Ω` to `Ew ≥ 1` on an open `N ⊇ G ∩ closure Ω`, and extends a representative continuous on
`closure Ω` to a continuous representative (here on all of `ℝⁿ`).

Route. Dimension `0` has empty frontiers (`X8_frontier_zero`). For `n = k + 1`
take the charts `Ψⱼ` of `exists_boundary_charts`. On the target `Tⱼ` of `Ψⱼ` the reflected piece
`X8_chart_piece` restricts `w` to `Tⱼ ∩ Ω` (`exists_sobolev_restrict`), pulls it back to the upper
half cube by `exists_pullbackEquiv`, reflects it evenly by `exists_evenReflection`, and pushes it
forward by `exists_pullbackEquiv` again; its value is `w ∘ ψⱼ` a.e. on `Tⱼ`, where the fold
`ψⱼ = Ψⱼ ∘ absLast ∘ Ψⱼ⁻¹` (`x8AbsLast` replaces the last coordinate by its absolute value)
maps `Tⱼ` into `closure Ω`, is the identity on `Tⱼ ∩ closure Ω`, is continuous, and pulls null
sets back to null sets (the charts are bi-Lipschitz, so they preserve null sets through the
Hausdorff measure, `X8_volume_image_null`). `Ω` itself is added as a piece with the identity
`X8_assembly_charts`. Smooth weights `ζᵢ ≥ 0` subordinate to the pieces with `∑ ζᵢ ≤ 1`
everywhere and `∑ ζᵢ = 1` on a thickening of `closure Ω` (`X8_weights`, from
`SmoothPartitionOfUnity.exists_isSubordinate`) multiply each piece (`exists_mul_w1infty`) into the
zero-trace space (`mem_zeroTraceSubspace_of_isCompact`), which extends by zero
(`exists_zeroExtension`, `X8_exists_localize`). The sum `E w` has value `∑ᵢ ζᵢ · w ∘ ψᵢ` a.e.
`X8_operator`, and every clause follows from this formula, because `frontier Ω` is null and
`ψᵢ` pulls null sets back, so a.e. properties of `w` on `Ω` hold for `w ∘ ψᵢ` a.e. on the piece
`X8_transfer`. For the unit obstacle, `N` is the interior of the set of points of the
thickening where every active fold lands in `G`; it contains `G ∩ closure Ω` because each fold
fixes `closure Ω` and is continuous (`X8_clause_G`); no countable subcover is needed, since the
a.e. bound is proved on all of `ℝⁿ` and then restricted.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace PLaplace

section X8Helpers

open scoped Manifold

/-- A map Lipschitz for the Euclidean length is Lipschitz for the supremum distance. -/
theorem X8_lipschitzOnWith {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    {L : ℝ≥0} (h : ∀ x ∈ S, ∀ y ∈ S, len (f x - f y) ≤ (L : ℝ) * len (x - y)) :
    LipschitzOnWith (L * n) f S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖f x - f y‖ ≤ len (f x - f y) := norm_le_len _
    _ ≤ L * len (x - y) := h x hx y hy
    _ ≤ L * (n * ‖x - y‖) := mul_le_mul_of_nonneg_left (len_le _) L.val_nonneg
    _ = ((L * n : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- A map Lipschitz for the Euclidean length on `S` sends null subsets of `S` to null sets. -/
theorem X8_volume_image_null {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {S s : Set (Fin n → ℝ)}
    {L : ℝ≥0} (h : ∀ x ∈ S, ∀ y ∈ S, len (f x - f y) ≤ (L : ℝ) * len (x - y)) (hs : s ⊆ S)
    (h0 : volume s = 0) : volume (f '' s) = 0 := by
  have hH := hausdorffMeasure_pi_real (ι := Fin n)
  rw [← hH] at h0 ⊢
  refine nonpos_iff_eq_zero.1 ?_
  calc μH[(Fintype.card (Fin n) : ℝ)] (f '' s)
      ≤ ((L * n : ℝ≥0) : ENNReal) ^ (Fintype.card (Fin n) : ℝ) *
          μH[(Fintype.card (Fin n) : ℝ)] s :=
        ((X8_lipschitzOnWith h).mono hs).hausdorffMeasure_image_le (Nat.cast_nonneg _)
    _ = 0 := by rw [h0, mul_zero]

/-- Transport of an a.e. property along a map whose preimages of null sets, inside `s`, are
null. -/
theorem X8_ae_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {g : α → β} {s : Set α} (hnull : ∀ N, ν N = 0 → μ (s ∩ g ⁻¹' N) = 0)
    {p : β → Prop} (h : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, x ∈ s → p (g x) := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun x hx => ?_) (hnull _ h)
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  exact ⟨hx.1, hx.2⟩

/-- The face `{y_last = 0}` is Lebesgue null. -/
theorem X8_volume_face {k : ℕ} : volume {y : Fin (k + 1) → ℝ | y (Fin.last k) = 0} = 0 := by
  have : {y : Fin (k + 1) → ℝ | y (Fin.last k) = 0} = Function.eval (Fin.last k) ⁻¹' {0} := rfl
  rw [this, volume_pi]
  exact Measure.pi_eval_preimage_null _ Real.volume_singleton

/-- The reflection in the last coordinate preserves Lebesgue measure. -/
theorem X8_reflect_measurePreserving {k : ℕ} :
    MeasurePreserving (reflectLast (k := k)) volume volume := by
  have : (reflectLast (k := k)) = fun (a : Fin (k + 1) → ℝ) i =>
      (if i = Fin.last k then (Neg.neg : ℝ → ℝ) else id) (a i) := by
    funext a i
    by_cases hi : i = Fin.last k <;> simp [reflectLast, hi]
  rw [this]
  refine volume_preserving_pi fun i => ?_
  by_cases hi : i = Fin.last k
  · simp only [hi, ite_true]
    exact Measure.measurePreserving_neg volume
  · simp only [hi, ite_false]
    exact MeasurePreserving.id volume

/-- Preimages of null sets under the reflection are null. -/
theorem X8_reflect_null {k : ℕ} {N : Set (Fin (k + 1) → ℝ)} (h : volume N = 0) :
    volume (reflectLast ⁻¹' N) = 0 :=
  X8_reflect_measurePreserving.quasiMeasurePreserving.preimage_null h

/-- A smooth compactly supported function has its classical gradient as weak gradient on every
open set. -/
theorem X8_hasWeakGradient_smooth {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    HasWeakGradient U ζ (fun x i => fderiv ℝ ζ x (Pi.single i 1)) := by
  intro i φ hφ hφc hs
  have hdζ : Continuous fun x => fderiv ℝ ζ x (Pi.single i 1) :=
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => ζ x * fderiv ℝ φ x (Pi.single i 1)) :=
    (hζ.continuous.mul hdφ).integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun x => fderiv ℝ φ x (Pi.single i 1)))
  have i2 : Integrable (fun x => fderiv ℝ ζ x (Pi.single i 1) * φ x) :=
    (hdζ.mul hφ.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).mul_right (f' := φ))
  have i3 : Integrable (fun x => ζ x * φ x) :=
    (hζ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_right (f' := φ))
  have z1 : ∀ x, x ∉ (U : Set (Fin n → ℝ)) → ζ x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    intro x hx
    have : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (hs (tsupport_fderiv_subset ℝ h'))
    simp [image_eq_zero_of_notMem_tsupport this]
  have z2 : ∀ x, x ∉ (U : Set (Fin n → ℝ)) → fderiv ℝ ζ x (Pi.single i 1) * φ x = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h' => hx (hs h')
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨i1.integrableOn, i2.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3
    (fun x _ => hζ.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

/-- Multiplication by a smooth weight with compact support in `U`, followed by extension by
zero: a bounded linear map `W^{1,r}(U) → W^{1,r}(ℝⁿ)` with value `ζ v`. -/
theorem X8_exists_localize {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hsU : tsupport ζ ⊆ (U : Set (Fin n → ℝ))) :
    ∃ L : SobolevSpace U r →L[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r,
      ∀ v, ∀ᵐ x ∂volume, (L v).value x = ζ x * v.value x := by
  have hdζ : Continuous fun x => (fun i => fderiv ℝ ζ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdζc : HasCompactSupport fun x => (fun i => fderiv ℝ ζ x (Pi.single i 1) : Fin n → ℝ) := by
    refine HasCompactSupport.mono (hc.fderiv (𝕜 := ℝ)) fun x hx => ?_
    refine Function.mem_support.2 fun h0 => (Function.mem_support.1 hx) ?_
    funext i
    simp [h0]
  have hη : MemLp ζ ⊤ (volume.restrict (U : Set (Fin n → ℝ))) :=
    (hζ.continuous.memLp_top_of_hasCompactSupport hc volume).restrict _
  have hH : MemLp (fun x i => fderiv ℝ ζ x (Pi.single i 1)) ⊤
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    (hdζ.memLp_top_of_hasCompactSupport hdζc volume).restrict _
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := r) hη hH (X8_hasWeakGradient_smooth U hζ hc)
  have hmem : ∀ v, M v ∈ zeroTraceSubspace U r := fun v =>
    mem_zeroTraceSubspace_of_isCompact (M v) hc hsU (by
      filter_upwards [(hM v).1] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  obtain ⟨Z, hZ⟩ := exists_zeroExtension U r
  refine ⟨Z.toContinuousLinearMap ∘L M.codRestrict _ hmem, fun v => ?_⟩
  have h1 := (hZ ⟨M v, hmem v⟩).1
  have h2 := (ae_restrict_iff' U.isOpen.measurableSet).1 (hM v).1
  filter_upwards [h1, h2] with x hx1 hx2
  have e : (Z.toContinuousLinearMap ∘L M.codRestrict _ hmem) v = Z ⟨M v, hmem v⟩ := rfl
  rw [e, hx1]
  by_cases hxU : x ∈ (U : Set (Fin n → ℝ))
  · rw [Set.indicator_of_mem hxU]
    exact hx2 hxU
  · rw [Set.indicator_of_notMem hxU,
      image_eq_zero_of_notMem_tsupport (fun h => hxU (hsU h)), zero_mul]

/-- Preimages under a bi-Lipschitz chart of null sets are null inside its source. -/
theorem X8_null_fwd {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (hlip : LipPair Ψ L₁ L₂) {N : Set (Fin n → ℝ)} (h0 : volume N = 0) :
    volume (Ψ.source ∩ Ψ ⁻¹' N) = 0 :=
  measure_mono_null (show Ψ.source ∩ Ψ ⁻¹' N ⊆ Ψ.symm '' (N ∩ Ψ.target) from
      fun y hy => ⟨Ψ y, ⟨hy.2, Ψ.map_source hy.1⟩, Ψ.left_inv hy.1⟩)
    (X8_volume_image_null hlip.2 Set.inter_subset_right
      (measure_mono_null Set.inter_subset_left h0))

/-- Preimages under the inverse of a bi-Lipschitz chart of null sets are null inside its
target. -/
theorem X8_null_symm {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (hlip : LipPair Ψ L₁ L₂) {N : Set (Fin n → ℝ)} (h0 : volume N = 0) :
    volume (Ψ.target ∩ Ψ.symm ⁻¹' N) = 0 :=
  measure_mono_null (show Ψ.target ∩ Ψ.symm ⁻¹' N ⊆ Ψ '' (N ∩ Ψ.source) from
      fun x hx => ⟨Ψ.symm x, ⟨hx.2, Ψ.map_target hx.1⟩, Ψ.right_inv hx.1⟩)
    (X8_volume_image_null hlip.1 Set.inter_subset_right
      (measure_mono_null Set.inter_subset_left h0))

/-- The last coordinate replaced by its absolute value (the fold `Ψ⁻¹`-side of the even
reflection). -/
noncomputable def x8AbsLast {k : ℕ} (y : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Function.update y (Fin.last k) |y (Fin.last k)|

theorem X8_absLast_last {k : ℕ} (y : Fin (k + 1) → ℝ) :
    x8AbsLast y (Fin.last k) = |y (Fin.last k)| := by
  simp [x8AbsLast]

theorem X8_absLast_of_nonneg {k : ℕ} {y : Fin (k + 1) → ℝ} (h : 0 ≤ y (Fin.last k)) :
    x8AbsLast y = y := by
  rw [x8AbsLast, abs_of_nonneg h, Function.update_eq_self]

theorem X8_absLast_of_neg {k : ℕ} {y : Fin (k + 1) → ℝ} (h : y (Fin.last k) < 0) :
    x8AbsLast y = reflectLast y := by
  rw [x8AbsLast, abs_of_neg h, reflectLast]

theorem X8_continuous_absLast {k : ℕ} : Continuous (x8AbsLast (k := k)) :=
  continuous_id.update (Fin.last k) (continuous_apply (Fin.last k)).abs

theorem X8_reflectLast_last {k : ℕ} (y : Fin (k + 1) → ℝ) :
    reflectLast y (Fin.last k) = -y (Fin.last k) := by
  simp [reflectLast]

/-- The pullback chain on the upper half of the chart source, for plain functions. -/
theorem X8_chain_ae {k : ℕ} {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {L₁ L₂ : ℝ≥0} (hlip : LipPair Ψ L₁ L₂) {v₁ v₂ v₃ f : (Fin (k + 1) → ℝ) → ℝ}
    (c1 : ∀ᵐ x ∂volume, x ∈ Ψ.target ∩ Ψ.symm ⁻¹' {y | 0 < y (Fin.last k)} → v₁ x = f x)
    (c2 : ∀ᵐ y ∂volume, y ∈ Ψ.source ∩ {y | 0 < y (Fin.last k)} → v₂ y = v₁ (Ψ y))
    (c3 : ∀ᵐ y ∂volume, y ∈ Ψ.source ∩ {y | 0 < y (Fin.last k)} → v₃ y = v₂ y) :
    ∀ᵐ y ∂volume, y ∈ Ψ.source → 0 < y (Fin.last k) → v₃ y = f (Ψ y) := by
  have c1' := X8_ae_comp (s := Ψ.source) (g := Ψ) (fun N h0 => X8_null_fwd hlip h0) c1
  filter_upwards [c1', c2, c3] with y h1 h2 h3 hy hpos
  have hΨy : Ψ y ∈ Ψ.target ∩ Ψ.symm ⁻¹' {y | 0 < y (Fin.last k)} := by
    refine ⟨Ψ.map_source hy, ?_⟩
    change 0 < Ψ.symm (Ψ y) (Fin.last k)
    rw [Ψ.left_inv hy]
    exact hpos
  rw [h3 ⟨hy, hpos⟩, h2 ⟨hy, hpos⟩, h1 hy hΨy]

/-- The even reflection of a function equal to `f` on the upper half of an `R`-invariant set is
`f ∘ absLast` there, a.e. -/
theorem X8_reflect_ae {k : ℕ} {Q : Set (Fin (k + 1) → ℝ)} (hR : reflectLast ⁻¹' Q = Q)
    {u s f : (Fin (k + 1) → ℝ) → ℝ}
    (h4 : ∀ᵐ y ∂volume, y ∈ Q → 0 < y (Fin.last k) → u y = f y)
    (h6 : ∀ᵐ y ∂volume, y ∈ Q → s y = (if 0 < y (Fin.last k) then u y
        else if y (Fin.last k) < 0 then u (reflectLast y) else 0)) :
    ∀ᵐ y ∂volume, y ∈ Q → s y = f (x8AbsLast y) := by
  have h5 := X8_ae_comp (s := Set.univ) (g := reflectLast)
    (fun N h0 => measure_mono_null Set.inter_subset_right (X8_reflect_null h0)) h4
  have h7 : ∀ᵐ y ∂(volume : Measure (Fin (k + 1) → ℝ)), y (Fin.last k) ≠ 0 := by
    rw [ae_iff]
    simpa using X8_volume_face (k := k)
  filter_upwards [h4, h5, h6, h7] with y h4 h5 h6 h7 hy
  rw [h6 hy]
  by_cases hpos : 0 < y (Fin.last k)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), X8_absLast_of_nonneg hpos.le]
    exact h4 hy hpos
  · have hneg : y (Fin.last k) < 0 := lt_of_le_of_ne (not_lt.1 hpos) h7
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpos),
      ite_eq_left_of_eq_true _ _ (eq_true hneg),
      X8_absLast_of_neg hneg]
    have hRy : reflectLast y ∈ Q := by
      rw [← hR] at hy
      exact hy
    have hRpos : 0 < reflectLast y (Fin.last k) := by
      rw [X8_reflectLast_last]
      linarith
    exact h5 (Set.mem_univ y) hRy hRpos

/-- The push-forward step of the value chain, for plain functions. -/
theorem X8_push_ae {k : ℕ} {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {L₁ L₂ : ℝ≥0} (hlip : LipPair Ψ L₁ L₂) {s v f : (Fin (k + 1) → ℝ) → ℝ}
    (c8 : ∀ᵐ y ∂volume, y ∈ Ψ.source → s y = f (x8AbsLast y))
    (c9 : ∀ᵐ x ∂volume, x ∈ Ψ.target → v x = s (Ψ.symm x)) :
    v =ᵐ[volume.restrict Ψ.target] fun x => f (x8AbsLast (Ψ.symm x)) := by
  have c10 := X8_ae_comp (s := Ψ.target) (g := Ψ.symm) (fun N h0 => X8_null_symm hlip h0) c8
  rw [EventuallyEq, ae_restrict_iff' Ψ.open_target.measurableSet]
  filter_upwards [c9, c10] with x h9 h10 hx
  rw [h9 hx, h10 hx (Ψ.map_target hx)]

/-- The reflected piece of one chart: `w` on the part of the chart target in `Ω`, and `w`
composed with the reflection `Ψ ∘ R ∘ Ψ⁻¹` on the part outside `closure Ω`, as a bounded linear
map `W^{1,r}(Ω) → W^{1,r}(Ψ.target)` (pull back by `Ψ`, reflect evenly, push forward). -/
theorem X8_chart_piece {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hlip : LipPair Ψ A A) (hR : reflectLast ⁻¹' Ψ.source = Ψ.source)
    (hup : ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω) :
    ∃ P : SobolevSpace Ω r →L[ℝ] SobolevSpace ⟨Ψ.target, Ψ.open_target⟩ r,
      ∀ w, (P w).value =ᵐ[volume.restrict Ψ.target]
        fun x => w.value (Ψ (x8AbsLast (Ψ.symm x))) := by
  have hU : IsOpen {y : Fin (k + 1) → ℝ | 0 < y (Fin.last k)} := (upperHalfSpace k).isOpen
  let Ψ' := Ψ.restrOpen _ hU
  have hsrc' : Ψ'.source = Ψ.source ∩ {y | 0 < y (Fin.last k)} := rfl
  have htgt' : Ψ'.target = Ψ.target ∩ Ψ.symm ⁻¹' {y | 0 < y (Fin.last k)} := rfl
  have hlip' : LipPair Ψ' A A := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [hsrc'] at hx hy
      exact hlip.1 x hx.1 y hy.1
    · rw [htgt'] at hx hy
      exact hlip.2 x hx.1 y hy.1
  have hX3 := exists_pullbackEquiv (n := k + 1) r A A
  obtain ⟨C, -, hC⟩ := hX3
  obtain ⟨B, -, hB2, -⟩ := hC Ψ hlip
  obtain ⟨B', hB'1, -, -⟩ := hC Ψ' hlip'
  have hT'Ω : ((⟨Ψ'.target, Ψ'.open_target⟩ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
      Set (Fin (k + 1) → ℝ)) ⊆ Ω := by
    intro x hx
    change x ∈ Ψ'.target at hx
    rw [htgt'] at hx
    have : x ∈ ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last k)}) :=
      ⟨Ψ.symm x, ⟨Ψ.map_target hx.1, hx.2⟩, Ψ.right_inv hx.1⟩
    rw [hup] at this
    exact this.2
  obtain ⟨ρ₁, hρ₁⟩ := exists_sobolev_restrict hT'Ω r
  let H : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := ⟨Ψ.source, Ψ.open_source⟩
  have hHH' : ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
      Set (Fin (k + 1) → ℝ)) ⊆
      ((⟨Ψ'.source, Ψ'.open_source⟩ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
        Set (Fin (k + 1) → ℝ)) := by
    intro y hy
    change y ∈ Ψ'.source
    rw [hsrc']
    exact hy
  obtain ⟨ρ₂, hρ₂⟩ := exists_sobolev_restrict hHH' r
  obtain ⟨S, hS⟩ := exists_evenReflection (k := k) r H hR
  refine ⟨B.symm.toContinuousLinearMap ∘L S ∘L ρ₂ ∘L B'.toContinuousLinearMap ∘L ρ₁,
    fun w => ?_⟩
  change (B.symm (S (ρ₂ (B' (ρ₁ w))))).value =ᵐ[volume.restrict Ψ.target] _
  have c1 : ∀ᵐ x ∂volume, x ∈ Ψ.target ∩ Ψ.symm ⁻¹' {y | 0 < y (Fin.last k)} →
      (ρ₁ w).value x = w.value x :=
    (ae_restrict_iff' Ψ'.open_target.measurableSet).1 (hρ₁ w)
  have c2 : ∀ᵐ y ∂volume, y ∈ Ψ.source ∩ {y | 0 < y (Fin.last k)} →
      (B' (ρ₁ w)).value y = (ρ₁ w).value (Ψ y) :=
    (ae_restrict_iff' Ψ'.open_source.measurableSet).1 (hB'1 (ρ₁ w)).1
  have c3 : ∀ᵐ y ∂volume, y ∈ Ψ.source ∩ {y | 0 < y (Fin.last k)} →
      (ρ₂ (B' (ρ₁ w))).value y = (B' (ρ₁ w)).value y :=
    (ae_restrict_iff' (H ⊓ upperHalfSpace k).isOpen.measurableSet).1 (hρ₂ (B' (ρ₁ w)))
  have c6 : ∀ᵐ y ∂volume, y ∈ Ψ.source → (S (ρ₂ (B' (ρ₁ w)))).value y =
      (if 0 < y (Fin.last k) then (ρ₂ (B' (ρ₁ w))).value y
        else if y (Fin.last k) < 0 then (ρ₂ (B' (ρ₁ w))).value (reflectLast y) else 0) :=
    (ae_restrict_iff' Ψ.open_source.measurableSet).1 (hS (ρ₂ (B' (ρ₁ w)))).1
  have c9 : ∀ᵐ x ∂volume, x ∈ Ψ.target → (B.symm (S (ρ₂ (B' (ρ₁ w))))).value x =
      (S (ρ₂ (B' (ρ₁ w)))).value (Ψ.symm x) :=
    (ae_restrict_iff' Ψ.open_target.measurableSet).1 (hB2 (S (ρ₂ (B' (ρ₁ w))))).1
  exact X8_push_ae (f := fun y => w.value (Ψ y)) hlip
    (X8_reflect_ae hR (X8_chain_ae hlip c1 c2 c3) c6) c9

/-- Membership in the cube `(-1, 1)^(k+1)`. -/
theorem X8_mem_box {k : ℕ} {y : Fin (k + 1) → ℝ} :
    y ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ↔
      ∀ i, |y i| < 1 := by
  change y ∈ Set.univ.pi _ ↔ _
  simp only [Set.mem_univ_pi, Set.mem_Ioo, abs_lt]

theorem X8_abs_reflectLast {k : ℕ} (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    |reflectLast y i| = |y i| := by
  by_cases hi : i = Fin.last k
  · subst hi
    rw [X8_reflectLast_last, abs_neg]
  · rw [reflectLast, Function.update_of_ne hi]

theorem X8_abs_absLast {k : ℕ} (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    |x8AbsLast y i| = |y i| := by
  by_cases hi : i = Fin.last k
  · subst hi
    rw [X8_absLast_last, abs_abs]
  · rw [x8AbsLast, Function.update_of_ne hi]

/-- The cube is invariant under the reflection. -/
theorem X8_reflect_box {k : ℕ} :
    reflectLast ⁻¹' (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) := by
  ext y
  simp only [Set.mem_preimage, X8_mem_box, X8_abs_reflectLast]

/-- The cube is invariant under `absLast`. -/
theorem X8_absLast_box {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hy : y ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ))) :
    x8AbsLast y ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) := by
  rw [X8_mem_box] at hy ⊢
  intro i
  rw [X8_abs_absLast]
  exact hy i

/-- The fold `Ψ ∘ absLast ∘ Ψ⁻¹` maps the chart target into `closure Ω`. -/
theorem X8_geom_maps {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (habs : ∀ y ∈ Ψ.source, x8AbsLast y ∈ Ψ.source)
    (hup : ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    (hface : ⇑Ψ '' (Ψ.source ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    ∀ x ∈ Ψ.target, Ψ (x8AbsLast (Ψ.symm x)) ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
  intro x hx
  have hq := habs _ (Ψ.map_target hx)
  have hnn : 0 ≤ x8AbsLast (Ψ.symm x) (Fin.last k) := by
    rw [X8_absLast_last]
    exact abs_nonneg _
  rcases hnn.lt_or_eq with hpos | hzero
  · have h : Ψ (x8AbsLast (Ψ.symm x)) ∈ ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last k)}) :=
      ⟨_, ⟨hq, hpos⟩, rfl⟩
    rw [hup] at h
    exact subset_closure h.2
  · have h : Ψ (x8AbsLast (Ψ.symm x)) ∈ ⇑Ψ '' (Ψ.source ∩ {y | y (Fin.last k) = 0}) :=
      ⟨_, ⟨hq, hzero.symm⟩, rfl⟩
    rw [hface] at h
    exact frontier_subset_closure h.2

/-- The fold is the identity on the part of the chart target in `closure Ω`. -/
theorem X8_geom_fix {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hup : ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    (hface : ⇑Ψ '' (Ψ.source ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    ∀ x ∈ Ψ.target, x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) →
      Ψ (x8AbsLast (Ψ.symm x)) = x := by
  intro x hx hcl
  have key : ∃ q ∈ Ψ.source, 0 ≤ q (Fin.last k) ∧ Ψ q = x := by
    by_cases hΩ : x ∈ (Ω : Set (Fin (k + 1) → ℝ))
    · have h : x ∈ Ψ.target ∩ Ω := ⟨hx, hΩ⟩
      rw [← hup] at h
      obtain ⟨q, ⟨hq, hpos⟩, hqx⟩ := h
      exact ⟨q, hq, le_of_lt hpos, hqx⟩
    · have hfr : x ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) :=
        ⟨hcl, by rwa [Ω.isOpen.interior_eq]⟩
      have h : x ∈ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := ⟨hx, hfr⟩
      rw [← hface] at h
      obtain ⟨q, ⟨hq, hz⟩, hqx⟩ := h
      exact ⟨q, hq, le_of_eq (Eq.symm hz), hqx⟩
  obtain ⟨q, hq, hnn, rfl⟩ := key
  rw [Ψ.left_inv hq, X8_absLast_of_nonneg hnn]

/-- The fold is continuous on the chart target. -/
theorem X8_geom_cont {k : ℕ} {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (habs : ∀ y ∈ Ψ.source, x8AbsLast y ∈ Ψ.source) :
    ContinuousOn (fun x => Ψ (x8AbsLast (Ψ.symm x))) Ψ.target :=
  Ψ.continuousOn.comp (X8_continuous_absLast.comp_continuousOn Ψ.continuousOn_symm)
    (fun _ hx => habs _ (Ψ.map_target hx))

/-- Preimages of null sets under the fold are null inside the chart target. -/
theorem X8_geom_null {k : ℕ} {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {A : ℝ≥0} (hlip : LipPair Ψ A A) (habs : ∀ y ∈ Ψ.source, x8AbsLast y ∈ Ψ.source)
    (N : Set (Fin (k + 1) → ℝ)) (h0 : volume N = 0) :
    volume (Ψ.target ∩ (fun x => Ψ (x8AbsLast (Ψ.symm x))) ⁻¹' N) = 0 := by
  have hM : volume (Ψ.symm '' (N ∩ Ψ.target)) = 0 :=
    X8_volume_image_null hlip.2 Set.inter_subset_right
      (measure_mono_null Set.inter_subset_left h0)
  have hM' : volume ((Ψ.symm '' (N ∩ Ψ.target) ∪
      reflectLast ⁻¹' (Ψ.symm '' (N ∩ Ψ.target))) ∩ Ψ.source) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_union_null hM (X8_reflect_null hM))
  refine measure_mono_null ?_ (X8_volume_image_null hlip.1 Set.inter_subset_right hM')
  rintro x ⟨hx, hN⟩
  have hq := Ψ.map_target hx
  have ha := habs _ hq
  have haM : x8AbsLast (Ψ.symm x) ∈ Ψ.symm '' (N ∩ Ψ.target) :=
    ⟨Ψ (x8AbsLast (Ψ.symm x)), ⟨hN, Ψ.map_source ha⟩, Ψ.left_inv ha⟩
  refine ⟨Ψ.symm x, ⟨?_, hq⟩, Ψ.right_inv hx⟩
  by_cases hnn : 0 ≤ Ψ.symm x (Fin.last k)
  · left
    rwa [X8_absLast_of_nonneg hnn] at haM
  · right
    rw [X8_absLast_of_neg (not_le.1 hnn)] at haM
    exact haM

/-- The part of `frontier Ω` in a chart target is null. -/
theorem X8_geom_frontier {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)} {A : ℝ≥0}
    (hlip : LipPair Ψ A A)
    (hface : ⇑Ψ '' (Ψ.source ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    volume (Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
  rw [← hface]
  exact X8_volume_image_null hlip.1 Set.inter_subset_left
    (measure_mono_null Set.inter_subset_right X8_volume_face)

/-- In dimension `0` every frontier is empty. -/
theorem X8_frontier_zero (s : Set (Fin 0 → ℝ)) : frontier s = ∅ := by
  rcases s.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, frontier_empty]
  · have : s = Set.univ := Set.eq_univ_of_forall fun z => by
      rw [Subsingleton.elim z y]
      exact hy
    rw [this, frontier_univ]

theorem X8_value_zero {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} :
    (0 : SobolevSpace U r).value = 0 := rfl

theorem X8_value_add {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (v v' : SobolevSpace U r) : (v + v').value = v.value + v'.value := rfl

/-- The value of a finite sum of Sobolev elements is the sum of the values, a.e. -/
theorem X8_value_sum {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {ι : Type*} (s : Finset ι) (g : ι → SobolevSpace U r) :
    ∀ᵐ x ∂volume.restrict (U : Set (Fin n → ℝ)),
      (∑ i ∈ s, g i).value x = ∑ i ∈ s, (g i).value x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal r) (volume.restrict (U : Set (Fin n → ℝ)))]
      with x hx
    rw [Finset.sum_empty, Finset.sum_empty, X8_value_zero]
    exact hx
  | insert a s ha ih =>
    filter_upwards [ih, Lp.coeFn_add (g a).value (∑ i ∈ s, g i).value] with x h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, X8_value_add, h2, Pi.add_apply, h1]

/-- Lebesgue measure restricted to the whole space. -/
theorem X8_ae_top {n : ℕ} {p : (Fin n → ℝ) → Prop} :
    (∀ᵐ x ∂(volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))),
      p x) ↔ ∀ᵐ x ∂volume, p x := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- Smooth weights subordinate to a finite open cover of a compact set, nonnegative, with sum at
most one everywhere and equal to one on a thickening of the compact set. -/
theorem X8_weights {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C) {ι : Type} [Fintype ι]
    (T : ι → Set (Fin n → ℝ)) (hT : ∀ i, IsOpen (T i)) (hcover : C ⊆ ⋃ i, T i) :
    ∃ (ζ : ι → (Fin n → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧ (∀ i, tsupport (ζ i) ⊆ T i) ∧ (∀ i x, 0 ≤ ζ i x) ∧
      (∀ x, ∑ i, ζ i x ≤ 1) ∧ ∀ x ∈ Metric.thickening δ C, ∑ i, ζ i x = 1 := by
  obtain ⟨δ, hδ, hδsub⟩ := hC.exists_cthickening_subset_open (isOpen_iUnion hT) hcover
  have hsc : IsCompact (Metric.cthickening δ C) := hC.cthickening
  obtain ⟨R, hR⟩ := hsc.isBounded.subset_ball (0 : Fin n → ℝ)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin n → ℝ)
    Metric.isClosed_cthickening (fun i => T i ∩ Metric.ball 0 R)
    (fun i => (hT i).inter Metric.isOpen_ball) (fun x hx => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hδsub hx)
      exact Set.mem_iUnion.2 ⟨i, hi, hR hx⟩)
  refine ⟨fun i => f i, δ, hδ, fun i => contMDiff_iff_contDiff.1 (f i).contMDiff,
    fun i => ?_, fun i => (hf i).trans Set.inter_subset_left, fun i x => f.nonneg i x,
    fun x => ?_, fun x hx => ?_⟩
  · exact (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset (isClosed_tsupport _)
      ((hf i).trans (Set.inter_subset_right.trans Metric.ball_subset_closedBall))
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_le_one x
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (Metric.thickening_subset_cthickening _ _ hx)

/-- The assembled operator `w ↦ ∑ᵢ ζᵢ (Pᵢ w)`, each term extended by zero, with value
`∑ᵢ ζᵢ · w ∘ ψᵢ` a.e. -/
theorem X8_operator {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) [Fact (1 ≤ r)]
    {ι : Type} [Fintype ι] (T : ι → TopologicalSpace.Opens (Fin n → ℝ))
    (ψ : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (P : ∀ i, SobolevSpace Ω r →L[ℝ] SobolevSpace (T i) r)
    (hP : ∀ i w, (P i w).value =ᵐ[volume.restrict (T i : Set (Fin n → ℝ))]
      fun x => w.value (ψ i x))
    (ζ : ι → (Fin n → ℝ) → ℝ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hζc : ∀ i, HasCompactSupport (ζ i)) (hζT : ∀ i, tsupport (ζ i) ⊆ (T i : Set (Fin n → ℝ))) :
    ∃ Eop : SobolevSpace Ω r →L[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r,
      ∀ w, ∀ᵐ x ∂volume, (Eop w).value x = ∑ i, ζ i x * w.value (ψ i x) := by
  choose L hL using fun i => X8_exists_localize (T i) r (hζ i) (hζc i) (hζT i)
  refine ⟨∑ i, (L i).comp (P i), fun w => ?_⟩
  have h0 := X8_ae_top.1 (X8_value_sum Finset.univ (fun i => L i (P i w)))
  have h1 : ∀ᵐ x ∂volume, ∀ i, (L i (P i w)).value x = ζ i x * (P i w).value x :=
    ae_all_iff.2 fun i => hL i (P i w)
  have h2 : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) →
      (P i w).value x = w.value (ψ i x) :=
    ae_all_iff.2 fun i => (ae_restrict_iff' (T i).isOpen.measurableSet).1 (hP i w)
  filter_upwards [h0, h1, h2] with x hx0 hx1 hx2
  rw [_root_.sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hx0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx1 i]
  by_cases hxi : x ∈ (T i : Set (Fin n → ℝ))
  · rw [hx2 i hxi]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hxi (hζT i h)), zero_mul, zero_mul]

/-- An a.e. property of `w` on `Ω` transfers to `w ∘ ψ` on the chart target, when `ψ` maps it
into `closure Ω`, pulls null sets back to null sets, and `frontier Ω` is null. -/
theorem X8_transfer {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {T : Set (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hmaps : ∀ x ∈ T, ψ x ∈ closure Ω)
    (hnull : ∀ N, volume N = 0 → volume (T ∩ ψ ⁻¹' N) = 0) (hfr : volume (frontier Ω) = 0)
    {p : (Fin n → ℝ) → Prop} (h : ∀ᵐ z ∂volume.restrict Ω, p z) :
    ∀ᵐ x ∂volume, x ∈ T → p (ψ x) := by
  rw [ae_restrict_iff' hΩ.measurableSet] at h
  have hN : ∀ᵐ z ∂volume, z ∉ {z | ¬(z ∈ Ω → p z)} ∪ frontier Ω := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact measure_union_null (ae_iff.1 h) hfr
  filter_upwards [X8_ae_comp hnull hN] with x hx hxT
  have hψ := hx hxT
  by_cases hin : ψ x ∈ Ω
  · by_contra hp
    exact hψ (Or.inl fun h' => hp (h' hin))
  · exact absurd (Or.inr ⟨hmaps x hxT, by rwa [hΩ.interior_eq]⟩) hψ

/-- The unit-obstacle clause of the assembled operator. -/
theorem X8_clause_G {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {ι : Type} [Fintype ι]
    {T : ι → TopologicalSpace.Opens (Fin n → ℝ)} {ψ : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), ψ i x ∈ closure (Ω : Set (Fin n → ℝ)))
    (hfix : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → ψ i x = x)
    (hcont : ∀ i, ContinuousOn (ψ i) (T i))
    (hnull : ∀ i N, volume N = 0 → volume ((T i : Set (Fin n → ℝ)) ∩ ψ i ⁻¹' N) = 0)
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) {ζ : ι → (Fin n → ℝ) → ℝ}
    (hζT : ∀ i, tsupport (ζ i) ⊆ (T i : Set (Fin n → ℝ))) (hnn : ∀ i x, 0 ≤ ζ i x) {δ : ℝ}
    (hδ : 0 < δ)
    (hsum1 : ∀ x ∈ Metric.thickening δ (closure (Ω : Set (Fin n → ℝ))), ∑ i, ζ i x = 1)
    {u v : (Fin n → ℝ) → ℝ} (hE : ∀ᵐ x ∂volume, v x = ∑ i, ζ i x * u (ψ i x))
    (G : TopologicalSpace.Opens (Fin n → ℝ))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∈ G → 1 ≤ u x) :
    ∃ N : TopologicalSpace.Opens (Fin n → ℝ),
      (G : Set (Fin n → ℝ)) ∩ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
      ∀ᵐ x ∂(volume.restrict (N : Set (Fin n → ℝ))), 1 ≤ v x := by
  let S : Set (Fin n → ℝ) := {y | y ∈ Metric.thickening δ (closure (Ω : Set (Fin n → ℝ))) ∧
    ∀ i, ζ i y = 0 ∨ (y ∈ (T i : Set (Fin n → ℝ)) ∧ ψ i y ∈ (G : Set (Fin n → ℝ)))}
  refine ⟨⟨interior S, isOpen_interior⟩, fun x hx => ?_, ?_⟩
  · change x ∈ interior S
    rw [mem_interior_iff_mem_nhds]
    have hall : ∀ i, ∀ᶠ y in 𝓝 x,
        ζ i y = 0 ∨ (y ∈ (T i : Set (Fin n → ℝ)) ∧ ψ i y ∈ (G : Set (Fin n → ℝ))) := by
      intro i
      by_cases hxi : x ∈ tsupport (ζ i)
      · have hxT : x ∈ (T i : Set (Fin n → ℝ)) := hζT i hxi
        have hca : ContinuousAt (ψ i) x := (hcont i).continuousAt ((T i).isOpen.mem_nhds hxT)
        have hG' : ψ i ⁻¹' (G : Set (Fin n → ℝ)) ∈ 𝓝 x := hca.preimage_mem_nhds
          (G.isOpen.mem_nhds (by rw [hfix i x hxT hx.2]; exact hx.1))
        filter_upwards [(T i).isOpen.mem_nhds hxT, hG'] with y hy1 hy2
        exact Or.inr ⟨hy1, hy2⟩
      · filter_upwards [(isClosed_tsupport (ζ i)).isOpen_compl.mem_nhds hxi] with y hy
        exact Or.inl (image_eq_zero_of_notMem_tsupport hy)
    exact Filter.inter_mem
      (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ hx.2))
      (Filter.eventually_all.2 hall)
  · change ∀ᵐ x ∂volume.restrict (interior S), 1 ≤ v x
    rw [ae_restrict_iff' isOpen_interior.measurableSet]
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) →
        (ψ i x ∈ (G : Set (Fin n → ℝ)) → 1 ≤ u (ψ i x)) :=
      ae_all_iff.2 fun i => X8_transfer Ω.isOpen (hmaps i) (hnull i) hfr hG
    filter_upwards [hE, ht] with y hy hty hyS
    obtain ⟨hyth, hyall⟩ := interior_subset hyS
    rw [hy]
    calc (1 : ℝ) = ∑ i, ζ i y := (hsum1 y hyth).symm
      _ ≤ ∑ i, ζ i y * u (ψ i y) := Finset.sum_le_sum fun i _ => by
        rcases hyall i with h0 | ⟨hT, hGψ⟩
        · rw [h0, zero_mul]
        · exact le_mul_of_one_le_right (hnn i y) (hty i hT hGψ)

/-- The continuity clause of the assembled operator. -/
theorem X8_clause_cont {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {ι : Type} [Fintype ι]
    {T : ι → TopologicalSpace.Opens (Fin n → ℝ)} {ψ : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), ψ i x ∈ closure (Ω : Set (Fin n → ℝ)))
    (hfix : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → ψ i x = x)
    (hcont : ∀ i, ContinuousOn (ψ i) (T i))
    (hnull : ∀ i N, volume N = 0 → volume ((T i : Set (Fin n → ℝ)) ∩ ψ i ⁻¹' N) = 0)
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) {ζ : ι → (Fin n → ℝ) → ℝ}
    (hζcont : ∀ i, Continuous (ζ i)) (hζT : ∀ i, tsupport (ζ i) ⊆ (T i : Set (Fin n → ℝ)))
    {δ : ℝ} (hδ : 0 < δ)
    (hsum1 : ∀ x ∈ Metric.thickening δ (closure (Ω : Set (Fin n → ℝ))), ∑ i, ζ i x = 1)
    {u v : (Fin n → ℝ) → ℝ} (hE : ∀ᵐ x ∂volume, v x = ∑ i, ζ i x * u (ψ i x))
    (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))))
    (huf : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
    ∃ (N : TopologicalSpace.Opens (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
      closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧ ContinuousOn F N ∧
      F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] v ∧
      Set.EqOn F f (closure (Ω : Set (Fin n → ℝ))) := by
  refine ⟨⊤, fun y => ∑ i, ζ i y * f (ψ i y), ?_, ?_, ?_, ?_⟩
  · rw [TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ _
  · refine (continuous_finsetSum _ fun i _ => ?_).continuousOn
    refine continuous_of_tsupport fun x hx => ?_
    have hxT : x ∈ (T i : Set (Fin n → ℝ)) := hζT i (tsupport_mul_subset_left hx)
    have hfψ : ContinuousOn (fun y => f (ψ i y)) (T i) :=
      hf.comp (hcont i) (fun y hy => hmaps i y hy)
    exact (hζcont i).continuousAt.mul (hfψ.continuousAt ((T i).isOpen.mem_nhds hxT))
  · rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) → u (ψ i x) = f (ψ i x) :=
      ae_all_iff.2 fun i =>
        X8_transfer (p := fun z => u z = f z) Ω.isOpen (hmaps i) (hnull i) hfr huf
    filter_upwards [hE, ht] with y hy hty
    rw [hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hyi : y ∈ (T i : Set (Fin n → ℝ))
    · rw [hty i hyi]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hyi (hζT i h)), zero_mul, zero_mul]
  · intro y hy
    change ∑ i, ζ i y * f (ψ i y) = f y
    have hth : y ∈ Metric.thickening δ (closure (Ω : Set (Fin n → ℝ))) :=
      Metric.self_subset_thickening hδ _ hy
    calc ∑ i, ζ i y * f (ψ i y) = ∑ i, ζ i y * f y := Finset.sum_congr rfl fun i _ => by
          by_cases hyi : y ∈ (T i : Set (Fin n → ℝ))
          · rw [hfix i y hyi hy]
          · rw [image_eq_zero_of_notMem_tsupport (fun h => hyi (hζT i h)), zero_mul, zero_mul]
      _ = (∑ i, ζ i y) * f y := (Finset.sum_mul _ _ _).symm
      _ = f y := by rw [hsum1 y hth, one_mul]

/-- The assembly: a finite family of pieces `Pᵢ : W^{1,r}(Ω) → W^{1,r}(Tᵢ)` with value
`w ∘ ψᵢ`, where `ψᵢ` folds `Tᵢ` into `closure Ω` fixing `Tᵢ ∩ closure Ω`, and the `Tᵢ` cover
`closure Ω`, glue with smooth weights to the extension operator of the target. -/
theorem X8_assembly {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (r : ℝ) [Fact (1 ≤ r)] {ι : Type}
    [Finite ι] (T : ι → TopologicalSpace.Opens (Fin n → ℝ))
    (ψ : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (P : ∀ i, SobolevSpace Ω r →L[ℝ] SobolevSpace (T i) r)
    (hP : ∀ i w, (P i w).value =ᵐ[volume.restrict (T i : Set (Fin n → ℝ))]
      fun x => w.value (ψ i x))
    (hmaps : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), ψ i x ∈ closure (Ω : Set (Fin n → ℝ)))
    (hfix : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → ψ i x = x)
    (hcont : ∀ i, ContinuousOn (ψ i) (T i))
    (hnull : ∀ i N, volume N = 0 → volume ((T i : Set (Fin n → ℝ)) ∩ ψ i ⁻¹' N) = 0)
    (hcover : closure (Ω : Set (Fin n → ℝ)) ⊆ ⋃ i, (T i : Set (Fin n → ℝ)))
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) :
    ∃ (Eop : SobolevSpace Ω r →L[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (K : Set (Fin n → ℝ)), IsCompact K ∧ ∀ w : SobolevSpace Ω r,
      (Eop w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      (∀ᵐ x ∂volume, x ∉ K → (Eop w).value x = 0) ∧
      ((∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ w.value x) →
        ∀ᵐ x ∂volume, 0 ≤ (Eop w).value x) ∧
      (∀ a b : ℝ,
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a ≤ w.value x ∧ w.value x ≤ b) →
        ∀ᵐ x ∂volume, min a 0 ≤ (Eop w).value x ∧ (Eop w).value x ≤ max b 0) ∧
      (∀ G : TopologicalSpace.Opens (Fin n → ℝ),
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∈ G → 1 ≤ w.value x) →
        ∃ N : TopologicalSpace.Opens (Fin n → ℝ),
          (G : Set (Fin n → ℝ)) ∩ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
          ∀ᵐ x ∂(volume.restrict (N : Set (Fin n → ℝ))), 1 ≤ (Eop w).value x) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
        ∃ (N : TopologicalSpace.Opens (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
          closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧ ContinuousOn F N ∧
          F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (Eop w).value ∧
          Set.EqOn F f (closure (Ω : Set (Fin n → ℝ))) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ζ, δ, hδ, hζ, hζc, hζT, hnn, hle, hsum1⟩ :=
    X8_weights (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
      (fun i => (T i : Set (Fin n → ℝ))) (fun i => (T i).isOpen) hcover
  obtain ⟨Eop, hE⟩ := X8_operator Ω r T ψ P hP ζ hζ hζc hζT
  have hz : ∀ i x, x ∉ (T i : Set (Fin n → ℝ)) → ζ i x = 0 :=
    fun i x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hζT i h))
  refine ⟨Eop, ⋃ i, tsupport (ζ i), isCompact_iUnion hζc, fun w => ⟨?_, ?_, ?_, ?_,
    fun G hG => X8_clause_G hmaps hfix hcont hnull hfr hζT hnn hδ hsum1 (hE w) G hG,
    fun f hf hwf => X8_clause_cont hmaps hfix hcont hnull hfr (fun i => (hζ i).continuous)
      hζT hδ hsum1 (hE w) f hf hwf⟩⟩
  · rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hE w] with x hx hxΩ
    have hcl : x ∈ closure (Ω : Set (Fin n → ℝ)) := subset_closure hxΩ
    rw [hx]
    calc ∑ i, ζ i x * w.value (ψ i x) = ∑ i, ζ i x * w.value x :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hxi : x ∈ (T i : Set (Fin n → ℝ))
            · rw [hfix i x hxi hcl]
            · rw [hz i x hxi, zero_mul, zero_mul]
      _ = (∑ i, ζ i x) * w.value x := (Finset.sum_mul _ _ _).symm
      _ = w.value x := by rw [hsum1 x (Metric.self_subset_thickening hδ _ hcl), one_mul]
  · filter_upwards [hE w] with x hx hxK
    rw [hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hxK (Set.mem_iUnion.2 ⟨i, h⟩)), zero_mul]
  · intro h0
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) → 0 ≤ w.value (ψ i x) :=
      ae_all_iff.2 fun i => X8_transfer Ω.isOpen (hmaps i) (hnull i) hfr h0
    filter_upwards [hE w, ht] with x hx hxt
    rw [hx]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hxi : x ∈ (T i : Set (Fin n → ℝ))
    · exact mul_nonneg (hnn i x) (hxt i hxi)
    · rw [hz i x hxi, zero_mul]
  · intro a b hab
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) →
        (a ≤ w.value (ψ i x) ∧ w.value (ψ i x) ≤ b) :=
      ae_all_iff.2 fun i => X8_transfer Ω.isOpen (hmaps i) (hnull i) hfr hab
    filter_upwards [hE w, ht] with x hx hxt
    rw [hx]
    have hl : ∀ i, ζ i x * min a 0 ≤ ζ i x * w.value (ψ i x) := fun i => by
      by_cases hxi : x ∈ (T i : Set (Fin n → ℝ))
      · exact mul_le_mul_of_nonneg_left ((min_le_left a 0).trans (hxt i hxi).1) (hnn i x)
      · rw [hz i x hxi, zero_mul, zero_mul]
    have hu : ∀ i, ζ i x * w.value (ψ i x) ≤ ζ i x * max b 0 := fun i => by
      by_cases hxi : x ∈ (T i : Set (Fin n → ℝ))
      · exact mul_le_mul_of_nonneg_left ((hxt i hxi).2.trans (le_max_left b 0)) (hnn i x)
      · rw [hz i x hxi, zero_mul, zero_mul]
    have hs := hle x
    constructor
    · calc min a 0 ≤ (∑ i, ζ i x) * min a 0 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 (min_le_right a 0))]
        _ = ∑ i, ζ i x * min a 0 := Finset.sum_mul _ _ _
        _ ≤ ∑ i, ζ i x * w.value (ψ i x) := Finset.sum_le_sum fun i _ => hl i
    · calc ∑ i, ζ i x * w.value (ψ i x) ≤ ∑ i, ζ i x * max b 0 :=
            Finset.sum_le_sum fun i _ => hu i
        _ = (∑ i, ζ i x) * max b 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ max b 0 := mul_le_of_le_one_left (le_max_right b 0) hs

/-- The assembly with the interior piece added: the pieces need only cover `frontier Ω`; `Ω`
itself is added with the identity operator and the identity fold. -/
theorem X8_assembly_charts {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (r : ℝ) [Fact (1 ≤ r)] {ι : Type}
    [Finite ι] (T : ι → TopologicalSpace.Opens (Fin n → ℝ))
    (ψ : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (P : ∀ i, SobolevSpace Ω r →L[ℝ] SobolevSpace (T i) r)
    (hP : ∀ i w, (P i w).value =ᵐ[volume.restrict (T i : Set (Fin n → ℝ))]
      fun x => w.value (ψ i x))
    (hmaps : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), ψ i x ∈ closure (Ω : Set (Fin n → ℝ)))
    (hfix : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → ψ i x = x)
    (hcont : ∀ i, ContinuousOn (ψ i) (T i))
    (hnull : ∀ i N, volume N = 0 → volume ((T i : Set (Fin n → ℝ)) ∩ ψ i ⁻¹' N) = 0)
    (hcover : frontier (Ω : Set (Fin n → ℝ)) ⊆ ⋃ i, (T i : Set (Fin n → ℝ)))
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) :
    ∃ (Eop : SobolevSpace Ω r →L[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (K : Set (Fin n → ℝ)), IsCompact K ∧ ∀ w : SobolevSpace Ω r,
      (Eop w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      (∀ᵐ x ∂volume, x ∉ K → (Eop w).value x = 0) ∧
      ((∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ w.value x) →
        ∀ᵐ x ∂volume, 0 ≤ (Eop w).value x) ∧
      (∀ a b : ℝ,
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a ≤ w.value x ∧ w.value x ≤ b) →
        ∀ᵐ x ∂volume, min a 0 ≤ (Eop w).value x ∧ (Eop w).value x ≤ max b 0) ∧
      (∀ G : TopologicalSpace.Opens (Fin n → ℝ),
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∈ G → 1 ≤ w.value x) →
        ∃ N : TopologicalSpace.Opens (Fin n → ℝ),
          (G : Set (Fin n → ℝ)) ∩ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
          ∀ᵐ x ∂(volume.restrict (N : Set (Fin n → ℝ))), 1 ≤ (Eop w).value x) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
        ∃ (N : TopologicalSpace.Opens (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
          closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧ ContinuousOn F N ∧
          F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (Eop w).value ∧
          Set.EqOn F f (closure (Ω : Set (Fin n → ℝ))) := by
  let : Fintype ι := Fintype.ofFinite ι
  refine X8_assembly Ω hb r (ι := Option ι) (fun o => o.elim Ω T) (fun o => o.elim id ψ)
    (fun o => match o with
      | none => ContinuousLinearMap.id ℝ (SobolevSpace Ω r)
      | some i => P i) ?_ ?_ ?_ ?_ ?_ ?_ hfr
  · rintro (_ | i) w
    · exact Filter.Eventually.of_forall fun x => rfl
    · exact hP i w
  · rintro (_ | i) x hx
    · exact subset_closure hx
    · exact hmaps i x hx
  · rintro (_ | i) x hx hcl
    · rfl
    · exact hfix i x hx hcl
  · rintro (_ | i)
    · exact continuousOn_id
    · exact hcont i
  · rintro (_ | i) N h0
    · exact measure_mono_null Set.inter_subset_right h0
    · exact hnull i N h0
  · intro x hx
    by_cases hxΩ : x ∈ (Ω : Set (Fin n → ℝ))
    · exact Set.mem_iUnion.2 ⟨none, hxΩ⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩

end X8Helpers

/-- A bounded linear extension operator `W^{1,r}(Ω) → W^{1,r}(ℝⁿ)` for a bounded Lipschitz open
set, with one compact support, which preserves positivity and every essential amplitude bound
(`a ≤ w ≤ b` on `Ω` gives `min a 0 ≤ Ew ≤ max b 0` on `ℝⁿ`), preserves a lower
bound `≥ 1` on an ambient neighbourhood of `G ∩ closure Ω`, and preserves representatives
continuous on `closure Ω` near the closure. -/
theorem exists_reflection_extension {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (r : ℝ) [Fact (1 ≤ r)] :
    ∃ (Eop : SobolevSpace Ω r →L[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (K : Set (Fin n → ℝ)), IsCompact K ∧ ∀ w : SobolevSpace Ω r,
      (Eop w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      (∀ᵐ x ∂volume, x ∉ K → (Eop w).value x = 0) ∧
      ((∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ w.value x) →
        ∀ᵐ x ∂volume, 0 ≤ (Eop w).value x) ∧
      (∀ a b : ℝ,
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a ≤ w.value x ∧ w.value x ≤ b) →
        ∀ᵐ x ∂volume, min a 0 ≤ (Eop w).value x ∧ (Eop w).value x ≤ max b 0) ∧
      (∀ G : TopologicalSpace.Opens (Fin n → ℝ),
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∈ G → 1 ≤ w.value x) →
        ∃ N : TopologicalSpace.Opens (Fin n → ℝ),
          (G : Set (Fin n → ℝ)) ∩ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
          ∀ᵐ x ∂(volume.restrict (N : Set (Fin n → ℝ))), 1 ≤ (Eop w).value x) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
        ∃ (N : TopologicalSpace.Opens (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
          closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧ ContinuousOn F N ∧
          F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (Eop w).value ∧
          Set.EqOn F f (closure (Ω : Set (Fin n → ℝ))) := by
  cases n with
  | zero =>
    have hfr0 : frontier (Ω : Set (Fin 0 → ℝ)) = ∅ := X8_frontier_zero _
    exact X8_assembly_charts Ω hb r (ι := Fin 0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (by rw [hfr0]; exact Set.empty_subset _)
      (by rw [hfr0]; exact measure_empty)
  | succ k =>
    obtain ⟨m, Ψ, A, hcov, hch⟩ := exists_boundary_charts Ω hb hΩ
    have hR : ∀ j, reflectLast ⁻¹' (Ψ j).source = (Ψ j).source := fun j => by
      rw [(hch j).1]
      exact X8_reflect_box
    have habs : ∀ j, ∀ y ∈ (Ψ j).source, x8AbsLast y ∈ (Ψ j).source := fun j y hy => by
      rw [(hch j).1] at hy ⊢
      exact X8_absLast_box hy
    have hup : ∀ j, ⇑(Ψ j) '' ((Ψ j).source ∩ {y | 0 < y (Fin.last k)}) =
        (Ψ j).target ∩ Ω := fun j => by
      rw [(hch j).1]
      exact (hch j).2.2.1
    have hface : ∀ j, ⇑(Ψ j) '' ((Ψ j).source ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := fun j => by
      rw [(hch j).1]
      exact (hch j).2.2.2.1
    choose P hP using fun j => X8_chart_piece Ω r (Ψ j) A (hch j).2.1 (hR j) (hup j)
    have hfr : volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
      refine measure_mono_null (fun x hx => ?_)
        (measure_iUnion_null fun j => X8_geom_frontier (hch j).2.1 (hface j))
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hx)
      exact Set.mem_iUnion.2 ⟨j, hj, hx⟩
    exact X8_assembly_charts Ω hb r (ι := Fin m)
      (fun j => ⟨(Ψ j).target, (Ψ j).open_target⟩)
      (fun j x => Ψ j (x8AbsLast ((Ψ j).symm x))) P hP
      (fun j => X8_geom_maps (habs j) (hup j) (hface j))
      (fun j => X8_geom_fix (hup j) (hface j)) (fun j => X8_geom_cont (habs j))
      (fun j => X8_geom_null (hch j).2.1 (habs j)) hcov hfr


open Set in
/-- The frontier of a bounded Lipschitz domain has zero Lebesgue volume. -/
theorem lipschitz_frontier_null {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    volume (frontier (Ω : Set (Fin n → ℝ))) = 0 := by
  cases n with
  | zero => rw [X8_frontier_zero, measure_empty]
  | succ k =>
    obtain ⟨m, Ψ, A, hcov, hch⟩ := exists_boundary_charts Ω hΩb hΩL
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null fun j =>
      X8_geom_frontier (hch j).2.1 (by rw [(hch j).1]; exact (hch j).2.2.2.1))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨j, hj, hx⟩
end PLaplace

end
