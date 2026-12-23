/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Positive.Holder.Assembly
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Connected.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# Precise values of the real caps of a superharmonic function

For a superharmonic `u` and a real `k`, the real cap `v = min(u, k)` has vanishing ball means
`⨍_{B(x,r)} |v - v(x)|` at every point of `Q` (weak Harnack at `q = 1` for the shifted cap and the
fixed-point identity), is quasi continuous on every `D ⋐ Q` (it agrees off a polar set with the
precise representative of a whole-space Sobolev function equal to it near `D`), is Borel on the
subtype `Q`, and every version quasi continuous on each `D ⋐ Q` equals it quasi everywhere on `Q`
(countable exhaustion of `Q` and countable subadditivity). The whole-space Sobolev function near
`D` is `η v` for a smooth cutoff `η = 1` near `closure D`, placed in `W^{1,p}_0` of a neighbourhood
by its compact support and extended by zero.
-/

public section

section UT5_helpers

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

/-- A real cap of a function lower semicontinuous on `Q` is measurable on the subtype `Q`. -/
theorem UT5_measurable_cap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hu : LowerSemicontinuousOn u (Q : Set (Fin n → ℝ))) (k : ℝ) :
    Measurable (fun x : (Q : Set (Fin n → ℝ)) => (min (u x) (k : EReal)).toReal) := by
  have h1 : LowerSemicontinuous ((Q : Set (Fin n → ℝ)).domRestrict u) :=
    lowerSemicontinuous_restrict_iff.2 hu
  have h2 : LowerSemicontinuous (fun x : (Q : Set (Fin n → ℝ)) => min (u x) (k : EReal)) :=
    h1.inf lowerSemicontinuous_const
  exact h2.measurable.ereal_toReal

/-- Two functions, quasi continuous on every compactly contained open `D ⋐ Q` and equal a.e. on
`Q`, agree quasi everywhere on `Q`: apply the uniqueness on each member of a countable cover of
`Q` by such `D` and use countable subadditivity. -/
theorem UT5_qe_eq_of_qc {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) {f g : (Fin n → ℝ) → ℝ}
    (hf : ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) f)
    (hg : ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) g)
    (he : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] g) :
    QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => f x = g x) := by
  set S : Set (Set (Fin n → ℝ)) := {s | IsOpen s ∧ IsCompact (closure s) ∧
    closure s ⊆ (Q : Set (Fin n → ℝ))} with hS
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun s hs => hs.1)
  have hQ : (Q : Set (Fin n → ℝ)) ⊆ ⋃₀ S := by
    intro x hx
    obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 Q.isOpen x hx
    refine ⟨Metric.ball x (r / 2), ⟨Metric.isOpen_ball, ?_, ?_⟩, Metric.mem_ball_self (by linarith)⟩
    · exact (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    · exact Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith)).trans hrQ)
  have hpolar : ∀ s ∈ T, IsPolar p {x | x ∈ s ∧ ¬ f x = g x} := by
    intro s hs
    obtain ⟨hso, hsc, hsQ⟩ := hTS hs
    have hsQ' : s ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hsQ
    exact PLaplace.Capacity.qe_eq_of_ae_eq hp ⟨s, hso⟩ (hf ⟨s, hso⟩ hsc hsQ)
      (hg ⟨s, hso⟩ hsc hsQ) (ae_restrict_of_ae_restrict_of_subset hsQ' he)
  obtain ⟨F, hF⟩ := Set.countable_iff_exists_subset_range.1 hTc
  set A : ℕ → Set (Fin n → ℝ) := fun j => {x | F j ∈ T ∧ x ∈ F j ∧ ¬ f x = g x} with hAdef
  have hA : ∀ j, capacity p (A j) = 0 := by
    intro j
    by_cases hj : F j ∈ T
    · refine le_antisymm ?_ zero_le
      exact (PLaplace.Capacity.wholeCap_mono hp
        (fun x (hx : x ∈ A j) => (⟨hx.2.1, hx.2.2⟩ : x ∈ {x | x ∈ F j ∧ ¬ f x = g x}))).trans
        (hpolar _ hj).le
    · have h0 : A j = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hj hx.1
      rw [h0]
      exact PLaplace.capacity_empty hp
  have hsub : {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ f x = g x} ⊆ ⋃ j, A j := by
    rintro x ⟨hxQ, hx⟩
    have hxT : x ∈ ⋃₀ T := hTU ▸ hQ hxQ
    obtain ⟨s, hsT, hxs⟩ := hxT
    obtain ⟨j, rfl⟩ := hF hsT
    exact Set.mem_iUnion.2 ⟨j, hsT, hxs, hx⟩
  change capacity p _ = 0
  refine le_antisymm ?_ zero_le
  calc capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ f x = g x}
      ≤ capacity p (⋃ j, A j) := PLaplace.Capacity.wholeCap_mono hp hsub
    _ ≤ ∑' j, capacity p (A j) := PLaplace.Capacity.wholeCap_iUnion_le hp A
    _ = 0 := by simp [hA]

/-- A weak supersolution in `Q`, shifted by a constant, is a weak supersolution in every open
`D ⊆ Q`, with the same gradient. -/
theorem UT5_super_restrict_add {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G) (hDQ : D ≤ Q) (c : ℝ) :
    IsSupersolution D p b (fun y => v y + c) G := by
  obtain ⟨hp1, ⟨hLp, hLpG, hW⟩, hT⟩ := hv
  have hDQ' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := hDQ
  have hzero : ∀ φ : (Fin n → ℝ) → ℝ, ∀ y, y ∉ tsupport φ → ∀ i : Fin n,
      fderiv ℝ φ y (Pi.single i 1) = 0 := fun φ y hy i => by
    rw [fderiv_of_notMem_tsupport ℝ hy]
    rfl
  refine ⟨hp1, ⟨fun V hVc hVD => ?_, fun V hVc hVD => hLpG V hVc (hVD.trans hDQ'),
    fun i φ hφ hcs hsupp => ?_⟩, fun φ hφ hcs hsupp hφ0 => ?_⟩
  · have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2
        (ne_top_of_le_ne_top hVc.measure_lt_top.ne (measure_mono subset_closure))
    exact (hLp V hVc (hVD.trans hDQ')).add (memLp_const c)
  · obtain ⟨hi1, hi2, hi3⟩ := hW i φ hφ hcs (hsupp.trans hDQ')
    have hdc : Continuous (fun y => fderiv ℝ φ y (Pi.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdi : Integrable (fun y => fderiv ℝ φ y (Pi.single i 1)) :=
      hdc.integrable_of_hasCompactSupport (hcs.fderiv_apply (𝕜 := ℝ) _)
    have hconst : ∫ y, fderiv ℝ φ y (Pi.single i 1) = 0 := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun _ => (1 : ℝ)) (g := φ) (v := Pi.single i 1) (by simp) (by simpa using hdi)
        (by simpa using hφ.continuous.integrable_of_hasCompactSupport hcs)
        (fun _ _ => differentiableAt_const _) (fun y _ => (hφ.differentiable (by simp)) y)
      simpa using h
    have h1 : Integrable (fun y => v y * fderiv ℝ φ y (Pi.single i 1))
        (volume.restrict (D : Set (Fin n → ℝ))) :=
      hi1.mono_measure (Measure.restrict_mono hDQ' le_rfl)
    have h2 : Integrable (fun y => c * fderiv ℝ φ y (Pi.single i 1))
        (volume.restrict (D : Set (Fin n → ℝ))) := hdi.restrict.const_mul c
    have hsum : (fun y => (v y + c) * fderiv ℝ φ y (Pi.single i 1)) =
        fun y => v y * fderiv ℝ φ y (Pi.single i 1) + c * fderiv ℝ φ y (Pi.single i 1) := by
      funext y
      ring
    refine ⟨?_, hi2.mono_measure (Measure.restrict_mono hDQ' le_rfl), ?_⟩
    · rw [hsum]
      exact h1.add h2
    · have eQ1 : ∫ y in (Q : Set (Fin n → ℝ)), v y * fderiv ℝ φ y (Pi.single i 1) =
          ∫ y in (D : Set (Fin n → ℝ)), v y * fderiv ℝ φ y (Pi.single i 1) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ'
          (fun y hy => by rw [hzero φ y (fun h => hy.2 (hsupp h)) i, mul_zero])
      have eQ2 : ∫ y in (Q : Set (Fin n → ℝ)), G y i * φ y =
          ∫ y in (D : Set (Fin n → ℝ)), G y i * φ y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ'
          (fun y hy => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hsupp h)), mul_zero])
      have eD3 : ∫ y in (D : Set (Fin n → ℝ)), fderiv ℝ φ y (Pi.single i 1) =
          ∫ y, fderiv ℝ φ y (Pi.single i 1) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          fun y hy => hzero φ y (fun h => hy (hsupp h)) i
      rw [hsum, integral_add h1 h2, integral_const_mul, eD3, hconst, mul_zero, add_zero, ← eQ1,
        hi3, eQ2]
  · obtain ⟨hi1, hi2⟩ := hT φ hφ hcs (hsupp.trans hDQ') hφ0
    refine ⟨hi1.mono_measure (Measure.restrict_mono hDQ' le_rfl), ?_⟩
    have e : ∫ y in (Q : Set (Fin n → ℝ)),
          dot (b y (G y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) =
        ∫ y in (D : Set (Fin n → ℝ)),
          dot (b y (G y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ'
        (fun y hy => by
          simp only [dot, hzero φ y (fun h => hy.2 (hsupp h)), mul_zero, Finset.sum_const_zero])
    rw [← e]
    exact hi2

/-- The Euclidean ball lies in the metric (sup-norm) ball of the same radius. -/
theorem UT5_euclidBall_subset {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    (euclidBall x r : Set (Fin n → ℝ)) ⊆ Metric.ball x r := fun y hy => by
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt (PLaplace.norm_le_len _) (show len (y - x) < r from hy)

/-- Euclidean balls increase with the radius. -/
theorem UT5_euclidBall_mono {n : ℕ} (x : Fin n → ℝ) {r s : ℝ} (h : r ≤ s) :
    euclidBall x r ≤ euclidBall x s :=
  SetLike.coe_subset_coe.1 fun _ hy => lt_of_lt_of_le hy h

/-- A Euclidean ball of positive radius has positive volume. -/
theorem UT5_euclidBall_ne_zero {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclidBall x r : Set (Fin n → ℝ)) ≠ 0 :=
  (euclidBall x r).isOpen.measure_ne_zero volume
    ⟨x, show len (x - x) < r by simp [len, dot, hr]⟩

/-- On `Q`, the real cap of a superharmonic function, cast back to `EReal`, is the cap. -/
theorem UT5_coe_cap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) (k : ℝ) :
    ∀ y ∈ (Q : Set (Fin n → ℝ)),
      (((min (u y) (k : EReal)).toReal : ℝ) : EReal) = min (u y) (k : EReal) := by
  intro y hy
  refine EReal.coe_toReal ?_ ?_
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top k) (min_le_right _ _)
  · exact (lt_min (bot_lt_iff_ne_bot.2 (hu.2.2.1 y hy)) (EReal.bot_lt_coe k)).ne'

/-- If the real cap is `≥ c` a.e. on a ball `B(x, r) ⊆ Q`, then it is `≥ c` at `x`: the fixed
point identity for `u` and the bound `cap ≤ k`. -/
theorem UT5_le_cap_of_ae_le {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) {r : ℝ} (hr : 0 < r)
    (hrQ : euclidBall x r ≤ Q) {c : ℝ}
    (hc : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
      c ≤ (min (u y) (k : EReal)).toReal) :
    c ≤ (min (u x) (k : EReal)).toReal := by
  have hrQ' : (euclidBall x r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := hrQ
  have hfin := UT5_coe_cap hu k
  have hc' : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
      (c : EReal) ≤ min (u y) (k : EReal) := by
    filter_upwards [hc, ae_restrict_mem (euclidBall x r).isOpen.measurableSet] with y hy hyB
    rw [← hfin y (hrQ' hyB)]
    exact EReal.coe_le_coe_iff.2 hy
  have hck : (c : EReal) ≤ (k : EReal) := by
    have : (ae (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))).NeBot :=
      ae_neBot.2 (by
        rw [Ne, Measure.restrict_eq_zero]
        exact UT5_euclidBall_ne_zero x hr)
    obtain ⟨y, hy⟩ := hc'.exists
    exact hy.trans (min_le_right _ _)
  have hcu : (c : EReal) ≤ u x := by
    refine le_trans ?_ (eq_lowerRep_of_bSuper hp hνΛ hb hm hu hx).ge
    refine le_iSup_of_le (⟨r, hr⟩ : {r : ℝ // 0 < r}) ?_
    have hinter : (Q : Set (Fin n → ℝ)) ∩ euclidBall x r = euclidBall x r :=
      Set.inter_eq_right.2 hrQ'
    change (c : EReal) ≤ essInf u (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r))
    rw [hinter]
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [hc'] with y hy
    exact hy.trans (min_le_left _ _)
  have h1 : (c : EReal) ≤ (((min (u x) (k : EReal)).toReal : ℝ) : EReal) := by
    rw [hfin x hx]
    exact le_min hcu hck
  exact EReal.coe_le_coe_iff.1 h1

/-- Step 1: the ball means of `|v - v(x)|` of the real cap `v` tend to zero at every `x ∈ Q`. -/
theorem UT5_mean_tendsto {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) :
    Filter.Tendsto (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)),
        |(min (u y) (k : EReal)).toReal - (min (u x) (k : EReal)).toReal|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hfin := UT5_coe_cap hu k
  have hκ : 1 ≤ Λ / ν := (one_le_div hνΛ.1).2 hνΛ.2
  have hq : (0 : ℝ) < 1 ∧ (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) :=
    ⟨one_pos, (lt_div_iff₀ (by linarith [hp.2])).2 (by nlinarith [hp.1, hp.2])⟩
  obtain ⟨C, hC1, hWH⟩ := weakHarnack n p (Λ / ν) 1 hp hκ hq
  have hbκ : StructureOn Q p ν (Λ / ν * ν) b := by
    rwa [div_mul_cancel₀ Λ hνΛ.1.ne']
  obtain ⟨G, hG⟩ := super_upperCap_of_bSuper hp hνΛ hb hm hu k
  obtain ⟨δ₀, hδ₀, hδ₀Q⟩ := Metric.isOpen_iff.1 Q.isOpen x hx
  have key : ∀ ε > (0 : ℝ), ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ⨍ y in (euclidBall x r : Set (Fin n → ℝ)),
        |(min (u y) (k : EReal)).toReal - (min (u x) (k : EReal)).toReal| ≤ (C + 1) * ε := by
    intro ε hε
    have hax : (((min (u x) (k : EReal)).toReal : ℝ) : EReal) = min (u x) (k : EReal) :=
      hfin x hx
    have hlsc : ∀ᶠ y in nhds x,
        (min (u x) (k : EReal)).toReal - ε < (min (u y) (k : EReal)).toReal := by
      have hc0 : (((min (u x) (k : EReal)).toReal - ε : ℝ) : EReal) <
          (((min (u x) (k : EReal)).toReal : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by linarith)
      have hc1 : (((min (u x) (k : EReal)).toReal - ε : ℝ) : EReal) < u x :=
        lt_of_lt_of_le hc0 (by
          rw [hax]
          exact min_le_left _ _)
      have hc2 : (((min (u x) (k : EReal)).toReal - ε : ℝ) : EReal) < (k : EReal) :=
        lt_of_lt_of_le hc0 (by
          rw [hax]
          exact min_le_right _ _)
      have h1 := lowerSemicontinuousWithinAt_iff.1 (hu.2.2.2.1 x hx) _ hc1
      rw [nhdsWithin_eq_nhds.2 (Q.isOpen.mem_nhds hx)] at h1
      filter_upwards [h1, Q.isOpen.mem_nhds hx] with y hy hyQ
      have h2 : (((min (u x) (k : EReal)).toReal - ε : ℝ) : EReal) <
          (((min (u y) (k : EReal)).toReal : ℝ) : EReal) := by
        rw [hfin y hyQ]
        exact lt_min hy hc2
      exact EReal.coe_lt_coe_iff.1 h2
    obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.eventually_nhds_iff.1 hlsc
    have hδ : (0 : ℝ) < min δ₀ δ₁ / 2 := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    obtain ⟨hr0, hrδ⟩ := hr
    have h2r0 : 2 * r ≤ δ₀ := by linarith [min_le_left δ₀ δ₁]
    have h2r1 : 2 * r ≤ δ₁ := by linarith [min_le_right δ₀ δ₁]
    have hballQ : euclidBall x (2 * r) ≤ Q := SetLike.coe_subset_coe.1 fun y hy =>
      hδ₀Q (Metric.ball_subset_ball h2r0 (UT5_euclidBall_subset x _ hy))
    have hball1 : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)),
        (min (u x) (k : EReal)).toReal - ε < (min (u y) (k : EReal)).toReal := fun y hy =>
      hδ₁b (lt_of_lt_of_le (UT5_euclidBall_subset x _ hy) h2r1)
    have hBr : euclidBall x r ≤ euclidBall x (2 * r) := UT5_euclidBall_mono x (by linarith)
    have hBr' : (euclidBall x r : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) := hBr
    have hsup := UT5_super_restrict_add hG hballQ (ε - (min (u x) (k : EReal)).toReal)
    have hnn : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
        0 ≤ (min (u y) (k : EReal)).toReal + (ε - (min (u x) (k : EReal)).toReal) := by
      filter_upwards [ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet] with y hy
      linarith [hball1 y hy]
    obtain ⟨hint, m, hm0, hmeq, hmean⟩ :=
      hWH Q b ν hνΛ.1 hbκ x r hr0 hballQ _ G hsup hnn
    -- the essential infimum `m` is at most `ε`
    have hmε : m ≤ ε := by
      have h1 : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
          essInf (fun y => (((min (u y) (k : EReal)).toReal +
              (ε - (min (u x) (k : EReal)).toReal) : ℝ) : EReal))
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
          (((min (u y) (k : EReal)).toReal + (ε - (min (u x) (k : EReal)).toReal) : ℝ) :
            EReal) := ae_essInf_le
      have h2 : essInf (fun y => (((min (u y) (k : EReal)).toReal +
              (ε - (min (u x) (k : EReal)).toReal) : ℝ) : EReal))
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) := hmeq
      have h3 : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
          (min (u x) (k : EReal)).toReal + (m - ε) ≤ (min (u y) (k : EReal)).toReal := by
        filter_upwards [h1] with y hy
        rw [h2] at hy
        have := EReal.coe_le_coe_iff.1 hy
        linarith
      have := UT5_le_cap_of_ae_le hp hνΛ hb hm hu k hx hr0 (hBr.trans hballQ) h3
      linarith
    -- the mean bound of weak Harnack at `q = 1`
    have hgint : Integrable (fun y => max ((min (u y) (k : EReal)).toReal +
        (ε - (min (u x) (k : EReal)).toReal)) 0)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
      have h := hint
      simp only [Real.rpow_one] at h
      exact h
    have hgmean : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max ((min (u y) (k : EReal)).toReal +
        (ε - (min (u x) (k : EReal)).toReal)) 0 ≤ C * m := by
      have h := hmean
      simp only [Real.rpow_one, div_one] at h
      exact h
    have hBfin : volume (euclidBall x r : Set (Fin n → ℝ)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (UT5_euclidBall_subset x r))
    have hB0 := UT5_euclidBall_ne_zero x hr0
    have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hBfin
    have hpt : ∀ y ∈ (euclidBall x r : Set (Fin n → ℝ)),
        |(min (u y) (k : EReal)).toReal - (min (u x) (k : EReal)).toReal| ≤
          max ((min (u y) (k : EReal)).toReal + (ε - (min (u x) (k : EReal)).toReal)) 0 + ε := by
      intro y hy
      have h1 := hball1 y (hBr' hy)
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [le_max_right ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0]
      · linarith [le_max_left ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0]
    have hf1meas : AEStronglyMeasurable
        (fun y => |(min (u y) (k : EReal)).toReal - (min (u x) (k : EReal)).toReal|)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
      have h2 : AEStronglyMeasurable (fun y => |max ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0 - ε|)
          (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
        continuous_abs.comp_aestronglyMeasurable
          (hgint.aestronglyMeasurable.sub aestronglyMeasurable_const)
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem (euclidBall x r).isOpen.measurableSet] with y hy
      have h1 := hball1 y (hBr' hy)
      rw [max_eq_left (by linarith)]
      congr 1
      ring
    have hf2int : Integrable (fun y => max ((min (u y) (k : EReal)).toReal +
        (ε - (min (u x) (k : EReal)).toReal)) 0 + ε)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := hgint.add (integrable_const ε)
    have hle : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)),
        |(min (u y) (k : EReal)).toReal - (min (u x) (k : EReal)).toReal| ≤
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (max ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0 + ε) := by
      rw [average_eq, average_eq]
      refine smul_le_smul_of_nonneg_left (integral_mono_ae ?_ hf2int ?_)
        (inv_nonneg.2 measureReal_nonneg)
      · refine hf2int.mono' hf1meas ?_
        filter_upwards [ae_restrict_mem (euclidBall x r).isOpen.measurableSet] with y hy
        rw [Real.norm_eq_abs, abs_abs]
        exact hpt y hy
      · filter_upwards [ae_restrict_mem (euclidBall x r).isOpen.measurableSet] with y hy
        exact hpt y hy
    have heq : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (max ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0 + ε) =
        (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max ((min (u y) (k : EReal)).toReal +
          (ε - (min (u x) (k : EReal)).toReal)) 0) +
          ⨍ _ in (euclidBall x r : Set (Fin n → ℝ)), ε :=
      average_add hgint (integrable_const ε)
    rw [setAverage_const hB0 hBfin] at heq
    have hCm : C * m ≤ C * ε := mul_le_mul_of_nonneg_left hmε (by linarith)
    linarith
  refine tendsto_order.2 ⟨fun c hc => Filter.Eventually.of_forall fun r => ?_, fun c hc => ?_⟩
  · refine lt_of_lt_of_le hc ?_
    rw [average_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun _ => abs_nonneg _)
  · have hC0 : (0 : ℝ) < C + 1 := by linarith
    have hε : (0 : ℝ) < c / (2 * (C + 1)) := by positivity
    filter_upwards [key _ hε] with r hr
    have h1 : (C + 1) * (c / (2 * (C + 1))) = c / 2 := by
      field_simp
    linarith

/-- If `w ∈ W^{1,p}(ℝⁿ)` equals `v` a.e. on an open `U ∋ y`, the ball means of `|w - c|` and of
`|v - v(y)|` both tend to zero at `y`, then `c = v(y)`. -/
theorem UT5_eq_of_tendsto {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {v : (Fin n → ℝ) → ℝ} (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hw : ∀ᵐ z ∂(volume.restrict U), w.value z = v z) {y : Fin n → ℝ} (hy : y ∈ U) {c : ℝ}
    (h1 : Filter.Tendsto (fun r : ℝ => ⨍ z in (euclidBall y r : Set (Fin n → ℝ)),
      |w.value z - c|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2 : Filter.Tendsto (fun r : ℝ => ⨍ z in (euclidBall y r : Set (Fin n → ℝ)),
      |v z - v y|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    c = v y := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU y hy
  have hS := h1.add h2
  rw [add_zero] at hS
  have hle : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), |c - v y| ≤
      (⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |w.value z - c|) +
        ⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |v z - v y| := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    obtain ⟨hr0, hrδ⟩ := hr
    have hBU : (euclidBall y r : Set (Fin n → ℝ)) ⊆ U :=
      ((UT5_euclidBall_subset y r).trans (Metric.ball_subset_ball hrδ.le)).trans hδU
    have hBfin : volume (euclidBall y r : Set (Fin n → ℝ)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (UT5_euclidBall_subset y r))
    have hB0 := UT5_euclidBall_ne_zero y hr0
    have : IsFiniteMeasure (volume.restrict (euclidBall y r : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hBfin
    have hmem : MemLp (w.value : (Fin n → ℝ) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (euclidBall y r : Set (Fin n → ℝ))) :=
      (Lp.memLp w.value).mono_measure (Measure.restrict_mono (fun z _ => by simp) le_rfl)
    have hwint : Integrable (w.value : (Fin n → ℝ) → ℝ)
        (volume.restrict (euclidBall y r : Set (Fin n → ℝ))) :=
      hmem.integrable (ENNReal.one_le_ofReal.2 (Fact.out : 1 ≤ p))
    have hwB : ∀ᵐ z ∂(volume.restrict (euclidBall y r : Set (Fin n → ℝ))), w.value z = v z :=
      ae_restrict_of_ae_restrict_of_subset hBU hw
    have hF1 : Integrable (fun z => |w.value z - c|)
        (volume.restrict (euclidBall y r : Set (Fin n → ℝ))) :=
      (hwint.sub (integrable_const c)).abs
    have hF2 : Integrable (fun z => |v z - v y|)
        (volume.restrict (euclidBall y r : Set (Fin n → ℝ))) := by
      refine ((hwint.sub (integrable_const (v y))).abs).congr ?_
      filter_upwards [hwB] with z hz
      simp only [Pi.sub_apply, hz]
    have hadd : ⨍ z in (euclidBall y r : Set (Fin n → ℝ)), (|w.value z - c| + |v z - v y|) =
        (⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |w.value z - c|) +
          ⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |v z - v y| :=
      average_add hF1 hF2
    rw [← hadd, ← setAverage_const hB0 hBfin |c - v y|, average_eq, average_eq]
    refine smul_le_smul_of_nonneg_left (integral_mono_ae (integrable_const _) (hF1.add hF2) ?_)
      (inv_nonneg.2 measureReal_nonneg)
    filter_upwards [hwB] with z hz
    rw [← hz]
    calc |c - v y| ≤ |c - w.value z| + |w.value z - v y| := abs_sub_le _ _ _
      _ = |w.value z - c| + |w.value z - v y| := by rw [abs_sub_comm c]
  have h0 := ge_of_tendsto hS hle
  have h3 : c - v y = 0 := abs_nonpos_iff.1 h0
  linarith

/-- Step 2, the capacity part: if some `w ∈ W^{1,p}(ℝⁿ)` equals `v` a.e. on an open `U ⊇ D`
and the ball means of `|v - v(y)|` tend to zero at every `y ∈ D`, then `v` is quasi continuous
on `D`: it agrees on `D` with the precise representative of `w` off a polar set. -/
theorem UT5_qc_of_rep {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {D U : Set (Fin n → ℝ)} (hDU : D ⊆ U) (hU : IsOpen U) {v : (Fin n → ℝ) → ℝ}
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hw : ∀ᵐ z ∂(volume.restrict U), w.value z = v z)
    (hmean : ∀ y ∈ D, Filter.Tendsto (fun r : ℝ => ⨍ z in (euclidBall y r : Set (Fin n → ℝ)),
      |v z - v y|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    IsQuasiContinuousOn p D v := by
  obtain ⟨f, -, ⟨hfqc, -⟩, hfmean⟩ := PLaplace.Capacity.exists_preciseRep hn hp w
  set N : Set (Fin n → ℝ) := {y | y ∈ Set.univ ∧ ¬ Filter.Tendsto
    (fun r : ℝ => ⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |w.value z - f y|)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)} with hNdef
  have hN : capacity p N = 0 := hfmean
  intro ε hε
  obtain ⟨G1, hG1o, hG1c, hG1f⟩ := hfqc (ε / 2) (by linarith)
  have h0 : (⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : N ⊆ G), capacity p G) <
      ENNReal.ofReal (ε / 2) := by
    rw [← PLaplace.Capacity.wholeCap_eq_iInf_open hp N, hN]
    exact ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨G2, h1⟩ := iInf_lt_iff.1 h0
  obtain ⟨hG2o, h2⟩ := iInf_lt_iff.1 h1
  obtain ⟨hNG2, hG2c⟩ := iInf_lt_iff.1 h2
  set A : ℕ → Set (Fin n → ℝ) := fun j => if j = 0 then G1 else if j = 1 then G2 else ∅
    with hAdef
  have hUA : G1 ∪ G2 = ⋃ j, A j := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, hAdef]
    constructor
    · rintro (hz | hz)
      · exact ⟨0, by simpa using hz⟩
      · exact ⟨1, by simpa using hz⟩
    · rintro ⟨j, hj⟩
      by_cases h0 : j = 0
      · subst h0
        exact Or.inl (by simpa using hj)
      · by_cases h1 : j = 1
        · subst h1
          exact Or.inr (by simpa using hj)
        · simp [h0, h1] at hj
  have hsum : ∑' j, capacity p (A j) = capacity p G1 + capacity p G2 := by
    rw [tsum_eq_sum (s := Finset.range 2) (fun j hj => by
      have h0 : j ≠ 0 := by
        rintro rfl
        simp at hj
      have h1 : j ≠ 1 := by
        rintro rfl
        simp at hj
      simp only [hAdef, h0, h1, ite_false]
      exact PLaplace.capacity_empty hp)]
    simp [Finset.sum_range_succ, hAdef]
  refine ⟨G1 ∪ G2, hG1o.union hG2o, ?_, ?_⟩
  · calc capacity p (G1 ∪ G2) ≤ ∑' j, capacity p (A j) := by
          rw [hUA]
          exact PLaplace.Capacity.wholeCap_iUnion_le hp A
      _ = capacity p G1 + capacity p G2 := hsum
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hG1c hG2c
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring
  · refine (hG1f.mono (t := D \ (G1 ∪ G2))
      fun z hz => ⟨Set.mem_univ z, fun h => hz.2 (Or.inl h)⟩).congr ?_
    intro y hy
    have hyN : y ∉ N := fun h => hy.2 (Or.inr (hNG2 h))
    have htend : Filter.Tendsto
        (fun r : ℝ => ⨍ z in (euclidBall y r : Set (Fin n → ℝ)), |w.value z - f y|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      by_contra hc
      exact hyN ⟨Set.mem_univ y, hc⟩
    exact (UT5_eq_of_tendsto hU w hw (hDU hy.1) htend (hmean y hy.1)).symm

/-- An `Lᵖ(Ω)` function with an `Lᵖ(Ω)` weak gradient is the value of an element of
`W^{1,p}(Ω)`. -/
theorem UT5_exists_sobolev_of {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hW : HasWeakGradient Ω f H) :
    ∃ z : SobolevSpace Ω p,
      (z.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f := by
  have hH' : MemLp (fun x => WithLp.toLp 2 (H x) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp_memLp'
      hH
  have hcoe1 := hf.coeFn_toLp
  have hcoe2 := hH'.coeFn_toLp
  refine ⟨⟨WithLp.toLp (ENNReal.ofReal p) (hf.toLp f, hH'.toLp _), ?_⟩, hcoe1⟩
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hW i φ hφ hc hs
  have e1 : (fun x => (hf.toLp f : (Fin n → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => f x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hcoe1] with x hx
    rw [hx]
  have e2 : (fun x => (hH'.toLp _ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) x i * φ x)
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => H x i * φ x := by
    filter_upwards [hcoe2] with x hx
    rw [hx]
  refine ⟨h1.congr e1.symm, h2.congr e2.symm, ?_⟩
  rw [integral_congr_ae e1, integral_congr_ae e2, h3]

/-- Product rule for a weak gradient against a smooth multiplier `η`, for integrable `f`. -/
theorem UT5_hasWeakGradient_mul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} {η : (Fin n → ℝ) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hfi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hW : HasWeakGradient Ω f H) :
    HasWeakGradient Ω (fun x => η x * f x)
      (fun x i => η x * H x i + f x * fderiv ℝ η x (Pi.single i 1)) := by
  intro i φ hφ hc hs
  have hηφ : ContDiff ℝ ∞ (fun x => η x * φ x) := hη.mul hφ
  have hηφc : HasCompactSupport (fun x => η x * φ x) := hc.mul_left
  have hηφs : tsupport (fun x => η x * φ x) ⊆ (Ω : Set (Fin n → ℝ)) :=
    tsupport_mul_subset_right.trans hs
  obtain ⟨g1, g2, g3⟩ := hW i _ hηφ hηφc hηφs
  have hd : ∀ x, fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1) =
      η x * fderiv ℝ φ x (Pi.single i 1) + φ x * fderiv ℝ η x (Pi.single i 1) := by
    intro x
    rw [fderiv_fun_mul ((hη.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x)]
    simp [smul_eq_mul]
  have hB : Continuous (fun x => φ x * fderiv ℝ η x (Pi.single i 1)) :=
    hφ.continuous.mul ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hBc : HasCompactSupport (fun x => φ x * fderiv ℝ η x (Pi.single i 1)) := hc.mul_right
  obtain ⟨CB, hCB⟩ := hB.bounded_above_of_compact_support hBc
  have hfB : Integrable (fun x => f x * (φ x * fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hfi.mul_bdd hB.aestronglyMeasurable (Filter.Eventually.of_forall hCB)
  have hsplit : (fun x => η x * f x * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => f x * fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1) -
        f x * (φ x * fderiv ℝ η x (Pi.single i 1)) := by
    funext x
    rw [hd x]
    ring
  have hC1 : (fun x => (η x * H x i + f x * fderiv ℝ η x (Pi.single i 1)) * φ x) =
      fun x => H x i * (η x * φ x) + f x * (φ x * fderiv ℝ η x (Pi.single i 1)) := by
    funext x
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]
    exact g1.sub hfB
  · rw [hC1]
    exact g2.add hfB
  · rw [hsplit, hC1, integral_sub g1 hfB, integral_add g2 hfB, g3]
    ring

/-- A weak gradient on `Q` is a weak gradient on every open `V ⊆ Q`. -/
theorem UT5_hasWeakGradient_restrict {n : ℕ} {Q V : Set (Fin n → ℝ)} (hQ : IsOpen Q)
    (hV : IsOpen V) (hVQ : V ⊆ Q) {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hW : HasWeakGradient ⟨Q, hQ⟩ f H) : HasWeakGradient ⟨V, hV⟩ f H := by
  intro i φ hφ hc hs
  obtain ⟨g1, g2, g3⟩ := hW i φ hφ hc (hs.trans hVQ)
  refine ⟨g1.mono_measure (Measure.restrict_mono hVQ le_rfl),
    g2.mono_measure (Measure.restrict_mono hVQ le_rfl), ?_⟩
  have e1 : ∫ x in Q, f x * fderiv ℝ φ x (Pi.single i 1) =
      ∫ x in V, f x * fderiv ℝ φ x (Pi.single i 1) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ.measurableSet hVQ (fun y hy => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hy.2 (hs h))]
      simp)
  have e2 : ∫ x in Q, H x i * φ x = ∫ x in V, H x i * φ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ.measurableSet hVQ (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hs h)), mul_zero])
  change ∫ x in V, f x * fderiv ℝ φ x (Pi.single i 1) = -∫ x in V, H x i * φ x
  rw [← e1, ← e2]
  exact g3

/-- Step 2, the Sobolev part: a function in `W^{1,p}_loc(Q)` agrees a.e. near every compactly
contained open `D ⋐ Q` with some `w ∈ W^{1,p}(ℝⁿ)` (cutoff, compact support, zero extension). -/
theorem UT5_exists_sobolev_rep {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {hp1 : 1 ≤ p} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolevLoc Q p hp1 v G) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (D : Set (Fin n → ℝ)) ⊆ U ∧
      ∃ w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
        ∀ᵐ z ∂(volume.restrict U), w.value z = v z := by
  obtain ⟨hLp, hLpG, hW⟩ := hv
  obtain ⟨V3, hV3o, hDV3, hV3Q, hV3c⟩ :=
    exists_open_between_and_isCompact_closure hDc Q.isOpen hDQ
  obtain ⟨V2, hV2o, hDV2, hV2V3, hV2c⟩ :=
    exists_open_between_and_isCompact_closure hDc hV3o hDV3
  obtain ⟨V1, hV1o, hDV1, hV1V2, -⟩ :=
    exists_open_between_and_isCompact_closure hDc hV2o hDV2
  obtain ⟨η, hη, hηr, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV2o isClosed_closure hV1V2
  let Ω : TopologicalSpace.Opens (Fin n → ℝ) := ⟨V3, hV3o⟩
  have hΩV : (Ω : Set (Fin n → ℝ)) = V3 := rfl
  have hΩc : IsCompact (closure (Ω : Set (Fin n → ℝ))) := by
    rw [hΩV]
    exact hV3c
  have hΩQ : closure (Ω : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
    rw [hΩV]
    exact hV3Q
  have hvL : MemLp v (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hLp Ω hΩc hΩQ
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hLpG Ω hΩc hΩQ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top hΩc.measure_lt_top.ne (measure_mono subset_closure))
  have hvi : Integrable v (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hvL.integrable (ENNReal.one_le_ofReal.2 hp1)
  have hWΩ : HasWeakGradient Ω v G :=
    UT5_hasWeakGradient_restrict Q.isOpen hV3o (subset_closure.trans hV3Q) hW
  have hηb : ∀ x, ‖η x‖ ≤ 1 := fun x => by
    have h := hηr ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hηc : Continuous η := hη.continuous
  have hηcs : HasCompactSupport η := by
    rw [HasCompactSupport, tsupport, hηs]
    exact hV2c
  have hDη : Continuous (fun x => fun i : Fin n => fderiv ℝ η x (Pi.single i 1)) :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDηc : HasCompactSupport (fun x => fun i : Fin n => fderiv ℝ η x (Pi.single i 1)) :=
    (hηcs.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i : Fin n => L (Pi.single i 1)) (by
        funext i
        simp)
  obtain ⟨CD, hCD⟩ := hDη.bounded_above_of_compact_support hDηc
  have hfL : MemLp (fun x => η x * v x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hvL.of_le_mul (c := 1) (hηc.aestronglyMeasurable.mul hvL.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hηb x))
  have hF1 : MemLp (fun x => η x • G x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hGL.of_le_mul (c := 1) (hηc.aestronglyMeasurable.smul hGL.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hηb x))
  have hF2 : MemLp (fun x => v x • fun i : Fin n => fderiv ℝ η x (Pi.single i 1))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hvL.of_le_mul (c := CD) (hvL.aestronglyMeasurable.smul hDη.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCD x) (norm_nonneg _))
  have hHeq : (fun x i => η x * G x i + v x * fderiv ℝ η x (Pi.single i 1)) =
      (fun x => η x • G x) + fun x => v x • fun i : Fin n => fderiv ℝ η x (Pi.single i 1) := by
    funext x i
    simp [smul_eq_mul]
  have hHL : MemLp (fun x i => η x * G x i + v x * fderiv ℝ η x (Pi.single i 1))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [hHeq]
    exact hF1.add hF2
  obtain ⟨z, hz⟩ := UT5_exists_sobolev_of hfL hHL (UT5_hasWeakGradient_mul hη hvi hWΩ)
  have hz0 : z ∈ zeroTraceSubspace Ω p := by
    refine mem_zeroTraceSubspace_of_isCompact z hV2c hV2V3 ?_
    filter_upwards [hz] with x hx hxK
    rw [hx]
    have h0 : η x = 0 := Function.notMem_support.1 (by
      rw [hηs]
      exact fun h => hxK (subset_closure h))
    rw [h0, zero_mul]
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  refine ⟨V1, hV1o, subset_closure.trans hDV1, Z ⟨z, hz0⟩, ?_⟩
  have hV1Ω : V1 ⊆ (Ω : Set (Fin n → ℝ)) :=
    subset_closure.trans (hV1V2.trans (subset_closure.trans hV2V3))
  filter_upwards [ae_restrict_of_ae (hZ ⟨z, hz0⟩).1,
    ae_restrict_of_ae_restrict_of_subset hV1Ω hz,
    ae_restrict_mem hV1o.measurableSet] with x hx1 hx2 hx3
  rw [hx1, Set.indicator_of_mem (hV1Ω hx3), hx2, (hη1 x).1 (subset_closure hx3), one_mul]

end PLaplace.Positive

end UT5_helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- Under the same hypotheses, every real cap `v = min(u, k)` of a superharmonic `u` has
`⨍_{B(x,r)} |v - v(x)| → 0` as `r ↓ 0` at every `x ∈ Q`; some `w`, Borel on the subtype `Q`, is a
version of `v` that is quasi continuous on each compactly contained open `D ⋐ Q`; and every such
version equals `v` quasi everywhere on `Q`. -/
theorem upperCap_precise {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ) :
    let v : (Fin n → ℝ) → ℝ := fun x => (min (u x) (k : EReal)).toReal
    (∀ x ∈ (Q : Set (Fin n → ℝ)), Tendsto
        (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |v y - v x|)
        (𝓝[>] 0) (𝓝 0)) ∧
      (∃ w : (Fin n → ℝ) → ℝ, Measurable (fun x : (Q : Set (Fin n → ℝ)) => w x) ∧
        w =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v ∧
        ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
          closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
          IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) w) ∧
      ∀ w : (Fin n → ℝ) → ℝ, w =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v →
        (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
          closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
          IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) w) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => w x = v x) := by
  intro v
  have hp1 : 1 < p := by linarith [hp.1]
  have hn : 0 < n := by
    have h : (0 : ℝ) < n := by linarith [hp.1, hp.2]
    exact_mod_cast h
  obtain ⟨G, hG⟩ := super_upperCap_of_bSuper hp hνΛ hb hm hu k
  obtain ⟨_, hloc, -⟩ := hG
  have hqc : ∀ D : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) v := by
    intro D hDc hDQ
    obtain ⟨U, hUo, hDU, w, hw⟩ := UT5_exists_sobolev_rep hloc D hDc hDQ
    exact UT5_qc_of_rep hn hp1 hDU hUo w hw fun y hy =>
      UT5_mean_tendsto hp hνΛ hb hm hu k (hDQ (subset_closure hy))
  exact ⟨fun x hx => UT5_mean_tendsto hp hνΛ hb hm hu k hx,
    ⟨v, UT5_measurable_cap hu.2.2.2.1 k, Filter.EventuallyEq.rfl, hqc⟩,
    fun w hw hwqc => UT5_qe_eq_of_qc hp1 Q hwqc hqc hw⟩

end PLaplace.Positive

end
