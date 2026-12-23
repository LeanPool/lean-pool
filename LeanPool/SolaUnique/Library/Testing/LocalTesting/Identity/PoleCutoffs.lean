/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.CapEnergy
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate

/-!
# Cutoffs at the pole set

Construct pole compacts and smooth spatial cutoffs. The Wolff bounds on
interior balls yield height and band estimates for the comparison witness.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

/-! ### Construction helpers: lower bounds, cutoffs and the pole compact -/

open Metric Set Function ContinuousLinearMap
open scoped Convolution Pointwise

/-- A superharmonic function is bounded below on every compact subset of `Q`. -/
theorem KT3_exists_lower {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : Positive.IsSuperharmonic Q p b u) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) : ∃ m : ℝ, ∀ x ∈ K, (m : EReal) < u x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨a, haK, hmin⟩ := (hu.2.2.2.1.mono hKQ).exists_isMinOn hne hK
  have hbot : u a ≠ ⊥ := hu.2.2.1 a (hKQ haK)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) < u a := by
    rcases eq_or_ne (u a) ⊤ with h | h
    · exact ⟨0, by rw [h]; exact EReal.coe_lt_top 0⟩
    · refine ⟨(u a).toReal - 1, ?_⟩
      calc (((u a).toReal - 1 : ℝ) : EReal) < ((u a).toReal : EReal) :=
            EReal.coe_lt_coe_iff.2 (by linarith)
        _ = u a := EReal.coe_toReal h hbot
  exact ⟨m, fun x hx => lt_of_lt_of_le hm (hmin hx)⟩

theorem KT3_mem_cthickening_iff {n : ℕ} {K : Set (Fin n → ℝ)} (hK : K.Nonempty) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : Fin n → ℝ) : x ∈ cthickening δ K ↔ infDist x K ≤ δ := by
  rw [mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hK),
    ENNReal.ofReal_le_ofReal_iff hδ]
  rfl

/-- A smooth cutoff `0 ≤ θ ≤ 1` with compact support in an open `U ⊇ K`, `K` compact, equal to
one on a closed neighbourhood `cthickening r K` (mollified distance profile). -/
theorem KT3_exists_cutoff {n : ℕ} {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ θ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, 0 ≤ θ x) ∧ (∀ x, θ x ≤ 1) ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ cthickening r K, θ x = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport, tsupport],
      by simp [tsupport], fun _ => le_rfl, fun _ => zero_le_one, 1, one_pos, ?_⟩
    intro x hx
    rw [cthickening_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set r : ℝ := δ / 4 with hr
  have hr0 : 0 < r := by positivity
  set g : (Fin n → ℝ) → ℝ := fun x => max 0 (min 1 (2 - infDist x K / r)) with hg_def
  have hg : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_infDist_pt K).div_const r)))
  have hg1 : ∀ x, infDist x K ≤ r → g x = 1 := by
    intro x hx
    have : 1 ≤ 2 - infDist x K / r := by
      have := (div_le_one hr0).2 hx
      linarith
    simp only [hg_def, min_eq_left this, max_eq_right zero_le_one]
  have hg0 : ∀ x, x ∉ cthickening (2 * r) K → g x = 0 := by
    intro x hx
    rw [KT3_mem_cthickening_iff hne (by positivity), not_le] at hx
    have : 2 - infDist x K / r < 0 := by
      rw [sub_neg, lt_div_iff₀ hr0]
      linarith
    simp only [hg_def]
    exact max_eq_left ((min_le_right _ _).trans this.le)
  have hgnn : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hgle : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hgc : HasCompactSupport g := HasCompactSupport.intro (hK.cthickening) hg0
  have hR : 0 < r / 4 := by positivity
  let bb : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 8, r / 4, by positivity, by linarith⟩
  have hconv : ConvolutionExists (bb.normed volume) g (lsmul ℝ ℝ) volume :=
    bb.hasCompactSupport_normed.convolutionExists_left _ bb.continuous_normed hg.locallyIntegrable
  refine ⟨bb.normed volume ⋆[lsmul ℝ ℝ, volume] g, ?_, ?_, ?_, ?_, ?_, r / 2, by positivity, ?_⟩
  · exact bb.hasCompactSupport_normed.contDiff_convolution_left _ bb.contDiff_normed
      hg.locallyIntegrable
  · exact bb.hasCompactSupport_normed.convolution _ hgc
  · have hsub : support (bb.normed volume ⋆[lsmul ℝ ℝ, volume] g) ⊆
        closedBall (0 : Fin n → ℝ) (r / 4) + cthickening (2 * r) K := by
      refine (support_convolution_subset _).trans (add_subset_add ?_ ?_)
      · rw [bb.support_normed_eq]
        exact ball_subset_closedBall
      · intro x hx
        by_contra h
        exact hx (hg0 x h)
    have hcl : IsCompact (closedBall (0 : Fin n → ℝ) (r / 4) + cthickening (2 * r) K) :=
      (isCompact_closedBall 0 _).add hK.cthickening
    refine (closure_minimal hsub hcl.isClosed).trans ?_
    rintro _ ⟨a, ha, k, hk, rfl⟩
    apply hδU
    have h1 : a + k ∈ cthickening (r / 4) (cthickening (2 * r) K) := by
      refine mem_cthickening_of_dist_le _ k _ _ hk ?_
      rw [dist_eq_norm, add_sub_cancel_right]
      simpa using ha
    have h2 := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ r / 4)
      (by positivity : (0 : ℝ) ≤ 2 * r) K h1
    exact cthickening_mono (by linarith) K h2
  · intro x
    rw [convolution_lsmul]
    exact integral_nonneg fun t => mul_nonneg (bb.nonneg_normed t) (hgnn _)
  · intro x
    rw [convolution_lsmul]
    calc ∫ t, bb.normed volume t • g (x - t) ≤ ∫ t, bb.normed volume t :=
          integral_mono (hconv x) bb.integrable_normed fun t => by
            change bb.normed volume t * g (x - t) ≤ bb.normed volume t
            exact mul_le_of_le_one_right (bb.nonneg_normed t) (hgle _)
      _ = 1 := bb.integral_normed
  · intro x hx
    rw [KT3_mem_cthickening_iff hne (by positivity)] at hx
    have hgx : g x = 1 := hg1 x (by linarith)
    rw [bb.normed_convolution_eq_right fun y hy => ?_, hgx]
    rw [hgx]
    refine hg1 y ?_
    have h1 := infDist_le_infDist_add_dist (x := y) (y := x) (s := K)
    have h2 : dist y x < r / 4 := hy
    linarith

/-- The poles of `u` in a set `V ⋐ Q` carry, up to `ε`, the mass of a compact subset (inner
regularity of the locally finite `μ` on `↥Q`). -/
theorem KT3_exists_pole_compact {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure Q) [IsLocallyFiniteMeasure μ] {u : (Fin n → ℝ) → EReal}
    (hum : Measurable fun y : Q => u y) {V : Set (Fin n → ℝ)} (hV : MeasurableSet V)
    (hVc : IsCompact (closure V)) (hVQ : closure V ⊆ (Q : Set (Fin n → ℝ))) {ε : ENNReal}
    (hε : ε ≠ 0) :
    ∃ K : Set Q, IsCompact K ∧ K ⊆ {y : Q | (y : Fin n → ℝ) ∈ V ∧ u y = ⊤} ∧
      μ ({y : Q | (y : Fin n → ℝ) ∈ V ∧ u y = ⊤} \ K) < ε := by
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  have hA : MeasurableSet {y : Q | (y : Fin n → ℝ) ∈ V ∧ u y = ⊤} :=
    (measurable_subtype_coe hV).inter (hum (measurableSet_singleton ⊤))
  have hAf : μ {y : Q | (y : Fin n → ℝ) ∈ V ∧ u y = ⊤} ≠ ⊤ :=
    ((measure_mono (show {y : Q | (y : Fin n → ℝ) ∈ V ∧ u y = ⊤} ⊆
      Subtype.val ⁻¹' closure V from fun y hy => subset_closure hy.1)).trans_lt
      (KT3_measure_preimage_lt_top μ hVc hVQ)).ne
  obtain ⟨K, hKA, hK, hlt⟩ := hA.exists_isCompact_lt_add hAf hε
  exact ⟨K, hK, hKA, measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKA
    ((measure_mono hKA).trans_lt hAf.lt_top).ne hlt⟩

/-- The pushforward to `ℝⁿ` of the transfer to an open `B` of `μ ⌊ E` gives a measurable `S` the
mass `μ(E ∩ (S ∩ B))`. -/
theorem KT3_map_comap_restrict_apply {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure Q) (E : Set Q) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (Measure.comap (Subtype.val : B → Fin n → ℝ)
      ((μ.restrict E).map (Subtype.val : Q → Fin n → ℝ))).map Subtype.val S =
      μ.restrict E (Subtype.val ⁻¹' (S ∩ (B : Set (Fin n → ℝ)))) := by
  have hemb : MeasurableEmbedding (Subtype.val : B → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
  rw [Measure.map_apply measurable_subtype_coe hS, hemb.comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Measure.map_apply measurable_subtype_coe (hS.inter B.isOpen.measurableSet)]

/-- The Wolff potential is monotone in the measure of the balls. -/
theorem KT3_wolff_mono {n : ℕ} (p : ℝ) (hp : 1 < p) {m₁ m₂ : Measure (Fin n → ℝ)}
    (x : Fin n → ℝ) (R : ℝ)
    (h : ∀ t, 0 < t → t < R → m₁ {y | len (y - x) < t} ≤ m₂ {y | len (y - x) < t}) :
    PLaplace.wolff p hp m₁ x R ≤ PLaplace.wolff p hp m₂ x R := by
  unfold PLaplace.wolff
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hexp : (0 : ℝ) ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (h t ht.1 ht.2) _) hexp) _

/-- The Wolff potential only sees the measure of the balls of radius below `R`. -/
theorem KT3_wolff_congr {n : ℕ} (p : ℝ) (hp : 1 < p) {m₁ m₂ : Measure (Fin n → ℝ)}
    (x : Fin n → ℝ) (R : ℝ)
    (h : ∀ t, 0 < t → t < R → m₁ {y | len (y - x) < t} = m₂ {y | len (y - x) < t}) :
    PLaplace.wolff p hp m₁ x R = PLaplace.wolff p hp m₂ x R :=
  le_antisymm (KT3_wolff_mono p hp x R fun t h0 h1 => (h t h0 h1).le)
    (KT3_wolff_mono p hp x R fun t h0 h1 => (h t h0 h1).ge)

/-! ### Wolff bounds for `u` on balls inside `Q` -/

/-- The closure of a Euclidean ball is compact. -/
theorem KT3_isCompact_closure_ball {n : ℕ} (x : Fin n → ℝ) (R : ℝ) :
    IsCompact (closure (euclidBall x R : Set (Fin n → ℝ))) := by
  refine (isCompact_closedBall x R).of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => ?_) isClosed_closedBall)
  rw [mem_closedBall, dist_eq_norm]
  exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))

/-- An a.e. finite function on `Q` is finite somewhere in every ball of positive radius in `Q`. -/
theorem KT3_exists_finite_point {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal}
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤)
    {V : Set (Fin n → ℝ)} (hVo : IsOpen V) (hVne : V.Nonempty)
    (hVQ : V ⊆ (Q : Set (Fin n → ℝ))) : ∃ y ∈ V, u y ≠ ⊥ ∧ u y ≠ ⊤ := by
  have h := ae_restrict_of_ae_restrict_of_subset hVQ hfin
  have hpos : volume V ≠ 0 := (hVo.measure_pos volume hVne).ne'
  have : (ae (volume.restrict V)).NeBot := ae_restrict_neBot.2 hpos
  obtain ⟨y, hyV, hy⟩ := ((ae_restrict_mem hVo.measurableSet).and h).exists
  exact ⟨y, hyV, hy⟩

/-- The shift `u - m₀` of a superharmonic `u` is superharmonic on every ball `B ⊆ Q`. -/
theorem KT3_isSuperharmonic_ball {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : Positive.IsSuperharmonic Q p b u)
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤)
    (x : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (hBQ : (euclidBall x R : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) (m : ℝ) :
    Positive.IsSuperharmonic (euclidBall x R) p b (fun y => u y - (m : EReal)) := by
  refine KT3_isSuperharmonic_sub hu hBQ (fun y hy => ?_) m
  rw [(PLaplace.isPreconnected_ball x hR).connectedComponentIn hy]
  exact KT3_exists_finite_point hfin (euclidBall x R).isOpen ⟨y, hy⟩ hBQ

/-- The Wolff lower bound for `u` on balls inside `Q`: `W^μ(x, r) ≤ C (u(x) - m₀)` whenever `B(x,
3r) ⋐ Q` and
`m₀ ≤ u` on `B(x, 3r)`. -/
theorem KT3_wolff_lower {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u) (hμ : Positive.IsRieszMeasure Q b u μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Fin n → ℝ) (r m₀ : ℝ), 0 < r →
      closure (euclidBall x (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      (∀ y ∈ (euclidBall x (3 * r) : Set (Fin n → ℝ)), (m₀ : EReal) ≤ u y) →
      (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r : EReal) ≤
        (C : EReal) * (u x - m₀) := by
  obtain ⟨C, hC, hW⟩ := exists_wolff_le_value p hp hpn ν Λ hν hΛ
  refine ⟨C, hC, fun x r m₀ hr hBQ hm₀ => ?_⟩
  have hBQ' : (euclidBall x (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    subset_closure.trans hBQ
  have h := hW Q b hb hm x r hr hBQ' (fun y => u y - (m₀ : EReal)) _
    (KT3_isSuperharmonic_ball hu hμ.1 x (by linarith) hBQ' m₀)
    (KT3_isRieszMeasure_sub hμ (KT3_isCompact_closure_ball x _) hBQ m₀)
    (fun y hy => (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top m₀))
      (Or.inr (EReal.coe_ne_bot m₀))).2 (hm₀ y hy))
  rwa [KT3_wolff_transfer p _ μ x r fun y hy => show len (y - x) < 3 * r by linarith] at h

/-- The Wolff upper bound for `u` on balls inside `Q`: `u(x) - m₀ ≤ C (inf_{B(x,R)} (u - m₀) +
W^μ(x, 2R))` whenever
`B(x, 3R) ⋐ Q` and `m₀ ≤ u` on `B(x, 3R)`. -/
theorem KT3_wolff_upper {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u) (hμ : Positive.IsRieszMeasure Q b u μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Fin n → ℝ) (R m₀ : ℝ), 0 < R →
      closure (euclidBall x (3 * R) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), (m₀ : EReal) ≤ u y) →
      u x - m₀ ≤ (C : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y - m₀) +
        (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x (2 * R) : EReal)) := by
  obtain ⟨C, hC, hW⟩ := exists_value_le_inf_add_wolff p hp hpn ν Λ hν hΛ
  refine ⟨C, hC, fun x R m₀ hR hBQ hm₀ => ?_⟩
  have hBQ' : (euclidBall x (3 * R) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    subset_closure.trans hBQ
  have h := hW Q b hb hm x R hR hBQ' (fun y => u y - (m₀ : EReal)) _
    (KT3_isSuperharmonic_ball hu hμ.1 x (by linarith) hBQ' m₀)
    (KT3_isRieszMeasure_sub hμ (KT3_isCompact_closure_ball x _) hBQ m₀)
    (fun y hy => (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top m₀))
      (Or.inr (EReal.coe_ne_bot m₀))).2 (hm₀ y hy))
  rwa [KT3_wolff_transfer p _ μ x (2 * R) fun y hy => show len (y - x) < 3 * R by linarith] at h

/-! ### The cutoff of a nonnegative superharmonic witness -/

/-- For a nonnegative superharmonic `w` on an open `B` with gradient `Gw` and `λ > 0`, the
cutoff `Ψ = cut_λ(min(w, 2λ))` on `B` (zero off `B`) is a Borel `W^{1,p}_loc(B)` function with
values in `[0, 1]` and a quasi continuous version (the quasi-continuous truncation representative
theorem for `w`); it vanishes where `w ≤ 5λ/4`,
`Ψ < 1` and `DΨ ≠ 0` only where `w < 2λ`, and `|DΨ| ≤ (2/λ) 1_{λ<w<2λ} |Gw|` a.e. on `B`. -/
theorem KT3_witness_cutoff {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 2 < p)
    (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ) (hb : Positive.StructureOn B p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {w : (Fin n → ℝ) → EReal} (hw : Positive.IsSuperharmonic B p b w)
    (hw0 : ∀ x ∈ (B : Set (Fin n → ℝ)), 0 ≤ w x) {Gw : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGw : MemSobolevLoc B 1 le_rfl (fun x => (w x).toReal) Gw) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (Ψ zΨ : (Fin n → ℝ) → ℝ) (HΨ : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc B p Fact.out Ψ HΨ ∧ Measurable Ψ ∧ (∀ x, 0 ≤ Ψ x) ∧ (∀ x, Ψ x ≤ 1) ∧
      zΨ =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] Ψ ∧
      (∀ D' : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D' : Set (Fin n → ℝ))) →
        closure (D' : Set (Fin n → ℝ)) ⊆ (B : Set (Fin n → ℝ)) →
        IsQuasiContinuousOn p (D' : Set (Fin n → ℝ)) zΨ) ∧
      QuasiEverywhereOn p (B : Set (Fin n → ℝ)) (fun x => zΨ x = Ψ x) ∧
      (∀ x ∈ (B : Set (Fin n → ℝ)), w x ≤ ((5 * lam / 4 : ℝ) : EReal) → Ψ x = 0) ∧
      (∀ x ∈ (B : Set (Fin n → ℝ)), Ψ x < 1 → w x < ((2 * lam : ℝ) : EReal)) ∧
      (∀ x ∈ (B : Set (Fin n → ℝ)), HΨ x ≠ 0 → w x < ((2 * lam : ℝ) : EReal)) ∧
      ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), len (HΨ x) ≤ 2 / lam *
        (if (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal) then len (Gw x) else 0) := by
  classical
  have hp1 : 1 < p := by linarith
  set k : ℝ := 2 * lam with hk
  have hk0 : 0 < k := by positivity
  set c : (Fin n → ℝ) → ℝ := fun x => (min (w x) (k : EReal)).toReal with hc
  set Gk : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if w x < (k : EReal) then Gw x else 0 with hGk
  have hcap : MemSobolevLoc B p Fact.out c Gk :=
    KT3_capJet B p ν Λ b w Gw hp hpn hν hb hm hw hGw k
  have hcut := KT3_cut_lipschitz hlam
  have hjet := lipschitz_comp_locJet hp1.le hcap hcut
  obtain ⟨-, -, hwm, hrep⟩ := (truncationRep_of_superharmonic B p ν Λ b w hp hpn hν hΛ hb hm hw).1
  obtain ⟨z, -, hzae, -, hzqc, hzqe⟩ := hrep k hk0
  set Ψ : (Fin n → ℝ) → ℝ := fun x =>
    if x ∈ (B : Set (Fin n → ℝ)) then KT3_cut lam (c x) else 0 with hΨ
  have hΨB : ∀ x ∈ (B : Set (Fin n → ℝ)), Ψ x = KT3_cut lam (c x) := fun x hx => by
    simp only [hΨ, hx, ↓reduceIte]
  -- values of the cap
  have hcx : ∀ x ∈ (B : Set (Fin n → ℝ)), w x < (k : EReal) → c x = (w x).toReal := by
    intro x hx hlt
    simp only [hc, min_eq_left hlt.le]
  have hcx' : ∀ x, (k : EReal) ≤ w x → c x = k := by
    intro x hge
    simp only [hc, min_eq_right hge, EReal.toReal_coe]
  have hwreal : ∀ x ∈ (B : Set (Fin n → ℝ)), w x < (k : EReal) →
      w x = (((w x).toReal : ℝ) : EReal) := fun x hx hlt =>
    (EReal.coe_toReal (ne_top_of_lt hlt) (ne_bot_of_le_ne_bot (by simp) (hw0 x hx))).symm
  refine ⟨Ψ, fun x => KT3_cut lam (z x), fun x => deriv (KT3_cut lam) (c x) • Gk x,
    ?_, ?_, fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine KT3_memSobolevLoc_congr_fun hjet ?_
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
    rw [hΨB x hx]
    rfl
  · refine measurable_of_restrict_of_restrict_compl B.isOpen.measurableSet ?_ ?_
    · have hm' : Measurable fun y : (B : Set (Fin n → ℝ)) => KT3_cut lam (c y) :=
        hcut.continuous.measurable.comp (measurable_ereal_toReal.comp
          (hwm.min measurable_const))
      have e : Set.domRestrict (B : Set (Fin n → ℝ)) Ψ =
          fun y : (B : Set (Fin n → ℝ)) => KT3_cut lam (c y) :=
        funext fun y => hΨB y y.2
      rw [e]
      exact hm'
    · have e : Set.domRestrict (B : Set (Fin n → ℝ))ᶜ Ψ = fun _ => 0 := by
        funext y
        change Ψ y = 0
        have hy : (y : Fin n → ℝ) ∉ (B : Set (Fin n → ℝ)) := y.2
        simp only [hΨ, hy, ↓reduceIte]
      rw [e]
      exact measurable_const
  · simp only [hΨ]; split_ifs
    · exact KT3_cut_nonneg _ _
    · exact le_rfl
  · simp only [hΨ]; split_ifs
    · exact KT3_cut_le_one _ _
    · exact zero_le_one
  · filter_upwards [hzae, ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
    rw [hΨB x hxB, hx]
  · intro D' hD'c hD'B ε hε
    obtain ⟨G, hGo, hGc, hcont⟩ := hzqc D' hD'c hD'B ε hε
    exact ⟨G, hGo, hGc, hcut.continuous.comp_continuousOn hcont⟩
  · refine KT3_isPolar_mono hp1 ?_ hzqe
    rintro x ⟨hxB, hx⟩
    refine ⟨hxB, fun h => hx ?_⟩
    change KT3_cut lam (z x) = Ψ x
    rw [hΨB x hxB]
    simp only [hc, h, EReal.toReal_coe]
  · intro x hxB hle
    rw [hΨB x hxB]
    refine KT3_cut_eq_zero hlam ?_
    have hlt : w x < (k : EReal) := lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.2 (by linarith))
    rw [hcx x hxB hlt]
    rw [hwreal x hxB hlt] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · intro x hxB h1
    by_contra hge
    rw [not_lt] at hge
    rw [hΨB x hxB, hcx' x hge, KT3_cut_eq_one hlam (by linarith)] at h1
    exact lt_irrefl _ h1
  · intro x hxB hH
    by_contra hge
    rw [not_lt] at hge
    refine hH ?_
    simp only [hGk, not_lt.2 hge, ↓reduceIte, smul_zero]
  · filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hxB
    by_cases hlt : w x < (k : EReal)
    · have hcw := hcx x hxB hlt
      by_cases hband : (lam : EReal) < w x ∧ w x < (k : EReal)
      · simp only [hband, and_self, ↓reduceIte]
        simp only [hGk, hlt, ↓reduceIte]
        rw [PLaplace.len_smul]
        exact mul_le_mul_of_nonneg_right (KT3_abs_deriv_cut_le hlam _) (PLaplace.len_nonneg _)
      · simp only [hband, ↓reduceIte, mul_zero]
        have hd : deriv (KT3_cut lam) (c x) = 0 := by
          refine KT3_deriv_cut_eq_zero hlam ?_
          rw [hcw]
          by_contra hc'
          rw [not_or, not_lt, not_lt] at hc'
          refine hband ⟨?_, hlt⟩
          rw [hwreal x hxB hlt]
          exact EReal.coe_lt_coe_iff.2 (by linarith [hc'.1])
        rw [hd, zero_smul]
        simp [len, dot]
    · have : Gk x = 0 := by simp only [hGk, hlt, ↓reduceIte]
      rw [this, smul_zero]
      have h0 : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
      rw [h0]
      split_ifs
      · exact mul_nonneg (by positivity) (PLaplace.len_nonneg _)
      · rw [mul_zero]

/-- The band energy of the cutoff: if `|DΨ| ≤ (2/λ) 1_S |Gw|` a.e. on `B` and
`ν ∫_{B ∩ S} |Gw|^p ≤ λ M` (the band estimate), then `∫_D |DΨ|^p ≤ (2/λ)^p λ M / ν` on every
`D ⊆ B`. -/
theorem KT3_band_integral {n : ℕ} {B D : Set (Fin n → ℝ)} (hDB : D ⊆ B) {p ν lam : ℝ}
    (hp : 0 < p) (hν : 0 < ν) (hlam : 0 < lam) {HΨ Gw : (Fin n → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin n → ℝ)} [DecidablePred (· ∈ S)]
    (hbound : ∀ᵐ x ∂(volume.restrict B), len (HΨ x) ≤ 2 / lam *
      (if x ∈ S then len (Gw x) else 0))
    {M : ENNReal} (hM : M ≠ ⊤)
    (hband : ENNReal.ofReal ν * ∫⁻ x in S, ENNReal.ofReal (len (Gw x)) ^ p ∂(volume.restrict B) ≤
      ENNReal.ofReal lam * M)
    (hHm : AEStronglyMeasurable HΨ (volume.restrict D)) :
    ∫ x in D, len (HΨ x) ^ p ≤ (2 / lam) ^ p * (lam * M.toReal / ν) := by
  have hc0 : (0 : ℝ) ≤ 2 / lam := by positivity
  set X : ENNReal := ∫⁻ x in S, ENNReal.ofReal (len (Gw x)) ^ p ∂(volume.restrict B) with hX
  have hXle : X ≤ ENNReal.ofReal lam * M / ENNReal.ofReal ν := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hν)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hband
  have hlin : ∫⁻ x in D, ENNReal.ofReal (len (HΨ x) ^ p) ≤
      ENNReal.ofReal ((2 / lam) ^ p) * X := by
    calc ∫⁻ x in D, ENNReal.ofReal (len (HΨ x) ^ p)
        ≤ ∫⁻ x in B, ENNReal.ofReal (len (HΨ x) ^ p) :=
          lintegral_mono' (Measure.restrict_mono hDB le_rfl) le_rfl
      _ ≤ ∫⁻ x in B, ENNReal.ofReal ((2 / lam) ^ p) *
            S.indicator (fun x => ENNReal.ofReal (len (Gw x)) ^ p) x := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbound] with x hx
          by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS, ENNReal.ofReal_rpow_of_nonneg (PLaplace.len_nonneg _)
              hp.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0 _), ← Real.mul_rpow hc0
                  (PLaplace.len_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (PLaplace.len_nonneg _) ?_ hp.le)
            simpa [hxS] using hx
          · rw [Set.indicator_of_notMem hxS, mul_zero]
            have h0 : len (HΨ x) = 0 :=
              le_antisymm (by simpa [hxS] using hx) (PLaplace.len_nonneg _)
            rw [h0, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
      _ = ENNReal.ofReal ((2 / lam) ^ p) *
            ∫⁻ x in B, S.indicator (fun x => ENNReal.ofReal (len (Gw x)) ^ p) x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 / lam) ^ p) * X := by
          gcongr
          exact lintegral_indicator_le _ _
  have hfin : ENNReal.ofReal ((2 / lam) ^ p) * (ENNReal.ofReal lam * M / ENNReal.ofReal ν) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) (by simpa using hν))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
    Real.rpow_nonneg (PLaplace.len_nonneg _) _) ((PLaplace.continuous_len.comp_aestronglyMeasurable
      hHm).aemeasurable.pow_const _).aestronglyMeasurable]
  calc (∫⁻ x in D, ENNReal.ofReal (len (HΨ x) ^ p)).toReal
      ≤ (ENNReal.ofReal ((2 / lam) ^ p) * (ENNReal.ofReal lam * M / ENNReal.ofReal ν)).toReal :=
        ENNReal.toReal_mono hfin (hlin.trans (by gcongr))
    _ = (2 / lam) ^ p * (lam * M.toReal / ν) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hc0 _), ENNReal.toReal_ofReal hlam.le,
          ENNReal.toReal_ofReal hν.le]

end PLaplace.Testing
