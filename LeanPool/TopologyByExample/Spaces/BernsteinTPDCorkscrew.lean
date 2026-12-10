/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# The Bernstein totally path-disconnected corkscrew

We replace the open upper half-plane in the Niemytzki plane with its intersection with the
Bernstein connected set `BernsteinPlane.carrier`, obtaining a subspace
`TopologyByExample.BernsteinTPDCorkscrew.Level` of `Niemytzki` consisting of the `x`-axis
together with `BernsteinPlane.carrier ∩ {y > 0}`.

`Level` inherits Hausdorffness and complete regularity from `Niemytzki`, remains connected,
locally connected, and countably metacompact, while becoming totally path disconnected: its open
upper half embeds into `BernsteinPlane.carrier` and its `x`-axis is closed discrete.

Applying the double Jones construction to `Level` with the Bernstein partition of the `x`-axis
from `BernsteinNiemytzkiCorkscrew` yields a regular, Hausdorff, connected, locally connected,
countably metacompact, totally path disconnected corkscrew `Space` on which every continuous
real-valued function takes the same value at both ideal ends.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped unitInterval Cardinal

namespace TopologyByExample.BernsteinTPDCorkscrew

open BernsteinNiemytzkiCorkscrew (bernstein dense_inter_bernstein dense_inter_compl_bernstein
  bernstein_nonempty compl_bernstein_nonempty)

/-! ### The level space `Level` -/

/-- The subspace of the Niemytzki plane consisting of the `x`-axis together with the points of
`BernsteinPlane.carrier` in the open upper half-plane. -/
abbrev Level : Type :=
  {p : Niemytzki // p.toPlane.2 = 0 ∨ p.toPlane ∈ BernsteinPlane.carrier}

/-- The underlying plane point of a point in `Level`. -/
def toPlane (p : Level) : ℝ × ℝ := p.val.toPlane

/-- Distinct points of `Level` lie over distinct plane points. -/
theorem toPlane_injective : Function.Injective toPlane := fun _ _ h ↦
  Subtype.ext (Niemytzki.toPlane_injective h)

/-- The map `Level → ℝ × ℝ` is continuous. -/
theorem continuous_toPlane : Continuous toPlane :=
  Niemytzki.continuous_toPlane.comp continuous_subtype_val

/-- Every point of `Level` has nonnegative second coordinate. -/
theorem snd_nonneg (p : Level) : 0 ≤ (toPlane p).2 := p.val.snd_nonneg

/-- The point `(x, 0)` on the `x`-axis of `Level`. -/
def axis (x : ℝ) : Level := ⟨Niemytzki.axisPt x, Or.inl (by simp)⟩

/-- `axis` is injective. -/
theorem axis_injective : Function.Injective axis := fun _ _ h ↦
  BernsteinNiemytzkiCorkscrew.axisPt_injective (congrArg Subtype.val h)

@[simp]
theorem toPlane_axis (x : ℝ) : toPlane (axis x) = (x, 0) :=
  Niemytzki.toPlane_axisPt x

/-- Constructor for points of `Level` lying in `BernsteinPlane.carrier` in the closed upper
half-plane. -/
def ofCarrier {q : ℝ × ℝ} (hq0 : 0 ≤ q.2) (hqB : q ∈ BernsteinPlane.carrier) : Level :=
  ⟨Niemytzki.ofPlane q, Or.inr (by rwa [Niemytzki.toPlane_ofPlane hq0])⟩

@[simp]
theorem toPlane_ofCarrier {q : ℝ × ℝ} (hq0 : 0 ≤ q.2) (hqB : q ∈ BernsteinPlane.carrier) :
    toPlane (ofCarrier hq0 hqB) = q :=
  Niemytzki.toPlane_ofPlane hq0

/-- Every subset of the `x`-axis is closed in `Level`. -/
theorem isClosed_axis_image (A : Set ℝ) : IsClosed (axis '' A) := by
  have hpre : ((↑) : Level → Niemytzki) ⁻¹' (Niemytzki.axisPt '' A) = axis '' A := by
    ext p
    constructor
    · rintro ⟨x, hxA, hpx⟩
      exact ⟨x, hxA, Subtype.ext hpx⟩
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨x, hxA, rfl⟩
  rw [← hpre]
  exact (BernsteinNiemytzkiCorkscrew.isClosed_axisPt_image A).preimage continuous_subtype_val

/-- The cardinality of `Level` is the continuum. -/
theorem cardinal_level : #Level = 𝔠 := by
  apply le_antisymm
  · calc #Level ≤ #(ℝ × ℝ) := Cardinal.mk_le_of_injective toPlane_injective
      _ = 𝔠 := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  · calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #Level := Cardinal.mk_le_of_injective axis_injective

/-- The open upper half-plane `{p : Level | 0 < (toPlane p).2}` embeds into `ℝ × ℝ` via
`toPlane`. -/
theorem isEmbedding_toPlane_upper :
    IsEmbedding (fun p : {p : Level // 0 < (toPlane p).2} ↦ toPlane p.val) := by
  let f : {p : Level // 0 < (toPlane p).2} → {q : ℝ × ℝ // 0 < q.2} :=
    fun p ↦ ⟨toPlane p.val, p.property⟩
  have hcomp : Niemytzki.ofUpper ∘ f = fun p ↦ p.val.val := by
    funext p
    exact Niemytzki.toPlane_injective (by
      change (Niemytzki.ofPlane (toPlane p.val)).toPlane = p.val.val.toPlane
      exact Niemytzki.toPlane_ofPlane p.property.le)
  have hf_emb : IsEmbedding f :=
    (Niemytzki.isOpenEmbedding_ofUpper.isEmbedding.of_comp_iff).mp (by
      rw [hcomp]
      exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact (IsEmbedding.subtypeVal (p := fun q : ℝ × ℝ ↦ 0 < q.2)).comp hf_emb

/-- Every open convex subset `O ⊆ {q : ℝ × ℝ | 0 < q.2}` pulls back to a preconnected subset of
`Level`. -/
theorem isPreconnected_preimage_open_convex {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hcO : Convex ℝ O)
    (hpos : ∀ q ∈ O, 0 < q.2) : IsPreconnected (toPlane ⁻¹' O : Set Level) := by
  let U : Set {p : Level // 0 < (toPlane p).2} := {p | toPlane p.val ∈ O}
  have himg_upper : (fun p : {p : Level // 0 < (toPlane p).2} ↦ toPlane p.val) '' U =
      BernsteinPlane.carrier ∩ O := by
    ext q
    constructor
    · rintro ⟨p, hpO, rfl⟩
      refine ⟨?_, hpO⟩
      rcases p.val.property with h0 | hB
      · exact absurd h0 (ne_of_gt p.property)
      · exact hB
    · rintro ⟨hqB, hqO⟩
      have hqpos : 0 < q.2 := hpos q hqO
      refine ⟨⟨ofCarrier hqpos.le hqB, by simpa using hqpos⟩, ?_, toPlane_ofCarrier hqpos.le hqB⟩
      change toPlane (ofCarrier hqpos.le hqB) ∈ O
      rwa [toPlane_ofCarrier hqpos.le hqB]
  have hU_pre : IsPreconnected U := by
    rw [← IsInducing.isPreconnected_image isEmbedding_toPlane_upper.isInducing, himg_upper]
    exact BernsteinPlane.isPreconnected_inter_open_convex hO hcO
  have hval_img : Subtype.val '' U = (toPlane ⁻¹' O : Set Level) := by
    ext p
    constructor
    · rintro ⟨q, hqO, rfl⟩
      exact hqO
    · intro hpO
      exact ⟨⟨p, hpos (toPlane p) hpO⟩, hpO, rfl⟩
  rw [← hval_img]
  exact hU_pre.image Subtype.val continuous_subtype_val.continuousOn

/-- Every open tangent disc `Niemytzki.planeDisc x r` is convex in `ℝ × ℝ`. -/
theorem convex_planeDisc (x r : ℝ) : Convex ℝ (Niemytzki.planeDisc x r) := by
  intro p hp q hq a b ha hb hab
  have hp' : (p.1 - x) ^ 2 + (p.2 - r) ^ 2 < r ^ 2 := by
    change (p.1 - x) ^ 2 + p.2 ^ 2 < 2 * r * p.2 at hp
    nlinarith
  have hq' : (q.1 - x) ^ 2 + (q.2 - r) ^ 2 < r ^ 2 := by
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * r * q.2 at hq
    nlinarith
  have hcomb : a * ((p.1 - x) ^ 2 + (p.2 - r) ^ 2) + b * ((q.1 - x) ^ 2 + (q.2 - r) ^ 2) <
      r ^ 2 := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * ((p.1 - x) ^ 2 + (p.2 - r) ^ 2) < a * r ^ 2 :=
        mul_lt_mul_of_pos_left hp' ha_pos
      have h2 : b * ((q.1 - x) ^ 2 + (q.2 - r) ^ 2) ≤ b * r ^ 2 :=
        mul_le_mul_of_nonneg_left hq'.le hb
      nlinarith
  have hsq1 : (a * p.1 + b * q.1 - x) ^ 2 ≤ a * (p.1 - x) ^ 2 + b * (q.1 - x) ^ 2 := by
    have hid : a * (p.1 - x) ^ 2 + b * (q.1 - x) ^ 2 - (a * p.1 + b * q.1 - x) ^ 2 =
        a * b * (p.1 - q.1) ^ 2 := by
      have hx : a * p.1 + b * q.1 - x = a * (p.1 - x) + b * (q.1 - x) := by
        have := congrArg (· * x) hab
        linarith
      rw [hx]
      calc a * (p.1 - x) ^ 2 + b * (q.1 - x) ^ 2 - (a * (p.1 - x) + b * (q.1 - x)) ^ 2
          = (a + b) * (a * (p.1 - x) ^ 2 + b * (q.1 - x) ^ 2) -
            (a * (p.1 - x) + b * (q.1 - x)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (p.1 - q.1) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (p.1 - q.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hsq2 : (a * p.2 + b * q.2 - r) ^ 2 ≤ a * (p.2 - r) ^ 2 + b * (q.2 - r) ^ 2 := by
    have hid : a * (p.2 - r) ^ 2 + b * (q.2 - r) ^ 2 - (a * p.2 + b * q.2 - r) ^ 2 =
        a * b * (p.2 - q.2) ^ 2 := by
      have hr : a * p.2 + b * q.2 - r = a * (p.2 - r) + b * (q.2 - r) := by
        have := congrArg (· * r) hab
        linarith
      rw [hr]
      calc a * (p.2 - r) ^ 2 + b * (q.2 - r) ^ 2 - (a * (p.2 - r) + b * (q.2 - r)) ^ 2
          = (a + b) * (a * (p.2 - r) ^ 2 + b * (q.2 - r) ^ 2) -
            (a * (p.2 - r) + b * (q.2 - r)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (p.2 - q.2) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (p.2 - q.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  change (a * p.1 + b * q.1 - x) ^ 2 + (a * p.2 + b * q.2) ^ 2 < 2 * r * (a * p.2 + b * q.2)
  nlinarith

/-- Every point on the `x`-axis lies in the closure of every tangent disc around it in `Level`. -/
theorem axis_mem_closure_disc (x : ℝ) {r : ℝ} (hr : 0 < r) :
    axis x ∈ closure (toPlane ⁻¹' Niemytzki.planeDisc x r : Set Level) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_subtype_eq_comap, mem_comap] at hU
  obtain ⟨V, hVnhds, hVU⟩ := hU
  obtain ⟨ρ, hρ, hρV⟩ := (Niemytzki.hasBasis_nhds_axisPt x).mem_iff.mp hVnhds
  let s : ℝ := min r ρ
  have hs : 0 < s := lt_min hr hρ
  have hne : (Niemytzki.planeDisc x s).Nonempty :=
    ⟨(x, s), by change (x - x) ^ 2 + s ^ 2 < 2 * s * s; nlinarith⟩
  obtain ⟨q, hqD, hqB⟩ :=
    BernsteinPlane.dense_carrier.inter_open_nonempty _ (Niemytzki.isOpen_planeDisc x s) hne
  have hq_pos : 0 < q.2 := by
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * s * q.2 at hqD
    nlinarith [sq_nonneg (q.1 - x), sq_nonneg q.2]
  refine ⟨ofCarrier hq_pos.le hqB, hVU ?_, ?_⟩
  · apply hρV
    refine Or.inr ?_
    change toPlane (ofCarrier hq_pos.le hqB) ∈ Niemytzki.planeDisc x ρ
    rw [toPlane_ofCarrier hq_pos.le hqB]
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * ρ * q.2
    have hle : s ≤ ρ := min_le_right _ _
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * s * q.2 at hqD
    nlinarith
  · change toPlane (ofCarrier hq_pos.le hqB) ∈ Niemytzki.planeDisc x r
    rw [toPlane_ofCarrier hq_pos.le hqB]
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * r * q.2
    have hle : s ≤ r := min_le_left _ _
    change (q.1 - x) ^ 2 + q.2 ^ 2 < 2 * s * q.2 at hqD
    nlinarith

/-- `Level` is connected: its open upper half is preconnected and dense. -/
instance connectedSpace_level : ConnectedSpace Level := by
  refine { toNonempty := ⟨axis 0⟩, toPreconnectedSpace := ⟨?_⟩ }
  let U : Set Level := toPlane ⁻¹' {q : ℝ × ℝ | 0 < q.2}
  have hU_pre : IsPreconnected U :=
    isPreconnected_preimage_open_convex (isOpen_lt continuous_const continuous_snd)
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0) fun _ hq ↦ hq
  have hU_dense : univ ⊆ closure U := by
    intro p _
    rcases (snd_nonneg p).eq_or_lt with h0 | hpos
    · have hpax : p = axis (toPlane p).1 := Subtype.ext (Niemytzki.eq_axisPt h0.symm)
      rw [hpax]
      refine closure_mono (fun q hq ↦ ?_) (axis_mem_closure_disc (toPlane p).1 one_pos)
      change ((toPlane q).1 - (toPlane p).1) ^ 2 + (toPlane q).2 ^ 2 <
        2 * 1 * (toPlane q).2 at hq
      change 0 < (toPlane q).2
      nlinarith [sq_nonneg ((toPlane q).1 - (toPlane p).1), sq_nonneg (toPlane q).2]
    · exact subset_closure hpos
  exact hU_pre.subset_closure (subset_univ U) hU_dense

/-- `Level` is locally connected. -/
instance locallyConnectedSpace_level : LocallyConnectedSpace Level := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  rw [nhds_subtype_eq_comap, mem_comap] at hU
  obtain ⟨V, hVnhds, hVU⟩ := hU
  rcases (snd_nonneg p).eq_or_lt with h0 | hpos
  · have hpax : p = axis (toPlane p).1 := Subtype.ext (Niemytzki.eq_axisPt h0.symm)
    rw [hpax] at hVnhds ⊢
    obtain ⟨r, hr, hrV⟩ := (Niemytzki.hasBasis_nhds_axisPt (toPlane p).1).mem_iff.mp hVnhds
    let D : Set Level := toPlane ⁻¹' Niemytzki.planeDisc (toPlane p).1 r
    let W : Set Level := insert (axis (toPlane p).1) D
    have hD_pre : IsPreconnected D :=
      isPreconnected_preimage_open_convex (Niemytzki.isOpen_planeDisc _ _)
        (convex_planeDisc _ _) fun q hq ↦ by
          change (q.1 - (toPlane p).1) ^ 2 + q.2 ^ 2 < 2 * r * q.2 at hq
          nlinarith [sq_nonneg (q.1 - (toPlane p).1), sq_nonneg q.2]
    have hW_pre : IsPreconnected W :=
      hD_pre.subset_closure (subset_insert _ _)
        (insert_subset (axis_mem_closure_disc (toPlane p).1 hr) subset_closure)
    have hW_nhds : W ∈ 𝓝 (axis (toPlane p).1) := by
      rw [nhds_subtype_eq_comap, mem_comap]
      refine ⟨insert (Niemytzki.axisPt (toPlane p).1) (Niemytzki.disc (toPlane p).1 r),
        (Niemytzki.isOpen_insert_disc _ hr).mem_nhds (mem_insert _ _), ?_⟩
      rintro q (hq | hq)
      · exact Or.inl (Subtype.ext hq)
      · exact Or.inr hq
    refine ⟨W, hW_nhds, hW_pre, fun q hq ↦ hVU ?_⟩
    rcases hq with rfl | hq
    · exact hrV (Or.inl rfl)
    · exact hrV (Or.inr hq)
  · have hVplane : Niemytzki.toPlane ⁻¹' (Niemytzki.ofPlane ⁻¹' V) ⊆ V := fun q hq ↦ by
      simpa [Niemytzki.ofPlane_toPlane] using hq
    have hnhds_plane : Niemytzki.ofPlane ⁻¹' V ∈ 𝓝 (toPlane p) :=
      (Niemytzki.continuousAt_ofPlane hpos).preimage_mem_nhds (by
        simpa [toPlane, Niemytzki.ofPlane_toPlane] using hVnhds)
    obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.mp hnhds_plane
    let r : ℝ := min r₀ ((toPlane p).2 / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hpos)
    have hball_pos : ∀ q ∈ Metric.ball (toPlane p) r, 0 < q.2 := fun q hq ↦ by
      have hd : dist q.2 (toPlane p).2 < r :=
        (max_lt_iff.mp (by simpa [Prod.dist_eq] using hq)).2
      rw [Real.dist_eq, abs_lt] at hd
      have hle : r ≤ (toPlane p).2 / 2 := min_le_right _ _
      linarith [hd.1]
    let W : Set Level := toPlane ⁻¹' Metric.ball (toPlane p) r
    have hW_open : IsOpen W := Metric.isOpen_ball.preimage continuous_toPlane
    have hW_pre : IsPreconnected W :=
      isPreconnected_preimage_open_convex Metric.isOpen_ball (convex_ball _ _) hball_pos
    refine ⟨W, hW_open.mem_nhds (Metric.mem_ball_self hr), hW_pre, fun q hq ↦ hVU ?_⟩
    exact hVplane
      (hr₀V (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))))

/-- `Level` is countably metacompact, covered by the closed discrete `x`-axis and the closed
metrizable half-planes `y ≥ 1 / (n + 1)`. -/
theorem countablyMetacompactSpace_level : CountablyMetacompactSpace Level := by
  let C : ℕ → Set Level
    | 0 => {p | (toPlane p).2 = 0}
    | n + 1 => {p | 1 / ((n : ℝ) + 1) ≤ (toPlane p).2}
  have hC_cl : ∀ k, IsClosed (C k) := by
    intro k
    cases k with
    | zero => exact isClosed_eq (continuous_snd.comp continuous_toPlane) continuous_const
    | succ n => exact isClosed_le continuous_const (continuous_snd.comp continuous_toPlane)
  have hC_cov : ⋃ k, C k = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (snd_nonneg p).eq_or_lt with h0 | hpos
    · exact mem_iUnion.mpr ⟨0, h0.symm⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n + 1, hn.le⟩
  have hC_cm : ∀ k, CountablyMetacompactSpace (C k) := by
    intro k
    cases k with
    | zero =>
      have hdisc : DiscreteTopology (C 0) := by
        rw [discreteTopology_iff_isOpen_singleton]
        rintro ⟨p, hp0⟩
        have hcl : IsClosed (axis '' ({(toPlane p).1}ᶜ : Set ℝ)) := isClosed_axis_image _
        have hpre : (Subtype.val : C 0 → Level) ⁻¹' (axis '' ({(toPlane p).1}ᶜ : Set ℝ))ᶜ =
            {⟨p, hp0⟩} := by
          ext ⟨q, hq0⟩
          simp only [mem_preimage, mem_compl_iff, mem_image, mem_singleton_iff, Subtype.mk.injEq]
          constructor
          · intro hnot
            apply toPlane_injective
            apply Prod.ext
            · by_contra hne
              exact hnot ⟨(toPlane q).1, hne, Subtype.ext (Niemytzki.eq_axisPt hq0).symm⟩
            · exact hq0.trans hp0.symm
          · rintro rfl ⟨x, hne, hxeq⟩
            exact hne (congrArg (fun z : Level ↦ (toPlane z).1) hxeq)
        rw [← hpre]
        exact hcl.isOpen_compl.preimage continuous_subtype_val
      refine ⟨fun U _ _ hU ↦ ?_⟩
      refine ⟨range (fun x : C 0 ↦ ({x} : Set (C 0))), ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩; exact isOpen_discrete _
      · exact eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩
      · intro x
        refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
        refine (Set.finite_singleton ({x} : Set (C 0))).subset ?_
        rintro _ ⟨⟨_, ⟨y, rfl⟩⟩, hxy, rfl⟩
        rw [mem_singleton_iff.mp hxy]
        rfl
      · rintro _ ⟨x, rfl⟩
        obtain ⟨u, huU, hxu⟩ := mem_sUnion.mp (hU ▸ mem_univ x)
        exact ⟨u, huU, singleton_subset_iff.mpr hxu⟩
    | succ n =>
      let f : C (n + 1) → {p : Level // 0 < (toPlane p).2} :=
        fun p ↦ ⟨p.val, lt_of_lt_of_le (by positivity) p.property⟩
      have hf : IsEmbedding f :=
        (IsEmbedding.subtypeVal.of_comp_iff (f := f)).mp IsEmbedding.subtypeVal
      have hf_emb : IsEmbedding (fun p : C (n + 1) ↦ toPlane p.val) :=
        isEmbedding_toPlane_upper.comp hf
      let _ : MetricSpace (C (n + 1)) := hf_emb.comapMetricSpace (fun p : C (n + 1) ↦ toPlane p.val)
      infer_instance
  exact countablyMetacompactSpace_of_countable_closed_cover C hC_cl hC_cov hC_cm

/-- The open upper half of `Level` is totally path disconnected, embedding continuously into
`BernsteinPlane.carrier`. -/
theorem totallyPathDisconnectedSpace_upper :
    TotallyPathDisconnectedSpace {p : Level // 0 < (toPlane p).2} := by
  let f : {p : Level // 0 < (toPlane p).2} → BernsteinPlane.carrier :=
    fun p ↦ ⟨toPlane p.val, p.val.property.resolve_left (ne_of_gt p.property)⟩
  have hf_cont : Continuous f :=
    (continuous_toPlane.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (toPlane_injective (congrArg (fun z : BernsteinPlane.carrier ↦ z.val) h))
  refine ⟨fun x y ⟨γ⟩ ↦ hf_inj ?_⟩
  exact BernsteinPlane.totally_path_disconnected.eq_of_joined _ _ ⟨γ.map hf_cont⟩

/-! ### Baire propagation on `Level` -/

/-- If a continuous real function on `Level` is bounded above by `a` on a Euclidean-dense subset of
the `x`-axis, then the set of axis points where it stays at most `a` contains a countable
intersection of dense open subsets of `ℝ`. -/
theorem exists_dense_open_iInter_le (g : C(Level, ℝ)) (a : ℝ) {S : Set ℝ} (hS : Dense S)
    (hSa : ∀ x ∈ S, g (axis x) ≤ a) :
    ∃ U : ℕ → Set ℝ, (∀ k, IsOpen (U k) ∧ Dense (U k)) ∧
      (⋂ k, U k) ⊆ {x : ℝ | g (axis x) ≤ a} := by
  let E (m k : ℕ) : Set ℝ :=
    {x : ℝ | ∀ p : Level, p.val ∈ Niemytzki.disc x (1 / ((k : ℝ) + 1)) →
      a + 1 / ((m : ℝ) + 1) < g p}
  have hcover : ∀ x : ℝ, a < g (axis x) → ∃ m k, x ∈ E m k := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    have hga : a + 1 / ((m : ℝ) + 1) < g (axis x) := by linarith
    have hnhds : g ⁻¹' Ioi (a + 1 / ((m : ℝ) + 1)) ∈ 𝓝 (axis x) :=
      (isOpen_Ioi.preimage g.continuous).mem_nhds hga
    rw [nhds_subtype_eq_comap, mem_comap] at hnhds
    obtain ⟨V, hVnhds, hVsub⟩ := hnhds
    obtain ⟨r, hr, hrsub⟩ := (Niemytzki.hasBasis_nhds_axisPt x).mem_iff.mp hVnhds
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    exact ⟨m, k, fun p hp ↦ hVsub (hrsub (Or.inr (Niemytzki.disc_mono hk.le hp)))⟩
  have hdense (m k : ℕ) : Dense (closure (E m k))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    apply eq_empty_of_forall_notMem
    intro x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let u := x₀ - ε
    let v := x₀ + ε
    have huv_sub : Ioo u v ⊆ closure (E m k) := by
      intro x hx
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, show u = x₀ - ε from rfl],
        by linarith [hx.2, show v = x₀ + ε from rfl]⟩
    let u' := (2 * u + v) / 3
    let v' := (u + 2 * v) / 3
    have hu_lt : u < u' := by dsimp only [u', u, v]; linarith
    have hv_lt : v' < v := by dsimp only [v', u, v]; linarith
    have hu'v' : u' < v' := by dsimp only [u', v', u, v]; linarith
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by dsimp only [r]; positivity
    have hstrip : ∀ p : Level, (toPlane p).1 ∈ Ioo u' v' →
        0 < (toPlane p).2 → (toPlane p).2 < r → a + 1 / ((m : ℝ) + 1) < g p := by
      intro p hpx hpy0 hpyr
      have hpx_uv : (toPlane p).1 ∈ Ioo u v := ⟨hu_lt.trans hpx.1, hpx.2.trans hv_lt⟩
      let δ := min (min ((toPlane p).1 - u) (v - (toPlane p).1)) (min 1 (r * (toPlane p).2 / 2))
      have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hpx_uv.1) (sub_pos.mpr hpx_uv.2))
        (lt_min zero_lt_one (by positivity))
      obtain ⟨x, hxE, hxd⟩ := Metric.mem_closure_iff.mp (huv_sub hpx_uv) δ hδ
      rw [Real.dist_eq] at hxd
      have habs1 : |(toPlane p).1 - x| ≤ 1 :=
        hxd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have habs2 : |(toPlane p).1 - x| < r * (toPlane p).2 / 2 :=
        hxd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hsq : ((toPlane p).1 - x) ^ 2 < r * (toPlane p).2 := by
        rw [← sq_abs]
        have hnn : 0 ≤ |(toPlane p).1 - x| := abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left habs1 hnn]
      have hdisc : p.val ∈ Niemytzki.disc x r := by
        change ((toPlane p).1 - x) ^ 2 + (toPlane p).2 ^ 2 < 2 * r * (toPlane p).2
        nlinarith
      exact hxE p hdisc
    obtain ⟨s, hsI, hsS⟩ := hS.inter_open_nonempty (Ioo u' v') isOpen_Ioo
      ⟨(u' + v') / 2, by linarith, by linarith⟩
    have hgs : g (axis s) < a + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [hSa s hsS]
    have hnhds : g ⁻¹' Iio (a + 1 / ((m : ℝ) + 1)) ∈ 𝓝 (axis s) :=
      (isOpen_Iio.preimage g.continuous).mem_nhds hgs
    rw [nhds_subtype_eq_comap, mem_comap] at hnhds
    obtain ⟨V, hVnhds, hVsub⟩ := hnhds
    obtain ⟨ρ, hρ, hρsub⟩ := (Niemytzki.hasBasis_nhds_axisPt s).mem_iff.mp hVnhds
    let t := min (r / 2) ρ
    have ht0 : 0 < t := lt_min (half_pos hr) hρ
    have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have ht2ρ : t < 2 * ρ := (min_le_right _ _).trans_lt (by linarith)
    let W : Set (ℝ × ℝ) := (Ioo u' v' ×ˢ Ioo 0 r) ∩ Niemytzki.planeDisc s ρ
    have hW_open : IsOpen W :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (Niemytzki.isOpen_planeDisc s ρ)
    have hW_ne : W.Nonempty := ⟨(s, t), ⟨hsI, ht0, htr⟩, by
      change (s - s) ^ 2 + t ^ 2 < 2 * ρ * t; nlinarith⟩
    obtain ⟨q, ⟨⟨hqx, hqy0, hqyr⟩, hqdisc⟩, hqB⟩ :=
      BernsteinPlane.dense_carrier.inter_open_nonempty W hW_open hW_ne
    let p : Level := ofCarrier hqy0.le hqB
    have hgt : a + 1 / ((m : ℝ) + 1) < g p := by
      apply hstrip p
      · simpa [p] using hqx
      · simpa [p] using hqy0
      · simpa [p] using hqyr
    have hlt : g p < a + 1 / ((m : ℝ) + 1) := by
      apply hVsub
      apply hρsub
      refine Or.inr ?_
      change toPlane p ∈ Niemytzki.planeDisc s ρ
      simpa [p] using hqdisc
    linarith
  refine ⟨fun n ↦ (closure (E (Nat.unpair n).1 (Nat.unpair n).2))ᶜ,
    fun n ↦ ⟨isClosed_closure.isOpen_compl, hdense _ _⟩, fun x hx ↦ ?_⟩
  by_contra hlt
  have hgt : a < g (axis x) := not_le.mp hlt
  obtain ⟨m, k, hmk⟩ := hcover x hgt
  have hmem := mem_iInter.mp hx (Nat.pair m k)
  rw [Nat.unpair_pair] at hmem
  exact hmem (subset_closure hmk)

/-! ### The double Jones corkscrew over `Level` -/

/-- The alternating gluing data on `Level`, gluing along the Bernstein partition of the `x`-axis. -/
def gluing : DoubleJones.Data Level where
  H := axis '' bernstein
  K := axis '' bernsteinᶜ
  closedH := isClosed_axis_image bernstein
  closedK := isClosed_axis_image bernsteinᶜ
  disjoint := disjoint_left.mpr fun _ ⟨_, hx, hpx⟩ ⟨_, hy, hpy⟩ ↦
    hy (axis_injective (hpy.trans hpx.symm) ▸ hx)

private theorem gluing_H_nonempty : gluing.H.Nonempty := bernstein_nonempty.image _

private theorem gluing_K_nonempty : gluing.K.Nonempty := compl_bernstein_nonempty.image _

/-- The Bernstein totally path-disconnected corkscrew. -/
abbrev Space := DoubleJones.Space gluing

instance : Nontrivial Space := ⟨⟨.neg, .pos, by intro h; cases h⟩⟩

/-- Points of `Level` with positive second coordinate do not lie in either gluing locus. -/
theorem slot_of_pos_snd (n : ℤ) {p : Level} (hp : 0 < (toPlane p).2) :
    gluing.slot n p = n := by
  have hH : p ∉ gluing.H := by
    rintro ⟨x, -, rfl⟩
    simp at hp
  have hK : p ∉ gluing.K := by
    rintro ⟨x, -, rfl⟩
    simp at hp
  simp [DoubleJones.Data.slot, hH, hK]

/-! ### Ideal end coincidence -/

private theorem ideal_values_le (f : C(Space, ℝ)) : f .pos ≤ f .neg := by
  by_contra hlt
  have hgt : f .neg < f .pos := not_le.mp hlt
  let c : ℝ := (f .neg + f .pos) / 2
  have hneg : f .neg < c := by dsimp only [c]; linarith
  have hpos : c < f .pos := by dsimp only [c]; linarith
  obtain ⟨N₁, hN₁⟩ := (gluing.isOpen_iff.mp (isOpen_Iio.preimage f.continuous)).2.1 hneg
  obtain ⟨N₂, hN₂⟩ := (gluing.isOpen_iff.mp (isOpen_Ioi.preimage f.continuous)).2.2 hpos
  have hind : ∀ k : ℕ, ∃ U : ℕ → Set ℝ, (∀ j, IsOpen (U j) ∧ Dense (U j)) ∧
      (⋂ j, U j) ⊆ {x : ℝ | f (gluing.chart (N₁ + k) (axis x)) ≤ c} := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ univ, fun _ ↦ ⟨isOpen_univ, dense_univ⟩, fun x _ ↦ ?_⟩
      simpa using (hN₁ N₁ le_rfl (axis x)).le
    | succ k ih =>
      obtain ⟨U, hU, hUsub⟩ := ih
      let g : C(Level, ℝ) :=
        ⟨fun p ↦ f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) p),
          f.continuous.comp (gluing.continuous_chart _)⟩
      have hsucc : N₁ + ((k + 1 : ℕ) : ℤ) = (N₁ + k) + 1 := by omega
      by_cases hp : (N₁ + (k : ℤ)) % 2 = 0
      · refine exists_dense_open_iInter_le g c (dense_inter_bernstein hU) fun x ⟨hxU, hxB⟩ ↦ ?_
        change f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) (axis x)) ≤ c
        rw [hsucc, ← gluing.chart_add_one_of_even hp ⟨x, hxB, rfl⟩]
        exact hUsub hxU
      · refine exists_dense_open_iInter_le g c (dense_inter_compl_bernstein hU)
          fun x ⟨hxU, hxB⟩ ↦ ?_
        change f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) (axis x)) ≤ c
        rw [hsucc, ← gluing.chart_add_one_of_odd hp ⟨x, hxB, rfl⟩]
        exact hUsub hxU
  let k : ℕ := Int.toNat (N₂ - N₁)
  have hk : N₂ ≤ N₁ + k := by omega
  obtain ⟨U, hU, hUsub⟩ := hind k
  obtain ⟨x, hxU, -⟩ := (dense_inter_bernstein hU).nonempty
  have hle : f (gluing.chart (N₁ + k) (axis x)) ≤ c := hUsub hxU
  have hgt2 : c < f (gluing.chart (N₁ + k) (axis x)) := hN₂ _ hk _
  linarith

/-- Every continuous real-valued function on `Space` takes the same value at both ideal ends. -/
theorem ideal_values_eq (f : C(Space, ℝ)) : f .neg = f .pos := by
  have h1 := ideal_values_le f
  have h2 := ideal_values_le ⟨fun x ↦ -f x, f.continuous.neg⟩
  change -f .pos ≤ -f .neg at h2
  linarith

/-! ### Topological properties of `Space` -/

/-- `Space` is regular. -/
theorem regularSpace : RegularSpace Space := inferInstance

/-- `Space` is Hausdorff. -/
theorem t2Space : T2Space Space := inferInstance

/-- `Space` is connected. -/
theorem connectedSpace : ConnectedSpace Space :=
  gluing.connectedSpace gluing_H_nonempty gluing_K_nonempty

/-- `Space` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Space :=
  gluing.locallyConnectedSpace gluing_H_nonempty gluing_K_nonempty

/-- `Space` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let _ : CountablyMetacompactSpace Level := countablyMetacompactSpace_level
  exact gluing.countablyMetacompactSpace

/-- `Space` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace Space := by
  let posLevel : Set Level := {p | 0 < (toPlane p).2}
  have hposLevel_open : IsOpen posLevel :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_toPlane)
  have hposLevel_disjH : Disjoint posLevel gluing.H := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, rfl⟩
    simp [posLevel] at hp
  have hposLevel_disjK : Disjoint posLevel gluing.K := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, rfl⟩
    simp [posLevel] at hp
  let posSlice (n : ℤ) : Set Space := gluing.chart n '' posLevel
  have hposSlice_open (n : ℤ) : IsOpen (posSlice n) :=
    gluing.isOpen_chart_image hposLevel_open hposLevel_disjH hposLevel_disjK n
  let PosUnion : Set Space := ⋃ n : ℤ, posSlice n
  refine ⟨fun x y ⟨γ⟩ ↦ ?_⟩
  by_cases hpos : ∃ t₀ : unitInterval, γ t₀ ∈ PosUnion
  · obtain ⟨t₀, ht₀⟩ := hpos
    obtain ⟨n, ht₀n⟩ := mem_iUnion.mp ht₀
    let S : Set unitInterval := {t | γ t = γ t₀}
    have hS_cl : IsClosed S := isClosed_singleton.preimage γ.continuous
    have hS_op : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro t ht
      have htn : γ t ∈ posSlice n := ht ▸ ht₀n
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp ((hposSlice_open n).preimage γ.continuous) t htn
      refine ⟨ε, hε, fun s hs ↦ ?_⟩
      let seg (u : unitInterval) : unitInterval :=
        ⟨(1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s : ℝ),
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one u)) (unitInterval.nonneg t))
            (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg s)),
          by nlinarith [unitInterval.nonneg u, unitInterval.le_one u,
            unitInterval.le_one t, unitInterval.le_one s]⟩
      have hseg_in (u : unitInterval) : seg u ∈ Metric.ball t ε := by
        change dist (seg u : ℝ) (t : ℝ) < ε
        have hs' : dist (s : ℝ) (t : ℝ) < ε := hs
        rw [Real.dist_eq] at hs' ⊢
        have hdiff : (seg u : ℝ) - (t : ℝ) = (u : ℝ) * ((s : ℝ) - (t : ℝ)) := by
          dsimp [seg]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (unitInterval.nonneg u)]
        nlinarith [unitInterval.le_one u, abs_nonneg ((s : ℝ) - (t : ℝ))]
      have hseg_cont : Continuous seg :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
      have hchart_emb : IsEmbedding (gluing.chart n ∘ Subtype.val :
          {p : Level // 0 < (toPlane p).2} → Space) :=
        (gluing.closedEmbedding_chart n).isEmbedding.comp IsEmbedding.subtypeVal
      have hrange_eq : range (gluing.chart n ∘ Subtype.val :
          {p : Level // 0 < (toPlane p).2} → Space) = posSlice n := by
        ext z
        simp [posSlice, posLevel]
      have hTPD_slice : TotallyPathDisconnectedSpace (posSlice n) := by
        let e : {p : Level // 0 < (toPlane p).2} ≃ₜ posSlice n :=
          hchart_emb.toHomeomorph.trans (Homeomorph.setCongr hrange_eq)
        refine ⟨fun a b ⟨δ⟩ ↦ ?_⟩
        exact e.symm.injective (totallyPathDisconnectedSpace_upper.eq_of_joined _ _
          ⟨δ.map e.symm.continuous⟩)
      let δ : Path (⟨γ t, htn⟩ : posSlice n) ⟨γ s, hball hs⟩ :=
        { toFun := fun u ↦ ⟨γ (seg u), hball (hseg_in u)⟩
          continuous_toFun := (γ.continuous.comp hseg_cont).subtype_mk _
          source' := Subtype.ext (by
            change γ (seg 0) = γ t
            have h0 : seg 0 = t := Subtype.ext (by simp [seg])
            rw [h0])
          target' := Subtype.ext (by
            change γ (seg 1) = γ s
            have h1 : seg 1 = s := Subtype.ext (by simp [seg])
            rw [h1]) }
      have heq := congrArg Subtype.val (hTPD_slice.eq_of_joined _ _ ⟨δ⟩)
      exact heq.symm.trans ht
    have huniv : S = univ := IsClopen.eq_univ ⟨hS_cl, hS_op⟩ ⟨t₀, rfl⟩
    have h0 : γ 0 = γ t₀ := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
    have h1 : γ 1 = γ t₀ := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
    rw [γ.source] at h0
    rw [γ.target] at h1
    exact h0.trans h1.symm
  · push Not at hpos
    by_cases hord : ∃ t₀ : unitInterval, γ t₀ ≠ .neg ∧ γ t₀ ≠ .pos
    · obtain ⟨t₀, ht₀_neg, ht₀_pos⟩ := hord
      obtain ⟨k, p, hγt₀⟩ : ∃ k p, γ t₀ = .point k p := by
        cases h : γ t₀ with
        | neg => exact (ht₀_neg h).elim
        | pos => exact (ht₀_pos h).elim
        | point k p => exact ⟨k, p, rfl⟩
      let V : Set Space := insert (.point k p) PosUnion
      have hV_open : IsOpen V := by
        apply gluing.isOpen_iff.mpr
        refine ⟨fun n ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have hpre : gluing.chart n ⁻¹' V =
              (if gluing.slot n p = k then {p} else ∅) ∪ posLevel := by
            ext q
            constructor
            · rintro (heq | hmem)
              · left
                obtain ⟨hs, hqp⟩ := DoubleJones.Space.point.inj heq
                rw [hqp] at hs ⊢
                simp [hs]
              · right
                obtain ⟨m, r, hr, hrq⟩ := mem_iUnion.mp hmem
                obtain ⟨-, hrq'⟩ := DoubleJones.Space.point.inj hrq
                exact hrq' ▸ hr
            · rintro (hq | hq)
              · left
                split_ifs at hq with hslot
                · rw [mem_singleton_iff.mp hq]
                  change DoubleJones.Space.point (gluing.slot n p) p = .point k p
                  rw [hslot]
                · exact hq.elim
              · exact Or.inr (mem_iUnion.mpr ⟨n, q, hq, rfl⟩)
          rw [hpre]
          split_ifs with hslot
          · have hcompl : ({p} ∪ posLevel : Set Level)ᶜ =
                axis '' {x : ℝ | axis x ≠ p} := by
              ext q
              simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_image, mem_ofPred_eq,
                posLevel, not_or, not_lt]
              constructor
              · rintro ⟨hqne, hqle⟩
                have hq0 : (toPlane q).2 = 0 := le_antisymm hqle (snd_nonneg q)
                have hqax : axis (toPlane q).1 = q := Subtype.ext (Niemytzki.eq_axisPt hq0).symm
                exact ⟨(toPlane q).1, hqax.symm ▸ hqne, hqax⟩
              · rintro ⟨x, hne, rfl⟩
                exact ⟨hne, by simp⟩
            rw [← isClosed_compl_iff, hcompl]
            exact isClosed_axis_image _
          · rw [empty_union]
            exact hposLevel_open
        · rcases h with h | h
          · cases h
          · obtain ⟨m, q, -, hq⟩ := mem_iUnion.mp h
            cases hq
        · rcases h with h | h
          · cases h
          · obtain ⟨m, q, -, hq⟩ := mem_iUnion.mp h
            cases hq
      have hpre_V : γ ⁻¹' V = {t : unitInterval | γ t = γ t₀} := by
        ext t
        simp only [mem_preimage, mem_ofPred_eq, V, mem_insert_iff, hγt₀]
        exact ⟨fun h ↦ h.resolve_right (hpos t), fun h ↦ Or.inl h⟩
      let S : Set unitInterval := {t | γ t = γ t₀}
      have hS_clopen : IsClopen S :=
        ⟨isClosed_singleton.preimage γ.continuous, by
          change IsOpen {t : unitInterval | γ t = γ t₀}
          rw [← hpre_V]
          exact hV_open.preimage γ.continuous⟩
      have huniv : S = univ := hS_clopen.eq_univ ⟨t₀, rfl⟩
      have h0 : γ 0 = γ t₀ := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
      have h1 : γ 1 = γ t₀ := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
      rw [γ.source] at h0
      rw [γ.target] at h1
      exact h0.trans h1.symm
    · push Not at hord
      have hall : ∀ t : unitInterval, γ t = .neg ∨ γ t = .pos := fun t ↦ by
        by_cases hneg : γ t = .neg
        · exact Or.inl hneg
        · exact Or.inr (hord t hneg)
      let S : Set unitInterval := {t | γ t = .neg}
      have hcompl : Sᶜ = {t : unitInterval | γ t = .pos} := by
        ext t
        constructor
        · intro h
          exact (hall t).resolve_left h
        · intro h hneg
          have h1 : γ t = .pos := h
          have h2 : γ t = .neg := hneg
          rw [h2] at h1
          cases h1
      have hclopen : IsClopen S :=
        ⟨isClosed_singleton.preimage γ.continuous, by
          rw [← isClosed_compl_iff, hcompl]
          exact isClosed_singleton.preimage γ.continuous⟩
      rcases isClopen_iff.mp hclopen with hemp | huniv
      · have h0 : γ 0 = .pos := (hall 0).resolve_left (fun h ↦ by
          have : (0 : unitInterval) ∈ (∅ : Set unitInterval) := hemp ▸ h
          exact this)
        have h1 : γ 1 = .pos := (hall 1).resolve_left (fun h ↦ by
          have : (1 : unitInterval) ∈ (∅ : Set unitInterval) := hemp ▸ h
          exact this)
        rw [γ.source] at h0
        rw [γ.target] at h1
        exact h0.trans h1.symm
      · have h0 : γ 0 = .neg := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
        have h1 : γ 1 = .neg := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
        rw [γ.source] at h0
        rw [γ.target] at h1
        exact h0.trans h1.symm

end TopologyByExample.BernsteinTPDCorkscrew
