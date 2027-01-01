/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.NearRatio
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom
public import LeanPool.MandelbrotLocalConnectivity.CenterHeights
public import LeanPool.MandelbrotLocalConnectivity.CenterArc
public import LeanPool.MandelbrotLocalConnectivity.FirstStep

/-! # [Jas26b, Section 9]: shortening paths at a center

Main results: `lemma_9_3a`, `lemma_9_3b`, `lemma_9_3c`, `Dyn.lemma_9_4`, `Dyn.proposition_9_5`.

**Conventions.** The based disk at a vertex is `ℍ` with base point `o = i`; the coordinate of the
disk is `ycay o`. The metric of `ℍ` is the metric
of curvature `-1` of the paper, so the length in `X = ℂ \ W` of a path is the variation of its
lift. `Φ i` is the lift to the based disk
at the vertex of `D_i` of `z ↦ b_i^{-1}(e(z))`; internal modulus `1/2` is the height `sh = log 2 /
2π`. The condition "homotopic in `X` with fixed
ends to the path of the pair" is expressed by the ends of the lifts (`Dyn.len`).

**Quantifiers.** The constants depend only on the constant `C` of the data at the center (Section
6, Lemma 6.1(a)) and on `C₈`, the constant of
(8.1). They are chosen before the component, `k`, `n`, `L`, `K` and `τ`.

**Hypotheses.**
* ACCEPTED: `Near.Schottky`, `FinOrb.GaussBonnet` (hypotheses of the theorems).
* ACCEPTED: the fields of `Dyn` without a label (coverings, Böttcher coordinates, external rays).
* NEW: the fields of `Center.Data` so labelled in `MLC/Center.lean`; `Dyn.p_per`, `Dyn.vertex`,
  `Dyn.Φ_zero` (Lemma 5.2(a), (b), qualitative);
  `Dyn.sep` (Lemma 6.1(a)); `Dyn.Sectors` (first sentence of the proof of Lemma 9.3, qualitative);
  `Eq81`, which is (8.1).

**Not done.** No instance of `Dyn` is constructed, so it is not proved here that the hypotheses
are satisfiable. `Eq81` is not deduced from
`lemma_8_2` in `MLC/Delay.lean`.

Lemma 6.8 and Lemma 6.9(a), (b) are proved in `MLC/CenterHeights.lean` and `MLC/CenterArc.lean`;
Lemma 6.9(c), (d) is not used.

**Proved here and not assumed:** the existence and uniqueness of the lifted path of a pair, the
image of a pair, the relation of the lifted
paths under the inverse lifts and deck transformations, "short loops", the agreement of the local
inverses, all estimates.

**Differences from the proofs of the paper.** "Short loops" uses winding numbers (`closed_lift`)
and no polygons. (9.3) is replaced by `area_lower`
and a count of separated points (`one_index`). In Proposition 9.5(b) heights on the geodesic are
bounded by a power of `K`, and not by `C (1 + K)`, which
suffices since `τ ≥ B₀ log (2K)`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real UpperHalfPlane ComplexConjugate ENNReal MatrixGroups

namespace MLC.Short
open MLC.FinOrb

/-! ## Plane topology: a loop all of whose subloops have winding number zero -/

/-- A bump homeomorphism. -/
lemma bump_homeo {a b : ℂ} {r : ℝ} (hb : b ∈ ball a r) :
    ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ ball a r, h x = x :=
  by
  have hr : 0 < r := pos_of_mem_ball hb
  have hd : ‖b - a‖ < r := mem_ball_iff_norm.1 hb
  set c : NNReal := ⟨‖b - a‖ / r, by positivity⟩ with hc
  set f : ℂ → ℂ := fun x => x + (max 0 (1 - ‖x - a‖ / r) : ℝ) * (b - a) with hf
  have h1 :
    ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ
      c :=
    by
    intro x _ y _
    have e :
      f x - f y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        ((max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r) : ℝ) : ℂ) * (b - a) :=
      by simp [hf]; ring
    rw [e, norm_mul, norm_real, Real.norm_eq_abs]
    have h2 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r :=
      by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      · have : (1 - ‖x - a‖ / r) - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r := by ring
        rw [this, abs_div, abs_of_pos hr]
        gcongr
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [sub_sub_sub_cancel_right, norm_sub_rev]
    calc
      _ ≤ ‖x - y‖ / r * ‖b - a‖ := by gcongr
      _ = _ := by rw [hc]; change _ = ‖b - a‖ / r * ‖x - y‖; ring
  have h3 : c < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ :=
    by
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by ext; simp
    rw [this, inv_one, ← NNReal.coe_lt_coe]
    change ‖b - a‖ / r < 1
    rwa [div_lt_one hr]
  refine ⟨h1.toHomeomorph f (Or.inr h3), ?_, fun x hx => ?_⟩
  · change f a = b; simp [hf]
  · change f x = x
    have : 1 ≤ ‖x - a‖ / r := by
      rw [one_le_div hr]; rw [mem_ball_iff_norm, not_lt] at hx; exact hx
    simp only [hf]; rw [max_eq_left (by linarith)]; simp

/--
Points of a connected open set can be exchanged by homeomorphisms that fix the complement.
-/
lemma homogeneous {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {a b : ℂ} (ha : a ∈ U)
    (hb : b ∈ U) : ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ U, h x = x :=
  by
  refine
    hc.induction₂' (fun a b => ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ U, h x = x) (fun x hx => ?_)
      (fun x y z _ _ _ => ?_) ha hb
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hr)] with y hy
    obtain ⟨h, h1, h2⟩ := bump_homeo hy
    exact
      ⟨⟨h, h1, fun z hz => h2 z fun hz' => hz (hrU hz')⟩, h.symm, by
        rw [← h1, h.symm_apply_apply], fun z hz => by
        rw [h.symm_apply_eq, h2 z fun hz' => hz (hrU hz')]⟩
  · rintro ⟨h, h1, h2⟩ ⟨k, k1, k2⟩
    exact ⟨h.trans k, by simp [h1, k1], fun w hw => by simp [h2 w hw, k2 w hw]⟩

lemma isPreconnected_punctured (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball a r \ { a }) :=
  by
  have h1 :=
    (isConnected_ball_diff {0} hr).isPreconnected.image (fun x => x + a) (by fun_prop)
  convert h1 using 1
  ext x
  simp only [Set.mem_sdiff, mem_ball_iff_norm, mem_singleton_iff, Finset.coe_singleton,
    mem_image, sub_zero]
  exact ⟨fun h => ⟨x - a, ⟨h.1, sub_ne_zero.2 h.2⟩, by ring⟩, by
    rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    simpa using ⟨h1, h2⟩⟩

lemma isPreconnected_sdiff_singleton {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (a : ℂ) : IsPreconnected (V \ { a }) :=
  by
  by_cases ha : a ∈ V
  swap; · rwa [sdiff_singleton_eq_self ha]
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV a ha
  rw [isPreconnected_iff_subset_of_disjoint]
    -- the punctured disk lies in one of the two sets
  have key :
    ∀ u v : Set ℂ,
      IsOpen u →
        IsOpen v →
          V \ { a } ⊆ u ∪ v →
            (V \ { a }) ∩ (u ∩ v) = ∅ → ball a r \ { a } ⊆ u → V \ { a } ⊆ u :=
    by
    intro u v hu hv h1 h2 h3
    have h4 :=
      isPreconnected_iff_subset_of_disjoint.1 hVc (u ∪ ball a r) (v \ { a })
        (hu.union isOpen_ball) (hv.sdiff isClosed_singleton) (fun x hx => ?_) ?_
    · rcases h4 with h4 | h4
      · intro x hx
        rcases h4 hx.1 with h5 | h5
        · exact h5
        · exact h3 ⟨h5, hx.2⟩
      · exact absurd rfl (h4 ha).2
    · by_cases hxa : x = a
      · exact Or.inl (Or.inr (hxa ▸ mem_ball_self hr))
      · rcases h1 ⟨hx, hxa⟩ with h5 | h5
        · exact Or.inl (Or.inl h5)
        · exact Or.inr ⟨h5, hxa⟩
    · rw [eq_empty_iff_forall_notMem] at h2 ⊢
      rintro x ⟨hx, h5, h6, h7⟩
      refine h2 x ⟨⟨hx, h7⟩, ?_, h6⟩
      rcases h5 with h5 | h5
      · exact h5
      · exact h3 ⟨h5, h7⟩
  intro u v hu hv h1 h2
  have h3 : ball a r \ { a } ⊆ V \ { a } := sdiff_subset_sdiff_left hrV
  rcases
    isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_punctured a hr) u v hu hv
      (h3.trans h1) (eq_empty_of_subset (inter_subset_inter_left _ h3) h2) with
    h4 | h4
  · exact Or.inl (key u v hu hv h1 h2 h4)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v]) h4)

lemma isPreconnected_sdiff {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (T : Finset ℂ) :
    IsPreconnected (V \ T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa
  | insert a T _ ih =>
    have := isPreconnected_sdiff_singleton (hV.sdiff T.finite_toSet.isClosed) ih a
    rwa [sdiff_sdiff, union_singleton, ← Finset.coe_insert] at this

/-- Finitely many points of an unbounded domain can be moved outside a disk. -/
lemma move_out {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVu : ¬Bornology.IsBounded V) (R : ℝ) (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ V) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x ∉ V, h x = x) ∧ ∀ w ∈ S, h w ∉ ball (0 : ℂ) R := by
  classical
    induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, by simp, by simp⟩
  | insert a S ha
    ih =>
    obtain ⟨h, h1, h2⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
    have hmaps : ∀ x ∈ V, h x ∈ V := fun x hx =>
      by
      by_contra hc
      have := h1 _ hc
      exact hc (by rwa [h.injective this])
    set T := S.image h
    have hU : IsOpen (V \ T) := hV.sdiff T.finite_toSet.isClosed
    have hUc : IsPreconnected (V \ T) := isPreconnected_sdiff hV hVc T
    have haU : h a ∈ V \ T :=
      ⟨hmaps a (hS a (Finset.mem_insert_self _ _)), fun hc =>
        by
        obtain ⟨w, hw, hwa⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
        exact ha (h.injective hwa ▸ hw)⟩
    obtain ⟨b, hbV, hb⟩ : ∃ b ∈ V \ T, b ∉ ball (0 : ℂ) R :=
      by
      by_contra! hc
      refine
        hVu
          (((isBounded_ball (x := (0 : ℂ)) (r := R)).union T.finite_toSet.isBounded).subset
            fun x hx => ?_)
      by_cases hxT : x ∈ (T : Set ℂ)
      · exact Or.inr hxT
      · exact Or.inl (hc x ⟨hx, hxT⟩)
    obtain ⟨k, k1, k2⟩ := homogeneous hU hUc haU hbV
    refine ⟨h.trans k, fun x hx => ?_, fun w hw => ?_⟩
    · simp [h1 x hx, k2 x fun hx' => hx hx'.1]
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · simpa [k1] using hb
      · have := h2 w hw
        have h3 : h w ∉ V \ T := fun hc =>
          hc.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
        simpa [k2 _ h3] using this

/-- **Loops without winding.** Let `γ` be a loop in the plane without the finite set `S`, such
that for every `w ∈ S` a
continuous argument of `γ - w` takes equal values whenever `γ` takes equal values (all subloops
have winding number zero
about `w`). Then every lift of `γ` to a covering of `ℂ \ S` is closed. This replaces the cutting
of a polygon into simple
closed polygons, and the Jordan curve theorem, in the paper (p. 41-42, "Short loops"). -/
theorem closed_lift {S : Finset ℂ} {p : ℍ → ℂ} (hp : IsCoveringMapOn p ((S : Set ℂ)ᶜ))
    {γ : C(unitInterval, ℂ)}
    (h01 : γ 0 = γ 1) (hS : ∀ t, γ t ∉ S)
    (hw : ∀ w ∈ S, ∃ θ : unitInterval → ℝ, Continuous θ ∧ (∀ t, γ t - w = ‖γ t - w‖ * exp (θ t *
        Complex.I)) ∧
      ∀ s t, γ s = γ t → θ s = θ t)
    {Γ : C(unitInterval, ℍ)} (hΓ : ∀ t, p (Γ t) = γ t) : Γ 0 = Γ 1 := by
  set K : Set ℂ := range γ
  have hK : IsCompact K := isCompact_range γ.continuous
  have hSK : ∀ w ∈ S, w ∉ K := by rintro w hw ⟨t, rfl⟩; exact hS t hw
  -- all points of `S` lie in unbounded components
  have hunb : ∀ w ∈ S, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w) := by
    intro w hwS
    obtain ⟨θ, h1, h2, h3⟩ := hw w hwS
    choose! τ hτ using fun x (hx : x ∈ K) => hx
    refine Sides.unbounded_of_log hK (hSK w hwS) (l := fun x => (Real.log ‖x - w‖ : ℂ) + θ (τ x)
        * Complex.I) ?_ ?_
    · have hθ : ContinuousOn (fun x => θ (τ x)) K := by
        rw [continuousOn_iff_isClosed]
        intro F hF
        refine ⟨γ '' (θ ⁻¹' F), ((hF.preimage h1).isCompact.image γ.continuous).isClosed, ?_⟩
        ext x; constructor
        · rintro ⟨hx, hxK⟩; exact ⟨⟨τ x, hx, hτ x hxK⟩, hxK⟩
        · rintro ⟨⟨t, ht, rfl⟩, hxK⟩
          refine ⟨?_, hxK⟩
          change θ (τ (γ t)) ∈ F
          rw [h3 _ t (hτ (γ t) hxK)]; exact ht
      have hlog : ContinuousOn (fun x : ℂ => Real.log ‖x - w‖) K := by
        refine ContinuousOn.log (by fun_prop) fun x hx => ?_
        rw [norm_ne_zero_iff, sub_ne_zero]; rintro rfl; exact hSK _ hwS hx
      exact (continuous_ofReal.comp_continuousOn hlog).add ((continuous_ofReal.comp_continuousOn
          hθ).mul continuousOn_const)
    · intro x hx
      have hx0 : 0 < ‖x - w‖ := by rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hSK _ hwS hx
      have := h2 (τ x)
      rw [hτ x hx] at this
      rw [exp_add, ← ofReal_exp, Real.exp_log hx0, ← this]
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  -- the unbounded component is unique
  have hRK : (R : ℂ) ∈ Kᶜ := fun h => by
    have := hR h; rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hR0.le] at this; exact
        lt_irrefl _ this
  set V := connectedComponentIn Kᶜ (R : ℂ)
  have hout : (ball (0 : ℂ) R)ᶜ ⊆ V := (Sides.compl_ball 0 hR0).subset_connectedComponentIn
    (by simp [abs_of_pos hR0]) (compl_subset_compl.2 hR)
  have hSV : ∀ w ∈ S, w ∈ V := by
    intro w hwS
    obtain ⟨x, hx, hxR⟩ : ∃ x ∈ connectedComponentIn Kᶜ w, x ∉ ball (0 : ℂ) R := by
      by_contra! hc; exact hunb w hwS (isBounded_ball.subset hc)
    have h1 : connectedComponentIn Kᶜ w = V :=
      (connectedComponentIn_eq hx).trans (connectedComponentIn_eq (hout hxR)).symm
    exact h1 ▸ mem_connectedComponentIn (hSK w hwS)
  have hVo : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
  have hVu : ¬ Bornology.IsBounded V := fun hb => by
    obtain ⟨r, hr0, hr⟩ := hb.subset_ball_lt R 0
    have h1 : (r : ℂ) ∈ V := hout (by simp [abs_of_pos (hR0.trans hr0), hr0.le])
    have := hr h1
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR0.trans hr0).le] at this; exact
        lt_irrefl _ this
  obtain ⟨h, h1, h2⟩ := move_out hVo isPreconnected_connectedComponentIn hVu R S hSV
  have hfix : ∀ x ∈ K, h.symm x = x := fun x hx => by
    rw [h.symm_apply_eq, h1 x fun hxV => connectedComponentIn_subset _ _ hxV hx]
  -- a retraction to a smaller disk
  obtain ⟨r, hr0, hrR, hr⟩ : ∃ r, 0 < r ∧ r < R ∧ K ⊆ closedBall (0 : ℂ) r := by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
    have hxR : ‖x‖ < R := by simpa using hR hx
    refine ⟨(‖x‖ + R) / 2, by positivity, by linarith, fun y hy => ?_⟩
    have : ‖y‖ ≤ ‖x‖ := hmax hy
    rw [mem_closedBall_zero_iff]; linarith
  set ρ : ℂ → ℂ := fun x => (r / max r ‖x‖ : ℝ) * x with hρ
  have hρc : Continuous ρ := by
    refine (continuous_ofReal.comp ?_).mul continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun x => (lt_max_of_lt_left
        hr0).ne'
  have hρR : ∀ x, ‖ρ x‖ < R := fun x => by
    have h3 : 0 < max r ‖x‖ := lt_max_of_lt_left hr0
    refine lt_of_le_of_lt ?_ hrR
    rw [hρ, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ h3]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr0.le
  have hρK : ∀ x ∈ K, ρ x = x := fun x hx => by
    have := hr hx
    rw [mem_closedBall_zero_iff] at this
    rw [hρ]; simp only; rw [max_eq_left this, div_self hr0.ne']; simp
  have hmem : ∀ x, h.symm (ρ x) ∈ ((S : Set ℂ)ᶜ) := fun x hx => by
    refine h2 _ hx ?_
    rw [h.apply_symm_apply, mem_ball_zero_iff]; exact hρR x
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨fun x => h.symm (ρ x), h.symm.continuous.comp hρc⟩ : C(ℂ, ℂ)) (a₀ := γ 0) (e₀ := Γ 0)
    (by simp [hΓ, hρK _ (mem_range_self 0), hfix _ (mem_range_self 0)]) hmem
  have hF' : ∀ x, p (F x) = h.symm (ρ x) := fun x => congrFun hF x
  have h3 : ∀ t, p (F (γ t)) = γ t := fun t => by
    rw [hF', hρK _ (mem_range_self t), hfix _ (mem_range_self t)]
  have hmem' : ∀ t, γ t ∈ ((S : Set ℂ)ᶜ) := fun t => hS t
  have h4 := hp.isCoveringMap_restrictPreimage.eq_of_comp_eq (A := unitInterval)
    (g₁ := fun t => (⟨F (γ t), by rw [mem_preimage, h3]; exact hmem' t⟩ : p ⁻¹' ((S : Set ℂ)ᶜ)))
    (g₂ := fun t => ⟨Γ t, by rw [mem_preimage, hΓ]; exact hmem' t⟩) (by fun_prop) (by fun_prop)
    (by funext t; exact Subtype.ext (by simp [h3, hΓ])) 0 (Subtype.ext hF0)
  have h5 : ∀ t, F (γ t) = Γ t := fun t => congrArg Subtype.val (congrFun h4 t)
  rw [← h5, ← h5, h01]

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near

/-! ## Disk charts of `ℍ` -/

/-- A function on `ℍ` in the disk chart centred at `a`. -/
noncomputable def dk (g : ℍ → ℂ) (a : ℍ) (u : ℂ) : ℂ := g (UpperHalfPlane.ofComplex (cay a u))

lemma dk_diff {g : ℍ → ℂ} (hg : Hol g) (a : ℍ) : DifferentiableOn ℂ (dk g a) (ball 0 1) :=
  fun u hu => by
  have hu' : ‖u‖ < 1 := by simpa using hu
  exact ((hg ⟨cay a u, cay_im a hu'⟩).comp u (diff_cay a hu')).differentiableWithinAt

lemma dk_ycay (g : ℍ → ℂ) (a z : ℍ) : dk g a (ycay a z) = g z := by
  rw [dk, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma dk_zero (g : ℍ → ℂ) (a : ℍ) : dk g a 0 = g a := by rw [← ycay_self a, dk_ycay]

lemma ycay_cay (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ycay a ⟨cay a u, cay_im a hu⟩ = u := by
  have h1 := one_sub_ne hu
  have h2 := conj_sub_ne ⟨cay a u, cay_im a hu⟩ a
  have h3 : (a : ℂ) - conj (a : ℂ) ≠ 0 := conj_sub_ne a a
  rw [ycay, div_eq_iff h2]
  change cay a u - a = u * (cay a u - conj (a : ℂ))
  rw [cay]; field_simp; ring

lemma exists_chart (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ∃ z : ℍ, ycay a z = u := ⟨_, ycay_cay a hu⟩

lemma ycay_inj (a : ℍ) {z w : ℍ} (h : ycay a z = ycay a w) : z = w :=
  UpperHalfPlane.ext (by rw [← cay_ycay a z, h, cay_ycay])

lemma tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (tanh_lt h).le

lemma tanh_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by simpa using tanh_lt h

lemma dist_lt_iff_ycay (a z : ℍ) (R : ℝ) : dist z a < R ↔ ‖ycay a z‖ < Real.tanh (R / 2) := by
  rw [norm_ycay]
  constructor
  · intro h; exact tanh_lt (by linarith)
  · intro h; by_contra hc; exact absurd h (not_lt.2 (tanh_mono (by linarith [not_lt.1 hc])))

lemma tanh_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x :=
  by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
  have h1 : ∀ y ∈ Icc (0 : ℝ) x, Real.sinh y ≤ y * Real.cosh y :=
    by
    have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Icc 0 x) :=
      by
      refine
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun y hy =>
          ?_
      rw [interior_Icc] at hy
      have :
        HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
          (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
        ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      rw [this.deriv]
      have := mul_nonneg hy.1.le (Real.sinh_nonneg_iff.2 hy.1.le)
      linarith
    intro y hy
    have := hm (left_mem_Icc.2 hx) hy hy.1
    simp at this; linarith
  exact h1 x (right_mem_Icc.2 hx)

/-- **Schottky's theorem** for functions on `ℍ` that omit `0, 1` on a ball. -/
lemma schottkyH (hS : Schottky) (K : ℝ) {r R : ℝ} (hrR : r < R) :
    ∃ S : ℝ,
      ∀ (g : ℍ → ℂ),
        Hol g →
          ∀ x y : ℍ,
            (∀ z, dist z x < R → g z ≠ 0 ∧ g z ≠ 1) →
              dist y x ≤ r → ‖g x‖ ≤ K → ‖g y‖ ≤ S :=
  by
  set ρ := Real.tanh (R / 2) - Real.tanh (r / 2) with hρ
  have hρ0 : 0 < ρ := sub_pos.2 (tanh_lt (by linarith))
  obtain ⟨S, hS'⟩ := hS.along K ρ 1 hρ0
  refine ⟨S, fun g hg x y ho hxy hx => ?_⟩
  have hy : ‖ycay x y‖ ≤ Real.tanh (r / 2) := by rw [norm_ycay]; exact tanh_mono (by linarith)
  have :=
    hS' (dk g x) 0 (ycay x y) (by rw [sub_zero]; exact (norm_ycay_lt _ _).le)
      (fun w hw => ?_) (by rwa [dk_zero])
  · rwa [dk_ycay] at this
  have hw' : ‖w‖ ≤ Real.tanh (r / 2) :=
    by
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    simp only [sub_zero, zero_add]
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have hz : ∀ z ∈ ball w ρ, ‖z‖ < Real.tanh (R / 2) := fun z hz =>
    by
    have h1 := norm_sub_norm_le z w
    have h2 := mem_ball_iff_norm.1 hz
    linarith
  refine ⟨(dk_diff hg x).mono fun z h => ?_, fun z h => ?_⟩
  · rw [mem_ball_zero_iff]; exact (hz z h).trans (Real.tanh_lt_one _)
  · obtain ⟨v, rfl⟩ := exists_chart x ((hz z h).trans (Real.tanh_lt_one _))
    rw [dk_ycay]
    exact ho v ((dist_lt_iff_ycay _ _ _).2 (hz _ h))

/-! ## Variation of paths -/

lemma var_le_of_lip {c : unitInterval → ℍ} {K : ℝ}
    (h : ∀ a b : unitInterval, dist (c a) (c b) ≤ K * |(a : ℝ) - b|) :
    eVariationOn c univ ≤ ENNReal.ofReal K :=
  by
  have hK : 0 ≤ K := by have := dist_nonneg.trans (h 1 0); simpa using this
  have h1 : LipschitzOnWith ⟨K, hK⟩ c univ :=
    (LipschitzWith.of_dist_le_mul fun a b => h a b).lipschitzOnWith
  refine (h1.comp_eVariationOn_le (g := id) (mapsTo_univ _ _)).trans ?_
  have h3 : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 :=
    by
    have h4 :
      eVariationOn (id : unitInterval → unitInterval) univ =
        eVariationOn (Subtype.val : unitInterval → ℝ) univ :=
      rfl
    have h5 :=
      MonotoneOn.eVariationOn_eq (f := (Subtype.val : unitInterval → ℝ)) (s := univ)
        ((Subtype.val_monotone _).monotoneOn _) (mem_univ 0) (mem_univ 1)
    rw [h4, ← (show univ ∩ Icc (0 : unitInterval) 1 = univ from by
      ext x;
        simp only [univ_inter, mem_Icc, mem_univ, iff_true]; exact ⟨x.property.1, x.property.2⟩),
      h5]
    simp
  have h6 : ENNReal.ofNNReal ⟨K, hK⟩ = ENNReal.ofReal K :=
    (ENNReal.ofReal_eq_coe_nnreal hK).symm
  rw [h6]
  calc
    _ ≤ ENNReal.ofReal K * 1 := by gcongr
    _ = _ := mul_one _

lemma var_map {F : ℍ → ℍ} (hF : ∀ z w, dist (F z) (F w) ≤ dist z w) (c : unitInterval → ℍ) :
    eVariationOn (F ∘ c) univ ≤ eVariationOn c univ :=
  by
  have :=
    (LipschitzWith.of_dist_le_mul (K := 1) (f := F) (by simpa using hF)).lipschitzOnWith
        (s := univ) |>.comp_eVariationOn_le
      (g := c) (mapsTo_univ _ univ)
  simpa using this

lemma dist_le_var (c : unitInterval → ℍ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : eVariationOn c univ ≤ ENNReal.ofReal ℓ) (s t : unitInterval) :
    dist (c s) (c t) ≤ ℓ :=
  by
  have h1 := (eVariationOn.edist_le c (mem_univ s) (mem_univ t)).trans h
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h1

/-- The sum of the distances along a monotone sequence of times. -/
lemma sum_dist_le (c : unitInterval → ℍ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : eVariationOn c univ ≤ ENNReal.ofReal ℓ) {u : ℕ → unitInterval} (hu : Monotone u)
    (n : ℕ) : ∑ i ∈ Finset.range n, dist (c (u (i + 1))) (c (u i)) ≤ ℓ :=
  by
  have h1 := (eVariationOn.sum_le (f := c) (n := n) hu (fun i => mem_univ (u i))).trans h
  simp only [edist_dist] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h1

lemma var_trans {x y z : ℍ} (γ : Path x y) (γ' : Path y z) :
    eVariationOn (γ.trans γ') univ ≤ eVariationOn γ univ + eVariationOn γ' univ :=
  by
  set m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hm
  have h1 :
    eVariationOn (γ.trans γ') univ =
      eVariationOn (γ.trans γ') (Iic m) + eVariationOn (γ.trans γ') (Ici m) :=
    by
    rw [←
      eVariationOn.union _ (x := m) ⟨le_refl m, fun a ha => ha⟩ ⟨le_refl m, fun a ha => ha⟩,
      Iic_union_Ici]
  rw [h1]
  gcongr
  · set φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t : ℝ)
    have h2 : EqOn (γ.trans γ') (γ ∘ φ) (Iic m) := fun t ht =>
      by
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      rw [Path.trans_apply, dite_eq_left ht', Function.comp_apply]
      congr 1
      exact (projIcc_of_mem zero_le_one ⟨by linarith [t.property.1], by linarith⟩).symm
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn _ φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact
      monotone_projIcc _
        (by
          have : (a : ℝ) ≤ b := hab
          linarith)
  · set φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t - 1 : ℝ)
    have h2 : EqOn (γ.trans γ') (γ' ∘ φ) (Ici m) := fun t ht =>
      by
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      rw [Path.trans_apply, Function.comp_apply]
      split_ifs with h3
      · have : (t : ℝ) = 1 / 2 := le_antisymm h3 ht'
        have e1 :
          (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h3⟩⟩ :
              unitInterval) =
            1 :=
          by ext; simp [this]
        have e2 : φ t = 0 := by ext; simp only [φ, this]; norm_num [projIcc]
        rw [e1, e2, γ.target, γ'.source]
      · congr 1
        exact (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.property.2]⟩).symm
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn _ φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact
      monotone_projIcc _
        (by
          have : (a : ℝ) ≤ b := hab
          linarith)

/-! ## Change of the argument along a path -/

/-- Every continuous argument of `h` along the path changes by at most `M` between any two times. -/
def Ang (h : unitInterval → ℂ) (M : ℝ) : Prop := ∀ θ : unitInterval → ℝ, Continuous θ →
  (∀ t, h t = ‖h t‖ * exp (θ t * Complex.I)) → ∀ s t, |θ s - θ t| ≤ M

lemma Ang.mono {h : unitInterval → ℂ} {M M' : ℝ} (H : Ang h M) (hM : M ≤ M') : Ang h M' :=
  fun θ h1 h2 s t => (H θ h1 h2 s t).trans hM

lemma Ang.trans {x y z : ℍ} {γ : Path x y} {γ' : Path y z} {g : ℍ → ℂ} {M M' : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (H : Ang (g ∘ γ) M) (H' : Ang (g ∘ γ') M') :
    Ang (g ∘ (γ.trans γ')) (M + M') := by
  intro θ h1 h2
  set φ : unitInterval → unitInterval := fun t =>
    ⟨t / 2, by linarith [t.property.1], by linarith [t.property.2]⟩ with hφ
  set ψ : unitInterval → unitInterval := fun t =>
    ⟨(1 + t) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩ with hψ
  have e1 : ∀ t, (γ.trans γ') (φ t) = γ t := fun t =>
    by
    rw [Path.trans_apply, dite_eq_left (by simp only [φ]; linarith [t.property.2])]
    congr 1; ext; simp only [φ]; ring
  have e2 : ∀ t, (γ.trans γ') (ψ t) = γ' t := fun t =>
    by
    rw [Path.trans_apply]
    split_ifs with h
    · have h0 : (t : ℝ) = 0 := le_antisymm (by simp only [ψ] at h; linarith) t.property.1
      have h0' : t = 0 := Subtype.ext h0
      subst h0'
      have h3 :
        (⟨2 * (ψ 0 : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(ψ 0).property.1, h⟩⟩ :
            unitInterval) =
          1 :=
        by ext; simp [ψ]
      rw [h3, γ.target, γ'.source]
    · congr 1; ext; simp only [ψ]; ring
  have hφc : Continuous φ := by fun_prop
  have hψc : Continuous ψ := by fun_prop
  have a1 :=
    H (θ ∘ φ) (h1.comp hφc) fun t => by have := h2 (φ t); simp only
      [Function.comp_apply, e1] at this ⊢; exact this
  have a2 :=
    H' (θ ∘ ψ) (h1.comp hψc) fun t => by
      have := h2 (ψ t)
      simp only [Function.comp_apply, e2] at this ⊢; exact this
  have hmid : φ 1 = ψ 0 := by
    ext
    simp [φ, ψ]
  -- Every time lies in one half.
  have hh : ∀ s, (∃ t, φ t = s) ∨ ∃ t, ψ t = s := fun s =>
    by
    rcases le_total (s : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨⟨2 * s, by linarith [s.property.1], by linarith⟩, by ext; simp only [φ]; ring⟩
    · exact
        Or.inr ⟨⟨2 * s - 1, by linarith, by linarith [s.property.2]⟩, by ext; simp only [ψ]; ring⟩
  simp only [Function.comp_apply] at a1 a2
  intro s t
  rcases hh s with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases hh t with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · linarith [a1 s t]
  · have := abs_sub_le (θ (φ s)) (θ (φ 1)) (θ (ψ t)); have := a1 s 1; have := a2 0 t;
    rw [hmid] at *; linarith
  · have := abs_sub_le (θ (ψ s)) (θ (φ 1)) (θ (φ t)); have := a1 1 t; have := a2 s 0;
    rw [hmid] at *; linarith
  · linarith [a2 s t]

lemma Ang.symm {x y : ℍ} {γ : Path x y} {g : ℍ → ℂ} {M : ℝ} (H : Ang (g ∘ γ) M) :
    Ang (g ∘ γ.symm) M := by
  intro θ h1 h2 s t
  have :=
    H (θ ∘ unitInterval.symm) (h1.comp unitInterval.continuous_symm)
      (fun t => by have := h2 (unitInterval.symm t); simpa using this) (unitInterval.symm s)
      (unitInterval.symm t)
  simpa using this

/-- close points outside `D(0,1/2)` have close arguments -/
lemma arg_close {u v : ℂ} {a b : ℝ} (hu : 1 / 2 ≤ ‖u‖) (h1 : u = ‖u‖ * exp (a * Complex.I))
    (h2 : v = ‖v‖ * exp (b * Complex.I)) :
    ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ 4 * ‖u - v‖ :=
  by
  have e :
    (‖u‖ : ℂ) * (exp (a * Complex.I) - exp (b * Complex.I)) =
      (u - v) + ((‖v‖ - ‖u‖ : ℝ) : ℂ) * exp (b * Complex.I) :=
    by push_cast; linear_combination -h1 + h2
  have h3 : ‖u‖ * ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ 2 * ‖u - v‖ := by
    calc
      _ = ‖(‖u‖ : ℂ) * (exp (a * Complex.I) - exp (b * Complex.I))‖ := by
        rw [norm_mul, norm_real, norm_norm]
      _ ≤ ‖u - v‖ + |‖v‖ - ‖u‖| := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      _ ≤ _ := by have := abs_norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
  nlinarith [norm_nonneg (exp (a * Complex.I) - exp (b * Complex.I))]

lemma abs_le_of_exp_close {x : ℝ} (hx : |x| ≤ 1) :
    |x| ≤ 2 * ‖exp (x * Complex.I) - 1‖ :=
  by
  have h1 := Complex.norm_exp_I_mul_ofReal_sub_one x
  rw [mul_comm] at h1
  rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 : |x| / 4 ≤ |Real.sin (x / 2)| :=
    by
    have h3 :=
      Real.mul_abs_le_abs_sin (x := x / 2)
        (by rw [abs_div, abs_two]; linarith [Real.pi_gt_three])
    have h4 : (1 : ℝ) / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    rw [abs_div, abs_two] at h3
    nlinarith [abs_nonneg x]
  linarith

/--
**Angle and length.** If `h` moves by at most `A` times the distance on steps of size `r₀`, along
a path of length at
most `ℓ`, and stays outside `D(0,1/2)`, then its argument changes by at most `8 A ℓ`. -/
lemma ang_of_var {c : unitInterval → ℍ} (hc : Continuous c) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ) {h : unitInterval → ℂ} {A r₀ : ℝ}
    (hA : 0 ≤ A) (hr₀ : 0 < r₀) (h1 : ∀ t, 1 / 2 ≤ ‖h t‖)
    (h2 : ∀ s t, dist (c s) (c t) ≤ r₀ → ‖h s - h t‖ ≤ A * dist (c s) (c t)) :
    Ang h (8 * A * ℓ) := by
  intro θ hθ hθh
  have key : ∀ s t : unitInterval, s ≤ t → |θ s - θ t| ≤ 8 * A * ℓ :=
    by
    intro s t hst
    have u1 := CompactSpace.uniformContinuous_of_continuous hθ
    have u2 := CompactSpace.uniformContinuous_of_continuous hc
    obtain ⟨δ₁, d1, hδ₁⟩ := Metric.uniformContinuous_iff.1 u1 1 one_pos
    obtain ⟨δ₂, d2, hδ₂⟩ := Metric.uniformContinuous_iff.1 u2 r₀ hr₀
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ₁ δ₂)
    have hm : 0 < min δ₁ δ₂ := lt_min d1 d2
    have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hst' : (s : ℝ) ≤ t := hst
    set u : ℕ → unitInterval := fun j =>
      projIcc 0 1 zero_le_one (s + min (j / N : ℝ) 1 * (t - s)) with hu
    have hmem : ∀ j : ℕ, (s + min (j / N : ℝ) 1 * (t - s) : ℝ) ∈ Icc (0 : ℝ) 1 := fun j =>
      by
      have a1 : 0 ≤ min (j / N : ℝ) 1 := le_min (by positivity) zero_le_one
      have a2 := min_le_right (j / N : ℝ) 1
      constructor <;> nlinarith [s.property.1, t.property.2, mul_nonneg a1 (sub_nonneg.2 hst')]
    have huv : ∀ j, (u j : ℝ) = s + min (j / N : ℝ) 1 * (t - s) := fun j => by
      rw [hu]
      simp only; rw [projIcc_of_mem _ (hmem j)]
    have hmono : Monotone u := fun i j hij =>
      by
      refine monotone_projIcc _ ?_
      have : min (i / N : ℝ) 1 ≤ min (j / N : ℝ) 1 := min_le_min_right _ (by gcongr)
      nlinarith
    have hu0 : u 0 = s := by ext; rw [huv]; simp
    have huN : u N = t := by ext; rw [huv]; simp [div_self hN0.ne']
    have hstep : ∀ j, dist (u (j + 1)) (u j) < min δ₁ δ₂ := fun j =>
      by
      rw [Subtype.dist_eq, huv, huv, Real.dist_eq]
      have e :
        (s + min ((j + 1 : ℕ) / N : ℝ) 1 * (t - s) - (s + min (j / N : ℝ) 1 * (t - s)) :
            ℝ) =
          (min ((j + 1 : ℕ) / N : ℝ) 1 - min (j / N : ℝ) 1) * (t - s) :=
        by ring
      rw [e, abs_mul]
      have e1 : |min ((j + 1 : ℕ) / N : ℝ) 1 - min (j / N : ℝ) 1| ≤ 1 / N :=
        by
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
        have : ((j + 1 : ℕ) / N - j / N : ℝ) = 1 / N := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]
      have e2 : |(t - s : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith [s.property.1, t.property.2]
      have e3 : 1 / (N : ℝ) < min δ₁ δ₂ := by
        rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hm] at hN; linarith
      calc
        _ ≤ 1 / (N : ℝ) * 1 := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ < _ := by linarith
    have hpt : ∀ j, |θ (u (j + 1)) - θ (u j)| ≤ 8 * A * dist (c (u (j + 1))) (c (u j)) :=
      fun j => by
      have a1 := hδ₁ ((hstep j).trans_le (min_le_left _ _))
      have a2 := hδ₂ ((hstep j).trans_le (min_le_right _ _))
      rw [Real.dist_eq] at a1
      have a3 := h2 _ _ a2.le
      have a4 := arg_close (h1 _) (hθh (u (j + 1))) (hθh (u j))
      have a5 := abs_le_of_exp_close a1.le
      have a6 :
        ‖exp ((θ (u (j + 1)) - θ (u j) : ℝ) * Complex.I) - 1‖ =
          ‖exp (θ (u (j + 1)) * Complex.I) - exp (θ (u j) * Complex.I)‖ :=
        by
        have :
          exp ((θ (u (j + 1)) - θ (u j) : ℝ) * Complex.I) - 1 =
            (exp (θ (u (j + 1)) * Complex.I) - exp (θ (u j) * Complex.I)) *
              exp (-(θ (u j)) * Complex.I) :=
          by
          rw [sub_mul, ← exp_add, ← exp_add]; congr 2
          · push_cast; ring
          · rw [show (θ (u j) * Complex.I + -(θ (u j)) * Complex.I : ℂ) = 0 by ring,
              exp_zero]
        rw [this, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
      rw [a6] at a5
      linarith
    have hsum : θ (u N) - θ (u 0) = ∑ j ∈ Finset.range N, (θ (u (j + 1)) - θ (u j)) :=
      (Finset.sum_range_sub (fun j => θ (u j)) N).symm
    rw [abs_sub_comm, ← hu0, ← huN, hsum]
    refine
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hpt j).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dist_le c hℓ hv hmono N) (by positivity)
  intro s t
  rcases le_total s t with h | h
  · exact key s t h
  · rw [abs_sub_comm]; exact key t s h

/-- A continuous nonvanishing function on the interval has a continuous argument. -/
lemma exists_arg {h : unitInterval → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0) :
    ∃ θ : unitInterval → ℝ, Continuous θ ∧ ∀ t, h t = ‖h t‖ * exp (θ t * Complex.I) :=
  by
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨fun x : ℝ => h (projIcc 0 1 zero_le_one x), hc.comp continuous_projIcc⟩ : C(ℝ, ℂ))
      (a₀ := 0) (e₀ := log (h (projIcc 0 1 zero_le_one 0))) (exp_log (h0 _))
      (fun x => by simpa using h0 _)
  have hF' : ∀ t : unitInterval, exp (F t) = h t := fun t => by
    have := congrFun hF (t : ℝ); simpa using this
  refine ⟨fun t => (F t).im, by fun_prop, fun t => ?_⟩
  rw [← hF' t, norm_exp, ofReal_exp, ← exp_add, re_add_im]

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near

/-! ## Maps into the disk, near the unit circle -/

/-- Schwarz-Pick near the center, for a value close to the unit circle. -/
lemma near_bound {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖H z‖ < 1) {u : ℂ} (hu : ‖u‖ ≤ 1 / 3) {η : ℝ}
    (hη : 1 - η ≤ ‖H 0‖) : ‖H u - H 0‖ ≤ 3 * η * ‖u‖ :=
  by
  have hu1 : ‖u‖ < 1 := by linarith
  have h0 := hm 0 (by simp)
  have h1 := MLC.Pick.φ_le hd hm hu1 (v := 0) (by simp)
  have h2 : MLC.Pick.φ 0 u = u := by simp [MLC.Pick.φ]
  rw [h2] at h1
  have hne := MLC.Pick.den_ne h0 (hm u hu1)
  have h3 : ‖H u - H 0‖ ≤ ‖u‖ * ‖1 - conj (H 0) * H u‖ := by
    rwa [MLC.Pick.φ, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)] at h1
  have h4 : ‖1 - conj (H 0) * H u‖ ≤ (1 - ‖H 0‖ ^ 2) + ‖H u - H 0‖ :=
    by
    have e : 1 - conj (H 0) * H u = ((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ) - conj (H 0) * (H u - H 0) :=
      by
      have : conj (H 0) * H 0 = ((‖H 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq]
      push_cast at this ⊢; linear_combination -this
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg (H 0)]), norm_mul,
      RCLike.norm_conj]
    have := mul_le_of_le_one_left (norm_nonneg (H u - H 0)) h0.le
    linarith
  have h5 : 1 - ‖H 0‖ ^ 2 ≤ 2 * η := by nlinarith [norm_nonneg (H 0)]
  have h6 := norm_nonneg u
  have h7 := norm_nonneg (H u - H 0)
  have h8 : ‖H u - H 0‖ ≤ ‖u‖ * (2 * η) + 1 / 3 * ‖H u - H 0‖ := by
    calc
      _ ≤ ‖u‖ * (2 * η + ‖H u - H 0‖) :=
        h3.trans (mul_le_mul_of_nonneg_left (by linarith) h6)
      _ ≤ _ := by nlinarith
  linarith

lemma tanh_half_lower : (2 : ℝ) / 5 ≤ Real.tanh (1 / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have h1 : (13 : ℝ) / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num); linarith
  have h2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(1 / 2 : ℝ))
  have h4 : Real.exp (-(1 / 2)) ≤ 8 / 13 := by nlinarith
  linarith

/--
`q : ℍ → ℂ` maps the unit ball about `z₀` into `Ω` and `g : Ω → 𝔻`: near `z₀` the composition
moves at most
by `4 η d` where `|g q| ≥ 1 - η`. -/
lemma step_bound {q : ℍ → ℂ} (hq : Hol q) {Ω : Set ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hgm : ∀ z ∈ Ω, ‖g z‖ < 1) {z₀ z : ℍ}
    (h0 : ∀ v, dist v z₀ < 1 → q v ∈ Ω) (hz : dist z z₀ ≤ 1 / 4) {η : ℝ}
    (hη : 1 - η ≤ ‖g (q z₀)‖) : ‖g (q z) - g (q z₀)‖ ≤ 4 * η * dist z z₀ :=
  by
  set T := Real.tanh (1 / 2) with hT
  have hT1 := tanh_half_lower
  have hT2 : T < 1 := Real.tanh_lt_one _
  have hT0 : 0 < T := by linarith
  have hTn : ‖(T : ℂ)‖ = T := by rw [norm_real, Real.norm_of_nonneg hT0.le]
  have hsm : ∀ u : ℂ, ‖u‖ < 1 → ‖(T : ℂ) * u‖ < T := fun u hu => by
    rw [norm_mul, hTn]
    exact mul_lt_of_lt_one_right hT0 hu
  have hin : ∀ u : ℂ, ‖u‖ < 1 → dk q z₀ (T * u) ∈ Ω := fun u hu =>
    by
    obtain ⟨v, hv⟩ := exists_chart z₀ ((hsm u hu).trans hT2)
    rw [← hv, dk_ycay]
    exact h0 v ((dist_lt_iff_ycay _ _ _).2 (by rw [hv]; exact hsm u hu))
  have hd : DifferentiableOn ℂ (fun u => g (dk q z₀ (T * u))) (ball 0 1) :=
    by
    refine
      hg.comp ((dk_diff hq z₀).comp (by fun_prop) fun u hu => ?_) fun u hu =>
        hin u (by simpa using hu)
    rw [mem_ball_zero_iff]; exact (hsm u (by simpa using hu)).trans hT2
  have hu : ‖ycay z₀ z / T‖ ≤ 5 / 4 * dist z z₀ :=
    by
    rw [norm_div, hTn, norm_ycay, div_le_iff₀ hT0]
    have h1 := tanh_le (x := dist z z₀ / 2) (by positivity)
    have h2 := dist_nonneg (x := z) (y := z₀)
    nlinarith
  have e1 : (T : ℂ) * (ycay z₀ z / T) = ycay z₀ z :=
    mul_div_cancel₀ _ (by exact_mod_cast hT0.ne')
  have h1 :=
    near_bound hd (fun u hu => hgm _ (hin u hu)) (u := ycay z₀ z / T) (by linarith) (η := η)
      (by simpa [dk_zero] using hη)
  simp only [e1, dk_ycay, mul_zero, dk_zero] at h1
  have hη0 : 0 ≤ η := by have := hgm _ (h0 z₀ (by simp)); linarith
  calc
    _ ≤ _ := h1
    _ ≤ 3 * η * (5 / 4 * dist z z₀) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hη0 (dist_nonneg (x := z) (y := z₀))]

/-! ## Geodesics -/

lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

lemma ray_lt {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) : ‖(Real.tanh (s / 2) : ℂ) * e‖ < 1 := by
  rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- the point at signed distance `s` from `x` in the direction `e` -/
noncomputable def gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) : ℍ :=
  ⟨cay x (Real.tanh (s / 2) * e), cay_im x (ray_lt he s)⟩

lemma ycay_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) :
    ycay x (gray x he s) = Real.tanh (s / 2) * e :=
  ycay_cay x (ray_lt he s)

lemma continuous_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) : Continuous (gray x he) :=
  by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have h1 : Continuous fun s : ℝ => (Real.tanh (s / 2) : ℂ) * e :=
    (continuous_ofReal.comp (continuous_tanh.comp (continuous_id.div_const 2))).mul
      continuous_const
  have hne : ∀ s : ℝ, 1 - (Real.tanh (s / 2) : ℂ) * e ≠ 0 := fun s =>
    one_sub_ne (ray_lt he s)
  generalize hq : (fun s : ℝ => (Real.tanh (s / 2) : ℂ) * e) = q at h1
  have hq' : ∀ s, (Real.tanh (s / 2) : ℂ) * e = q s := fun s => congrFun hq s
  have e1 :
    (UpperHalfPlane.coe ∘ gray x he) = fun s =>
      ((x : ℂ) - conj (x : ℂ) * q s) / (1 - q s) :=
    by funext s; rw [← hq' s]; rfl
  rw [e1]
  exact
    (continuous_const.sub (continuous_const.mul h1)).div (continuous_const.sub h1) fun s =>
      by rw [← hq' s]; exact hne s

lemma tanh_sub_aux (a b : ℝ) :
    |Real.tanh a - Real.tanh b| / √((1 - Real.tanh a ^ 2) * (1 - Real.tanh b ^ 2)) =
      Real.sinh |a - b| :=
  by
  have p1 := Real.cosh_pos a; have p2 := Real.cosh_pos b
  have e1 : ∀ t, 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := fun t =>
    by
    have := Real.cosh_sq t
    have h0 := Real.cosh_pos t
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have e2 : Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]; field_simp
  have e3 :
    √((1 - Real.tanh a ^ 2) * (1 - Real.tanh b ^ 2)) = 1 / (Real.cosh a * Real.cosh b) := by
    rw [e1, e1, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; field_simp
  rw [e3, e2, abs_div, abs_of_pos (mul_pos p1 p2), div_div_eq_mul_div, div_one,
    div_mul_cancel₀ _ (mul_pos p1 p2).ne', Real.abs_sinh]

lemma dist_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s t : ℝ) :
    dist (gray x he s) (gray x he t) ≤ |s - t| :=
  by
  have h1 := sinh_dist_chart x (gray x he s) (gray x he t)
  have hn : ∀ r : ℝ, ‖(r : ℂ) * e‖ = |r| := fun r => by
    rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs]
  rw [ycay_gray, ycay_gray, ← sub_mul, ← ofReal_sub, hn, hn, hn, sq_abs, sq_abs,
    tanh_sub_aux] at h1
  have h2 := Real.sinh_le_sinh.1 h1
  have e4 : |s / 2 - t / 2| = |s - t| / 2 := by rw [← sub_div, abs_div, abs_two]
  linarith

/-- A geodesic path. -/
lemma exists_geodesic (x y : ℍ) :
    ∃ γ : Path x y,
      eVariationOn γ univ ≤ ENNReal.ofReal (dist x y) ∧
        ∀ t, dist x (γ t) + dist (γ t) y ≤ dist x y :=
  by
  obtain ⟨d, hd⟩ : ∃ d, d = dist x y := ⟨_, rfl⟩
  rw [← hd]
  by_cases hd0 : d = 0
  · have hxy : x = y := dist_eq_zero.1 (hd.symm.trans hd0)
    subst hxy
    refine ⟨Path.refl x, var_le_of_lip fun a b => by simp [hd0], fun t => by simp [hd0]⟩
  have hdp : 0 < d := lt_of_le_of_ne (hd ▸ dist_nonneg) (Ne.symm hd0)
  have hT := tanh_pos (x := d / 2) (by positivity)
  have hen : ‖ycay x y / (Real.tanh (d / 2) : ℂ)‖ = 1 := by
    rw [norm_div, norm_ycay, norm_real, Real.norm_of_nonneg hT.le, dist_comm, ← hd,
      div_self hT.ne']
  have hc0 : gray x hen 0 = x := ycay_inj x (by rw [ycay_gray, ycay_self]; simp)
  have hc1 : gray x hen d = y :=
    ycay_inj x (by rw [ycay_gray]; exact mul_div_cancel₀ _ (by exact_mod_cast hT.ne'))
  have hcd : ∀ s t : ℝ, dist (gray x hen (s * d)) (gray x hen (t * d)) ≤ d * |s - t| :=
    fun s t => by
    refine (dist_gray x hen _ _).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul, abs_of_pos hdp, mul_comm]
  have hcont : Continuous fun t : unitInterval => gray x hen (t * d) :=
    (continuous_gray x hen).comp (continuous_subtypeVal.mul continuous_const)
  refine
    ⟨⟨⟨_, hcont⟩, (congrArg (gray x hen) (by simp)).trans hc0,
        (congrArg (gray x hen) (by simp)).trans hc1⟩,
      var_le_of_lip fun a b => hcd a b, fun t => ?_⟩
  change dist x (gray x hen (t * d)) + dist (gray x hen (t * d)) y ≤ d
  have h1 := hcd 0 t; have h2 := hcd t 1
  rw [zero_mul, hc0] at h1; rw [one_mul, hc1] at h2
  rw [zero_sub, abs_neg, abs_of_nonneg t.property.1] at h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [t.property.2])] at h2
  linarith

/-! ## Vertical and horizontal paths -/

/-- the point `x + i y` -/
noncomputable def pt (x y : ℝ) : ℍ := if h : 0 < y then ⟨⟨x, y⟩, h⟩ else UpperHalfPlane.I

lemma pt_coe {x y : ℝ} (h : 0 < y) : (pt x y : ℂ) = ⟨x, y⟩ := by rw [pt, dite_eq_left h]
lemma pt_im {x y : ℝ} (h : 0 < y) : (pt x y).im = y := by rw [← UpperHalfPlane.coe_im, pt_coe h]
lemma pt_re {x y : ℝ} (h : 0 < y) : (pt x y).re = x := by rw [← UpperHalfPlane.coe_re, pt_coe h]

lemma pt_continuous {f g : unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < g t) : Continuous fun t => pt (f t) (g t) :=
  by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have : (UpperHalfPlane.coe ∘ fun t => pt (f t) (g t)) = fun t => (f t : ℂ) + g t * Complex.I := by
    funext t; simp only [Function.comp_apply]; rw [pt_coe (h t)]; apply Complex.ext <;> simp
  rw [this]; fun_prop

lemma exists_vertical (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ γ : Path (pt x a) (pt x b),
      eVariationOn γ univ ≤ ENNReal.ofReal |Real.log a - Real.log b| ∧
        ∀ t, (γ t).re = x ∧ min a b ≤ (γ t).im ∧ (γ t).im ≤ max a b :=
  by
  set g : unitInterval → ℝ := fun t => Real.exp ((1 - t) * Real.log a + t * Real.log b) with
    hg
  have hg0 : ∀ t, 0 < g t := fun t => Real.exp_pos _
  refine
    ⟨⟨⟨fun t => pt x (g t), pt_continuous continuous_const (by fun_prop) hg0⟩, ?_, ?_⟩,
      var_le_of_lip fun s t => ?_, fun t => ?_⟩
  · simp [hg, Real.exp_log ha]
  · simp [hg, Real.exp_log hb]
  · change dist (pt x (g s)) (pt x (g t)) ≤ _
    rw [UpperHalfPlane.dist_of_re_eq (by rw [pt_re (hg0 _), pt_re (hg0 _)]), pt_im (hg0 _),
      pt_im (hg0 _), hg]
    simp only [Real.log_exp]
    rw [Real.dist_eq, ← abs_mul]
    apply le_of_eq; rw [← abs_neg]; congr 1; ring
  · change (pt x (g t)).re = x ∧ min a b ≤ (pt x (g t)).im ∧ (pt x (g t)).im ≤ max a b
    rw [pt_re (hg0 _), pt_im (hg0 _)]
    have h0 := t.property.1; have h1 := t.property.2
    have hm : 0 < min a b := lt_min ha hb
    refine ⟨rfl, ?_, ?_⟩
    · rw [← Real.log_le_iff_le_exp hm]
      have h2 := Real.log_le_log hm (min_le_left a b);
      have h3 := Real.log_le_log hm (min_le_right a b)
      nlinarith
    · have hM : 0 < max a b := lt_max_of_lt_left ha
      rw [hg, ← Real.le_log_iff_exp_le hM]
      have h2 := Real.log_le_log ha (le_max_left a b);
      have h3 := Real.log_le_log hb (le_max_right a b)
      nlinarith

lemma exists_horizontal (x x' : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ γ : Path (pt x y) (pt x' y),
      eVariationOn γ univ ≤ ENNReal.ofReal (|x - x'| / y) ∧ ∀ t, (γ t).im = y :=
  by
  refine
    ⟨⟨⟨fun t => pt (x + t * (x' - x)) y,
          pt_continuous (by fun_prop) continuous_const fun _ => hy⟩,
        ?_, ?_⟩,
      var_le_of_lip fun s t => ?_, fun t => pt_im hy⟩
  · simp
  · simp
  · change dist (pt (x + s * (x' - x)) y) (pt (x + t * (x' - x)) y) ≤ _
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    rw [pt_im hy, pt_im hy, Real.sqrt_mul_self hy.le, pt_coe hy, pt_coe hy,
      div_mul_eq_mul_div]
    gcongr
    rw [dist_eq_norm]
    have :
      (⟨x + s * (x' - x), y⟩ : ℂ) - ⟨x + t * (x' - x), y⟩ =
        (((x' - x) * (s - t) : ℝ) : ℂ) :=
      by
      apply Complex.ext
      · simp only [sub_re, ofReal_re]; ring
      · simp only [sub_im, ofReal_im]; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm x' x]

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near

/-! ## Areas -/

/-- the hyperbolic area of a Euclidean disk below height `2y` -/
lemma volume_disk {w : ℂ} {r y : ℝ} (hr : 0 < r) (hy : 0 < y)
    (hw : ∀ z ∈ ball w r, 0 < z.im ∧ z.im ≤ 2 * y) :
    ENNReal.ofReal (π * r ^ 2 / (4 * y ^ 2)) ≤ volume {z : ℍ | (z : ℂ) ∈ ball w r} :=
  by
  have himg : UpperHalfPlane.coe '' {z : ℍ | (z : ℂ) ∈ ball w r} = ball w r :=
    by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hz; exact ⟨⟨z, (hw z hz).1⟩, hz, rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral, himg]
  calc
    ENNReal.ofReal (π * r ^ 2 / (4 * y ^ 2)) =
        ∫⁻ _ in ball w r, ENNReal.ofReal (1 / (4 * y ^ 2)) :=
      by
      rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, ←
        ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity), ←
        ENNReal.ofReal_mul (by positivity)]
      congr 1; simp; field_simp
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
      obtain ⟨h1, h2⟩ := hw z hz
      have h3 : ((1 / ‖z.im‖₊ : NNReal) : ℝ) = 1 / z.im := by simp [abs_of_pos h1]
      have h4 : ENNReal.ofReal (1 / (4 * y ^ 2)) ≤ ENNReal.ofReal ((1 / z.im) ^ 2) :=
        by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_pow, one_pow]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      refine h4.trans (le_of_eq ?_)
      rw [← h3, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
      norm_cast

/-- **Area and displacement.** If a holomorphic map moves a point at distance `1/4` from `z₀` to
distance `δ` from `F z₀`, then
the image of the ball of radius `1/2` about `z₀` has area at least `c δ²`: otherwise it misses two
points at a small
scale, and Schottky's theorem bounds `δ`. This replaces (9.3) of the paper. -/
theorem area_lower (hS : Schottky) : ∃ c : ℝ, 0 < c ∧ ∀ (F : ℍ → ℍ), Hol (up F) → ∀ z₀ v : ℍ,
    dist v z₀ ≤ 1 / 4 →
    ENNReal.ofReal (c * dist (F v) (F z₀) ^ 2) ≤ volume (F '' ball z₀ (1 / 2)) := by
  obtain ⟨S₀, hS₀⟩ := schottkyH hS 1 (r := 1 / 4) (R := 1 / 2) (by norm_num)
  obtain ⟨S, hS1, hS0⟩ : ∃ S, S₀ ≤ S ∧ 0 ≤ S := ⟨max S₀ 0, le_max_left _ _, le_max_right _ _⟩
  refine ⟨π / (64 * (5 * S + 3) ^ 2), by positivity, fun F hF z₀ v hv => ?_⟩
  by_contra! hlt
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (F v) (F z₀) := ⟨_, rfl⟩
  rw [← hδ] at hlt
  have hδ1 : δ ≤ 1 / 4 := hδ ▸ (schwarz_pick hF v z₀).trans hv
  have hδ0 : 0 < δ := by
    rcases (hδ ▸ dist_nonneg : 0 ≤ δ).eq_or_lt with h | h
    · rw [← h] at hlt; simp at hlt
    · exact h
  obtain ⟨y, hy⟩ : ∃ y, y = (F z₀).im := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ (F z₀).im_pos
  obtain ⟨s, hs⟩ : ∃ s, s = δ / (5 * S + 3) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have hsy : 0 < s * y := mul_pos hs0 hy0
  have hsy1 : s * y ≤ y := by nlinarith
  -- omitted points
  have homit : ∀ σ : ℝ, ∃ a ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4), ∀ z ∈ ball z₀ (1
      / 2), (F z : ℂ) ≠ a := by
    intro σ
    by_contra! hc
    have him : ∀ z ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4), 0 < z.im ∧ z.im ≤ 2 * y :=
        fun z hz => by
      have h1 := (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_im, add_im, ofReal_im, add_zero, UpperHalfPlane.coe_im, ← hy, abs_lt] at h1
      constructor <;> linarith
    have h1 := volume_disk (by positivity) hy0 him
    have h2 : {z : ℍ | (z : ℂ) ∈ ball ((F z₀ : ℂ) + (σ * (s * y) : ℝ)) (s * y / 4)}
        ⊆ F '' ball z₀ (1 / 2) := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hc z hz
      exact ⟨w, hw, UpperHalfPlane.ext hwz⟩
    refine absurd (h1.trans (measure_mono h2)) (not_le.2 (hlt.trans_le (le_of_eq ?_)))
    congr 1; rw [hs]; field_simp; ring
  obtain ⟨a, ha, hao⟩ := homit 1
  obtain ⟨b, hb, hbo⟩ := homit (-1)
  have ha' : ‖(F z₀ : ℂ) - a‖ ≤ 5 / 4 * (s * y) := by
    have e : (F z₀ : ℂ) - a = -(a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ))) - (1 * (s * y) : ℝ) :=
        by push_cast; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [mem_ball_iff_norm.1 ha]
  have hab : b - a = (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) - (a - ((F z₀ : ℂ) + (1 * (s * y)
      : ℝ))) - (2 * (s * y) : ℝ) := by
    push_cast; ring
  have hab1 : 3 / 2 * (s * y) ≤ ‖b - a‖ := by
    have h1 := norm_sub_norm_le ((2 * (s * y) : ℝ) : ℂ) ((b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ)))
        - (a - ((F z₀ : ℂ) + (1 * (s * y) : ℝ))))
    rw [norm_sub_rev ((2 * (s * y) : ℝ) : ℂ), ← hab, norm_real, Real.norm_of_nonneg (by linarith)]
        at h1
    have h2 := norm_sub_le (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) (a - ((F z₀ : ℂ) + (1 * (s * y)
        : ℝ)))
    linarith [mem_ball_iff_norm.1 ha, mem_ball_iff_norm.1 hb]
  have hab2 : ‖b - a‖ ≤ 5 / 2 * (s * y) := by
    rw [hab]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_sub_le (b - ((F z₀ : ℂ) + (-1 * (s * y) : ℝ))) (a - ((F z₀ : ℂ) + (1 * (s * y)
        : ℝ)))
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [mem_ball_iff_norm.1 ha, mem_ball_iff_norm.1 hb]
  have hab0 : 0 < ‖b - a‖ := by linarith
  have hne : b - a ≠ 0 := norm_pos_iff.1 hab0
  have h1 := hS₀ (fun z => ((F z : ℂ) - a) / (b - a)) (hF.post (g := fun w => (w - a) / (b - a))
      fun z => by fun_prop) z₀ v
    (fun z hz => ⟨div_ne_zero (sub_ne_zero.2 (hao z hz)) hne, fun h => hbo z hz (by
      rw [div_eq_one_iff_eq hne] at h; linear_combination h)⟩) hv (by
      rw [norm_div, div_le_one hab0]; linarith)
  rw [norm_div, div_le_iff₀ hab0] at h1
  have h2 : ‖(F v : ℂ) - F z₀‖ ≤ (5 / 2 * S + 5 / 4) * (s * y) := by
    have e : (F v : ℂ) - F z₀ = (F v - a) - (F z₀ - a) := by ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    have h3 : S₀ * ‖b - a‖ ≤ S * (5 / 2 * (s * y)) := (mul_le_mul_of_nonneg_right hS1
        hab0.le).trans (mul_le_mul_of_nonneg_left hab2 hS0)
    linarith
  have h3 := UpperHalfPlane.le_dist_coe (F v) (F z₀)
  rw [dist_eq_norm, ← hδ, ← hy] at h3
  have h4 : δ / 2 ≤ 1 - Real.exp (-δ) := by
    have h5 := Real.abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_pos hδ0]; linarith)
    have := (abs_le.1 h5).2
    nlinarith
  have h5 : y * (δ / 2) ≤ y * ((5 / 2 * S + 5 / 4) * s) := by
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 hy0.le
      _ ≤ _ := h3.trans h2
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_left h5 hy0
  have h7 : s * (5 * S + 3) = δ := by rw [hs]; field_simp
  nlinarith

/-- holomorphic maps with nonvanishing derivative are open -/
lemma isOpenMap_of_dh_ne {F : ℍ → ℍ} (hF : Hol (up F)) (h : ∀ z, dh (up F) z ≠ 0) :
    IsOpenMap F := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : AnalyticAt ℂ (up F ∘ UpperHalfPlane.ofComplex) z :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hF ⟨z, hz⟩).differentiableWithinAt) hU) _
      z.im_pos
  have h2 : HasStrictDerivAt (up F ∘ UpperHalfPlane.ofComplex) (dh (up F) z) z :=
    h1.hasStrictDerivAt
  have h3 := h2.map_nhds_eq (h z)
  have h4 : (up F ∘ UpperHalfPlane.ofComplex) z = (F z : ℂ) := by simp
  rw [h4] at h3
  have h5 := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
  have h6 := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq (F z)
  rw [← h5, Filter.map_map] at h3
  have h7 :
    (up F ∘ UpperHalfPlane.ofComplex) ∘ UpperHalfPlane.coe = UpperHalfPlane.coe ∘ F := by
    funext w; simp
  rw [h7, ← Filter.map_map, ← h6] at h3
  exact (Filter.map_injective UpperHalfPlane.isOpenEmbedding_coe.injective h3).ge

/--
**Packing.** At most `M` points in a ball of radius `1/2` have mutual distances at least `1/4`.
-/
lemma packing :
    ∃ M : ℕ,
      ∀ {ι : Type} (S : Finset ι) (P : ι → ℍ) (x : ℍ),
        (∀ i ∈ S, dist (P i) x ≤ 1 / 2) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / 4 ≤ dist (P i) (P j)) → S.card ≤ M :=
  by
  classical
  obtain ⟨t, -, ht⟩ :=
    (isCompact_closedBall UpperHalfPlane.I (1 / 2)).elim_nhds_subcover
      (fun z => ball z (1 / 8)) fun z _ => ball_mem_nhds z (by norm_num)
  refine ⟨t.card, fun S P x h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) x UpperHalfPlane.I
  have h3 : ∀ i ∈ S, ∃ z ∈ t, dist (g • P i) z < 1 / 8 := fun i hi => by
    have : g • P i ∈ closedBall UpperHalfPlane.I (1 / 2) := by
      rw [mem_closedBall, ← hg, dist_smul]
      exact h1 i hi
    have := ht this
    simp only [mem_iUnion, mem_ball] at this
    obtain ⟨z, hz, h⟩ := this; exact ⟨z, hz, h⟩
  choose! φ hφ1 hφ2 using h3
  refine Finset.card_le_card_of_injOn φ hφ1 fun i hi j hj hij => ?_
  by_contra hne
  have h4 := h2 i hi j hj hne
  have h5 := hφ2 i hi; have h6 := hφ2 j hj
  rw [← dist_smul g] at h4
  rw [← hij] at h6
  linarith [dist_triangle_right (g • P i) (g • P j) (φ i)]

/-- finite families with bounded multiplicity -/
lemma sum_volume_le {ι : Type} (S : Finset ι) (A : ι → Set ℍ)
    (hA : ∀ i ∈ S, MeasurableSet (A i)) (M : ℕ)
    (hM : ∀ x, ∀ T ⊆ S, (∀ i ∈ T, x ∈ A i) → T.card ≤ M) :
    ∑ i ∈ S, volume (A i) ≤ M * volume (⋃ i ∈ S, A i) := by
  classical
  have h1 : ∑ i ∈ S, volume (A i) = ∫⁻ x, ∑ i ∈ S, (A i).indicator 1 x := by
    rw [lintegral_finsetSum' _ fun i hi => (measurable_one.indicator (hA i hi)).aemeasurable]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hA i hi)).symm
  have hU : MeasurableSet (⋃ i ∈ S, A i) := S.measurableSet_biUnion hA
  rw [h1, ← lintegral_indicator_one hU, ← lintegral_const_mul _ (measurable_one.indicator hU)]
  refine lintegral_mono fun x => ?_
  have h2 : ∑ i ∈ S, (A i).indicator (1 : ℍ → ℝ≥0∞) x = (S.filter fun i => x ∈ A i).card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]
  simp only
  rw [h2]
  by_cases hx : x ∈ ⋃ i ∈ S, A i
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    exact_mod_cast hM x _ (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2
  · rw [indicator_of_notMem hx, mul_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i hi hxi; exact hx (mem_biUnion hi hxi)

/-- a connected set covered by finitely many balls -/
lemma dist_le_sum_radii {A : Set ℍ} (hA : IsPreconnected A) {ι : Type} (S : Finset ι)
    (P : ι → ℍ) (R : ι → ℝ) (hR : ∀ i ∈ S, 0 ≤ R i)
    (h : ∀ x ∈ A, ∃ i ∈ S, dist x (P i) ≤ R i) {x y : ℍ} (hx : x ∈ A) (hy : y ∈ A) :
    dist x y ≤ ∑ i ∈ S, 2 * R i :=
  by
  have h1 : Icc 0 (dist x y) ⊆ (fun z => dist x z) '' A :=
    by
    have :=
      (hA.image (fun z => dist x z) (by fun_prop)).ordConnected.out ⟨x, hx, dist_self x⟩
        ⟨y, hy, rfl⟩
    exact this
  have h2 :
    (fun z => dist x z) '' A ⊆ ⋃ i ∈ S, Icc (dist x (P i) - R i) (dist x (P i) + R i) :=
    by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi, h3⟩ := h z hz
    refine mem_biUnion hi ⟨?_, ?_⟩
    · have := dist_triangle x z (P i); simp only; linarith
    · have := dist_triangle_right x z (P i); simp only; linarith
  have h3 :=
    (measure_mono (h1.trans h2)).trans (measure_biUnion_finset_le (μ := volume) S _)
  rw [Real.volume_Icc, sub_zero] at h3
  have h4 :
    ∀ i,
      volume (Icc (dist x (P i) - R i) (dist x (P i) + R i)) = ENNReal.ofReal (2 * R i) :=
    fun i => by rw [Real.volume_Icc]; congr 1; ring
  simp only [h4] at h3
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => by have := hR i hi; positivity] at h3
  exact
    (ENNReal.ofReal_le_ofReal_iff
          (Finset.sum_nonneg fun i hi => by have := hR i hi; positivity)).1
      h3

/--
`i₀, …, i_{m}` in increasing order: a set of times on a path of length at most `ℓ`, whose points
have mutual distances at
least `r`, has at most `1 + ℓ / r` elements. -/
lemma card_times (c : unitInterval → ℍ) {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r)
    (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ) (S : Finset unitInterval)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist (c s) (c t)) : (S.card : ℝ) ≤ 1 + ℓ / r :=
  by
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]; have : 0 ≤ ℓ / r := by positivity
    push_cast; linarith
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  set e := S.orderEmbOfFin hm
  set u : ℕ → unitInterval := fun j => e ⟨min j m, by omega⟩
  have hu : Monotone u := fun i j hij => e.monotone (by simp only [Fin.mk_le_mk]; omega)
  have h1 := sum_dist_le c hℓ hv hu m
  have h2 :
    ∑ _i ∈ Finset.range m, r ≤ ∑ i ∈ Finset.range m, dist (c (u (i + 1))) (c (u i)) :=
    by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine hS _ (S.orderEmbOfFin_mem hm _) _ (S.orderEmbOfFin_mem hm _) fun h => ?_
    have := e.injective h
    simp only [Fin.mk.injEq] at this; omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [hm]; push_cast
  have : (m : ℝ) ≤ ℓ / r := by rw [le_div_iff₀ hr]; linarith
  linarith

/-- **The area of one lifted neighborhood** (Section 9.2, "Counting area"). `c` is a path in `ℍ`
of length at most `2K`, `J` the
lift of the inclusion `X_a ⊂ X`, `q = π ∘ J` the covering of `X_a`. The part of the lifted path
within `Λ - 1` of its end
has a neighborhood `U`, inside the ball of radius `Λ` and inside `J` of the unit neighborhood of
`c`, whose area is
at least `(Λ - 1)² / (C K)`. -/
theorem one_index (hS : Schottky) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℍ → ℍ) (q : ℍ → ℂ)
    (c : unitInterval → ℍ) (K Λ : ℝ),
    Hol (up J) → (∀ z, dh (up J) z ≠ 0) → Continuous c → 1 ≤ K → eVariationOn c univ ≤
        ENNReal.ofReal (2 * K) →
    (∀ z z', J z = J z' → q z = q z') →
    (∀ z z', q z = q z' → ∃ g : ℍ → ℍ, g z = z' ∧ (∀ w, q (g w) = q w) ∧ ∀ v w, dist (g v)
        (g w) = dist v w) →
    (∀ z z', (∃ t, dist z (c t) < 1) → (∃ t, dist z' (c t) < 1) → q z = q z' → J z = J z') →
    1 ≤ Λ → Λ ≤ dist (J (c 0)) (J (c 1)) →
    ∃ U : Set ℍ, MeasurableSet U ∧ U ⊆ ball (J (c 1)) Λ ∧ (∀ x ∈ U, ∃ z, J z = x ∧ ∃ t,
        dist z (c t) < 1) ∧
      ENNReal.ofReal ((Λ - 1) ^ 2) ≤ ENNReal.ofReal (C * K) * volume U := by
  classical
  obtain ⟨c₀, hc₀, harea⟩ := area_lower hS
  obtain ⟨M, hM⟩ := packing
  refine ⟨36 * (M + 1) / c₀, by positivity, fun J q c K Λ hJ hJ' hc hK hv hJq hdeck hinj
      hΛ hdist => ?_⟩
  have hK0 : 0 ≤ 2 * K := by linarith
  have hJlip : ∀ z w, dist (J z) (J w) ≤ dist z w := fun z w => schwarz_pick hJ z w
  set u := J (c 1) with hu
  -- the terminal subarc
  obtain ⟨t₀, ht₀, ht₁⟩ : ∃ t₀ : unitInterval, Λ - 1 ≤ dist (J (c t₀)) u ∧ ∀ t,
      t₀ ≤ t → dist (J (c t)) u ≤ Λ - 1 := by
    have hcont : Continuous fun t => dist (J (c t)) u := ((hJ.upc.comp hc).dist continuous_const)
    obtain ⟨t₀, ht₀, hmax⟩ := (isClosed_Ici.preimage hcont : IsClosed ((fun t => dist (J
        (c t)) u) ⁻¹' Ici (Λ - 1))).isCompact.exists_isGreatest
      ⟨0, by change Λ - 1 ≤ _; linarith⟩
    refine ⟨t₀, ht₀, fun t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · -- a limit from the right
      by_contra! hlt
      have h1 : t₀ < 1 := lt_of_le_of_ne t₀.property.2 fun h => by
        rw [h] at hlt; rw [hu, dist_self] at hlt; linarith
      have h2 : ∀ᶠ t in 𝓝[>] t₀, Λ - 1 < dist (J (c t)) u := nhdsWithin_le_nhds
          (hcont.continuousAt.eventually_const_lt hlt)
      have : (𝓝[>] t₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h1⟩
      obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
      exact absurd (hmax h3.le) (not_le.2 h4)
    · by_contra! hlt
      exact absurd (hmax hlt.le) (not_le.2 ht)
  -- a maximal separated set of times
  set Sep : Finset unitInterval → Prop := fun S => (∀ s ∈ S, t₀ ≤ s) ∧ ∀ s ∈ S, ∀ t ∈ S,
      s ≠ t → ∀ z z', q z = q (c s) → q z' = q (c t) →
    1 / 4 ≤ dist z z' with hSep
  have hcard : ∀ S, Sep S → S.card ≤ ⌊1 + 2 * K / (1 / 4)⌋₊ := fun S hS =>
    Nat.le_floor (card_times c hK0 (by norm_num) hv S fun s hs t ht hst => hS.2 s hs t ht
        hst _ _ rfl rfl)
  obtain ⟨S, hSS, hSmax⟩ : ∃ S, Sep S ∧ ∀ T, Sep T → T.card ≤ S.card := by
    have hP : ∃ m, ∃ S, Sep S ∧ S.card = m := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hb : ∀ m, (∃ S, Sep S ∧ S.card = m) → m ≤ ⌊1 + 2 * K / (1 / 4)⌋₊ :=
        by rintro m ⟨S, h1, rfl⟩; exact hcard S h1
    obtain ⟨S, h1, h2⟩ := Nat.findGreatest_spec (P := fun m => ∃ S, Sep S ∧ S.card = m)
        (hb 0 ⟨∅, ⟨by simp, by simp⟩, rfl⟩)
      ⟨∅, ⟨by simp, by simp⟩, rfl⟩
    exact ⟨S, h1, fun T hT => h2 ▸ Nat.le_findGreatest (hb _ ⟨T, hT, rfl⟩) ⟨T, hT, rfl⟩⟩
  have hScard : (S.card : ℝ) ≤ 9 * K := by
    have := card_times c hK0 (r := 1 / 4) (by norm_num) hv S fun s hs t ht hst => hSS.2 s
        hs t ht hst _ _ rfl rfl
    linarith
  set A : unitInterval → Set ℍ := fun s => J '' ball (c s) (1 / 2) with hA
  have hAo : ∀ s, IsOpen (A s) := fun s => isOpenMap_of_dh_ne hJ hJ' _ isOpen_ball
  have hAball : ∀ s, A s ⊆ ball (J (c s)) (1 / 2) := by
    rintro s _ ⟨v, hv, rfl⟩; exact (hJlip v (c s)).trans_lt hv
  set a : unitInterval → ℝ := fun s => (volume (A s)).toReal with ha
  have hAfin : ∀ s, volume (A s) ≠ ⊤ := fun s =>
    ((measure_mono ((hAball s).trans ball_subset_closedBall)).trans_lt
        (isCompact_closedBall _ _).measure_lt_top).ne
  set R : unitInterval → ℝ := fun s => √(a s / c₀) with hR
  have hR0 : ∀ s, 0 ≤ R s := fun s => Real.sqrt_nonneg _
  have hosc : ∀ s v, dist v (c s) ≤ 1 / 4 → dist (J v) (J (c s)) ≤ R s := fun s v hv => by
    have h1 := harea J hJ (c s) v hv
    rw [ENNReal.ofReal_le_iff_le_toReal (hAfin s)] at h1
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc₀, mul_comm]; exact h1
  -- covering
  have hcov : ∀ x ∈ (fun t => J (c t)) '' Icc t₀ 1, ∃ s ∈ S, dist x (J (c s)) ≤ R s := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htS : t ∈ S
    · exact ⟨t, htS, by rw [dist_self]; exact hR0 t⟩
    have hnot : ¬ Sep (insert t S) := fun h => by
      have := hSmax _ h; rw [Finset.card_insert_of_notMem htS] at this; omega
    -- a point of `S` near `t`
    obtain ⟨s, hs, z, z', hz, hz', hzz⟩ : ∃ s ∈ S, ∃ z z', q z = q (c s) ∧ q z' = q (c t)
        ∧ dist z z' < 1 / 4 := by
      by_contra! hc'
      refine hnot ⟨fun s hs => ?_, fun s hs s' hs' hne z z' hz hz' => ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ht.1
        · exact hSS.1 s hs
      · rcases Finset.mem_insert.1 hs with h1 | h1 <;> rcases Finset.mem_insert.1 hs' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [dist_comm]; exact hc' s' h2 z' z hz' (h1 ▸ hz)
        · exact hc' s h1 z z' hz (h2 ▸ hz')
        · exact hSS.2 s h1 s' h2 hne z z' hz hz'
    obtain ⟨g, hg1, hg2, hg3⟩ := hdeck z (c s) hz
    have h1 : dist (g z') (c s) < 1 / 4 := by rw [← hg1, hg3, dist_comm]; exact hzz
    have h2 : J (g z') = J (c t) := hinj _ _ ⟨s, by linarith⟩ ⟨t, by simp⟩ (by rw [hg2, hz'])
    exact ⟨s, hs, by simp only; rw [← h2]; exact hosc s _ h1.le⟩
  have hconn : IsPreconnected ((fun t => J (c t)) '' Icc t₀ 1) :=
    isPreconnected_Icc.image _ (hJ.upc.comp hc).continuousOn
  have hsum := dist_le_sum_radii hconn S (fun s => J (c s)) R (fun s _ => hR0 s) hcov
    (mem_image_of_mem _ (left_mem_Icc.2 t₀.property.2)) (mem_image_of_mem _
        (right_mem_Icc.2 t₀.property.2))
  -- multiplicity
  have hmult : ∀ x, ∀ T ⊆ S, (∀ s ∈ T, x ∈ A s) → T.card ≤ M := by
    intro x T hT hx
    rcases T.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    choose! v hv1 hv2 using hx
    have h1 : ∀ s ∈ T, ∃ y, q y = q (c s) ∧ dist y (v s₀) ≤ 1 / 2 := fun s hs => by
      obtain ⟨g, hg1, hg2, hg3⟩ := hdeck (v s) (v s₀) (hJq _ _ ((hv2 s hs).trans (hv2 s₀ hs₀).symm))
      refine ⟨g (c s), hg2 _, ?_⟩
      rw [← hg1, hg3, dist_comm]; exact (mem_ball.1 (hv1 s hs)).le
    choose! y hy1 hy2 using h1
    exact hM T y (v s₀) hy2 fun s hs t ht hst => hSS.2 s (hT hs) t (hT ht)
        hst _ _ (hy1 s hs) (hy1 t ht)
  have hvol := sum_volume_le S A (fun s _ => (hAo s).measurableSet) M hmult
  refine ⟨⋃ s ∈ S, A s, S.measurableSet_biUnion fun s _ => (hAo s).measurableSet, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun s hs x hx => ?_
    have h1 := hAball s hx
    have h2 := ht₁ s (hSS.1 s hs)
    rw [mem_ball] at h1 ⊢
    linarith [dist_triangle x (J (c s)) u]
  · intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨s, -, v, hv, rfl⟩ := hx
    exact ⟨v, rfl, s, by rw [mem_ball] at hv; linarith⟩
  · -- Cauchy-Schwarz
    have h1 : Λ - 1 ≤ ∑ s ∈ S, 2 * R s := ht₀.trans hsum
    have h2 : (∑ s ∈ S, 2 * R s) ^ 2 ≤ S.card * ∑ s ∈ S, (2 * R s) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h3 : ∑ s ∈ S, (2 * R s) ^ 2 = 4 / c₀ * ∑ s ∈ S, a s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : 0 ≤ a s / c₀ := div_nonneg ENNReal.toReal_nonneg hc₀.le
      rw [mul_pow, hR, Real.sq_sqrt this]; ring
    have h4 : 0 ≤ ∑ s ∈ S, a s := Finset.sum_nonneg fun s _ => ENNReal.toReal_nonneg
    have h5 : (Λ - 1) ^ 2 ≤ 36 * K / c₀ * ∑ s ∈ S, a s := by
      calc (Λ - 1) ^ 2 ≤ (∑ s ∈ S, 2 * R s) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ ≤ S.card * (4 / c₀ * ∑ s ∈ S, a s) := h3 ▸ h2
        _ ≤ 9 * K * (4 / c₀ * ∑ s ∈ S, a s) := mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = _ := by ring
    have h6 : ENNReal.ofReal (∑ s ∈ S, a s) = ∑ s ∈ S, volume (A s) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun s _ => ENNReal.ofReal_toReal (hAfin s)
    calc ENNReal.ofReal ((Λ - 1) ^ 2) ≤ ENNReal.ofReal (36 * K / c₀) * ∑ s ∈ S, volume (A s) := by
          rw [← h6, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h5
      _ ≤ ENNReal.ofReal (36 * K / c₀) * (M * volume (⋃ s ∈ S, A s)) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hc₀.le
        nlinarith

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near

/-! ## The sum of the areas -/

/--
**Disjoint areas** (end of the proof of Lemma 9.4). Sets `U i` in universal coverings `P i` of the
plane without `N`
points, such that points over the same point of the plane lie in the same covering and agree, and
such that a point lies
in at most `M` of them: the sum of the areas is at most `M` times the area of the plane without
`N` points.
-/
theorem sum_areas (hGB : GaussBonnet) {S : Finset ℂ} (hS : 2 ≤ S.card) {n : ℕ}
    (P : ℕ → ℍ → ℂ) (hP : ∀ i, Cov ((S : Set ℂ)ᶜ) (P i)) (U : ℕ → Set ℍ)
    (hU : ∀ i < n, MeasurableSet (U i))
    (hag : ∀ i < n, ∀ j < n, ∀ x ∈ U i, ∀ y ∈ U j, P i x = P j y → P i = P j ∧ x = y)
    {M : ℕ}
    (hM :
      ∀ x,
        ∀ T ⊆ Finset.range n,
          (∀ i ∈ T, x ∈ U i) → (∀ i ∈ T, ∀ j ∈ T, P i = P j) → T.card ≤ M) :
    ∑ i ∈ Finset.range n, volume (U i) ≤ M * ENNReal.ofReal (2 * π * (S.card - 1)) := by
  classical
  have h1 :
    ∀ p : ℍ → ℂ,
      Cov ((S : Set ℂ)ᶜ) p →
        ∃ g k : ℍ → ℍ,
          Hol (up g) ∧
            Hol (up k) ∧ (∀ z, P 0 (g z) = p z) ∧ (∀ z, k (g z) = z) ∧ ∀ z, g (k z) = z :=
    by
    intro p hp
    obtain ⟨b, hb⟩ := (hP 0).surj (p UpperHalfPlane.I) (hp.maps _)
    obtain ⟨g, k, hg, hk, a1, -, -, a4, a5, -, -⟩ := hp.exists_iso (hP 0) hb
    exact ⟨g, k, hg, hk, a1, a4, a5⟩
  choose! g k hg hk hgp hkg hgk using h1
  set B : ℕ → Set ℍ := fun i => g (P i) '' U i with hB
  have hBk : ∀ i, B i = k (P i) ⁻¹' U i := fun i =>
    by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_preimage, hkg _ (hP i)]; exact hy
    · intro hx; exact ⟨_, hx, hgk _ (hP i) x⟩
  have hBm : ∀ i < n, MeasurableSet (B i) := fun i hi => by
    rw [hBk]
    exact (hk _ (hP i)).upc.measurable (hU i hi)
  have hvol : ∀ i < n, volume (U i) ≤ volume (B i) := fun i hi =>
    by
    have h2 : k (P i) '' B i = U i := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hkg _ (hP i)]; exact hy
      · intro hx;
        exact
          ⟨_, ⟨x, hx, rfl⟩, hkg _ (hP i) x⟩
            -- the inverse isometry does not decrease areas
    have h3 :=
      volume_image_ge (hg _ (hP i)) (E := U i) (hU i hi)
        (fun x _ y _ hxy => by rw [← hkg _ (hP i) x, hxy, hkg _ (hP i)]) (κ := 1)
        zero_le_one fun z _ => ?_
    · simpa using h3
    · -- the derivative of `g` at `z` is an isometry
      have h4 := sp_deriv (hk _ (hP i)) (g (P i) z)
      rw [hkg _ (hP i)] at h4
      have h5 : dh (up (k (P i))) (g (P i) z) * dh (up (g (P i))) z = 1 :=
        by
        rw [← dh_comp (hk _ (hP i)) (hg _ (hP i)), ← dh_id z]
        congr 1; funext w; simp [hkg _ (hP i) w]
      have h6 : ‖dh (up (k (P i))) (g (P i) z)‖ * ‖dh (up (g (P i))) z‖ = 1 := by
        rw [← norm_mul, h5, norm_one]
      rw [one_mul]
      calc
        (g (P i) z).im =
            ‖dh (up (g (P i))) z‖ * (‖dh (up (k (P i))) (g (P i) z)‖ * (g (P i) z).im) :=
          by rw [← mul_assoc, mul_comm ‖dh (up (g (P i))) z‖, h6, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  have hsame :
    ∀ i < n,
      ∀ j < n,
        ∀ x ∈ U i, ∀ y ∈ U j, P 0 (g (P i) x) = P 0 (g (P j) y) → P i = P j ∧ x = y :=
    fun i hi j hj x hx y hy h =>
    hag i hi j hj x hx y hy (by rwa [hgp _ (hP i), hgp _ (hP j)] at h)
  have hmult :=
    sum_volume_le (Finset.range n) B (fun i hi => hBm i (Finset.mem_range.1 hi)) M
      fun x T hT hx =>
      by
      rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp
      have hlt : ∀ i ∈ T, i < n := fun i hi => Finset.mem_range.1 (hT hi)
      have h2 : ∀ i ∈ T, ∃ y ∈ U i, g (P i) y = x := fun i hi => hx i hi
      choose! y hy hyx using h2
      have h3 : ∀ i ∈ T, P i = P i₀ ∧ y i = y i₀ := fun i hi =>
        hsame i (hlt i hi) i₀ (hlt _ hi₀) _ (hy i hi) _ (hy _ hi₀)
          (by rw [hyx i hi, hyx _ hi₀])
      exact
        hM (y i₀) T hT (fun i hi => (h3 i hi).2 ▸ hy i hi) fun i hi j hj =>
          (h3 i hi).1.trans (h3 j hj).1.symm
  have hinj : InjOn (P 0) (⋃ i ∈ Finset.range n, B i) :=
    by
    intro x hx y hy hxy
    simp only [mem_iUnion, Finset.mem_range] at hx hy
    obtain ⟨i, hi, x, hx, rfl⟩ := hx
    obtain ⟨j, hj, y, hy, rfl⟩ := hy
    obtain ⟨h4, h5⟩ := hsame i hi j hj x hx y hy hxy
    rw [h4, h5]
  calc
    ∑ i ∈ Finset.range n, volume (U i) ≤ ∑ i ∈ Finset.range n, volume (B i) :=
      Finset.sum_le_sum fun i hi => hvol i (Finset.mem_range.1 hi)
    _ ≤ _ := hmult
    _ ≤ _ := by
      gcongr
      exact
        hGB S hS (P 0) (hP 0) _
          ((Finset.range n).measurableSet_biUnion fun i hi => hBm i (Finset.mem_range.1 hi))
          hinj

/-! ## The setting -/

/-- the base point of `ℍ`, which corresponds to `0 ∈ 𝔻` -/
noncomputable abbrev o : ℍ := UpperHalfPlane.I

/-- a self-map of the disk, on `ℍ` -/
noncomputable def toH (F : ℂ → ℂ) (z : ℍ) : ℍ :=
  if h : ‖F (ycay o z)‖ < 1 then ⟨cay o (F (ycay o z)), cay_im o h⟩ else o

lemma ycay_toH {F : ℂ → ℂ} (hF : ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ < 1) (z : ℍ) :
    ycay o (toH F z) = F (ycay o z) :=
  by
  have h := hF _ (norm_ycay_lt o z)
  rw [toH, dite_eq_left h]; exact ycay_cay o h

lemma toH_hol {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (hF : ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ < 1) : Hol (up (toH F)) :=
  by
  refine
    hol_of (g := fun z => cay o (F ((z - o) / (z - conj (o : ℂ))))) (fun z => ?_) fun z =>
      ?_
  · have h1 := (hd_ycay o z).differentiableAt
    have h2 : (fun w : ℂ => (w - o) / (w - conj (o : ℂ))) z = ycay o z := rfl
    have h3 : DifferentiableAt ℂ F ((fun w : ℂ => (w - o) / (w - conj (o : ℂ))) z) :=
      hd.differentiableAt
        (isOpen_ball.mem_nhds (by rw [h2, mem_ball_zero_iff]; exact norm_ycay_lt o z))
    have h4 :
      DifferentiableAt ℂ (cay o) ((F ∘ fun w : ℂ => (w - o) / (w - conj (o : ℂ))) z) :=
      diff_cay o (hF _ (norm_ycay_lt o z))
    exact h4.comp (z : ℂ) (h3.comp (z : ℂ) h1)
  · have h := hF _ (norm_ycay_lt o z)
    rw [up_apply, toH, dite_eq_left h]; rfl

end MLC.Short

namespace MLC.Center.Data
open MLC.FinOrb MLC.Short
variable {C : ℝ} (D : Data C)

/--
the inverse lift `I_m` on `ℍ`, from the based disk at the vertex of `D_i` to that at the vertex of
`D_{i-m}`
-/
noncomputable def J (i : ℤ) (m : ℕ) : ℍ → ℍ :=
  toH (D.I i m)

lemma ycay_J (i : ℤ) (m : ℕ) (z : ℍ) : ycay o (D.J i m z) = D.I i m (ycay o z) :=
  ycay_toH (D.maps i m) z

lemma J_hol (i : ℤ) (m : ℕ) : Hol (up (D.J i m)) := toH_hol (D.diff i m) (D.maps i m)

lemma J_o (i : ℤ) (m : ℕ) : D.J i m o = o := ycay_inj o (by rw [ycay_J, ycay_self, D.zero])

lemma J_comp (i : ℤ) (a b : ℕ) (z : ℍ) : D.J (i - a) b (D.J i a z) = D.J i (a + b) z :=
  ycay_inj o (by rw [ycay_J, ycay_J, ycay_J, D.comp _ _ _ _ (norm_ycay_lt o z)])

lemma J_congr {i j : ℤ} (h : (D.nm : ℤ) ∣ j - i) : D.J j = D.J i := by funext m; rw [J, J,
    D.I_congr h]

end MLC.Center.Data

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-- the parameter `s` of internal modulus `e^{-2πs} = 1/2` -/
noncomputable def sh : ℝ := Real.log 2 / (2 * π)

lemma sh_pos : 0 < sh := div_pos (Real.log_pos one_lt_two) (by positivity)

/--
**The center `c = c_H` of a satellite component**: the map `f_c`, the cycle `W`, the based disks,
the basins, the
external rays (Sections 4, 5, 6.1 and 9.1 of the paper). It extends the data `D` of
`MLC/Center.lean`. Every field without a label is a
definition or an ACCEPTED fact (theory of coverings; Böttcher coordinates at `0` and at `∞`;
Douady-Hubbard), see
its docstring. The NEW fields are `p_per`, `vertex`, `Φ_zero` (qualitative, Lemma 5.2) and `sep`.
-/
structure Dyn {C : ℝ} (D : Data C) where
  /-- The quadratic parameter at the center of the component. -/
  c : ℂ
  /-- `w_i = f^i(0)`, indexed by integers modulo `n` -/
  w : ℤ → ℂ
  w_zero : w 0 = 0
  w_succ : ∀ i, w (i + 1) = f c (w i)
  w_per : ∀ i, w (i + (D.k * D.nm : ℕ)) = w i
  w_ne : ∀ i j, ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i → w j ≠ w i
  /--
  the based disk at the vertex of `D_i`, in the coordinate of `ℍ` in which `0 ∈ 𝔻` is `o` -/
  p : ℤ → ℍ → ℂ
  /-- a universal covering of `X = ℂ \ W` -/
  p_cov : ∀ i, Cov (range w)ᶜ (p i)
  /--
  NEW: [Jas26b, Lemma 5.2(a), (b)]: `D_i` and `D_{i+n₋}` have the same vertex ( the vertices form
  a cycle of period `n₋`)
  -/
  p_per : ∀ i, p (i + D.nm) = p i
  /-- NEW: [Jas26b, Section 5 and Lemma 5.2(a)]: the `n₋` vertices are distinct -/
  vertex : ∀ i j, p i o = p j o → (D.nm : ℤ) ∣ j - i
  /-- definition of the inverse lifts, `f^m ∘ π_{α'} ∘ I_m = π_α` (Section 6.1) -/
  p_J : ∀ i (m : ℕ) z, (f c)^[m] (p (i - m) (D.J i m z)) = p i z
  /--
  the inverse of the internal coordinate `b_i : D_i → 𝔻` (Böttcher coordinate at the
  superattracting cycle)
  -/
  B : ℤ → ℂ → ℂ
  B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1)
  B_inj : ∀ i, InjOn (B i) (ball 0 1)
  B_zero : ∀ i, B i 0 = w i
  B_per : ∀ i, B (i + (D.k * D.nm : ℕ)) = B i
  /-- the basins are disjoint -/
  B_disj :
    ∀ i j, ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i → ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → B i a ≠ B j b
  /-- `b_{i+1} ∘ f = b_i` for `i ≠ 0` and `b_1 ∘ f = b_0²`, so that `b_i ∘ F = b_i²` -/
  B_dyn :
    ∀ i,
      ∀ b : ℂ,
        ‖b‖ < 1 → f c (B i b) = B (i + 1) (if ((D.k * D.nm : ℕ) : ℤ) ∣ i then b ^ 2 else b)
  /-- the basins lie in the filled Julia set -/
  B_Gr : ∀ i, ∀ b : ℂ, ‖b‖ < 1 → Gr c (B i b) = 0
  /-- the lift of `z ↦ b_i^{-1}(e(z))` to the based disk at the vertex (coverings) -/
  Φ : ℤ → ℍ → ℍ
  Φ_hol : ∀ i, Hol (up (Φ i))
  Φ_p : ∀ i z, p i (Φ i z) = B i (ee z)
  /--
  NEW: [Jas26b, Lemma 5.2(a)], the arm of `D_i` lands at the vertex; the lift is chosen to start
  at `0`
  -/
  Φ_zero : ∀ i, Tendsto (fun s : ℝ => Φ i (pt 0 s)) (𝓝[>] 0) (𝓝 o)
  /-- the lifted arm is the one described by the data `D` -/
  Φ_arm : ∀ i (s : ℝ), 0 < s → ycay o (Φ i (pt 0 s)) = D.arm i s
  /--
  the point of depth `d` on the external ray of angle `ϑ`, `G_c = 2^{-d}` (Section 4); as `c ∈ M`,
  the rays are defined
    for all `d` and form the orbits of the Böttcher coordinate at `∞` -/
  ray : ℝ → ℝ → ℂ
  ray_cont : ∀ ϑ, Continuous (ray ϑ)
  ray_Gr : ∀ ϑ d, Gr c (ray ϑ d) = (2 : ℝ) ^ (-d)
  ray_dyn : ∀ ϑ d, f c (ray ϑ d) = ray (2 * ϑ) (d - 1)
  /--
  NEW: [Jas26b, Lemma 6.1(a)], `σ_i ≤ C r_i`, with the constant `C` of the data, where `σ_i =
  dist(w_i, W \ {w_i})` and `r_i = rad(D_i, w_i)`
  -/
  sep : ∀ i, ∃ j, ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i ∧ ‖w j - w i‖ ≤ C * ‖deriv (B i) 0‖

/-- NEW: **(8.1)** of [Jas26b] at the center of `H`, `0 ≤ log (rad(Ω_s, w_i) / r_i) ≤ L^C
2^{-s/n}` for `s/n ≥ C log L`, where
`Ω_s = {G_c < 2^{-s}}`. The radius is given by a Riemann map `ψ` of `Ω_s`, which exists since
`Ω_s` is a Jordan domain (ACCEPTED).
`lemma_8_2` in `MLC/Delay.lean` is (8.1) with conformal radii and `L = log (10 p)`; the passage
from it to this form is not carried out there.
PROVED where used (`Sect.eq81`); the labels give the origin. -/
def Eq81 {C : ℝ} {D : Data C} (Y : Dyn D) (C₈ L : ℝ) : Prop := ∀ s : ℝ, C₈ * Real.log L ≤ s / (D.k
    * D.nm : ℕ) → ∀ i,
  ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ InjOn ψ (ball 0 1) ∧ ψ '' ball 0 1 =
      {z | Gr Y.c z < (2 : ℝ) ^ (-s)} ∧ ψ 0 = Y.w i ∧
    0 ≤ Real.log (‖deriv ψ 0‖ / ‖deriv (Y.B i) 0‖) ∧
    Real.log (‖deriv ψ 0‖ / ‖deriv (Y.B i) 0‖) ≤ L ^ C₈ * (2 : ℝ) ^ (-(s / (D.k * D.nm : ℕ)))

namespace Dyn
variable {C : ℝ} {D : Data C} (Y : Dyn D)

lemma w_congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : Y.w j = Y.w i :=
  Data.per_congr Y.w_per h

lemma p_congr {i j : ℤ} (h : (D.nm : ℤ) ∣ j - i) : Y.p j = Y.p i := Data.per_congr Y.p_per h

lemma B_congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : Y.B j = Y.B i :=
  Data.per_congr Y.B_per h

/-- `W` as a finite set -/
noncomputable def W : Finset ℂ := (Finset.range (D.k * D.nm)).image fun i : ℕ => Y.w i

lemma exists_rep (D : Data C) (i : ℤ) :
    ∃ j : ℕ, j < D.k * D.nm ∧ ((D.k * D.nm : ℕ) : ℤ) ∣ i - j :=
  by
  have hn : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  refine ⟨(i % (D.k * D.nm : ℕ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos i hn; have := Int.emod_nonneg i hn.ne'; omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')]; exact Int.dvd_self_sub_emod

lemma coe_W : (Y.W : Set ℂ) = range Y.w := by
  ext z; simp only [W, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, mem_range]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, h⟩ := exists_rep D i
    exact ⟨j, hj, (Y.w_congr h).symm⟩

lemma card_W : Y.W.card = D.k * D.nm := by
  rw [W, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range, mem_Iio] at hi hj
  by_contra hne
  refine Y.w_ne i j (fun h => hne ?_) hij.symm
  have := Int.emod_emod_of_dvd
  obtain ⟨m, hm⟩ := h
  have h1 : |(j : ℤ) - i| < (D.k * D.nm : ℕ) := by rw [abs_lt]; omega
  have h2 := Int.eq_zero_of_abs_lt_dvd ⟨m, hm⟩ h1
  omega

lemma two_le_n (D : Data C) : 2 ≤ D.k * D.nm := by have := D.two_le; have := D.nm_pos; nlinarith

lemma cov' (i : ℤ) : Cov ((Y.W : Set ℂ)ᶜ) (Y.p i) := by rw [coe_W]; exact Y.p_cov i

lemma w_zero_iter (i : ℤ) (m : ℕ) : (f Y.c)^[m] (Y.w i) = Y.w (i + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← Y.w_succ]; push_cast; rw [add_assoc]

lemma dh_iter_ne (i : ℤ) (m : ℕ) (z : ℍ) : dh ((f Y.c)^[m] ∘ Y.p (i - m)) (D.J i m z) ≠ 0 :=
  by
  intro h
  have h1 : Hol ((f Y.c)^[m] ∘ Y.p (i - m)) :=
    (Y.p_cov _).hol.post fun _ => ((differentiable_f Y.c).iterate m) _
  have h2 := dh_comp h1 (D.J_hol i m) z
  rw [h, zero_mul] at h2
  have h3 : ((f Y.c)^[m] ∘ Y.p (i - m)) ∘ D.J i m = Y.p i := funext fun z => Y.p_J i m z
  rw [h3] at h2
  exact (Y.p_cov i).dh_ne z h2

lemma hol_iter (i : ℤ) (m : ℕ) : Hol ((f Y.c)^[m] ∘ Y.p i) :=
  (Y.p_cov _).hol.post fun _ => ((differentiable_f Y.c).iterate m) _

include Y in
lemma dh_J_ne (i : ℤ) (m : ℕ) (z : ℍ) : dh (up (D.J i m)) z ≠ 0 := by
  intro h
  have h2 := dh_comp (Y.hol_iter (i - m) m) (D.J_hol i m) z
  rw [h, mul_zero] at h2
  have h3 : ((f Y.c)^[m] ∘ Y.p (i - m)) ∘ D.J i m = Y.p i := funext fun z => Y.p_J i m z
  rw [h3] at h2
  exact (Y.p_cov i).dh_ne z h2

include Y in
/--
the only fixed point of `I = I_n` is `0`: otherwise `I_n = id` by Schwarz's lemma and `f^n = id`
on `X`, but `f` is even
-/
lemma fix_J (i : ℤ) {z : ℍ} (h : D.J i (D.k * D.nm) z = z) : z = o :=
  by
  have h1 : D.I i (D.k * D.nm) (ycay o z) = ycay o z := by rw [← D.ycay_J, h]
  by_contra hz
  have hz' : ycay o z ≠ 0 := fun h => hz (ycay_inj o (h.trans (ycay_self o).symm))
  have hu : ycay o z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_ycay_lt o z)
  obtain ⟨d1, d2, d3⟩ := D.dslope_facts i
  have h2 : dslope (D.R i) 0 (ycay o z) = 1 :=
    by
    have := d3 (ycay o z); rw [show D.R i (ycay o z) = ycay o z from h1] at this
    exact mul_left_cancel₀ hz' (by rw [mul_one]; exact this.symm)
  have h3 :
    EqOn (dslope (D.R i) 0) (Function.const ℂ (dslope (D.R i) 0 (ycay o z))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
      isOpen_ball d1 hu fun y hy =>
      by
      change ‖dslope (D.R i) 0 y‖ ≤ ‖dslope (D.R i) 0 (ycay o z)‖
      rw [h2, norm_one]; exact d2 y (mem_ball_zero_iff.1 hy)
  have h4 : ∀ v, D.J i (D.k * D.nm) v = v := fun v =>
    ycay_inj o
      (by
        rw [D.ycay_J, show D.I i (D.k * D.nm) = D.R i from rfl, d3,
          h3 (mem_ball_zero_iff.2 (norm_ycay_lt o v))];
        simp only [Function.const_apply]; rw [h2, mul_one])
  have h5 : Y.p (i - (D.k * D.nm : ℕ)) = Y.p i := Y.p_congr ⟨-D.k, by push_cast; ring⟩
  have h6 : ∀ v, (f Y.c)^[D.k * D.nm] (Y.p i v) = Y.p i v := fun v => by
    have := Y.p_J i (D.k * D.nm) v; rwa [h5, h4] at this
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x ∉ (insert 0 (Y.W ∪ Y.W.image Neg.neg) : Finset ℂ) :=
    Infinite.exists_notMem_finset _
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
    not_and] at hx
  obtain ⟨hx0, hx1, hx2⟩ := hx
  have hW : ∀ x, x ∉ Y.W → x ∈ (range Y.w)ᶜ := fun x hx => by rw [← coe_W]; exact hx
  obtain ⟨a, ha⟩ := (Y.p_cov i).surj x (hW x hx1)
  obtain ⟨b, hb⟩ := (Y.p_cov i).surj (-x) (hW (-x) fun h => hx2 _ h (neg_neg x))
  obtain ⟨m, hm⟩ : ∃ m, D.k * D.nm = m + 1 := ⟨D.k * D.nm - 1, by have := two_le_n D; omega⟩
  have h7 := h6 a; have h8 := h6 b
  rw [ha, hm, Function.iterate_succ_apply] at h7
  rw [hb, hm, Function.iterate_succ_apply, show f Y.c (-x) = f Y.c x by simp [f], h7] at h8
  exact hx0 (by linear_combination h8 / 2)

end Dyn

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## Uniqueness of lifts -/

/-- Uniqueness of lifts for a locally injective map. -/
lemma eq_of_locInj {A E β : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace E] [T2Space E] {q : E → β} {F G : A → E} (hF : Continuous F)
    (hG : Continuous G) (h : ∀ a, q (F a) = q (G a)) (hq : ∀ a, ∃ U ∈ 𝓝 (F a), InjOn q U)
    {a : A} (h0 : F a = G a) (b : A) : F b = G b :=
  by
  have h1 : IsClosed {x | F x = G x} := isClosed_eq hF hG
  have h2 : IsOpen {x | F x = G x} :=
    isOpen_iff_mem_nhds.2 fun x hx =>
      by
      obtain ⟨U, hU, hi⟩ := hq x
      filter_upwards [hF.continuousAt.preimage_mem_nhds hU,
        hG.continuousAt.preimage_mem_nhds (hx ▸ hU)] with y e1 e2
      exact hi e1 e2 (h y)
  have := IsClopen.eq_univ ⟨h1, h2⟩ ⟨a, h0⟩
  exact (this ▸ mem_univ b : b ∈ {x | F x = G x})

/-- Lifts with the same limit agree near it. -/
lemma eq_near_lim {A E β : Type*} [TopologicalSpace E] {q : E → β} {l : Filter A}
    {F G : A → E} {v : E} (hF : Tendsto F l (𝓝 v)) (hG : Tendsto G l (𝓝 v))
    (h : ∀ᶠ a in l, q (F a) = q (G a)) (hq : ∃ U ∈ 𝓝 v, InjOn q U) : ∀ᶠ a in l, F a = G a :=
  by
  obtain ⟨U, hU, hi⟩ := hq
  filter_upwards [hF hU, hG hU, h] with a e1 e2 e3 using hi e1 e2 e3

lemma ext_cont {g : ℝ → ℂ} {z₀ : ℂ} (hg : ContinuousOn g (Ioi 0))
    (h : Tendsto g (𝓝[>] 0) (𝓝 z₀)) : Continuous fun x : ℝ => if 0 < x then g x else z₀ :=
  by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := z₀)).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [ite_eq_right (not_lt.2 (mem_Iio.1 hy).le)]
  · have h1 : ContinuousWithinAt (fun x : ℝ => if 0 < x then g x else z₀) (Iic 0) 0 :=
      continuousWithinAt_const.congr (fun y hy => ite_eq_right (not_lt.2 hy))
        (ite_eq_right (lt_irrefl _))
    have h2 : ContinuousWithinAt (fun x : ℝ => if 0 < x then g x else z₀) (Ioi 0) 0 :=
      by
      have : Tendsto (fun x : ℝ => if 0 < x then g x else z₀) (𝓝[>] 0) (𝓝 z₀) :=
        h.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [ite_eq_left (mem_Ioi.1 hy)])
      simpa [ContinuousWithinAt] using this
    have h3 := h1.union h2
    rwa [Iic_union_Ioi, continuousWithinAt_univ] at h3
  · refine (hg.continuousAt (Ioi_mem_nhds hx)).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [ite_eq_left (mem_Ioi.1 hy)]

/-- Lifting a path with a limit. -/
lemma lift_lim {p : ℍ → ℂ} {X : Set ℂ} (hp : IsCoveringMapOn p X) {g : ℝ → ℂ} {z₀ : ℂ}
    (hg : ContinuousOn g (Ioi 0)) (hgX : ∀ x > 0, g x ∈ X) (hz : z₀ ∈ X)
    (h : Tendsto g (𝓝[>] 0) (𝓝 z₀)) {t : ℝ} {a : ℍ} (ha : p a = if 0 < t then g t else z₀) :
    ∃ G : ℝ → ℍ, Continuous G ∧ G t = a ∧ (∀ x > 0, p (G x) = g x) ∧ p (G 0) = z₀ :=
  by
  obtain ⟨G, ⟨h1, h2⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (⟨_, ext_cont hg h⟩ : C(ℝ, ℂ)) (a₀ := t) (e₀ := a)
      ha
      (fun x => by
        simp only [ContinuousMap.coe_mk]; split_ifs with hx
        · exact hgX x hx
        · exact hz)
  have h3 : ∀ x, p (G x) = if 0 < x then g x else z₀ := fun x => congrFun h2 x
  exact
    ⟨G, G.continuous, h1, fun x hx => by rw [h3, ite_eq_left hx], by
      rw [h3, ite_eq_right (lt_irrefl _)]⟩

lemma tendsto_half (e : ℕ) : Tendsto (fun s : ℝ => s / 2 ^ e) (𝓝[>] 0) (𝓝[>] 0) :=
  by
  refine
    tendsto_nhdsWithin_iff.2 ⟨?_, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_pos (mem_Ioi.1 hs) (pow_pos two_pos e)⟩
  have : Tendsto (fun s : ℝ => s / 2 ^ e) (𝓝 0) (𝓝 (0 / 2 ^ e)) :=
    (continuous_id.div_const _).tendsto 0
  rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds

/-! ## Dilations -/

/-- `z ↦ z / 2^e` -/
noncomputable def dil (e : ℕ) (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / 2 ^ e, by
    rw [show (2 : ℂ) ^ e = ((2 ^ e : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im];
    exact div_pos z.im_pos (by positivity)⟩

lemma coe_dil (e : ℕ) (z : ℍ) : (dil e z : ℂ) = z / 2 ^ e := rfl

lemma dil_pt (e : ℕ) {x y : ℝ} (hy : 0 < y) : dil e (pt x y) = pt (x / 2 ^ e) (y / 2 ^ e) :=
  by
  apply UpperHalfPlane.ext
  rw [coe_dil, pt_coe hy, pt_coe (by positivity),
    show (2 : ℂ) ^ e = ((2 ^ e : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext
  · rw [div_ofReal_re]
  · rw [div_ofReal_im]

lemma ee_dil (e : ℕ) (z : ℍ) : ee (dil e z) ^ 2 ^ e = ee z := by
  rw [ee, ee, ← exp_natCast_mul, coe_dil]; congr 1; push_cast; field_simp

lemma continuous_dil (e : ℕ) : Continuous (dil e) :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (UpperHalfPlane.continuous_coe.div_const _)

lemma tr_pt (r : ℤ) {x y : ℝ} (hy : 0 < y) : tr r (pt x y) = pt (x + r) y := by
  apply UpperHalfPlane.ext
  rw [coe_tr, pt_coe hy, pt_coe hy]; apply Complex.ext <;> simp

lemma continuous_tr (r : ℤ) : Continuous (tr r) := (hol_tr r).upc

lemma continuousOn_pt (x : ℝ) : ContinuousOn (pt x) (Ioi 0) := by
  intro y hy
  refine (UpperHalfPlane.isEmbedding_coe.isInducing.continuousWithinAt_iff).2 ?_
  have : ContinuousWithinAt (fun y : ℝ => (x : ℂ) + y * Complex.I) (Ioi 0) y := by fun_prop
  refine this.congr (fun z hz => ?_) ?_
  · simp only [Function.comp_apply]; rw [pt_coe hz]; apply Complex.ext <;> simp
  · simp only [Function.comp_apply]; rw [pt_coe hy]; apply Complex.ext <;> simp

namespace Dyn
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## The dynamics on the lifts -/

/-- the number of times that `i, i + 1, …, i + m - 1` passes a multiple of `n` -/
def cr (D : Data C) (i : ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j : ℕ => ((D.k * D.nm : ℕ) : ℤ) ∣ i + j).card

lemma cr_succ (D : Data C) (i : ℤ) (m : ℕ) :
    cr D i (m + 1) = cr D i m + if ((D.k * D.nm : ℕ) : ℤ) ∣ i + m then 1 else 0 :=
  by
  rw [cr, cr, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cr_zero (D : Data C) (i : ℤ) : cr D i 0 = 0 := by simp [cr]

lemma cr_add (D : Data C) (i : ℤ) (a b : ℕ) : cr D i (a + b) = cr D i a + cr D (i + a) b :=
  by
  induction b with
  | zero => simp [cr_zero]
  | succ b ih => rw [← add_assoc, cr_succ, ih, cr_succ, add_assoc]; congr 2; push_cast; rw
      [add_assoc]

lemma cr_n (D : Data C) (i : ℤ) : cr D i (D.k * D.nm) = 1 :=
  by
  have hn : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  rw [cr, Finset.card_eq_one]
  refine ⟨((-i) % (D.k * D.nm : ℕ)).toNat, ?_⟩
  have h1 := Int.emod_nonneg (-i) hn.ne'
  have h2 := Int.emod_lt_of_pos (-i) hn
  have h3 : ((D.k * D.nm : ℕ) : ℤ) ∣ -i - (-i) % (D.k * D.nm : ℕ) :=
    Int.dvd_self_sub_emod
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨h4, h5⟩
    have h6 : ((D.k * D.nm : ℕ) : ℤ) ∣ j - (-i) % (D.k * D.nm : ℕ) := by
      have := h5.add h3; convert this using 1; ring
    have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; omega)
    omega
  · intro h
    have h8 : (j : ℤ) = (-i) % (D.k * D.nm : ℕ) := by omega
    refine ⟨by omega, ?_⟩
    rw [h8]; have := h3.neg_right; convert this using 1; ring

lemma cr_mul (D : Data C) (i : ℤ) (τ : ℕ) : cr D i (τ * (D.k * D.nm)) = τ := by
  induction τ with
  | zero => simp [cr_zero]
  | succ τ ih => rw [add_mul, cr_add, ih, one_mul, cr_n]

lemma cr_le_one (D : Data C) (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : cr D i m ≤ 1 := by
  rw [← cr_n D i]; exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))

lemma cr_one (D : Data C) {i : ℤ} (hi : ((D.k * D.nm : ℕ) : ℤ) ∣ i - 1) {m : ℕ}
    (hm : m < D.k * D.nm) : cr D i m = 0 :=
  by
  rw [cr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj h
  rw [Finset.mem_range] at hj
  have h1 : ((D.k * D.nm : ℕ) : ℤ) ∣ (j + 1 : ℕ) := by
    have := h.sub hi
    convert this using 1
    push_cast
    ring
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h1)
  omega

lemma B_iter (i : ℤ) (m : ℕ) {b : ℂ} (hb : ‖b‖ < 1) :
    (f Y.c)^[m] (Y.B i b) = Y.B (i + m) (b ^ 2 ^ cr D i m) := by
  induction m with
  | zero => simp [cr_zero]
  | succ m
    ih =>
    have h1 : ‖b ^ 2 ^ cr D i m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hb (by positivity)
    rw [Function.iterate_succ_apply', ih, Y.B_dyn _ _ h1, cr_succ]
    push_cast; rw [← add_assoc]; congr 1
    split_ifs
    · rw [← pow_mul, pow_succ]
    · rfl

lemma ray_iter (ϑ d : ℝ) (m : ℕ) : (f Y.c)^[m] (Y.ray ϑ d) = Y.ray (2 ^ m * ϑ) (d - m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, Y.ray_dyn]; push_cast; congr 1 <;> ring

lemma p_J' (i : ℤ) (m : ℕ) (z : ℍ) : (f Y.c)^[m] (Y.p i (D.J (i + m) m z)) = Y.p (i + m) z := by
  have := Y.p_J (i + m) m z; rwa [add_sub_cancel_right] at this

lemma locInj_p (i : ℤ) (z : ℍ) : ∃ U ∈ 𝓝 z, InjOn (Y.p i) U :=
  injOn_nhds_of_dh_ne (Y.p_cov i).hol ((Y.p_cov i).dh_ne z)

lemma locInj_iter (i : ℤ) (m : ℕ) (z : ℍ) :
    ∃ U ∈ 𝓝 (D.J (i + m) m z), InjOn (fun w => (f Y.c)^[m] (Y.p i w)) U :=
  by
  have := Y.dh_iter_ne (i + m) m z
  rw [add_sub_cancel_right] at this
  exact injOn_nhds_of_dh_ne (Y.hol_iter i m) this

/-- `f^m` is locally injective at the points of `X_m` -/
lemma locInj_f (i : ℤ) (m : ℕ) (z : ℍ) :
    ∃ U ∈ 𝓝 (Y.p i (D.J (i + m) m z)), InjOn (f Y.c)^[m] U :=
  by
  have h1 := Y.dh_iter_ne (i + m) m z
  rw [add_sub_cancel_right] at h1
  have hd := (differentiable_f Y.c).iterate m
  have h2 : deriv (f Y.c)^[m] (Y.p i (D.J (i + m) m z)) ≠ 0 := fun h =>
    h1
      (by
        have h3 := ((Y.p_cov i).hol (D.J (i + m) m z)).hasDerivAt
        have h4 : HasDerivAt (f Y.c)^[m] 0 ((Y.p i ∘ UpperHalfPlane.ofComplex) (D.J (i + m)
            m z : ℂ)) := by
          simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]; rw [← h];
          exact (hd _).hasDerivAt
        have h5 := (h4.comp _ h3).deriv
        rw [zero_mul] at h5; exact h5)
  have h3 : HasStrictDerivAt (f Y.c)^[m] _ (Y.p i (D.J (i + m) m z)) :=
    (hd.analyticAt _).hasStrictDerivAt
  have h4 := h3.hasStrictFDerivAt_equiv h2
  exact
    ⟨_,
      (h4.toOpenPartialHomeomorph _).open_source.mem_nhds
        h4.mem_toOpenPartialHomeomorph_source,
      (h4.toOpenPartialHomeomorph _).injOn⟩

lemma Φ_cont (i : ℤ) : Continuous (Y.Φ i) := (Y.Φ_hol i).upc

/-- two lifts of the internal coordinate that agree at the arm -/
lemma J_Φ (i : ℤ) (m : ℕ) (z : ℍ) :
    D.J (i + m) m (Y.Φ (i + m) z) = Y.Φ i (dil (cr D i m) z) :=
  by
  have hc := (D.J_hol (i + m) m).upc
  have h1 :
    ∀ z,
      (f Y.c)^[m] (Y.p i (D.J (i + m) m (Y.Φ (i + m) z))) =
        (f Y.c)^[m] (Y.p i (Y.Φ i (dil (cr D i m) z))) :=
    fun z => by
    rw [Y.p_J', Y.Φ_p, Y.Φ_p, Y.B_iter _ _ (mem_ball_zero_iff.1 (ee_mem _)), ee_dil]
  have h2 : Tendsto (fun s : ℝ => D.J (i + m) m (Y.Φ (i + m) (pt 0 s))) (𝓝[>] 0) (𝓝 o) := by
    have := (hc.tendsto o).comp (Y.Φ_zero (i + m)); rwa [D.J_o] at this
  have h3 : Tendsto (fun s : ℝ => Y.Φ i (dil (cr D i m) (pt 0 s))) (𝓝[>] 0) (𝓝 o) :=
    by
    have h4 : Tendsto (fun s : ℝ => s / 2 ^ cr D i m) (𝓝[>] 0) (𝓝[>] 0) := tendsto_half _
    refine ((Y.Φ_zero i).comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply]; rw [dil_pt _ hs, zero_div]
  have h5 := Y.locInj_iter i m o
  rw [D.J_o] at h5
  obtain ⟨s, hs⟩ := (eq_near_lim h2 h3 (Eventually.of_forall fun s => h1 _) h5).exists
  exact
    eq_of_locInj (hc.comp (Y.Φ_cont _)) ((Y.Φ_cont i).comp (continuous_dil _)) h1
      (fun a => Y.locInj_iter i m _) hs z

lemma Φ_congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) (z : ℍ) : Y.Φ j z = Y.Φ i z :=
  by
  have hp : Y.p j = Y.p i :=
    Y.p_congr ((Dvd.intro_left (D.k : ℤ) (by push_cast; rfl)).trans h)
  have h1 : ∀ z, Y.p i (Y.Φ j z) = Y.p i (Y.Φ i z) := fun z => by
    rw [Y.Φ_p, ← hp, Y.Φ_p, Y.B_congr h]
  obtain ⟨s, hs⟩ :=
    (eq_near_lim (Y.Φ_zero j) (Y.Φ_zero i) (Eventually.of_forall fun s => h1 _)
        (Y.locInj_p i o)).exists
  exact eq_of_locInj (Y.Φ_cont j) (Y.Φ_cont i) h1 (fun a => Y.locInj_p i _) hs z

/-- the deck transformation of the turn about `w_i` -/
lemma exists_deck (i r : ℤ) :
    ∃ T : ℍ → ℍ,
      Hol (up T) ∧
        (∀ z, Y.p i (T z) = Y.p i z) ∧
          (∀ z w, dist (T z) (T w) = dist z w) ∧ ∀ z, T (Y.Φ i z) = Y.Φ i (tr r z) :=
  by
  have h0 : ∀ z, Y.p i (Y.Φ i (tr r z)) = Y.p i (Y.Φ i z) := fun z => by
    rw [Y.Φ_p, Y.Φ_p, coe_tr, ee_add_int]
  obtain ⟨T, k, hT, -, h1, -, h3, -, -, h6, -⟩ :=
    (Y.p_cov i).exists_iso (Y.p_cov i) (a := Y.Φ i o) (b := Y.Φ i (tr r o)) (h0 o)
  exact
    ⟨T, hT, h1, h6,
      eq_of_locInj (hT.upc.comp (Y.Φ_cont i)) ((Y.Φ_cont i).comp (continuous_tr r))
        (fun z => (h1 _).trans (h0 z).symm) (fun a => Y.locInj_p i _) h3⟩

/-! ## Pairs and their lifted paths (Definitions 9.1 and 9.2) -/

/--
**Definition 9.1.** `(i, φ, ϑ)` is a pair: `φ ≠ 0` is an internal angle of `D_i`, periodic under
doubling, and the internal ray of
angle `φ` in `D_i` and the external ray of angle `ϑ` land at the same point. `φ` is the
representative in `(-1/2, 1/2)`, the
`φ̂` of Definition 9.2. -/
structure IsPair (i : ℤ) (φ ϑ : ℝ) : Prop where
  lo : -(1 / 2) < φ
  hi : φ < 1 / 2
  ne : φ ≠ 0
  per : ∃ M : ℕ, 0 < M ∧ ∃ l : ℤ, 2 ^ M * φ - φ = l
  land :
    ∃ z₀,
      Tendsto (fun s : ℝ => Y.B i (ee (pt φ s))) (𝓝[>] 0) (𝓝 z₀) ∧
        Tendsto (Y.ray ϑ) atTop (𝓝 z₀)

/-- **Definition 9.2.** `u d` is the end of the lifted path of the pair at depth `d`: the join and
the internal ray lift to
`Φ i (i s)`, `0 < s ≤ log 2 / 2π`, `Φ i (x + i log 2 / 2π)`, `x` between `0` and `φ`, and `Φ i (φ
+ i s)`, `0 < s ≤ log 2 / 2π`; this has a
limit `v` over the landing point; and `u` is the lift of the external ray that tends to `v`. -/
structure IsEnd (i : ℤ) (φ ϑ : ℝ) (u : ℝ → ℍ) : Prop where
  cont : Continuous u
  lift : ∀ d, Y.p i (u d) = Y.ray ϑ d
  lim : ∃ v : ℍ, Tendsto (fun s : ℝ => Y.Φ i (pt φ s)) (𝓝[>] 0) (𝓝 v) ∧ Tendsto u atTop (𝓝 v)

lemma ray_mem (ϑ d : ℝ) : Y.ray ϑ d ∈ (range Y.w)ᶜ := by
  rintro ⟨i, hi⟩
  have h1 := Y.ray_Gr ϑ d
  rw [← hi, ← Y.B_zero, Y.B_Gr i 0 (by simp)] at h1
  exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1

lemma B_nhds (i : ℤ) : Y.B i '' ball 0 1 ∈ 𝓝 (Y.w i) :=
  by
  have h1 :=
    MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Y.B_diff i) (Y.B_inj i)
      (mem_ball_self one_pos)
  have h2 : HasStrictDerivAt (Y.B i) (deriv (Y.B i) 0) 0 :=
    ((Y.B_diff i).analyticAt (ball_mem_nhds _ one_pos)).hasStrictDerivAt
  rw [← Y.B_zero, ← h2.map_nhds_eq h1]
  exact image_mem_map (ball_mem_nhds _ one_pos)

lemma land_mem {ϑ : ℝ} {z₀ : ℂ} (h : Tendsto (Y.ray ϑ) atTop (𝓝 z₀)) : z₀ ∈ (range Y.w)ᶜ := by
  rintro ⟨i, rfl⟩
  obtain ⟨d, b, hb, hd⟩ := (h.eventually (Y.B_nhds i)).exists
  have h1 := Y.ray_Gr ϑ d
  rw [← hd, Y.B_Gr i b (mem_ball_zero_iff.1 hb)] at h1
  exact (Real.rpow_pos_of_pos two_pos (-d)).ne h1

/-- lifts of the external ray with the same limit agree -/
lemma ray_unique {q : ℍ → ℂ} {u u' : ℝ → ℍ} {v : ℍ} (hu : Continuous u)
    (hu' : Continuous u') (h : ∀ d, q (u d) = q (u' d)) (hq : ∀ d, ∃ U ∈ 𝓝 (u d), InjOn q U)
    (hv : ∃ U ∈ 𝓝 v, InjOn q U) (h1 : Tendsto u atTop (𝓝 v)) (h2 : Tendsto u' atTop (𝓝 v))
    (d : ℝ) : u d = u' d :=
  by
  obtain ⟨d₀, h3⟩ := (eq_near_lim h1 h2 (Eventually.of_forall h) hv).exists
  exact eq_of_locInj hu hu' h hq h3 d

/-- the end of the lifted path is unique -/
theorem IsEnd.unique {i : ℤ} {φ ϑ : ℝ} {u u' : ℝ → ℍ} (h : Y.IsEnd i φ ϑ u)
    (h' : Y.IsEnd i φ ϑ u') : u = u' :=
  by
  obtain ⟨v, h1, h2⟩ := h.lim
  obtain ⟨v', h1', h2'⟩ := h'.lim
  obtain rfl := tendsto_nhds_unique h1 h1'
  exact
    funext fun d =>
      ray_unique h.cont h'.cont (fun d => by rw [h.lift, h'.lift]) (fun d => Y.locInj_p i _)
        (Y.locInj_p i _) h2 h2' d

/-- every pair has a lifted path -/
theorem IsPair.exists_end {i : ℤ} {φ ϑ : ℝ} (h : Y.IsPair i φ ϑ) : ∃ u, Y.IsEnd i φ ϑ u :=
  by
  obtain ⟨z₀, h1, h2⟩ := h.land
  have hz := Y.land_mem h2
  have hcov := (Y.p_cov i).cov
  have hmem : ∀ x > 0, Y.B i (ee (pt φ x)) ∈ (range Y.w)ᶜ := fun x hx => by
    rw [← Y.Φ_p]
    exact (Y.p_cov i).maps _
  have hcont : ContinuousOn (fun s : ℝ => Y.B i (ee (pt φ s))) (Ioi 0) :=
    by
    simp only [← Y.Φ_p]
    exact
      ((Y.p_cov i).hol.continuous.comp (Y.Φ_cont i)).comp_continuousOn (continuousOn_pt φ)
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    lift_lim hcov hcont hmem hz h1 (t := 1) (a := Y.Φ i (pt φ 1))
      (by rw [ite_eq_left one_pos, Y.Φ_p])
  have h3 : ∀ x : ℝ, 0 < x → G x = Y.Φ i (pt φ x) := fun x hx =>
    by
    have : PreconnectedSpace (Ioi (0 : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
    exact
      eq_of_locInj (A := Ioi (0 : ℝ)) (q := Y.p i) (F := fun x => G x) (G := fun x =>
        Y.Φ i (pt φ x)) (g1.comp continuous_subtypeVal)
        ((Y.Φ_cont i).comp (continuousOn_iff_continuous_domRestrict.1 (continuousOn_pt φ)))
        (fun x => by rw [g3 _ x.property, Y.Φ_p]) (fun a => Y.locInj_p i _) (a :=
        ⟨1, mem_Ioi.2 one_pos⟩) g2 ⟨x, hx⟩
  have h4 : Tendsto (fun s : ℝ => Y.Φ i (pt φ s)) (𝓝[>] 0) (𝓝 (G 0)) :=
    ((g1.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx using h3 x hx)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 : Tendsto (fun x : ℝ => Y.ray ϑ (-Real.log x / Real.log 2)) (𝓝[>] 0) (𝓝 z₀) :=
    h2.comp
      ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hl2)
  have h6 : ContinuousOn (fun x : ℝ => Y.ray ϑ (-Real.log x / Real.log 2)) (Ioi 0) :=
    (Y.ray_cont ϑ).comp_continuousOn
      ((Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)).neg.div_const _)
  obtain ⟨G', k1, k2, k3, k4⟩ :=
    lift_lim hcov h6 (fun x _ => Y.ray_mem _ _) hz h5 (t := 0) (a := G 0)
      (by rw [ite_eq_right (lt_irrefl _), g4])
  refine
    ⟨fun d => G' ((2 : ℝ) ^ (-d)), k1.comp (by fun_prop (disch := norm_num)), fun d => ?_,
      G 0, h4, ?_⟩
  · rw [k3 _ (by positivity)]; congr 1
    rw [Real.log_rpow two_pos]; field_simp
  · rw [← k2]
    refine (k1.tendsto 0).comp ?_
    simp only [Real.rpow_def_of_pos two_pos]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot hl2)

/-- The image of a pair under `f^m` is a pair. -/
theorem IsPair.image {i : ℤ} {φ ϑ : ℝ} (h : Y.IsPair i φ ϑ) (m : ℕ) :
    ∃ (φ' : ℝ) (r : ℤ), Y.IsPair (i + m) φ' (2 ^ m * ϑ) ∧ 2 ^ cr D i m * φ = φ' + r :=
  by
  obtain ⟨e, he⟩ : ∃ e, e = cr D i m := ⟨_, rfl⟩
  rw [← he]
  obtain ⟨M, hM, l, hl⟩ := h.per
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = 2 ^ e * φ - round (2 ^ e * φ) := ⟨_, rfl⟩
  have hab : |φ'| ≤ 1 / 2 := hφ' ▸ abs_sub_round _
  have hper : 2 ^ M * φ' - φ' = ((2 ^ e * l - (2 ^ M - 1) * round (2 ^ e * φ) : ℤ) : ℝ) :=
    by push_cast; rw [← hl, hφ']; ring
  have hhalf : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → φ' ≠ σ / 2 :=
    by
    intro σ hσ h1
    rw [h1] at hper
    have h2 :
      (((2 ^ M - 1) * σ : ℤ) : ℝ) =
        ((2 * (2 ^ e * l - (2 ^ M - 1) * round (2 ^ e * φ)) : ℤ) : ℝ) :=
      by push_cast at hper ⊢; linarith
    have h3 := Int.cast_injective h2
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ] at h3
    generalize (2 : ℤ) ^ M' = a at h3
    rcases hσ with rfl | rfl <;> omega
  have hz0 : φ' ≠ 0 := by
    intro h1
    have h2 : ∀ k : ℕ, ∃ l : ℤ, (2 : ℝ) ^ (M * k) * φ - φ = l := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨l', hl'⟩ := ih
        refine ⟨2 ^ M * l' + l, ?_⟩
        push_cast; rw [← hl', ← hl, mul_add, mul_one, pow_add]; ring
    obtain ⟨l', hl'⟩ := h2 e
    have h3 : (2 : ℝ) ^ (M * e) * φ = ((2 ^ (M * e - e) * round (2 ^ e * φ) : ℤ) : ℝ) :=
      by
      have h4 : M * e = (M * e - e) + e := by have := Nat.le_mul_of_pos_left e hM; omega
      push_cast
      rw [h1] at hφ'
      rw [← sub_eq_zero.1 hφ'.symm, ← mul_assoc, ← pow_add, ← h4]
    have h5 : φ = ((2 ^ (M * e - e) * round (2 ^ e * φ) - l' : ℤ) : ℝ) := by
      push_cast at h3 ⊢; linarith
    generalize 2 ^ (M * e - e) * round (2 ^ e * φ) - l' = a at h5
    have h6 := h.lo; have h7 := h.hi; have h8 := h.ne
    rw [h5] at h6 h7 h8
    have h9 : |a| < 1 :=
      by
      have : |(a : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
      exact_mod_cast this
    exact h8 (by rw [Int.abs_lt_one_iff.1 h9]; simp)
  rw [abs_le] at hab
  refine ⟨φ', round (2 ^ e * φ), ⟨?_, ?_, hz0, ⟨M, hM, _, hper⟩, ?_⟩, by rw [hφ']; ring⟩
  · refine lt_of_le_of_ne hab.1 fun h => hhalf (-1) (Or.inr rfl) (by push_cast; linarith)
  · refine lt_of_le_of_ne hab.2 fun h => hhalf 1 (Or.inl rfl) (by push_cast; linarith)
  · obtain ⟨z₀, h1, h2⟩ := h.land
    have hc : Continuous (f Y.c)^[m] := ((differentiable_f Y.c).iterate m).continuous
    refine ⟨(f Y.c)^[m] z₀, ?_, ?_⟩
    · have h4 : Tendsto (fun s : ℝ => s / 2 ^ e) (𝓝[>] 0) (𝓝[>] 0) := tendsto_half _
      refine ((hc.tendsto z₀).comp (h1.comp h4)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s / 2 ^ e := div_pos hs (by positivity)
      simp only [Function.comp_apply]
      rw [Y.B_iter _ _ (mem_ball_zero_iff.1 (ee_mem _)), ← he]
      congr 1
      have e1 : pt φ (s / 2 ^ e) = dil e (pt (φ' + round (2 ^ e * φ)) s) := by
        rw [dil_pt _ hs]; congr 1; rw [hφ']; field_simp; ring
      rw [e1, ee_dil, ← tr_pt _ hs, coe_tr, ee_add_int]
    · have h3 : Tendsto (fun d : ℝ => d + m) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      refine ((hc.tendsto z₀).comp (h2.comp h3)).congr fun d => ?_
      simp only [Function.comp_apply]; rw [Y.ray_iter, add_sub_cancel_right]

/--
**The lifted path of a pair and of its image**: the inverse lift takes the one to the other, after
the deck transformation
which accounts for the difference of the joins. -/
theorem end_rel {i : ℤ} {φ ϑ φ' : ℝ} {u u' : ℝ → ℍ} {m : ℕ} {r : ℤ} (h : Y.IsEnd i φ ϑ u)
    (h' : Y.IsEnd (i + m) φ' (2 ^ m * ϑ) u') (hr : 2 ^ cr D i m * φ = φ' + r) {T : ℍ → ℍ}
    (hT : Continuous T) (hTp : ∀ z, Y.p (i + m) (T z) = Y.p (i + m) z)
    (hTΦ : ∀ z, T (Y.Φ (i + m) z) = Y.Φ (i + m) (tr r z)) (d : ℝ) :
    u d = D.J (i + m) m (T (u' (d - m))) :=
  by
  obtain ⟨v, h1, h2⟩ := h.lim
  obtain ⟨v', h1', h2'⟩ := h'.lim
  have hJ := (D.J_hol (i + m) m).upc
  have hv : D.J (i + m) m (T v') = v :=
    by
    refine tendsto_nhds_unique ((hJ.comp hT).tendsto v' |>.comp h1') ?_
    have h4 : Tendsto (fun s : ℝ => s / 2 ^ cr D i m) (𝓝[>] 0) (𝓝[>] 0) := tendsto_half _
    refine (h1.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply]
    rw [hTΦ, Y.J_Φ, tr_pt _ hs, dil_pt _ hs, ← hr]; congr 2; field_simp
  have h5 := Y.locInj_iter i m (T v')
  rw [hv] at h5
  have h6 : Tendsto (fun d : ℝ => D.J (i + m) m (T (u' (d - m)))) atTop (𝓝 v) := by
    rw [← hv];
    exact
      ((hJ.comp hT).tendsto v').comp
        (h2'.comp (tendsto_atTop_add_const_right _ (-(m : ℝ)) tendsto_id))
  refine
    (ray_unique (q := fun w => (f Y.c)^[m] (Y.p i w))
        ((hJ.comp hT).comp (h'.cont.comp (continuous_id.sub continuous_const))) h.cont
        (fun d => ?_) (fun d => Y.locInj_iter i m _) h5 h6 h2 d).symm
  simp only [Function.comp_apply, Pi.sub_apply, id]
  rw [Y.p_J', hTp, h'.lift, h.lift, Y.ray_iter]

end Dyn

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## The conformal maps `g_i` of `Ω_s` (Section 9.2, "Distance from `W`") -/

lemma isOpen_image {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hi : InjOn F U) : IsOpen (F '' U) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := MLC.Koebe.deriv_ne_zero_of_injOn hU hd hi hz
  have h2 : HasStrictDerivAt F (deriv F z) z :=
    (hd.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  rw [← h2.map_nhds_eq h1]
  exact image_mem_map (hU.mem_nhds hz)

/--
**Harnack's inequality for `1 - g_i(b_i^{-1}(b)) / b`**: `q : 𝔻 → 𝔻`, `q(0) = 0`, `q'(0) = ρ > 0`
with `1 - ρ ≤ ε²/4`. Then
`|q(b) - b| ≤ ε` for `|b| ≤ 1 - 2ε`. -/
lemma harnack_q {q : ℂ → ℂ} (hd : DifferentiableOn ℂ q (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖q z‖ < 1) (h0 : q 0 = 0) {ρ ε : ℝ} (hρ : deriv q 0 = ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ1 : 1 - ρ ≤ ε ^ 2 / 4) {b : ℂ} (hb : ‖b‖ ≤ 1 - 2 * ε) :
    ‖q b - b‖ ≤ ε := by
  have hb1 : ‖b‖ < 1 := by linarith
  have hsd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 hd
  have hle : ∀ z : ℂ, ‖z‖ < 1 → ‖dslope q 0 z‖ ≤ 1 := fun z hz =>
    by
    have :=
      norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) hd
        (fun z hz => by
          rw [h0, mem_closedBall_zero_iff]
          exact (hm z (by simpa using hz)).le)
        (z := z) (by simpa using hz)
    simpa using this
  have hρ2 : ρ ≤ 1 := by
    have := hle 0 (by simp); rw [dslope_same, hρ, norm_real] at this; exact (le_abs_self _).trans
        this
  obtain ⟨t, ht⟩ : ∃ t, t = ε ^ 2 / 4 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1 :=
    (MLC.Pick.harnack (h := fun z => 1 - dslope q 0 z + t) (by fun_prop)
        (fun z hz => by
          have h2 := (abs_re_le_norm _).trans (hle z hz)
          rw [abs_le] at h2
          simp only [add_re, sub_re, one_re, ofReal_re]; linarith)
        hb1 (v := 0) (by simp)).2
  have h2 : MLC.Pick.φ 0 b = b := by simp [MLC.Pick.φ]
  rw [h2, dslope_same, hρ] at h1
  have h3 : ‖(1 : ℂ) - ρ + t‖ = 1 - ρ + t := by
    rw [show (1 : ℂ) - ρ + t = ((1 - ρ + t : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [h3] at h1
  have h4 : (1 - ρ + t) * (2 / (1 - ‖b‖)) ≤ ε / 2 :=
    by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h5 : ‖1 - dslope q 0 b‖ ≤ ε :=
    by
    have h6 : 1 - dslope q 0 b = (1 - dslope q 0 b + t) - (t : ℂ) := by ring
    rw [h6]; refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg ht0.le]
    have : t ≤ ε / 4 := by rw [ht]; nlinarith
    linarith
  have h7 := sub_smul_dslope q 0 b
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at h7
  have h8 : q b - b = -(b * (1 - dslope q 0 b)) := by rw [← h7]; ring
  rw [h8, norm_neg, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb1.le).trans h5

/--
The image of the internal disk `|b| < r` contains the disk of radius `r - ε` where `|q(b) - b| ≤
ε` on `|b| = r`.
-/
lemma cover_q {q : ℂ → ℂ} (hd : DifferentiableOn ℂ q (ball 0 1)) (hi : InjOn q (ball 0 1))
    (h0 : q 0 = 0) {r ε : ℝ} (hr0 : 0 < r) (hr : r < 1)
    (h : ∀ b : ℂ, ‖b‖ ≤ r → ‖q b - b‖ ≤ ε) {ζ : ℂ} (hζ : ‖ζ‖ < r - ε) :
    ∃ b : ℂ, ‖b‖ < r ∧ q b = ζ :=
  by
  have hs : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hs' : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have h1 : ball (0 : ℂ) (r - ε) ⊆ q '' ball 0 r :=
    by
    refine
      (convex_ball (0 : ℂ) (r - ε)).isPreconnected.subset_of_closure_inter_subset
        (isOpen_image isOpen_ball (hd.mono hs) (hi.mono hs))
        ⟨0, mem_ball_self ((norm_nonneg _).trans_lt hζ), 0, mem_ball_self hr0, h0⟩ ?_
    rintro x ⟨hx1, hx2⟩
    have h2 : closure (q '' ball 0 r) ⊆ q '' closedBall 0 r :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
            (hd.continuousOn.mono hs')).isClosed
    obtain ⟨b, hb, rfl⟩ := h2 hx1
    rw [mem_closedBall_zero_iff] at hb
    refine ⟨b, mem_ball_zero_iff.2 (lt_of_le_of_ne hb fun hbr => ?_), rfl⟩
    rw [mem_ball_zero_iff] at hx2
    have h3 := h b hb
    have h4 := norm_sub_norm_le b (b - q b)
    rw [sub_sub_cancel, norm_sub_rev, hbr] at h4
    linarith
  obtain ⟨b, hb, hb'⟩ := h1 (mem_ball_zero_iff.2 hζ)
  exact ⟨b, mem_ball_zero_iff.1 hb, hb'⟩

/--
what is used about the conformal map `g_i : Ω → 𝔻`, `g_i(w_i) = 0`, where `B` is the inverse of
the internal coordinate and `δ` bounds
`1 - (g_i ∘ B)'(0)` -/
structure GMap (Ω : Set ℂ) (w : ℂ) (B : ℂ → ℂ) (δ : ℝ) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g Ω
  maps : ∀ z ∈ Ω, ‖g z‖ < 1
  log : ∃ l : ℂ → ℂ, ContinuousOn l Ω ∧ ∀ z ∈ Ω, z - w = g z * exp (l z)
  close :
    ∀ ε : ℝ,
      0 < ε → ε ≤ 1 / 4 → δ ≤ ε ^ 2 / 4 → ∀ b : ℂ, ‖b‖ ≤ 1 - 2 * ε → ‖g (B b) - b‖ ≤ ε
  far :
    ∀ ε : ℝ,
      0 < ε →
        ε ≤ 1 / 4 →
          δ ≤ ε ^ 2 / 4 → ∀ z ∈ Ω, (∀ b : ℂ, ‖b‖ < 1 - 2 * ε → B b ≠ z) → 1 - 3 * ε ≤ ‖g z‖

/-- The map `g_i` from a Riemann map `ψ` of `Ω`. -/
theorem exists_gmap {Ω : Set ℂ} {ψ B : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hψi : InjOn ψ (ball 0 1)) (hψΩ : ψ '' ball 0 1 = Ω)
    (hB : DifferentiableOn ℂ B (ball 0 1)) (hBi : InjOn B (ball 0 1)) (hBΩ : ∀ b : ℂ,
        ‖b‖ < 1 → B b ∈ Ω) (h0 : ψ 0 = B 0) {δ : ℝ}
    (hδ : Real.log (‖deriv ψ 0‖ / ‖deriv B 0‖) ≤ δ) : ∃ g, GMap Ω (B 0) B δ g := by
  have h00 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ha := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ hψi h00
  have hβ := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hB hBi h00
  obtain ⟨a, haa⟩ : ∃ a, a = deriv ψ 0 := ⟨_, rfl⟩
  obtain ⟨β, hββ⟩ : ∃ β, β = deriv B 0 := ⟨_, rfl⟩
  rw [← haa] at ha hδ; rw [← hββ] at hβ hδ
  have hna := norm_pos_iff.2 ha; have hnβ := norm_pos_iff.2 hβ
  have hna' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
  have hnβ' : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast hnβ.ne'
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = β * ‖a‖ / (‖β‖ * a) := ⟨_, rfl⟩
  have hκn : ‖κ‖ = 1 := by
    rw [hκ, norm_div, norm_mul, norm_mul, norm_real, norm_real, norm_norm, norm_norm]; field_simp
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκn]; exact one_pos)
  have hκb : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → κ * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at *; rwa [norm_mul, hκn, one_mul]
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => ψ (κ * z) := ⟨_, rfl⟩
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hψ.comp (by fun_prop) hκb
  have hPi : InjOn P (ball 0 1) := fun x hx y hy hxy => by
    rw [hP] at hxy; exact mul_left_cancel₀ hκ0 (hψi (hκb x hx) (hκb y hy) hxy)
  have hPΩ : P '' ball 0 1 = Ω := by
    rw [← hψΩ]; ext z; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hP]; exact ⟨_, hκb x hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨κ⁻¹ * x, ?_, by rw [hP]; simp only; rw [mul_inv_cancel_left₀ hκ0]⟩
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hκn, inv_one, one_mul]; exact mem_ball_zero_iff.1
          hx
  have hP0 : P 0 = B 0 := by rw [hP]; simp [h0]
  have hP1 : HasDerivAt P (κ * a) 0 := by
    have h1 : HasDerivAt ψ a (κ * 0) := by
      rw [mul_zero, haa]; exact (hψ.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have := h1.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul κ)
    rw [hP, show κ * a = a * (κ * 1) by ring]; exact this
  set g := Function.invFunOn P (ball 0 1) with hg
  have hgm : ∀ z ∈ Ω, g z ∈ ball (0 : ℂ) 1 ∧ P (g z) = z := fun z hz => by
    rw [← hPΩ] at hz; exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hgP : ∀ z ∈ ball (0 : ℂ) 1, g (P z) = z := fun z hz => hPi.leftInvOn_invFunOn hz
  have hgd : ∀ z ∈ Ω, HasDerivAt g (deriv P (g z))⁻¹ z := fun z hz => by
    have := MLC.Chart.hasDerivAt_invFunOn isOpen_ball hPd hPi (hgm z hz).1
        (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hPd hPi (hgm z hz).1)
    rwa [(hgm z hz).2] at this
  have hgdo : DifferentiableOn ℂ g Ω := fun z hz => (hgd z
      hz).differentiableAt.differentiableWithinAt
  have hg0 : g (B 0) = 0 := by rw [← hP0]; exact hgP 0 h00
  -- the composition `q = g ∘ B`
  have hqd : DifferentiableOn ℂ (g ∘ B) (ball 0 1) := hgdo.comp hB fun z hz => hBΩ z
      (mem_ball_zero_iff.1 hz)
  have hqm : ∀ z : ℂ, ‖z‖ < 1 → ‖(g ∘ B) z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hgm _ (hBΩ z
      hz)).1
  have hqi : InjOn (g ∘ B) (ball 0 1) := fun x hx y hy hxy => hBi hx hy (by
    rw [← (hgm _ (hBΩ x (mem_ball_zero_iff.1 hx))).2, ← (hgm _ (hBΩ y (mem_ball_zero_iff.1 hy))).2]
    exact congrArg P hxy)
  have hq1 : deriv (g ∘ B) 0 = ((‖β‖ / ‖a‖ : ℝ) : ℂ) := by
    have h1 := hgd (B 0) (hBΩ 0 (by simp))
    rw [hg0, hP1.deriv] at h1
    have h2 : HasDerivAt B β 0 := by rw [hββ]; exact (hB.differentiableAt (ball_mem_nhds _
        one_pos)).hasDerivAt
    rw [(h1.comp (0 : ℂ) h2).deriv, hκ]; push_cast; field_simp
  have hq2 : 1 - ‖β‖ / ‖a‖ ≤ δ := by
    have h1 := Real.add_one_le_exp (-Real.log (‖a‖ / ‖β‖))
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    linarith
  have hclose : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → δ ≤ ε ^ 2 / 4 → ∀ b : ℂ, ‖b‖ ≤ 1 - 2 * ε → ‖g (B b)
      - b‖ ≤ ε :=
    fun ε h1 h2 h3 b hb => harnack_q hqd hqm hg0 hq1 h1 (by linarith) (hq2.trans h3) hb
  refine ⟨g, hgdo, fun z hz => mem_ball_zero_iff.1 (hgm z hz).1, ?_, hclose, fun ε h1 h2 h3 z hz
      hzb => ?_⟩
  · -- the logarithm of `(P(ζ) - w) / ζ`
    have hsd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 hPd
    have hs0 : ∀ z ∈ ball (0 : ℂ) 1, dslope P 0 z ≠ 0 := fun z hz h1 => by
      by_cases hz0 : z = 0
      · rw [hz0, dslope_same, hP1.deriv] at h1; exact (mul_ne_zero hκ0 ha) h1
      · have h2 := sub_smul_dslope P 0 z
        rw [h1, smul_zero] at h2
        exact hz0 (hPi hz h00 (sub_eq_zero.1 h2.symm))
    obtain ⟨l, -, hl1, hl2⟩ := MLC.Koebe.exists_log hsd hs0
    refine ⟨fun z => l (g z) + Complex.log (dslope P 0 0), ?_, fun z hz => ?_⟩
    · have h1 : ContinuousOn l (ball 0 1) := fun z hz => (hl1 z hz).continuousAt.continuousWithinAt
      exact (h1.comp hgdo.continuousOn fun z hz => (hgm z hz).1).add continuousOn_const
    · obtain ⟨h1, h2⟩ := hgm z hz
      rw [exp_add, Complex.exp_log (hs0 0 h00), hl2 _ h1, div_mul_cancel₀ _ (hs0 0 h00)]
      have := sub_smul_dslope P 0 (g z)
      rw [sub_zero, smul_eq_mul, h2, hP0] at this; exact this.symm
  · by_contra! hlt
    obtain ⟨b, hb, hb'⟩ := cover_q hqd hqi hg0 (r := 1 - 2 * ε) (ε := ε) (by linarith)
        (by linarith) (hclose ε h1 h2 h3) (ζ := g z) (by linarith)
    refine hzb b hb ?_
    rw [← (hgm _ (hBΩ b (by linarith))).2, ← (hgm z hz).2]; exact congrArg P hb'

/--
**Short loops.** A lifted path in `Ω_s` with closed projection along which the arguments of all
`g_i` change by at most `1` is closed.
-/
theorem closed_of_ang {S : Finset ℂ} {p : ℍ → ℂ} (hp : Cov ((S : Set ℂ)ᶜ) p) {Ω : Set ℂ}
    {x y : ℍ} (Γ : Path x y) (hxy : p x = p y) (hΩ : ∀ t, p (Γ t) ∈ Ω)
    (hg : ∀ w ∈ S, ∃ B δ g, GMap Ω w B δ g ∧ (∀ t, g (p (Γ t)) ≠ 0) ∧ Ang ((g ∘ p) ∘ Γ) 1) :
    x = y :=
  by
  have hγ : Continuous fun t => p (Γ t) := hp.hol.continuous.comp Γ.continuous
  have h :=
    closed_lift hp.cov (γ := ⟨_, hγ⟩) (by simpa using hxy) (fun t => hp.maps (Γ t))
      (fun w hw => ?_) (Γ := Γ.toContinuousMap) fun t => rfl
  · simpa using h
  · obtain ⟨B, δ, g, hG, hne, hang⟩ := hg w hw
    obtain ⟨l, hl1, hl2⟩ := hG.log
    have hgc : Continuous fun t => g (p (Γ t)) := hG.diff.continuousOn.comp_continuous hγ hΩ
    obtain ⟨θ, hθ, hθ'⟩ := exists_arg hgc hne
    have hlc : Continuous fun t => l (p (Γ t)) := hl1.comp_continuous hγ hΩ
    refine
      ⟨fun t => θ t + (l (p (Γ t))).im, hθ.add (continuous_im.comp hlc), fun t => ?_,
        fun s t hst => ?_⟩
    · simp only [ContinuousMap.coe_mk]
      rw [hl2 _ (hΩ t), norm_mul, norm_exp]
      have e1 :
        exp (l (p (Γ t))) =
          Real.exp (l (p (Γ t))).re * exp ((l (p (Γ t))).im * Complex.I) :=
        by rw [ofReal_exp, ← exp_add, re_add_im]
      have e2 := hθ' t
      calc
        g (p (Γ t)) * exp (l (p (Γ t))) =
            (‖g (p (Γ t))‖ * exp (θ t * Complex.I)) *
              (Real.exp (l (p (Γ t))).re * exp ((l (p (Γ t))).im * Complex.I)) :=
          by rw [← e2, ← e1]
        _ = _ := by push_cast; rw [add_mul, exp_add]; ring
    · simp only [ContinuousMap.coe_mk] at hst
      simp only [hst]
      congr 1
      have h1 := hθ' s; have h2 := hθ' t
      simp only [hst] at h1
      have h3 : (‖g (p (Γ t))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne t)
      have h4 : exp (θ s * Complex.I) = exp (θ t * Complex.I) :=
        mul_left_cancel₀ h3 (h1.symm.trans h2)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      have h5 : θ s - θ t = 2 * π * m :=
        by
        have : ((θ s : ℝ) : ℂ) = ((θ t + 2 * π * m : ℝ) : ℂ) :=
          by
          have h6 :=
            mul_right_cancel₀ Complex.I_ne_zero
              (hm.trans
                (by ring :
                  (θ t : ℂ) * Complex.I + m * (2 * π * Complex.I) =
                    (θ t + 2 * π * m) * Complex.I))
          rw [h6]; push_cast; ring
        have := ofReal_injective this; linarith
      have h6 := hang θ hθ hθ' s t
      rw [h5, abs_mul, abs_of_pos (by positivity)] at h6
      have h7 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (m : ℝ)]
      have h8 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
      rw [h8] at h5; simp at h5; linarith

/-! ## Room (Section 9.2, "Room for the lifts") -/

namespace Dyn
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/--
**Admissible points** (Definition 9.1): height at most `1`, and internal modulus at least `1/2` in
the basins
-/
def Adm (z : ℂ) : Prop :=
  Gr Y.c z ≤ 1 ∧ ∀ j, ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = z → 1 / 2 ≤ ‖b‖

lemma norm_c : ‖Y.c‖ ≤ 2 := by
  have h : Y.c ∈ M := by
    change Bornology.IsBounded (range fun n : ℕ => (f Y.c)^[n] 0)
    refine (Y.W.finite_toSet.isBounded).subset ?_
    rintro _ ⟨m, rfl⟩
    rw [coe_W, ← Y.w_zero]; exact ⟨_, (Y.w_zero_iter 0 m).symm⟩
  simpa using M_subset h

lemma norm_le_of_Gr {z : ℂ} {A : ℝ} (h : Gr Y.c z ≤ A) : ‖z‖ ≤ 3 * Real.exp A :=
  by
  have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist Y.c z) (Gr_tendsto Y.c z)
  simp only [Function.iterate_zero, id, pow_zero, div_one, Real.dist_eq] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 : Real.log (1 + ‖Y.c‖) ≤ Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith [Y.norm_c])
  have h4 : Real.log ‖z‖ ≤ Lp z :=
    by
    rcases (norm_nonneg z).eq_or_lt with h5 | h5
    · rw [← h5, Real.log_zero]; exact Lp_nonneg z
    · exact Real.log_le_log h5 (le_max_right _ _)
  rcases (norm_nonneg z).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · rw [← Real.log_le_log_iff h5 (by positivity),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp];
    linarith

lemma norm_w (i : ℤ) : ‖Y.w i‖ ≤ 3 := by
  have h := Y.norm_le_of_Gr (z := Y.w i) (A := 0) (by rw [← Y.B_zero, Y.B_Gr i 0 (by simp)])
  simpa using h

/-- some point of `W` has modulus at least `1/2` -/
lemma exists_big : ∃ l, 1 / 2 ≤ ‖Y.w l‖ :=
  by
  obtain ⟨z, hz, hmax⟩ :=
    Y.W.exists_max_image norm ⟨Y.w 0, by rw [← Finset.mem_coe, coe_W]; exact ⟨0, rfl⟩⟩
  have hz' : z ∈ range Y.w := by rw [← coe_W]; exact hz
  obtain ⟨l, rfl⟩ := hz'
  have hm : ∀ i, ‖Y.w i‖ ≤ ‖Y.w l‖ := fun i =>
    hmax _ (by rw [← Finset.mem_coe, coe_W]; exact ⟨i, rfl⟩)
  refine
    ⟨l, ?_⟩
      -- `c = - w_{-1}²`
  have h1 : ‖Y.c‖ ≤ ‖Y.w l‖ ^ 2 := by
    have := Y.w_succ (-1)
    rw [neg_add_cancel, Y.w_zero, f] at this
    rw [show Y.c = -Y.w (-1) ^ 2 by linear_combination -this, norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm _) 2
  have h2 : ‖Y.w l‖ ≤ ‖Y.w l‖ ^ 2 + ‖Y.c‖ :=
    by
    have := Y.w_succ (l - 1)
    rw [sub_add_cancel, f] at this
    calc
      ‖Y.w l‖ = ‖Y.w (l - 1) ^ 2 + Y.c‖ := congrArg norm this
      _ ≤ ‖Y.w (l - 1)‖ ^ 2 + ‖Y.c‖ := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact hm _
  have h3 : 0 < ‖Y.w l‖ :=
    by
    have h4 : Y.w 1 ≠ Y.w 0 :=
      Y.w_ne 0 1 fun h => by
        have := Int.le_of_dvd (by norm_num) h
        have := two_le_n D; omega
    rw [Y.w_zero] at h4
    exact (norm_pos_iff.2 h4).trans_le (hm 1)
  nlinarith

lemma quarter_B (j : ℤ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {z : ℂ}
    (hz : ∀ b : ℂ, ‖b‖ < r → Y.B j b ≠ z) : r * ‖deriv (Y.B j) 0‖ / 4 ≤ ‖z - Y.w j‖ :=
  by
  by_contra! h
  have hs : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  have h1 := MLC.koebe.quarter hr ((Y.B_diff j).mono hs) ((Y.B_inj j).mono hs)
  rw [Y.B_zero] at h1
  obtain ⟨b, hb, hb'⟩ := h1 (mem_ball_iff_norm.2 h)
  exact hz b (mem_ball_zero_iff.1 hb) hb'

lemma hol_div {p : ℍ → ℂ} (hp : Hol p) (a b : ℂ) (h : ∀ v, p v - b ≠ 0) :
    Hol fun v => a / (p v - b) :=
  hp.post (g := fun w => a / (w - b)) fun v =>
    (differentiableAt_const a).div (differentiableAt_id.sub (differentiableAt_const b))
      (h v)

/--
Points within distance `2` of an admissible point have bounded height, and internal moduli bounded
below.
-/
theorem room (hS : Schottky) (hC : 1 ≤ C) :
    ∃ C₀ : ℝ,
      1 ≤ C₀ ∧
        ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (z z' : ℍ),
          Y.Adm (Y.p i z') →
            dist z z' ≤ 2 →
              Gr Y.c (Y.p i z) ≤ C₀ ∧
                ∀ j, ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = Y.p i z → Real.exp (-C₀) ≤ ‖b‖ :=
  by
  obtain ⟨S₁, hS₁⟩ := schottkyH hS (6 * Real.exp 1) (r := 2) (R := 3) (by norm_num)
  obtain ⟨S₂, hS₂⟩ := schottkyH hS (8 * C) (r := 2) (R := 3) (by norm_num)
  obtain ⟨A₁, hA₁, hA₁'⟩ : ∃ A, S₁ ≤ A ∧ 1 ≤ A :=
    ⟨max S₁ 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨A₂, hA₂, hA₂'⟩ : ∃ A, S₂ ≤ A ∧ 1 ≤ A :=
    ⟨max S₂ 1, le_max_left _ _, le_max_right _ _⟩
  have hl1 : 0 ≤ Real.log (3 * A₁) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (16 * A₂) := Real.log_nonneg (by linarith)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine
    ⟨1 + Real.log (3 * A₁) + Real.log 3 + Real.log (16 * A₂), by linarith,
      fun D Y i z z' hadm hzz => ⟨?_, fun j b hb hbz => ?_⟩⟩
  · -- at infinity
    obtain ⟨l, hl⟩ := Y.exists_big
    have hwl : 0 < ‖Y.w l‖ := by linarith
    have hwl' : Y.w l ≠ 0 := norm_pos_iff.1 hwl
    have h1 :=
      hS₁ (fun v => Y.p i v / Y.w l)
        ((Y.p_cov i).hol.post (g := fun w => w / Y.w l) fun _ => by fun_prop) z' z
        (fun v _ =>
          ⟨div_ne_zero (fun h => (Y.p_cov i).maps v ⟨0, by rw [h, Y.w_zero]⟩) hwl', fun h =>
            (Y.p_cov i).maps v ⟨l, by rw [div_eq_one_iff_eq hwl'] at h; exact h.symm⟩⟩)
        hzz
        (by
          rw [norm_div, div_le_iff₀ hwl]
          have := Y.norm_le_of_Gr hadm.1
          nlinarith [Real.exp_pos 1])
    rw [norm_div, div_le_iff₀ hwl] at h1
    have h2 : ‖Y.p i z‖ ≤ 3 * A₁ := h1.trans (by nlinarith [Y.norm_w l])
    have h3 := Gr_le Y.c (Y.p i z)
    have h4 : Lp (Y.p i z) ≤ Real.log (3 * A₁) :=
      Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by linarith) h2)
    have h5 : Real.log (1 + ‖Y.c‖) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (by linarith [Y.norm_c])
    linarith
  · -- at `w_j`
    obtain ⟨l, hl, hsep⟩ := Y.sep j
    obtain ⟨r, hr⟩ : ∃ r, r = ‖deriv (Y.B j) 0‖ := ⟨_, rfl⟩
    have hr0 : 0 < r :=
      hr ▸
        norm_pos_iff.2
          (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Y.B_diff j) (Y.B_inj j)
            (mem_ball_self one_pos))
    have h1 : r / 4 ≤ ‖Y.w l - Y.w j‖ :=
      by
      have :=
        Y.quarter_B j one_pos le_rfl (z := Y.w l) fun b hb h =>
          Y.B_disj j l hl b 0 hb (by simp) (by rw [h, Y.B_zero])
      rwa [one_mul, ← hr] at this
    have h2 : r / 8 ≤ ‖Y.p i z' - Y.w j‖ :=
      by
      have :=
        Y.quarter_B j (r := 1 / 2) (by norm_num) (by norm_num) (z := Y.p i z') fun b hb h =>
          by have := hadm.2 j b (by linarith) h; linarith
      rw [← hr] at this; linarith
    rw [← hr] at hsep
    have hwl : 0 < ‖Y.w l - Y.w j‖ := by linarith
    have hne : ∀ v, Y.p i v - Y.w j ≠ 0 := fun v h =>
      (Y.p_cov i).maps v ⟨j, (sub_eq_zero.1 h).symm⟩
    have hhol : Hol fun v => (Y.w l - Y.w j) / (Y.p i v - Y.w j) :=
      hol_div (Y.p_cov i).hol _ _ hne
    have h3 :=
      hS₂ (fun v => (Y.w l - Y.w j) / (Y.p i v - Y.w j)) hhol z' z
        (fun v _ =>
          ⟨div_ne_zero (norm_pos_iff.1 hwl) (hne v), fun h =>
            (Y.p_cov i).maps v
              ⟨l, by rw [div_eq_one_iff_eq (hne v)] at h; linear_combination h⟩⟩)
        hzz (by rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith)
    have h4 : 0 < ‖Y.p i z - Y.w j‖ := norm_pos_iff.2 (hne z)
    rw [norm_div, div_le_iff₀ h4] at h3
    have h5 : ‖Y.p i z - Y.w j‖ ≤ r * ‖b‖ / (1 - ‖b‖) ^ 2 :=
      by
      have := MLC.Koebe.growth (Y.B_diff j) (Y.B_inj j) hb
      rwa [hbz, Y.B_zero, ← hr] at this
    have h6 : 1 / (16 * A₂) ≤ ‖b‖ := by
      by_contra! h7
      have h8 : ‖b‖ < 1 / 16 :=
        h7.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have h9 : r * ‖b‖ / (1 - ‖b‖) ^ 2 ≤ 4 * (r * ‖b‖) :=
        by
        rw [div_le_iff₀ (by nlinarith)]
        have h10 : 1 / 4 ≤ (1 - ‖b‖) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h10 (mul_nonneg hr0.le (norm_nonneg b))
        linarith
      rw [lt_div_iff₀ (by positivity)] at h7
      have h10 : ‖Y.w l - Y.w j‖ ≤ A₂ * (4 * (r * ‖b‖)) :=
        h3.trans (mul_le_mul hA₂ (h5.trans h9) h4.le (by linarith))
      nlinarith
    refine le_trans ?_ h6
    calc
      _ ≤ Real.exp (-Real.log (16 * A₂)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

end Dyn

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## Directions -/

/-- the direction of `u` -/
noncomputable def dir (u : ℂ) : ℂ := u / ‖u‖

lemma dir_eq {u : ℂ} (hu : u ≠ 0) {a : ℝ} (h : u = ‖u‖ * exp (a * Complex.I)) :
    dir u = exp (a * Complex.I) :=
  by
  have h1 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  rw [dir, div_eq_iff h1, mul_comm]; exact h

lemma dir_mul_exp {r : ℝ} (hr : 0 < r) (a : ℝ) :
    dir (r * exp (a * Complex.I)) = exp (a * Complex.I) :=
  by
  have h1 : (r : ℂ) * exp (a * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
  refine dir_eq h1 ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

lemma dir_ee (z : ℂ) : dir (ee z) = exp ((2 * π * z.re : ℝ) * Complex.I) := by
  have : ee z = (Real.exp (-(2 * π * z.im)) : ℝ) * exp ((2 * π * z.re : ℝ) * Complex.I) := by
    rw [ee, ofReal_exp, ← exp_add]; congr 1
    apply Complex.ext <;> simp
  rw [this, dir_mul_exp (Real.exp_pos _)]

lemma dir_close {u v : ℂ} (hu : 1 / 2 ≤ ‖u‖) (hv : v ≠ 0) : ‖dir u - dir v‖ ≤ 4 * ‖u - v‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := (norm_mul_exp_arg_mul_I u).symm
  have h2 := (norm_mul_exp_arg_mul_I v).symm
  rw [dir_eq hu0 h1, dir_eq hv h2]
  exact arg_close hu h1 h2

lemma dir_of_ang {h : unitInterval → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0) {M : ℝ}
    (H : Ang h M) (s t : unitInterval) : ‖dir (h s) - dir (h t)‖ ≤ M :=
  by
  obtain ⟨θ, h1, h2⟩ := exists_arg hc h0
  rw [dir_eq (h0 s) (h2 s), dir_eq (h0 t) (h2 t)]
  refine le_trans ?_ (H θ h1 h2 s t)
  have h3 :
    exp (θ s * Complex.I) - exp (θ t * Complex.I) =
      exp (θ t * Complex.I) * (exp (Complex.I * ((θ s - θ t : ℝ) : ℂ)) - 1) :=
    by rw [mul_sub, ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [h3, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-! ## Good paths -/

section Good
variable {Ω : Set ℂ} {g : ℤ → ℂ → ℂ}

/--
`x` and `y` are joined by a path over `Ω` along which the arguments of `g_l`, `l ∈ I`, change by
at most `M`.
-/
def Good (Ω : Set ℂ) (g : ℤ → ℂ → ℂ) (p : ℍ → ℂ) (I : Set ℤ) (x y : ℍ) (M : ℝ) : Prop :=
  ∃ Γ : Path x y,
    (∀ t, p (Γ t) ∈ Ω) ∧ ∀ l ∈ I, (∀ t, g l (p (Γ t)) ≠ 0) ∧ Ang ((g l ∘ p) ∘ Γ) M

lemma Good.symm {p : ℍ → ℂ} {I : Set ℤ} {x y : ℍ} {M : ℝ} (h : Good Ω g p I x y M) :
    Good Ω g p I y x M := by
  obtain ⟨Γ, h1, h2⟩ := h
  exact ⟨Γ.symm, fun t => h1 _, fun l hl => ⟨fun t => (h2 l hl).1 _, (h2 l hl).2.symm⟩⟩

lemma Good.trans {p : ℍ → ℂ} {I : Set ℤ} {x y z : ℍ} {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (h : Good Ω g p I x y M) (h' : Good Ω g p I y z M') : Good Ω g p I x z (M + M') :=
  by
  obtain ⟨Γ, h1, h2⟩ := h
  obtain ⟨Γ', h1', h2'⟩ := h'
  have hr : ∀ t, (∃ s, (Γ.trans Γ') t = Γ s) ∨ ∃ s, (Γ.trans Γ') t = Γ' s := fun t =>
    by
    have : (Γ.trans Γ') t ∈ range (Γ.trans Γ') := ⟨t, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨s, hs.symm⟩
    · exact Or.inr ⟨s, hs.symm⟩
  refine
    ⟨Γ.trans Γ', fun t => ?_, fun l hl =>
      ⟨fun t => ?_, Ang.trans hM hM' (h2 l hl).2 (h2' l hl).2⟩⟩
  · rcases hr t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    · exact h1 s
    · exact h1' s
  · rcases hr t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    · exact (h2 l hl).1 s
    · exact (h2' l hl).1 s

lemma Good.mono {p : ℍ → ℂ} {I : Set ℤ} {x y : ℍ} {M M' : ℝ} (h : Good Ω g p I x y M)
    (hM : M ≤ M') : Good Ω g p I x y M' :=
  by
  obtain ⟨Γ, h1, h2⟩ := h
  exact ⟨Γ, h1, fun l hl => ⟨(h2 l hl).1, (h2 l hl).2.mono hM⟩⟩

lemma Good.dir {p : ℍ → ℂ} (hp : Continuous p) {I : Set ℤ} {x y : ℍ} {M : ℝ}
    (h : Good Ω g p I x y M) {l : ℤ} (hl : l ∈ I) (hg : ContinuousOn (g l) Ω) :
    ‖dir (g l (p x)) - dir (g l (p y))‖ ≤ M :=
  by
  obtain ⟨Γ, h1, h2⟩ := h
  have :=
    dir_of_ang (hg.comp_continuous (hp.comp Γ.continuous) h1) (h2 l hl).1 (h2 l hl).2 0 1
  simpa using this

/--
A path of length `ℓ`, whose unit neighborhood is mapped into `Ω` by `q`, at a place where `|g_l| ≥
1 - 3ε`.
-/
lemma good_piece {p : ℍ → ℂ} {I : Set ℤ} (hg : ∀ l ∈ I, DifferentiableOn ℂ (g l) Ω)
    (hgm : ∀ l ∈ I, ∀ z ∈ Ω, ‖g l z‖ < 1) {F : ℍ → ℍ} (hF : Continuous F) {q : ℍ → ℂ}
    (hq : Hol q) (hFq : ∀ v, p (F v) = q v) {x y : ℍ} (κ : Path x y) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hv : eVariationOn κ univ ≤ ENNReal.ofReal ℓ) (hΩ : ∀ t v, dist v (κ t) < 1 → q v ∈ Ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hfar : ∀ l ∈ I, ∀ t, 1 - 3 * ε ≤ ‖g l (q (κ t))‖) :
    Good Ω g p I (F x) (F y) (96 * ε * ℓ) :=
  by
  have h0 : ∀ t, q (κ t) ∈ Ω := fun t => hΩ t _ (by simp)
  refine
    ⟨κ.map hF, fun t => by rw [Path.map_coe, Function.comp_apply, hFq]; exact h0 t,
      fun l hl => ⟨fun t => ?_, ?_⟩⟩
  · rw [Path.map_coe, Function.comp_apply, hFq]
    exact norm_pos_iff.1 (by linarith [hfar l hl t])
  · have h1 :=
      ang_of_var κ.continuous hℓ hv (h := fun t => g l (q (κ t))) (A := 4 * (3 * ε)) (r₀ :=
        1 / 4) (by positivity) (by norm_num) (fun t => by linarith [hfar l hl t])
        (fun s t hst => step_bound hq (hg l hl) (hgm l hl) (hΩ t) hst (hfar l hl t))
    have h2 : ((g l ∘ p) ∘ (κ.map hF)) = fun t => g l (q (κ t)) := by
      funext t; simp only [Function.comp_apply, Path.map_coe]; rw [hFq]
    rw [h2]; exact h1.mono (le_of_eq (by ring))

end Good

/-! ## Subpaths, and the links -/

lemma exists_sub {a b : ℍ} (c : Path a b) (t t' : unitInterval) :
    ∃ κ : Path (c t) (c t'),
      eVariationOn κ univ ≤ eVariationOn c univ ∧ ∀ s, ∃ r, κ s = c r :=
  by
  have key :
    ∀ t t' : unitInterval,
      t ≤ t' →
        ∃ κ : Path (c t) (c t'),
          eVariationOn κ univ ≤ eVariationOn c univ ∧ ∀ s, ∃ r, κ s = c r :=
    by
    intro t t' htt
    have hm : ∀ s : unitInterval, (t : ℝ) + s * (t' - t) ∈ Icc (0 : ℝ) 1 := fun s =>
      by
      have h1 : (t : ℝ) ≤ t' := htt
      have := t.property.1; have := t'.property.2; have := s.property.1; have := s.property.2
      constructor <;> nlinarith
    set φ : unitInterval → unitInterval := fun s => ⟨t + s * (t' - t), hm s⟩ with hφ
    have hφc : Continuous φ := by fun_prop
    have hφm : Monotone φ := fun a b hab =>
      by
      have h1 : (t : ℝ) ≤ t' := htt
      have h2 : (a : ℝ) ≤ b := hab
      change (t : ℝ) + a * (t' - t) ≤ t + b * (t' - t)
      nlinarith
    refine ⟨⟨⟨c ∘ φ, c.continuous.comp hφc⟩, ?_, ?_⟩, ?_, fun s => ⟨φ s, rfl⟩⟩
    · simp [hφ]
    · simp [hφ]
    · exact eVariationOn.comp_le_of_monotoneOn c φ (hφm.monotoneOn _) (mapsTo_univ _ _)
  rcases le_total t t' with h | h
  · exact key t t' h
  · obtain ⟨κ, h1, h2⟩ := key t' t h
    refine ⟨κ.symm, le_trans (le_of_eq ?_) h1, fun s => h2 _⟩
    have :
      eVariationOn (κ ∘ unitInterval.symm) univ =
        eVariationOn κ (unitInterval.symm '' univ) :=
      eVariationOn.comp_eq_of_antitoneOn κ unitInterval.symm
        (fun a _ b _ hab => unitInterval.symm_le_symm.2 hab)
    rw [image_univ_of_surjective
        (fun s => ⟨unitInterval.symm s, unitInterval.symm_symm s⟩)] at this
    exact this

/-- a path between two points within distance `1` of a path of length `ℓ` -/
lemma near_path {a b : ℍ} (c : Path a b) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ) {z z' : ℍ} {t t' : unitInterval}
    (hz : dist z (c t) < 1) (hz' : dist z' (c t') < 1) :
    ∃ κ : Path z z',
      eVariationOn κ univ ≤ ENNReal.ofReal (ℓ + 2) ∧ ∀ s, ∃ r, dist (κ s) (c r) < 1 :=
  by
  obtain ⟨κ₁, h1, h1'⟩ := exists_geodesic z (c t)
  obtain ⟨κ₂, h2, h2'⟩ := exists_sub c t t'
  obtain ⟨κ₃, h3, h3'⟩ := exists_geodesic (c t') z'
  refine ⟨(κ₁.trans κ₂).trans κ₃, ?_, fun s => ?_⟩
  · refine (var_trans _ _).trans ?_
    have e :
      ENNReal.ofReal (ℓ + 2) = ENNReal.ofReal 1 + ENNReal.ofReal ℓ + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) hℓ, ←
        ENNReal.ofReal_add (by linarith) (by norm_num)];
      congr 1; ring
    rw [e]
    refine
      add_le_add
        ((var_trans _ _).trans
          (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hz.le)) (h2.trans hv)))
        (h3.trans (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact hz'.le)))
  · have : ((κ₁.trans κ₂).trans κ₃) s ∈ range ((κ₁.trans κ₂).trans κ₃) := ⟨s, rfl⟩
    rw [Path.trans_range, Path.trans_range] at this
    rcases this with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩ <;> rw [← hr]
    · exact ⟨t, by linarith [h1' r, dist_nonneg (x := z) (y := κ₁ r)]⟩
    · obtain ⟨r', hr'⟩ := h2' r; exact ⟨r', by rw [hr']; simp⟩
    · refine ⟨t', ?_⟩
      have := h3' r; rw [dist_comm (c t') z', dist_comm (c t') (κ₃ r)] at this
      linarith [dist_nonneg (x := κ₃ r) (y := z')]

/-- the link: up to height `y`, across by `φ`, down to height `2 s` -/
lemma exists_link (φ : ℝ) {s y : ℝ} (hs : 0 < s) (hy : 2 * s ≤ y) :
    ∃ κ : Path (pt φ s) (pt (2 * φ) (2 * s)),
      eVariationOn κ univ ≤
          ENNReal.ofReal
            ((Real.log y - Real.log s) + |φ| / y + (Real.log y - Real.log (2 * s))) ∧
        ∀ t, (κ t).im ≤ y :=
  by
  have hy0 : 0 < y := by linarith
  obtain ⟨κ₁, h1, h1'⟩ := exists_vertical φ hs hy0
  obtain ⟨κ₂, h2, h2'⟩ := exists_horizontal φ (2 * φ) hy0
  obtain ⟨κ₃, h3, h3'⟩ := exists_vertical (2 * φ) hy0 (show 0 < 2 * s by linarith)
  have e1 := Real.log_le_log hs (show s ≤ y by linarith)
  have e2 := Real.log_le_log (show 0 < 2 * s by linarith) hy
  refine ⟨(κ₁.trans κ₂).trans κ₃, ?_, fun t => ?_⟩
  · refine (var_trans _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity [sub_nonneg.2 e1]) (sub_nonneg.2 e2),
      ENNReal.ofReal_add (sub_nonneg.2 e1) (by positivity)]
    refine
      add_le_add
        ((var_trans _ _).trans
          (add_le_add (h1.trans (le_of_eq ?_)) (h2.trans (le_of_eq ?_))))
        (h3.trans (le_of_eq ?_))
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 e1)]
    · congr 2; rw [show φ - 2 * φ = -φ by ring, abs_neg]
    · rw [abs_of_nonneg (sub_nonneg.2 e2)]
  · have : ((κ₁.trans κ₂).trans κ₃) t ∈ range ((κ₁.trans κ₂).trans κ₃) := ⟨t, rfl⟩
    rw [Path.trans_range, Path.trans_range] at this
    rcases this with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩ <;> rw [← hr]
    · exact (h1' r).2.2.trans (max_le (by linarith) le_rfl)
    · exact (h2' r).le
    · exact (h3' r).2.2.trans (max_le le_rfl hy)

lemma sh_ge : 1 / 10 ≤ sh := MLC.Center.Data.s₀_bounds.1

lemma log_two_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

lemma neg_log_sh (τ : ℕ) : -Real.log (sh / 2 ^ τ) ≤ τ + 3 := by
  rw [Real.log_div sh_pos.ne' (by positivity), Real.log_pow]
  have h1 := Real.log_le_log (by norm_num) sh_ge
  have h2 : Real.log (1 / 10) = -Real.log 10 := by rw [one_div, Real.log_inv]
  have h3 : Real.log 10 ≤ 4 * Real.log 2 := by
    rw [show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h4 : (τ : ℝ) * Real.log 2 ≤ τ := mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le
  linarith [Real.log_two_lt_d9]

lemma norm_ee_ge {z : ℍ} {y : ℝ} (h : z.im ≤ y) : 1 - 2 * π * y ≤ ‖ee z‖ := by
  rw [norm_ee, UpperHalfPlane.coe_im]
  have := Real.add_one_le_exp (-(2 * π * z.im))
  have h2 : 2 * π * z.im ≤ 2 * π * y := mul_le_mul_of_nonneg_left h (by positivity)
  linarith

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

lemma hol_comp {p : ℍ → ℂ} (hp : Hol p) {F : ℍ → ℍ} (hF : Hol (up F)) : Hol fun v => p (F v) :=
  fun z => (hd_comp hp hF z).differentiableAt

namespace Dyn
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## The iterates `F^m`, `F = f^n` -/

lemma JF (i : ℤ) (m : ℕ) (z : ℍ) :
    (f Y.c)^[m * (D.k * D.nm)] (Y.p i (D.J i (m * (D.k * D.nm)) z)) = Y.p i z :=
  by
  have h1 : Y.p (i - (m * (D.k * D.nm) : ℕ)) = Y.p i :=
    Y.p_congr ⟨-(m * D.k), by push_cast; ring⟩
  have := Y.p_J i (m * (D.k * D.nm)) z; rwa [h1] at this

lemma JF_Φ (i : ℤ) (m : ℕ) (z : ℍ) : D.J i (m * (D.k * D.nm)) (Y.Φ i z) = Y.Φ i (dil m z) :=
  by
  have h := Y.J_Φ i (m * (D.k * D.nm)) z
  have h1 : ((D.k * D.nm : ℕ) : ℤ) ∣ i + (m * (D.k * D.nm) : ℕ) - i :=
    ⟨m, by push_cast; ring⟩
  rw [cr_mul, Y.Φ_congr h1,
    D.J_congr ((Dvd.intro_left (D.k : ℤ) (by push_cast; rfl)).trans h1)] at h
  exact h

lemma JF_succ (i : ℤ) (m : ℕ) (z : ℍ) :
    D.J i (D.k * D.nm) (D.J i (m * (D.k * D.nm)) z) = D.J i ((m + 1) * (D.k * D.nm)) z :=
  by
  have h1 := D.J_comp i (m * (D.k * D.nm)) (D.k * D.nm) z
  rw [D.J_congr (i := i) (j := i - (m * (D.k * D.nm) : ℕ))
      ⟨-(m * D.k), by push_cast; ring⟩] at h1
  rw [h1]; congr 1; ring

lemma JF_one (i : ℤ) (z : ℍ) : (f Y.c)^[D.k * D.nm] (Y.p i (D.J i (D.k * D.nm) z)) = Y.p i z := by
  have := Y.JF i 1 z; rwa [one_mul] at this

/-! ## The setting of Lemma 9.4 -/

/-- the numbers of the proof, and the maps `g_l`: `Ω = Ω_s`, `ε₁ = 2^{-τ/4}`, `ε₂ = 2^{-τ/40}` -/
structure Setup (Y : Dyn D) (τ : ℕ) (K s δ ε₁ ε₂ C₀ : ℝ) (g : ℤ → ℂ → ℂ) : Prop where
  hτ : 1 ≤ τ
  hK : 1 ≤ K
  hC₀ : 1 ≤ C₀
  room : ∀ (i : ℤ) (z z' : ℍ), Y.Adm (Y.p i z') → dist z z' ≤ 2 →
    Gr Y.c (Y.p i z) ≤ C₀ ∧ ∀ j, ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = Y.p i z → Real.exp (-C₀) ≤ ‖b‖
  hg : ∀ l, GMap {z | Gr Y.c z < (2 : ℝ) ^ (-s)} (Y.w l) (Y.B l) δ (g l)
  e1 : 0 < ε₁
  e12 : ε₁ ≤ ε₂
  e2 : ε₂ ≤ 1 / 8
  hδ : δ ≤ ε₁ ^ 2 / 4
  hs : C₀ / 2 ^ ((τ - 1) * (D.k * D.nm)) < (2 : ℝ) ^ (-s)
  hb : C₀ / 2 ^ (τ - 1) ≤ 2 * ε₁
  n1 : 96 * ε₁ * (8 * K + 4 * τ + 30) + 8 * ε₁ ≤ ε₂
  n2 : 96 * ε₂ * (4 * τ + 14) ≤ 1 / 2

/-- `Ω_s` -/
abbrev Om (Y : Dyn D) (s : ℝ) : Set ℂ := {z | Gr Y.c z < (2 : ℝ) ^ (-s)}

/--
the pulled-back path of a pair in `D_i`, before the inverse lift `J = I_{τn}`: a path `c` of
length at most `2K` in the based disk, with
admissible projection, which starts at the point of internal angle `2^τ φ` and modulus `1/2`
-/
structure Strand (Y : Dyn D) (τ : ℕ) (K : ℝ) (i : ℤ) (φ : ℝ) {b : ℍ}
    (c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b) : Prop where
  small : |φ| ≤ 1 / 2
  var : eVariationOn c univ ≤ ENNReal.ofReal (2 * K)
  adm : ∀ t, Y.Adm (Y.p i (c t))

namespace Setup
variable {Y} {τ : ℕ} {K s δ ε₁ ε₂ C₀ : ℝ} {g : ℤ → ℂ → ℂ} (H : Setup Y τ K s δ ε₁ ε₂ C₀ g)
include H

omit H in
lemma B_mem (i : ℤ) {b : ℂ} (hb : ‖b‖ < 1) : Y.B i b ∈ Om Y s := by
  change Gr Y.c _ < _; rw [Y.B_Gr i b hb]; exact Real.rpow_pos_of_pos two_pos _

/-- **Room**: the points of the neighborhood of radius `2`, for `F^m`, `m ∈ {τ - 1, τ}` -/
lemma near {i : ℤ} {φ : ℝ} {b : ℍ} {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b}
    (S : Strand Y τ K i φ c) {m : ℕ} (hm : τ - 1 ≤ m) {z : ℍ} {t : unitInterval}
    (hz : dist z (c t) ≤ 2) :
    Y.p i (D.J i (m * (D.k * D.nm)) z) ∈ Om Y s ∧
      ∀ l, 1 - 3 * ε₁ ≤ ‖g l (Y.p i (D.J i (m * (D.k * D.nm)) z))‖ :=
  by
  obtain ⟨h1, h2⟩ := H.room i z (c t) (S.adm t) hz
  have hC := H.hC₀
  have hF := Y.JF i m z
  have hΩ : Y.p i (D.J i (m * (D.k * D.nm)) z) ∈ Om Y s :=
    by
    have h3 := Gr_iter Y.c (Y.p i (D.J i (m * (D.k * D.nm)) z)) (m * (D.k * D.nm))
    rw [hF] at h3
    have h4 : (2 : ℝ) ^ ((τ - 1) * (D.k * D.nm)) ≤ 2 ^ (m * (D.k * D.nm)) :=
      pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hm)
    refine lt_of_le_of_lt ?_ H.hs
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ Gr Y.c (Y.p i (D.J i (m * (D.k * D.nm)) z)) * 2 ^ (m * (D.k * D.nm)) :=
        mul_le_mul_of_nonneg_left h4 (Gr_nonneg _ _)
      _ ≤ C₀ := by rw [mul_comm, ← h3]; exact h1
  refine
    ⟨hΩ, fun l =>
      (H.hg l).far ε₁ H.e1 (by linarith [H.e12, H.e2]) H.hδ _ hΩ fun b hb hbz => ?_⟩
  have hb1 : ‖b‖ < 1 := by linarith [H.e1]
  rw [← hbz, Y.B_iter l _ hb1, cr_mul,
    Y.B_congr (i := l) (j := l + (m * (D.k * D.nm) : ℕ)) ⟨m, by push_cast; ring⟩] at hF
  have h3 :=
    h2 l _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb1 (by positivity)) hF
  rw [norm_pow] at h3
  have h4 : Real.exp (-(C₀ / 2 ^ m)) ≤ ‖b‖ :=
    by
    refine le_of_pow_le_pow_left₀ (n := 2 ^ m) (by positivity) (norm_nonneg _) ?_
    rw [← Real.exp_natCast_mul]; refine le_trans (le_of_eq ?_) h3
    congr 1; push_cast; field_simp
  have h5 := Real.add_one_le_exp (-(C₀ / 2 ^ m))
  have h6 : C₀ / 2 ^ m ≤ C₀ / 2 ^ (τ - 1) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (pow_le_pow_right₀ one_le_two hm)
  linarith [H.hb]

lemma ε₁_le : ε₁ ≤ 1 / 8 := H.e12.trans H.e2

/-- the piece of a path near the strand -/
lemma good_strand {i : ℤ} {φ : ℝ} {b : ℍ} {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b}
    (S : Strand Y τ K i φ c) {m : ℕ} (hm : τ - 1 ≤ m) {z z' : ℍ} {t t' : unitInterval}
    (hz : dist z (c t) < 1) (hz' : dist z' (c t') < 1) {p : ℍ → ℂ} {A : ℍ → ℍ}
    (hA : Continuous A) (hAp : ∀ v, p (A v) = Y.p i v) :
    Good (Om Y s) g p univ (A (D.J i (m * (D.k * D.nm)) z))
      (A (D.J i (m * (D.k * D.nm)) z')) (96 * ε₁ * (2 * K + 2)) :=
  by
  have hK := H.hK
  obtain ⟨κ, h1, h2⟩ := near_path c (by linarith) S.var hz hz'
  have hJ := D.J_hol i (m * (D.k * D.nm))
  refine
    good_piece (F := A ∘ D.J i (m * (D.k * D.nm))) (q := fun v =>
      Y.p i (D.J i (m * (D.k * D.nm)) v)) (fun l _ => (H.hg l).diff)
      (fun l _ => (H.hg l).maps) (hA.comp hJ.upc) (hol_comp (Y.p_cov i).hol hJ)
      (fun v => hAp _) κ (by linarith) h1 (fun r v hv => ?_) H.e1.le H.ε₁_le fun l _ r => ?_
  · obtain ⟨t, ht⟩ := h2 r
    exact (H.near S hm (z := v) (t := t) (by linarith [dist_triangle v (κ r) (c t)])).1
  · obtain ⟨t, ht⟩ := h2 r
    exact (H.near S hm (t := t) (by linarith)).2 l

/-- the piece of a path in a basin, where `|b| ≥ 1 - 2ε` in the basin itself -/
lemma good_basin (i : ℤ) {z z' : ℍ} (κ : Path z z') {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hv : eVariationOn κ univ ≤ ENNReal.ofReal ℓ) {ε : ℝ} (hε : ε₁ ≤ ε) (hε1 : ε ≤ 1 / 8)
    {I : Set ℤ} (hI : ∀ l ∈ I, ((D.k * D.nm : ℕ) : ℤ) ∣ l - i → ∀ t, 1 - 2 * ε ≤ ‖ee (κ t)‖)
    {p : ℍ → ℂ} {A : ℍ → ℍ} (hA : Continuous A) (hAp : ∀ v, p (A v) = Y.p i v) :
    Good (Om Y s) g p I (A (Y.Φ i z)) (A (Y.Φ i z')) (96 * ε * ℓ) :=
  by
  have hε0 := H.e1
  have hb : ∀ v : ℍ, ‖ee v‖ < 1 := fun v => mem_ball_zero_iff.1 (ee_mem v)
  refine
    good_piece (F := A ∘ Y.Φ i) (q := fun v => Y.p i (Y.Φ i v)) (fun l _ => (H.hg l).diff)
      (fun l _ => (H.hg l).maps) (hA.comp (Y.Φ_cont i))
      (hol_comp (Y.p_cov i).hol (Y.Φ_hol i)) (fun v => hAp _) κ hℓ hv
      (fun r v hv => by rw [Y.Φ_p]; exact B_mem (Y := Y) (s := s) i (hb v)) (by linarith)
      hε1 fun l hl r => ?_
  rw [Y.Φ_p]
  refine
    (H.hg l).far ε (by linarith) (by linarith) (H.hδ.trans (by gcongr)) _
      (B_mem (Y := Y) (s := s) i (hb _)) fun b hb1 hbe => ?_
  by_cases h : ((D.k * D.nm : ℕ) : ℤ) ∣ l - i
  · rw [Y.B_congr h] at hbe
    have := Y.B_inj i (mem_ball_zero_iff.2 (by linarith)) (ee_mem _) hbe
    have h1 := hI l hl h r
    rw [← this] at h1; linarith
  · exact Y.B_disj i l h _ _ (hb _) (by linarith) hbe.symm

/-- **Agreement for one index**: the local inverse is well defined -/
theorem agree_same {i : ℤ} {φ : ℝ} {b : ℍ} {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b}
    (S : Strand Y τ K i φ c) {z z' : ℍ} {t t' : unitInterval} (hz : dist z (c t) < 1)
    (hz' : dist z' (c t') < 1)
    (h : Y.p i (D.J i (τ * (D.k * D.nm)) z) = Y.p i (D.J i (τ * (D.k * D.nm)) z')) :
    D.J i (τ * (D.k * D.nm)) z = D.J i (τ * (D.k * D.nm)) z' :=
  by
  have hK := H.hK; have h0 := H.e1; have h2 := H.n1; have h3 := H.e2
  have h4 := H.good_strand S (Nat.sub_le τ 1) hz hz' continuous_id (p := Y.p i) fun v => rfl
  have h5 : 96 * ε₁ * (2 * K + 2) ≤ 1 :=
    by
    have : 96 * ε₁ * (2 * K + 2) ≤ 96 * ε₁ * (8 * K + 4 * τ + 30) := by
      exact
        mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) τ]) (by positivity)
    linarith
  obtain ⟨Γ, h6, h7⟩ := h4.mono h5
  refine closed_of_ang (Y.cov' i) Γ h h6 fun w hw => ?_
  have hw' : w ∈ range Y.w := by rw [← coe_W]; exact hw
  obtain ⟨l, rfl⟩ := hw'
  exact ⟨Y.B l, δ, g l, H.hg l, (h7 l (mem_univ _)).1, (h7 l (mem_univ _)).2⟩

lemma s₀_le : 2 * (sh / 2 ^ τ) ≤ ε₁ / 4 := by
  have h1 := H.hb; have h2 := H.hC₀; have hτ := H.hτ
  have h3 : (2 : ℝ) ^ τ = 2 * 2 ^ (τ - 1) := by rw [← pow_succ']; congr 1; omega
  have h4 : 1 / 2 ^ (τ - 1) ≤ 2 * ε₁ := le_trans (by gcongr) h1
  have h5 : sh ≤ 1 / 8 := by
    rw [sh, div_le_iff₀ (by positivity)]
    linarith [Real.log_two_lt_d9, Real.pi_gt_d2]
  rw [h3, show 2 * (sh / (2 * 2 ^ (τ - 1))) = sh * (1 / 2 ^ (τ - 1)) by field_simp]
  calc _ ≤ 1 / 8 * (2 * ε₁) := by gcongr
    _ = _ := by ring

/-- **The angle is small** (proof of Lemma 9.4, "Agreement"): if the neighborhoods of the strands
of two different basins meet, then
the internal angle `φ` satisfies `|φ| ≤ ε₂ / 4` -/
lemma angle_small {i j : ℤ} (hij : ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ i - j) {φ φ' : ℝ} {b b' : ℍ}
    {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b}
    {c' : Path (Y.Φ j (pt (2 ^ τ * φ') sh)) b'} (S : Strand Y τ K i φ c) (S' : Strand Y τ K j φ'
        c') {z z' : ℍ} {t t' : unitInterval}
    (hz : dist z (c t) < 1) (hz' : dist z' (c' t') < 1)
    (h : Y.p i (D.J i (τ * (D.k * D.nm)) z) = Y.p j (D.J j (τ * (D.k * D.nm)) z'))
        : |φ| ≤ ε₂ / 4 := by
  have hK := H.hK; have h0 := H.e1; have h8 := H.ε₁_le; have hs0 := H.s₀_le
  have hcont := (H.hg i).diff.continuousOn
  have hpow : (2 : ℝ) ^ τ = 2 * 2 ^ (τ - 1) := by rw [← pow_succ']; congr 1; have := H.hτ; omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = sh / 2 ^ τ := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; exact div_pos sh_pos (by positivity)
  rw [← hs₀] at hs0
  have hlog := neg_log_sh τ
  rw [← hs₀] at hlog
  -- starting points
  have e1 : ∀ (i : ℤ) (φ : ℝ), D.J i (τ * (D.k * D.nm)) (Y.Φ i (pt (2 ^ τ * φ) sh)) =
      Y.Φ i (pt φ s₀) := fun i φ => by
    rw [Y.JF_Φ, dil_pt _ sh_pos, ← hs₀, mul_div_cancel_left₀ _ (by positivity)]
  have e2 : ∀ (i : ℤ) (φ : ℝ), D.J i ((τ - 1) * (D.k * D.nm)) (Y.Φ i (pt (2 ^ τ * φ) sh)) =
      Y.Φ i (pt (2 * φ) (2 * s₀)) := fun i φ => by
    rw [Y.JF_Φ, dil_pt _ sh_pos]; congr 2
    · rw [hpow]; field_simp
    · rw [hs₀, hpow]; field_simp
  -- `F` of the common point
  have e3 : ∀ (i : ℤ) (z : ℍ), (f Y.c)^[D.k * D.nm] (Y.p i (D.J i (τ * (D.k * D.nm)) z)) =
      Y.p i (D.J i ((τ - 1) * (D.k * D.nm)) z) := fun i z => by
    have h1 := JF_succ (D := D) i (τ - 1) z
    rw [Nat.sub_add_cancel H.hτ] at h1
    rw [← h1, Y.JF_one]
  have h' : Y.p i (D.J i ((τ - 1) * (D.k * D.nm)) z) = Y.p j (D.J j ((τ - 1) * (D.k * D.nm)) z')
      := by rw [← e3, ← e3, h]
  have hc0 : dist (Y.Φ i (pt (2 ^ τ * φ) sh)) (c 0) < 1 := by simp
  have hc0' : dist (Y.Φ j (pt (2 ^ τ * φ') sh)) (c' 0) < 1 := by simp
  have hd : ∀ (l : ℤ) {I : Set ℤ} {x y : ℍ} {M : ℝ}, i ∈ I → Good (Om Y s) g (Y.p l)
      I x y M → ‖dir (g i (Y.p l x)) - dir (g i (Y.p l y))‖ ≤ M :=
    fun l I x y M hi hG => hG.dir (Y.p_cov l).hol.continuous hi hcont
  -- the four strand pieces
  have a1 := hd i (mem_univ _) (H.good_strand S (Nat.sub_le τ 1) hc0 hz continuous_id (p := Y.p i)
      fun v => rfl)
  have a2 := hd j (mem_univ _) (H.good_strand S' (Nat.sub_le τ 1) hz' hc0' continuous_id (p :=
      Y.p j) fun v => rfl)
  have a3 := hd j (mem_univ _) (H.good_strand S' le_rfl hc0' hz' continuous_id (p := Y.p j)
      fun v => rfl)
  have a4 := hd i (mem_univ _) (H.good_strand S le_rfl hz hc0 continuous_id (p := Y.p i)
      fun v => rfl)
  simp only [id, e1, e2] at a1 a2 a3 a4
  -- the link in the other basin, at height `1`
  obtain ⟨κ, k1, -⟩ := exists_link φ' hs₀0 (y := 1) (by linarith)
  have hlog2 : -Real.log (2 * s₀) ≤ τ + 3 := by
    have := Real.log_le_log hs₀0 (show s₀ ≤ 2 * s₀ by linarith); linarith
  have hℓ : Real.log 1 - Real.log s₀ + |φ'| / 1 + (Real.log 1 - Real.log (2 * s₀)) ≤ 2 * τ + 7 := by
    rw [Real.log_one, div_one]; linarith [S'.small]
  have a5 := hd j (I := {i}) (mem_singleton _) (H.good_basin j κ (ℓ := 2 * τ + 7) (by positivity)
      (k1.trans (ENNReal.ofReal_le_ofReal hℓ)) le_rfl h8
    (fun l hl hlj => absurd (by rwa [mem_singleton_iff.1 hl] at hlj) hij) continuous_id (p :=
        Y.p j) fun v => rfl)
  simp only [id] at a5
  -- the two radii of `D_i`
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = -Real.log (1 - 2 * ε₁) / (2 * π) := ⟨_, rfl⟩
  have hx0 : 0 < 1 - 2 * ε₁ := by linarith
  have hee : ∀ v : ℍ, v.im = s₁ → ‖ee v‖ = 1 - 2 * ε₁ := fun v hv => by
    rw [norm_ee, UpperHalfPlane.coe_im, hv, hs₁, mul_div_cancel₀ _ (by positivity), neg_neg,
        Real.exp_log hx0]
  have hs₁1 : 2 * s₀ ≤ s₁ := by
    rw [hs₁, le_div_iff₀ (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos hx0
    have : 2 * s₀ * (2 * π) ≤ ε₁ / 4 * (2 * 4) := by gcongr; exact Real.pi_le_four
    linarith
  have hs₁2 : s₁ ≤ 1 := by
    rw [hs₁, div_le_one (by positivity)]
    have h1 := Real.log_le_log (by norm_num) (show 1 / 2 ≤ 1 - 2 * ε₁ by linarith)
    rw [one_div, Real.log_inv] at h1
    linarith [log_two_le, Real.pi_gt_three]
  have hs₁0 : 0 < s₁ := by linarith
  have rad : ∀ (ψ r : ℝ), 0 < r → s₀ ≤ r → r ≤ s₁ →
      ‖dir (g i (Y.p i (Y.Φ i (pt ψ r)))) - exp ((2 * π * ψ : ℝ) * Complex.I)‖ ≤ 96 * ε₁ * (τ + 3)
          + 4 * ε₁ := by
    intro ψ r hr hr1 hr2
    obtain ⟨κ, k1, k2⟩ := exists_vertical ψ hr hs₁0
    have b1 : |Real.log r - Real.log s₁| ≤ τ + 3 := by
      have h1 := Real.log_le_log hr hr2
      have h2 := Real.log_le_log hs₀0 hr1
      have h3 := Real.log_nonpos hs₁0.le hs₁2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have b2 := hd i (I := univ) (mem_univ _) (H.good_basin i κ (ℓ := τ + 3) (by positivity)
        (k1.trans (ENNReal.ofReal_le_ofReal b1)) le_rfl h8
      (fun l _ _ t => by
        have h1 := (k2 t).2.2
        rw [max_eq_right hr2] at h1
        rw [← hee (pt ψ s₁) (pt_im hs₁0), norm_ee, norm_ee, UpperHalfPlane.coe_im,
            UpperHalfPlane.coe_im, pt_im hs₁0, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * π by positivity)
        linarith) continuous_id (p := Y.p i) fun v => rfl)
    simp only [id] at b2
    have b3 := (H.hg i).close ε₁ h0 (by linarith) H.hδ (ee (pt ψ s₁)) (hee _ (pt_im hs₁0)).le
    rw [← Y.Φ_p] at b3
    have b4 : ‖dir (g i (Y.p i (Y.Φ i (pt ψ s₁)))) - dir (ee (pt ψ s₁))‖ ≤ 4 * ε₁ := by
      have h1 : g i (Y.p i (Y.Φ i (pt ψ s₁))) ≠ 0 := by
        intro h1; rw [h1, zero_sub, norm_neg, hee _ (pt_im hs₁0)] at b3; linarith
      rw [norm_sub_rev]
      refine (dir_close (by rw [hee _ (pt_im hs₁0)]; linarith) h1).trans ?_
      rw [norm_sub_rev]; linarith
    rw [dir_ee, UpperHalfPlane.coe_re, pt_re hs₁0] at b4
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b2 b4)
  have r1 := rad φ s₀ hs₀0 le_rfl (by linarith)
  have r2 := rad (2 * φ) (2 * s₀) (by linarith) (by linarith) hs₁1
  -- the sum
  have tri : ‖exp ((2 * π * φ : ℝ) * Complex.I) - exp ((2 * π * (2 * φ) : ℝ) * Complex.I)‖ ≤ ε₂ :=
      by
    have hG : ∀ a b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℂ, ‖a - b₇‖ ≤ ‖b₁ - a‖ + ‖b₁ - b₂‖ + ‖b₂ - b₃‖ + ‖b₃ -
        b₄‖ + ‖b₄ - b₅‖ + ‖b₅ - b₆‖ + ‖b₆ - b₇‖ :=
      fun a b₁ b₂ b₃ b₄ b₅ b₆ b₇ => by
        have e : a - b₇ = -(b₁ - a) + (b₁ - b₂) + (b₂ - b₃) + (b₃ - b₄) + (b₄ - b₅) + (b₅ - b₆)
            + (b₆ - b₇) := by ring
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le
              _ _).trans (add_le_add (norm_neg _).le le_rfl))
          le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    rw [h] at a1; rw [h'] at a4
    refine (hG _ _ _ _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add r1 a1) a2) a5) a3) a4) r2).trans ?_)
    have := H.n1
    nlinarith
  -- `|φ|` from the chord
  have e4 : exp ((2 * π * φ : ℝ) * Complex.I) - exp ((2 * π * (2 * φ) : ℝ) * Complex.I) =
      -(exp ((2 * π * φ : ℝ) * Complex.I) * (exp (Complex.I * ((2 * π * φ : ℝ) : ℂ)) - 1)) := by
    rw [mul_sub, ← exp_add, mul_one, neg_sub]; congr 2; push_cast; ring
  rw [e4, norm_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two] at tri
  have h9 := Real.mul_abs_le_abs_sin (x := 2 * π * φ / 2) (by
    rw [show 2 * π * φ / 2 = π * φ by ring, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left S.small Real.pi_pos.le; linarith)
  rw [show 2 * π * φ / 2 = π * φ by ring] at h9 tri
  rw [abs_mul π φ, abs_of_pos Real.pi_pos, show 2 / π * (π * |φ|) = 2 * |φ| by field_simp] at h9
  linarith

/-- **Agreement for two indices** (proof of Lemma 9.4): if the neighborhoods of the strands of two
different basins meet, then the
vertices coincide and the local inverses agree at a common point -/
theorem agree_diff {i j : ℤ} (hij : ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ i - j) {φ φ' : ℝ} {b b' : ℍ}
    {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b}
    {c' : Path (Y.Φ j (pt (2 ^ τ * φ') sh)) b'} (S : Strand Y τ K i φ c) (S' : Strand Y τ K j φ'
        c') {z z' : ℍ} {t t' : unitInterval}
    (hz : dist z (c t) < 1) (hz' : dist z' (c' t') < 1)
    (h : Y.p i (D.J i (τ * (D.k * D.nm)) z) = Y.p j (D.J j (τ * (D.k * D.nm)) z')) :
    Y.p i = Y.p j ∧ D.J i (τ * (D.k * D.nm)) z = D.J j (τ * (D.k * D.nm)) z' := by
  have hK := H.hK; have h0 := H.e1; have h8 := H.ε₁_le; have hs0 := H.s₀_le; have he := H.e12
  have s1 := H.angle_small hij S S' hz hz' h
  have s2 := H.angle_small (fun h => hij (by have := h.neg_right; rwa [neg_sub] at this))
      S' S hz' hz h.symm
  have hpow : (2 : ℝ) ^ τ = 2 * 2 ^ (τ - 1) := by rw [← pow_succ']; congr 1; have := H.hτ; omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = sh / 2 ^ τ := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; exact div_pos sh_pos (by positivity)
  rw [← hs₀] at hs0
  have hlog := neg_log_sh τ
  rw [← hs₀] at hlog
  have e1 : ∀ (i : ℤ) (φ : ℝ), D.J i (τ * (D.k * D.nm)) (Y.Φ i (pt (2 ^ τ * φ) sh)) =
      Y.Φ i (pt φ s₀) := fun i φ => by
    rw [Y.JF_Φ, dil_pt _ sh_pos, ← hs₀, mul_div_cancel_left₀ _ (by positivity)]
  have e2 : ∀ (i : ℤ) (φ : ℝ), D.J i ((τ - 1) * (D.k * D.nm)) (Y.Φ i (pt (2 ^ τ * φ) sh)) =
      Y.Φ i (pt (2 * φ) (2 * s₀)) := fun i φ => by
    rw [Y.JF_Φ, dil_pt _ sh_pos]; congr 2
    · rw [hpow]; field_simp
    · rw [hs₀, hpow]; field_simp
  have e4 : ∀ (i : ℤ) (z : ℍ), D.J i (D.k * D.nm) (D.J i ((τ - 1) * (D.k * D.nm)) z) =
      D.J i (τ * (D.k * D.nm)) z := fun i z => by
    have h1 := JF_succ (D := D) i (τ - 1) z
    rwa [Nat.sub_add_cancel H.hτ] at h1
  have e3 : ∀ (i : ℤ) (z : ℍ), (f Y.c)^[D.k * D.nm] (Y.p i (D.J i (τ * (D.k * D.nm)) z)) =
      Y.p i (D.J i ((τ - 1) * (D.k * D.nm)) z) := fun i z => by
    rw [← e4, Y.JF_one]
  have h' : Y.p i (D.J i ((τ - 1) * (D.k * D.nm)) z) = Y.p j (D.J j ((τ - 1) * (D.k * D.nm)) z')
      := by rw [← e3, ← e3, h]
  have hc0 : dist (Y.Φ i (pt (2 ^ τ * φ) sh)) (c 0) < 1 := by simp
  have hc0' : dist (Y.Φ j (pt (2 ^ τ * φ') sh)) (c' 0) < 1 := by simp
  -- the isometry between the based disks
  obtain ⟨A, A', hA, hA', a1, a2, a3, a4, a5, -, -⟩ := (Y.p_cov j).exists_iso (Y.p_cov i) h
  -- the links at height `ε₂ / 4`
  have hy : 2 * s₀ ≤ ε₂ / 4 := by linarith
  have hy0 : 0 < ε₂ / 4 := by linarith
  have link : ∀ (l : ℤ) (ψ : ℝ), |ψ| ≤ ε₂ / 4 → ∀ B : ℍ → ℍ, Continuous B → (∀ v, Y.p i (B v) =
      Y.p l v) →
      Good (Om Y s) g (Y.p i) univ (B (Y.Φ l (pt ψ s₀))) (B (Y.Φ l (pt (2 * ψ) (2 * s₀))))
          (96 * ε₂ * (2 * τ + 7)) := by
    intro l ψ hψ B hB hBp
    obtain ⟨κ, k1, k2⟩ := exists_link ψ hs₀0 hy
    have hl1 : -Real.log (2 * s₀) ≤ τ + 3 := by
      have := Real.log_le_log hs₀0 (show s₀ ≤ 2 * s₀ by linarith); linarith
    have hl2 : Real.log (ε₂ / 4) ≤ 0 := Real.log_nonpos hy0.le (by linarith [H.e2])
    have hl3 : |ψ| / (ε₂ / 4) ≤ 1 := (div_le_one hy0).2 hψ
    refine H.good_basin l κ (ℓ := 2 * τ + 7) (by positivity) (k1.trans (ENNReal.ofReal_le_ofReal
        (by linarith))) he H.e2 (fun l' _ _ t => ?_) hB hBp
    refine le_trans ?_ (norm_ee_ge (k2 t))
    have : 2 * π * (ε₂ / 4) ≤ 2 * 4 * (ε₂ / 4) := by gcongr; exact Real.pi_le_four
    linarith
  -- the closed path
  have g1 := H.good_strand S le_rfl hz hc0 continuous_id (p := Y.p i) fun v => rfl
  have g2 := (link i φ s1 id continuous_id fun v => rfl).symm
  have g3 := H.good_strand S (Nat.sub_le τ 1) hc0 hz continuous_id (p := Y.p i) fun v => rfl
  have g4 := H.good_strand S' (Nat.sub_le τ 1) hz' hc0' hA.upc a1
  have g5 := link j φ' s2 A hA.upc a1
  have g6 := H.good_strand S' le_rfl hc0' hz' hA.upc a1
  simp only [id, e1, e2] at g1 g2 g3
  rw [e1] at g4
  rw [e2] at g6
  rw [a3] at g4
  have m1 : 0 ≤ 96 * ε₁ * (2 * K + 2) := by positivity
  have hε₂ : 0 ≤ ε₂ := by linarith
  have m2 : 0 ≤ 96 * ε₂ * (2 * (τ : ℝ) + 7) := by positivity
  have hG := (((((g1.trans m1 m2 g2).trans (by positivity) m1 g3).trans (by positivity)
      m1 g4).trans (by positivity) m2 g5).trans (by positivity) m1 g6)
  obtain ⟨Γ, h6, h7⟩ := hG.mono (M' := 1) (by
    have q1 := H.n1; have q2 := H.n2; have q3 := H.e2
    have : 96 * ε₁ * (8 * K + 8) ≤ 96 * ε₁ * (8 * K + 4 * τ + 30) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) τ]) (by positivity)
    nlinarith)
  have hclosed : D.J i ((τ - 1) * (D.k * D.nm)) z = A (D.J j ((τ - 1) * (D.k * D.nm)) z') := by
    refine closed_of_ang (Y.cov' i) Γ (by rw [a1, h']) h6 fun w hw => ?_
    have hw' : w ∈ range Y.w := by rw [← coe_W]; exact hw
    obtain ⟨l, rfl⟩ := hw'
    exact ⟨Y.B l, δ, g l, H.hg l, (h7 l (mem_univ _)).1, (h7 l (mem_univ _)).2⟩
  -- `I ∘ A = A ∘ I`, both are lifts of `π_j` by `f^n ∘ π_i`
  have hI : ∀ v, D.J i (D.k * D.nm) (A v) = A (D.J j (D.k * D.nm) v) := by
    have b1 : ∀ v, (f Y.c)^[D.k * D.nm] (Y.p i (D.J i (D.k * D.nm) (A v))) = (f Y.c)^[D.k * D.nm]
        (Y.p i (A (D.J j (D.k * D.nm) v))) := fun v => by
      rw [Y.JF_one, a1, a1, Y.JF_one]
    refine eq_of_locInj (q := fun w => (f Y.c)^[D.k * D.nm] (Y.p i w)) ((D.J_hol _ _).upc.comp
        hA.upc) (hA.upc.comp (D.J_hol _ _).upc) b1
      (fun v => ?_) (a := D.J j ((τ - 1) * (D.k * D.nm)) z') ?_
    · have := Y.locInj_iter i (D.k * D.nm) (A v)
      rwa [D.J_congr (i := i) (j := i + (D.k * D.nm : ℕ)) ⟨D.k, by push_cast; ring⟩] at this
    · rw [← hclosed, e4, e4, a3]
  have hfix : A o = o := Y.fix_J i (by rw [hI, D.J_o])
  have hv : Y.p i o = Y.p j o := by rw [← a1 o, hfix]
  have hpp : Y.p i = Y.p j := (Y.p_congr (Y.vertex i j hv)).symm
  have hAid : ∀ v, A v = v := eq_of_locInj (q := Y.p i) hA.upc continuous_id (fun v => by rw [a1,
      hpp]) (fun v => Y.locInj_p i _) hfix
  exact ⟨hpp, by rw [← a3, hAid]⟩

end Setup
end Dyn
end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## Distances from the center of the disk -/

lemma one_sub_tanh_half (d : ℝ) : 1 - Real.tanh (d / 2) = 2 / (Real.exp d + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-(d / 2)) = (Real.exp (d / 2))⁻¹ := Real.exp_neg _
  have h2 := Real.exp_pos (d / 2)
  rw [h, h1]; field_simp; ring

lemma one_sub_norm (z : ℍ) : 1 - ‖ycay o z‖ = 2 / (Real.exp (dist o z) + 1) := by
  rw [norm_ycay, dist_comm, one_sub_tanh_half]

lemma one_sub_norm_le (z : ℍ) : 1 - ‖ycay o z‖ ≤ 2 * Real.exp (-dist o z) := by
  rw [one_sub_norm, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith)

lemma dist_o_le {z : ℍ} {η : ℝ} (hη : 0 < η) (h : η ≤ 1 - ‖ycay o z‖) :
    dist o z ≤ Real.log (2 / η) :=
  by
  rw [one_sub_norm, le_div_iff₀ (by positivity)] at h
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hη]
  linarith [Real.exp_pos (dist o z)]

/-- the chord in the disk -/
lemma chord_eq (z w : ℍ) :
    ‖ycay o z - ycay o w‖ ^ 2 =
      (1 - ‖ycay o z‖ ^ 2) * (1 - ‖ycay o w‖ ^ 2) * Real.sinh (dist z w / 2) ^ 2 :=
  by
  have hz := z.im_pos; have hw := w.im_pos
  have e0 : conj (o : ℂ) = -Complex.I := by simp
  have hI : (o : ℂ) = Complex.I := rfl
  have hz0 : (z : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg im h; simp at this
    linarith
  have hw0 : (w : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg im h; simp at this
    linarith
  have e1 : ∀ v : ℍ, ycay o v = ((v : ℂ) - Complex.I) / (v + Complex.I) := fun v => by
    rw [ycay, e0, hI, sub_neg_eq_add]
  have e2 :
    ycay o z - ycay o w = 2 * Complex.I * (z - w) / ((z + Complex.I) * (w + Complex.I)) :=
    by rw [e1, e1]; field_simp; ring
  have e3 :
    ∀ v : ℍ,
      (v : ℂ) + Complex.I ≠ 0 → 1 - ‖ycay o v‖ ^ 2 = 4 * v.im / ‖(v : ℂ) + Complex.I‖ ^ 2 :=
    fun v hv => by
    have h0 := norm_pos_iff.2 hv
    rw [e1, norm_div, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
      div_mul_cancel₀ _ (by positivity)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im,
      UpperHalfPlane.coe_im];
    ring
  have n1 := norm_pos_iff.2 hz0; have n2 := norm_pos_iff.2 hw0
  rw [e2, e3 z hz0, e3 w hw0, UpperHalfPlane.sinh_half_dist, dist_eq_norm, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), norm_div, norm_mul, norm_mul, norm_mul, norm_I,
    Complex.norm_two]
  field_simp
  ring

/-- points of the disk at bounded hyperbolic distance, far from the center, are close -/
lemma chord_le {z w : ℍ} {Λ : ℝ} (h : dist z w ≤ Λ) :
    ‖ycay o z - ycay o w‖ ≤ 2 * Real.exp (Λ - dist o z) :=
  by
  have h1 := one_sub_norm_le z; have h2 := one_sub_norm_le w
  have hz := norm_ycay_lt o z; have hw := norm_ycay_lt o w
  have h3 : Real.exp (-dist o w) ≤ Real.exp (Λ - dist o z) :=
    Real.exp_le_exp.2 (by linarith [dist_triangle_right o z w])
  have h4 : Real.sinh (dist z w / 2) ≤ Real.exp (Λ / 2) / 2 :=
    by
    rw [Real.sinh_eq]
    have : Real.exp (dist z w / 2) ≤ Real.exp (Λ / 2) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(dist z w / 2))]
  have h5 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
  rw [chord_eq]
  have g1 : 1 - ‖ycay o z‖ ^ 2 ≤ 4 * Real.exp (-dist o z) := by
    nlinarith [norm_nonneg (ycay o z)]
  have g2 : 1 - ‖ycay o w‖ ^ 2 ≤ 4 * Real.exp (Λ - dist o z) := by
    nlinarith [norm_nonneg (ycay o w)]
  have g3 : 0 ≤ 1 - ‖ycay o w‖ ^ 2 := by nlinarith [norm_nonneg (ycay o w)]
  calc
    _ ≤
        4 * Real.exp (-dist o z) * (4 * Real.exp (Λ - dist o z)) *
          (Real.exp (Λ / 2) / 2) ^ 2 :=
      by gcongr
    _ = _ :=
      by
      have e : Real.exp (-dist o z) * Real.exp (Λ / 2) ^ 2 = Real.exp (Λ - dist o z) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      calc
        _ = 4 * Real.exp (Λ - dist o z) * (Real.exp (-dist o z) * Real.exp (Λ / 2) ^ 2) :=
          by ring
        _ = _ := by rw [e]; ring

/-! ## Counting ends -/

lemma packing_plane (A : ℝ) :
    ∃ M : ℕ,
      ∀ {ι : Type} (S : Finset ι) (P : ι → ℂ) (x : ℂ) (ρ : ℝ),
        0 < ρ →
          (∀ i ∈ S, ‖P i - x‖ ≤ A * ρ) →
            (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ ‖P i - P j‖) → S.card ≤ M :=
  by
  classical
  obtain ⟨t, -, ht⟩ :=
    (isCompact_closedBall (0 : ℂ) A).elim_nhds_subcover (fun z => ball z (1 / 2)) fun z _ =>
      ball_mem_nhds z (by norm_num)
  refine ⟨t.card, fun S P x ρ hρ h1 h2 => ?_⟩
  have hn : ∀ v : ℂ, ‖v / (ρ : ℂ)‖ = ‖v‖ / ρ := fun v => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have h3 : ∀ i ∈ S, ∃ z ∈ t, ‖(P i - x) / ρ - z‖ < 1 / 2 := fun i hi =>
    by
    have : (P i - x) / ρ ∈ closedBall (0 : ℂ) A := by
      rw [mem_closedBall_zero_iff, hn, div_le_iff₀ hρ]; exact h1 i hi
    have := ht this
    simp only [mem_iUnion, mem_ball_iff_norm] at this
    obtain ⟨z, hz, h⟩ := this; exact ⟨z, hz, h⟩
  choose! φ hφ1 hφ2 using h3
  refine Finset.card_le_card_of_injOn φ hφ1 fun i hi j hj hij => ?_
  by_contra hne
  have h4 := h2 i hi j hj hne
  have h5 := hφ2 i hi; have h6 := hφ2 j hj
  rw [← hij, norm_sub_rev] at h6
  have h7 : ‖(P i - P j) / (ρ : ℂ)‖ < 1 :=
    by
    have : (P i - P j) / (ρ : ℂ) = ((P i - x) / ρ - φ i) + (φ i - (P j - x) / ρ) := by ring
    rw [this]; refine (norm_add_le _ _).trans_lt (by linarith)
  rw [hn, div_lt_one hρ] at h7
  linarith

variable {C : ℝ}

/-- the ends of two basins with the same vertex are `1 / (C k)` apart (Lemma 6.8(a)) -/
lemma ends_apart {D : Data C} {C₈ : ℝ}
    (h : ∀ i r : ℤ, 0 < r → r < D.k → 1 / (C₈ * D.k) ≤ ‖D.η i - D.η (i + r * D.h)‖)
    {i j : ℤ} (h1 : (D.nm : ℤ) ∣ j - i) (h2 : ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i) :
    1 / (C₈ * D.k) ≤ ‖D.η i - D.η j‖ :=
  by
  obtain ⟨q, hq⟩ := h1
  obtain ⟨a, ha⟩ := D.inv
  have hk : (0 : ℤ) < D.k := by have := D.two_le; omega
  have h3 := Int.emod_nonneg (D.ν * q) hk.ne'
  have h4 := Int.emod_lt_of_pos (D.ν * q) hk
  have h5 := Int.emod_add_mul_ediv (D.ν * q) D.k
  obtain ⟨r, hr⟩ : ∃ r, r = (D.ν * q) % D.k := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (D.ν * q) / D.k := ⟨_, rfl⟩
  rw [← hr] at h3 h4 h5; rw [← he] at h5
  have h6 : ((D.k * D.nm : ℕ) : ℤ) ∣ i + r * D.h - j :=
    ⟨a * q - e * D.ν', by
      push_cast;
      rw [show i + r * D.h - j = r * (D.ν' * D.nm) - (j - i) by rw [Data.h]; ring, hq,
        show r = D.ν * q - D.k * e by linear_combination h5]
      linear_combination (D.nm * q : ℤ) * ha⟩
  have h7 : 0 < r := by
    refine lt_of_le_of_ne h3 fun h => h2 ?_
    rw [← h, zero_mul, add_zero] at h6
    have := h6.neg_right; rwa [neg_sub] at this
  have := h i r h7 h4
  rwa [Data.per_congr D.η_per h6] at this

lemma count_ends (hC : 1 ≤ C) (A : ℝ) :
    ∃ M : ℕ,
      ∀ (D : Data C) (S : Finset ℤ) (x : ℂ),
        (∀ i ∈ S, ∀ j ∈ S, (D.nm : ℤ) ∣ j - i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i) →
            (∀ i ∈ S, ‖D.η i - x‖ ≤ A / D.k) → S.card ≤ M :=
  by
  obtain ⟨C₈, hC₈, h68⟩ := Data.lemma_6_8 hC
  obtain ⟨M, hM⟩ := packing_plane (A * C₈)
  refine
    ⟨M, fun D S x h1 h2 h3 =>
      hM S D.η x (1 / (C₈ * D.k)) (by have := D.k_pos; positivity)
        (fun i hi => (h3 i hi).trans (le_of_eq ?_)) fun i hi j hj hij =>
        ends_apart (h68 D).2.1 (h1 i hi j hj) (h2 i hi j hj hij)⟩
  have := D.k_pos; field_simp

/-! ## Lemma 9.3 -/

/--
`u` lies in one of the two sectors of the disk adjacent to the lifted arm of `D_i`: the radius
from `u` outwards meets the lifted arm of `D_i`, or
the next one on one side, or the arc of the circle between their ends (`t i 0` is the argument of
`η i`, and `t i (-1)`, `t i 1` those
of the neighboring ends). -/
def InSector (D : Data C) (i : ℤ) (u : ℂ) : Prop :=
  ∃ r : ℝ,
    1 ≤ r ∧
      ((∃ i',
          (i' = i ∨ i' = i + 1 * D.h ∨ i' = i + (-1) * D.h) ∧
            ∃ s : ℝ, 0 < s ∧ r * u = D.arm i' s) ∨
        ∃ θ : ℝ, D.t i (-1) ≤ θ ∧ θ ≤ D.t i 1 ∧ r * u = exp (θ * Complex.I))

/-- (9.1) for points of a sector -/
theorem sector_bound (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (i : ℤ) (u : ℂ),
          ‖u‖ < 1 → InSector D i u → ‖u - D.η i‖ ≤ A * (1 / D.k + (1 - ‖u‖)) :=
  by
  obtain ⟨C₈, hC₈, h68⟩ := Data.lemma_6_8 hC
  obtain ⟨K, hK, h69⟩ := Data.lemma_6_9b hC
  refine ⟨C₈ + K + 1, by linarith, fun D i u hu h => ?_⟩
  have hk := D.k_pos
  obtain ⟨h1, -, -⟩ := h68 D
  have hgap1 : D.t i 1 - D.t i 0 ≤ C₈ / D.k := by simpa using (h1 i 0).2
  have hgap2 : D.t i 0 - D.t i (-1) ≤ C₈ / D.k := by simpa using (h1 i (-1)).2
  have hη0 : D.η i = exp (D.t i 0 * Complex.I) := by simpa using D.t_eq i 0
  have hm1 := D.t_mono i (show (-1 : ℤ) < 0 by norm_num)
  have hm2 := D.t_mono i (show (0 : ℤ) < 1 by norm_num)
  have hC8k : 0 ≤ C₈ / D.k := by positivity
  have hd : 0 ≤ 1 - ‖u‖ := by linarith
  have hfin :
    ∀ x,
      x ≤ (1 - ‖u‖) + K * (1 - ‖u‖) + C₈ / D.k → x ≤ (C₈ + K + 1) * (1 / D.k + (1 - ‖u‖)) :=
    fun x hx => by
    refine hx.trans ?_
    have h2 : 0 ≤ (K + 1) * (1 / (D.k : ℝ)) := by positivity
    have h3 : 0 ≤ C₈ * (1 - ‖u‖) := by positivity
    rw [show C₈ / D.k = C₈ * (1 / (D.k : ℝ)) by ring]; nlinarith
  apply hfin
  obtain ⟨r, hr, h⟩ := h
  have hru : ‖u - r * u‖ = ‖(r : ℂ) * u‖ - ‖u‖ := by
    rw [show u - r * u = -(((r - 1 : ℝ) : ℂ) * u) by push_cast; ring, norm_neg, norm_mul,
      norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)];
    ring
  rcases h with ⟨i', hi', s, hs, h⟩ | ⟨θ, hθ1, hθ2, h⟩
  · have h2 := h69 D i' s hs
    have h3 := D.arm_lt i' hs
    have h4 : ‖D.η i' - D.η i‖ ≤ C₈ / D.k :=
      by
      rcases hi' with rfl | rfl | rfl
      · simpa using hC8k
      · rw [show D.η (i + 1 * D.h) = exp (D.t i 1 * Complex.I) from D.t_eq i 1, hη0]
        refine (Data.chord_le_arc _ _).trans ?_
        rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hgap1
      · rw [show D.η (i + (-1) * D.h) = exp (D.t i (-1) * Complex.I) from D.t_eq i (-1),
          hη0]
        refine (Data.chord_le_arc _ _).trans ?_
        rw [abs_of_pos (by linarith)]; exact hgap2
    have h5 : ‖u‖ ≤ ‖D.arm i' s‖ := by
      rw [← h, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)];
      exact le_mul_of_one_le_left (norm_nonneg _) hr
    rw [h] at hru
    have e : u - D.η i = (u - D.arm i' s) + (D.arm i' s - D.η i') + (D.η i' - D.η i) := by
      ring
    rw [e]
    refine
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (by linarith) (h2.trans ?_))) h4)
    gcongr
  · rw [h, norm_exp_ofReal_mul_I] at hru
    have e : u - D.η i = (u - exp (θ * Complex.I)) + (exp (θ * Complex.I) - D.η i) := by
      ring
    rw [e]
    have h2 : ‖exp (θ * Complex.I) - D.η i‖ ≤ C₈ / D.k :=
      by
      rw [hη0]; refine (Data.chord_le_arc _ _).trans ?_
      rw [abs_le]; constructor <;> linarith
    have h3 : 0 ≤ K * (1 - ‖u‖) := by positivity
    linarith [norm_add_le (u - exp (θ * Complex.I)) (exp (θ * Complex.I) - D.η i)]

namespace Dyn
variable {D : Data C} (Y : Dyn D)

/-- the points of the lifted path of a pair at the depths `d ≥ 0` (Definition 9.2) -/
def OnPath (i : ℤ) (φ : ℝ) (u : ℝ → ℍ) (z : ℍ) : Prop :=
  (∃ s : ℝ, 0 < s ∧ s ≤ sh ∧ z = Y.Φ i (pt 0 s)) ∨
    (∃ x ∈ uIcc 0 φ, z = Y.Φ i (pt x sh)) ∨
      (∃ s : ℝ, 0 < s ∧ s ≤ sh ∧ z = Y.Φ i (pt φ s)) ∨
        Tendsto (fun s : ℝ => Y.Φ i (pt φ s)) (𝓝[>] 0) (𝓝 z) ∨ ∃ d : ℝ, 0 ≤ d ∧ z = u d

/--
NEW, PROVED where used (`Sect.sectors`): the first sentence of the proof of [Jas26b, Lemma 9.3],
with Lemma 5.2(a); planar topology, no estimate is involved. After it leaves the lifted arm of
`D_i`
the lifted path of a pair meets no lifted arm: its projection stays in `D_i` off the arm, then
passes the landing point, which is not the
vertex because `φ ≠ 0`, and then stays in the complement of the filled Julia set. So it stays in
one of the two sectors into which the
`k` lifted arms at `0` divide the disk and which are adjacent to that arm; the radius from a point
outwards leaves this sector through a
bounding arm, or ends on the arc of the circle between the ends. On the arm itself take `r = 1`.
-/
def Sectors : Prop :=
  ∀ i φ ϑ u,
    Y.IsPair i φ ϑ → Y.IsEnd i φ ϑ u → ∀ z, Y.OnPath i φ u z → InSector D i (ycay o z)

end Dyn

/-- **[Jas26b, Lemma 9.3(a)]** -/
theorem lemma_9_3a (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D),
          Y.Sectors →
            ∀ i φ ϑ u,
              Y.IsPair i φ ϑ →
                Y.IsEnd i φ ϑ u →
                  ∀ z,
                    Y.OnPath i φ u z →
                      ‖ycay o z - D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o z‖)) :=
  by
  obtain ⟨A, hA, h⟩ := sector_bound hC
  exact
    ⟨A, hA, fun D Y hs i φ ϑ u h1 h2 z hz =>
      h D i _ (norm_ycay_lt o z) (hs i φ ϑ u h1 h2 z hz)⟩

/--
**[Jas26b, Lemma 9.3(b)]**. `v` is the lift, starting at `0`, of an external ray that lands at the
vertex; that the ray is adjacent to the arm of
`D_i` in the cyclic order around the vertex is expressed in the based disk: the lift lies in one
of the two sectors adjacent to the lifted arm.
NEW: that adjacency in the plane implies this is part of the proof of Lemma 9.3, and is not proved
here.
-/
theorem lemma_9_3b (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (ϑ : ℝ) (v : ℝ → ℍ),
          (∀ d, Y.p i (v d) = Y.ray ϑ d) →
            Tendsto v atTop (𝓝 o) →
              (∀ d, InSector D i (ycay o (v d))) →
                ∀ d, ‖ycay o (v d) - D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o (v d)‖)) :=
  by
  obtain ⟨A, hA, h⟩ := sector_bound hC
  exact ⟨A, hA, fun D Y i ϑ v _ _ hs d => h D i _ (norm_ycay_lt o _) (hs d)⟩

/--
**[Jas26b, Lemma 9.3(c)]**: one point `u i` for each basin `D_i` with a given vertex, which
satisfies (9.1); at most `M` of those with
`1 - |u| ≤ 1/k` have their direction within `1/k` of a given point `e` of the unit circle. (9.1)
is a hypothesis here: for the lifted paths of
pairs it is (a), and for the `k` external rays it is (b), where each ray is assigned to the arm
that precedes it in the cyclic order.
-/
theorem lemma_9_3c (hC : 1 ≤ C) (A : ℝ) :
    ∃ M : ℕ,
      ∀ (D : Data C) (S : Finset ℤ) (u : ℤ → ℂ) (e : ℂ),
        (∀ i ∈ S, ∀ j ∈ S, (D.nm : ℤ) ∣ j - i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i) →
            (∀ i ∈ S,
                u i ≠ 0 ∧ ‖u i‖ < 1 ∧ ‖u i - D.η i‖ ≤ A * (1 / D.k + (1 - ‖u i‖))) →
              (∀ i ∈ S, 1 - ‖u i‖ ≤ 1 / D.k) →
                (∀ i ∈ S, ‖u i / ‖u i‖ - e‖ ≤ 1 / D.k) → S.card ≤ M :=
  by
  obtain ⟨M, hM⟩ := count_ends hC (2 * |A| + 2)
  refine ⟨M, fun D S u e h1 h2 h3 h4 h5 => hM D S e h1 h2 fun i hi => ?_⟩
  obtain ⟨g0, g1, g2⟩ := h3 i hi
  have g3 := h4 i hi; have g4 := h5 i hi
  have hk := D.k_pos
  have n0 : (‖u i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 g0
  have g5 : ‖u i - u i / ‖u i‖‖ = 1 - ‖u i‖ :=
    by
    have : u i - u i / ‖u i‖ = -(((1 - ‖u i‖ : ℝ) : ℂ) * (u i / ‖u i‖)) := by
      push_cast; field_simp; ring
    rw [this, norm_neg, norm_mul, norm_div, norm_real, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 g0), mul_one, Real.norm_of_nonneg (by linarith)]
  have g6 : A * (1 / D.k + (1 - ‖u i‖)) ≤ |A| * (2 * (1 / D.k)) :=
    mul_le_mul (le_abs_self A) (by linarith)
      (add_nonneg (by positivity) (by linarith)) (abs_nonneg A)
  have e1 : D.η i - e = -(u i - D.η i) + (u i - u i / ‖u i‖) + (u i / ‖u i‖ - e) := by
    ring
  rw [e1]
  refine
    (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_neg _).le le_rfl))
            le_rfl).trans
        ?_)
  rw [g5,
    show (2 * |A| + 2) / (D.k : ℝ) = |A| * (2 * (1 / D.k)) + 1 / D.k + 1 / D.k by
      ring]
  linarith

/-! ## The start of the pulled-back path -/

/--
the lifted arm at internal modulus `1/2` is at distance `log k + O(1)` from the center (Lemma
6.9(a))
-/
lemma dist_arm (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D) (i : ℤ), dist o (Y.Φ i (pt 0 sh)) ≤ Real.log D.k + A :=
  by
  obtain ⟨C₉, hC₉, h69⟩ := Data.lemma_6_9a hC
  refine ⟨1 + Real.log (2 * C₉), by
    have := Real.log_nonneg (show 1 ≤ 2 * C₉ by linarith)
    linarith, fun D Y i => ?_⟩
  have hk := D.k_pos
  have h1 := (h69 D i).1
  have h2 := Y.Φ_arm i sh sh_pos
  rw [sh, ← Data.x_eq_arm, ← sh] at h2
  rw [← h2] at h1
  have h3 := dist_o_le (by positivity) h1
  rw [show 2 / (1 / (C₉ * D.k)) = D.k * (2 * C₉) by field_simp,
    Real.log_mul hk.ne' (by positivity)] at h3
  linarith

lemma dist_pt_le (x x' : ℝ) {y : ℝ} (hy : 0 < y) : dist (pt x y) (pt x' y) ≤ |x - x'| / y := by
  obtain ⟨γ, h, -⟩ := exists_horizontal x x' hy
  have := dist_le_var γ (by positivity) h 0 1; simpa using this

lemma dist_pt_vert (x : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    dist (pt x y) (pt x y') ≤ |Real.log y - Real.log y'| :=
  by
  obtain ⟨γ, h, -⟩ := exists_vertical x hy hy'
  have := dist_le_var γ (by positivity) h 0 1; simpa using this

lemma dist_start (hC : 1 ≤ C) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (φ : ℝ) (τ : ℕ),
          |φ| ≤ 1 / 2 → dist o (Y.Φ i (pt φ (sh / 2 ^ τ))) ≤ Real.log D.k + A * (1 + τ) :=
  by
  obtain ⟨A, hA, h⟩ := dist_arm hC
  refine ⟨A + 5, by linarith, fun D Y i φ τ hφ => ?_⟩
  have h1 := schwarz_pick (Y.Φ_hol i) (pt 0 sh) (pt φ sh)
  have h2 := schwarz_pick (Y.Φ_hol i) (pt φ sh) (pt φ (sh / 2 ^ τ))
  have h3 : dist (pt 0 sh) (pt φ sh) ≤ 5 :=
    (dist_pt_le _ _ sh_pos).trans
      (by rw [div_le_iff₀ sh_pos, zero_sub, abs_neg]; linarith [sh_ge])
  have h4 : dist (pt φ sh) (pt φ (sh / 2 ^ τ)) ≤ τ :=
    (dist_pt_vert φ sh_pos (div_pos sh_pos (by positivity))).trans
      (by
        rw [Real.log_div sh_pos.ne' (by positivity), Real.log_pow, sub_sub_cancel,
          abs_of_nonneg (by have := Real.log_nonneg one_le_two; positivity)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le)
  have h5 := h D Y i
  have h6 :=
    dist_triangle4 o (Y.Φ i (pt 0 sh)) (Y.Φ i (pt φ sh)) (Y.Φ i (pt φ (sh / 2 ^ τ)))
  have h7 : 0 ≤ A * τ := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) τ]

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## The choice of `B₀` -/

/-- the numbers of the proof of Lemma 9.4 in terms of `b = 2^{τ/80}` and `B = b^{20}` -/
lemma numbers (C₀ C₈ : ℝ) (hC₈ : 0 < C₈) :
    ∃ B₀ : ℝ,
      2 ≤ B₀ ∧
        ∀ (L K : ℝ) (τ : ℕ),
          0 < L →
            1 ≤ Real.log L →
              2 ≤ K →
                B₀ * (Real.log (2 * K) + Real.log L) ≤ τ →
                  ∃ b B : ℝ,
                    100000 ≤ b ∧
                      2 * C₀ ≤ b ∧
                        b ^ 2 * b ^ 2 ≤ B ∧
                          (2 : ℝ) ^ τ = B ^ 4 ∧
                            (2 : ℝ) ^ (-(3 * τ / 4 : ℝ)) = (B ^ 3)⁻¹ ∧
                              L ^ C₈ ≤ b ∧
                                2 * K ≤ b ∧
                                  (τ : ℝ) ≤ 120 * b ∧ 1 ≤ τ ∧ C₈ * Real.log L ≤ 3 * τ / 4 :=
  by
  have hl2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_gt_d9
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀ : ℝ, 100000 ≤ b₀ ∧ 2 * C₀ ≤ b₀ :=
    ⟨max 100000 (2 * C₀), le_max_left _ _, le_max_right _ _⟩
  have hlb : 0 ≤ Real.log b₀ := Real.log_nonneg (by linarith)
  refine
    ⟨80 / Real.log 2 * (1 + C₈ + Real.log b₀) + 2 * C₈ + 2, by
      nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity], ?_⟩
  intro L K τ hL hlL hK hτ
  have hlK : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.log (2 * K) + Real.log L := ⟨_, rfl⟩
  rw [← hQ] at hτ
  have hQ1 : 1 ≤ Q := by
    linarith
      -- `log b`
  obtain ⟨y, hy⟩ : ∃ y, y = τ / 80 * Real.log 2 := ⟨_, rfl⟩
  have h1 : (1 + C₈ + Real.log b₀) * Q ≤ y :=
    by
    have h2 : 80 / Real.log 2 * (1 + C₈ + Real.log b₀) * Q ≤ τ := by nlinarith
    have h3 :
      80 / Real.log 2 * (1 + C₈ + Real.log b₀) * Q =
        (1 + C₈ + Real.log b₀) * Q / (Real.log 2 / 80) :=
      by field_simp
    rw [h3, div_le_iff₀ (by positivity)] at h2
    rw [hy]; linarith
  have h4 : Q ≤ y := by
    nlinarith [mul_nonneg hC₈.le (by linarith : 0 ≤ Q),
      mul_nonneg hlb (by linarith : 0 ≤ Q)]
  have h5 : C₈ * Q ≤ y := by nlinarith [mul_nonneg hlb (by linarith : 0 ≤ Q)]
  have h6 : Real.log b₀ ≤ y := by
    nlinarith [mul_nonneg hC₈.le (by linarith : 0 ≤ Q),
      mul_nonneg hlb (by linarith : 0 ≤ Q - 1)]
  have hτ1 : (1 : ℝ) ≤ τ := by
    nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity]
  have hexp : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x => by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have hpow : ∀ m : ℕ, Real.exp y ^ m = Real.exp (m * y) := fun m =>
    (Real.exp_natCast_mul m y).symm
  have hb0 : 0 < b₀ := by linarith
  have hby : b₀ ≤ Real.exp y := by rw [← Real.log_le_iff_le_exp hb0]; exact h6
  refine
    ⟨Real.exp y, Real.exp (20 * y), hb₀.trans hby, hb₁.trans hby, ?_, ?_, ?_, ?_, ?_, ?_, by
      exact_mod_cast hτ1, ?_⟩
  · rw [hpow, ← Real.exp_add, Real.exp_le_exp]; push_cast; linarith [show 0 ≤ y by linarith]
  · rw [← Real.rpow_natCast 2 τ, hexp, ← Real.exp_natCast_mul, hy]; congr 1; push_cast; ring
  · rw [hexp, ← Real.exp_natCast_mul, hy, ← Real.exp_neg]; congr 1; push_cast; ring
  · rw [Real.rpow_def_of_pos hL, Real.exp_le_exp]; nlinarith
  · rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  · have := Real.add_one_le_exp y
    have h7 : (τ : ℝ) * 0.6931471803 ≤ 80 * y := by rw [hy]; nlinarith
    nlinarith
  · nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity,
      mul_nonneg hC₈.le hlK]

namespace Dyn
variable {C : ℝ} {D : Data C}

lemma log_ten_le (D : Data C) {L : ℝ} (hL : Real.log (10 * D.k) ≤ L) : 0 < L ∧ 1 ≤
    Real.log L ∧ Real.log D.k ≤ L := by
  have hk : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have h1 : Real.exp 1 ≤ L := by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2 : Real.exp (Real.exp 1) ≤ Real.exp 1 ^ (3 : ℕ) := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2
          (by push_cast; linarith [Real.exp_one_lt_d9])
    have h3 : Real.exp 1 ^ (3 : ℕ) ≤ 2.72 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by
        linarith [Real.exp_one_lt_d9]) 3
    have h4 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    -- `exp (e) ≤ 20`
    have h5 : Real.exp (Real.exp 1) ≤ 20 := by
      have h6 : Real.exp (Real.exp 1) ≤ Real.exp 2.72 := Real.exp_le_exp.2 (by linarith
          [Real.exp_one_lt_d9])
      have h7 : Real.exp 2.72 = Real.exp 1 ^ (3 : ℕ) * Real.exp (-0.28) :=
          by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
      have h8 : Real.exp (-0.28) * 1.28 ≤ 1 := by
        have h9 := Real.add_one_le_exp (0.28 : ℝ)
        have h10 : Real.exp (-0.28) * Real.exp 0.28 = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-0.28)]
      rw [h7] at h6
      have h11 := Real.exp_pos (-0.28 : ℝ)
      nlinarith
    linarith
  have h0 := Real.exp_pos 1
  refine ⟨by linarith, (Real.le_log_iff_exp_le (by linarith)).2 h1, le_trans ?_ hL⟩
  exact Real.log_le_log (by linarith) (by linarith)

/-- the setting of Lemma 9.4 holds for `τ ≥ B₀ (log 2K + log L)` -/
theorem exists_setup (hS : Schottky) (hC : 1 ≤ C) {C₈ : ℝ} (hC₈ : 0 < C₈) : ∃ B₀ : ℝ,
    2 ≤ B₀ ∧ ∀ (D : Data C) (Y : Dyn D) (L K : ℝ) (τ : ℕ),
    Eq81 Y C₈ L → Real.log (10 * D.k) ≤ L → 2 ≤ K → B₀ * (Real.log (2 * K) + Real.log L) ≤ τ →
    ∃ s δ ε₁ ε₂ C₀ g, Setup Y τ K s δ ε₁ ε₂ C₀ g := by
  obtain ⟨C₀, hC₀, hroom⟩ := room hS hC
  obtain ⟨B₀, hB₀, hnum⟩ := numbers C₀ C₈ hC₈
  refine ⟨B₀, hB₀, fun D Y L K τ h81 hL hK hτ => ?_⟩
  obtain ⟨hL0, hL1, -⟩ := log_ten_le D hL
  obtain ⟨b, B, hb, hbC, hbB, h2τ, h34, hLb, hKb, hτb, hτ1, h8⟩ := hnum L K τ hL0 hL1 hK hτ
  have hn : 0 < D.k * D.nm := D.n_pos
  have hn' : (0 : ℝ) < (D.k * D.nm : ℕ) := by exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have hb2 : 100000 * b ≤ b ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hb hb0.le
  have hb3 : b ^ 2 ≤ B := by nlinarith
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 3 * τ / 4 * (D.k * D.nm : ℕ) := ⟨_, rfl⟩
  have hsn : s / (D.k * D.nm : ℕ) = 3 * τ / 4 := by rw [hs]; field_simp
  have h := h81 s (by rw [hsn]; exact h8)
  choose ψ h1 h2 h3 h4 h5 h6 using h
  rw [hsn, h34] at h6
  have hg : ∀ l, ∃ g, GMap {z | Gr Y.c z < (2 : ℝ) ^ (-s)} (Y.w l) (Y.B l) (L ^ C₈ * (B ^ 3)⁻¹)
      g := fun l => by
    have := exists_gmap (h1 l) (h2 l) (h3 l) (Y.B_diff l) (Y.B_inj l) (fun x hx => by
      change Gr Y.c _ < _; rw [Y.B_Gr l x hx]; exact Real.rpow_pos_of_pos two_pos _) (by rw [h4,
          Y.B_zero]) (h6 l)
    rwa [Y.B_zero] at this
  choose g hg using hg
  have hpow : (2 : ℝ) ^ (τ - 1) = B ^ 4 / 2 := by
    rw [← h2τ, eq_div_iff two_ne_zero, ← pow_succ]; congr 1; omega
  have hB20 : 2 * C₀ < B := by nlinarith
  refine ⟨s, _, B⁻¹, (b ^ 2)⁻¹, C₀, g, hτ1, by linarith, hC₀, fun i z z' => hroom D Y i z z', hg,
      by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inv_anti₀ (by positivity) hb3
  · rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  · have h7 : L ^ C₈ * (B ^ 3)⁻¹ ≤ b * (B ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hLb (by positivity)
    refine h7.trans ?_
    have e : (B⁻¹) ^ 2 / 4 = B / 4 * (B ^ 3)⁻¹ := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have e1 : (2 : ℝ) ^ (-s) = ((B ^ 3) ^ (D.k * D.nm))⁻¹ := by
      rw [hs, show -(3 * (τ : ℝ) / 4 * (D.k * D.nm : ℕ)) = -(3 * τ / 4) * (D.k * D.nm : ℕ)
          by ring, Real.rpow_mul two_pos.le, h34, Real.rpow_natCast, inv_pow]
    rw [e1, pow_mul, hpow, div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (by
        positivity)]
    have e2 : (B ^ 4 / 2) ^ (D.k * D.nm) = (B / 2) ^ (D.k * D.nm) * (B ^ 3) ^ (D.k * D.nm) :=
        by rw [← mul_pow]; congr 1; ring
    rw [e2]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    calc C₀ < B / 2 := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) hn.ne'
  · rw [hpow, div_le_iff₀ (by positivity)]
    have e : 2 * B⁻¹ * (B ^ 4 / 2) = B ^ 3 := by field_simp
    rw [e]
    have := le_self_pow₀ hB1 (n := 3) (by norm_num)
    linarith
  · have h9 : 96 * (8 * K + 4 * τ + 30) + 8 ≤ b ^ 2 := by nlinarith
    have e : (b ^ 2)⁻¹ = b ^ 2 * (b ^ 2 * b ^ 2)⁻¹ := by field_simp
    calc _ = (96 * (8 * K + 4 * τ + 30) + 8) * B⁻¹ := by ring
      _ ≤ b ^ 2 * B⁻¹ := mul_le_mul_of_nonneg_right h9 (by positivity)
      _ ≤ b ^ 2 * (b ^ 2 * b ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hbB)
          (by positivity)
      _ = _ := e.symm
  · rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith

/-! ## Lemma 9.4 -/

variable (Y : Dyn D)

/-- **Definition 9.1**, the length of a pair at depth `d`: the infimum of the lengths of the
admissible paths that are homotopic with fixed ends to the path
of the pair; that is, whose lift from the start `Φ i (φ + i log 2 / 2π)` of the lifted path, after
the join, ends at `u d`. The length in `X` is
the length of the lift in `ℍ`. -/
noncomputable def len (i : ℤ) (φ : ℝ) (u : ℝ → ℍ) (d : ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Path (Y.Φ i (pt φ sh)) (u d)) (_ : ∀ t, Y.Adm (Y.p i (γ t))), eVariationOn γ univ

lemma exists_adm {i : ℤ} {φ : ℝ} {u : ℝ → ℍ} {d K : ℝ} (hK : 0 < K)
    (h : Y.len i φ u d ≤ ENNReal.ofReal K) :
    ∃ γ : Path (Y.Φ i (pt φ sh)) (u d),
      (∀ t, Y.Adm (Y.p i (γ t))) ∧ eVariationOn γ univ ≤ ENNReal.ofReal (2 * K) :=
  by
  have h1 : Y.len i φ u d < ENNReal.ofReal (2 * K) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  rw [len, iInf_lt_iff] at h1
  obtain ⟨γ, h2⟩ := h1
  rw [iInf_lt_iff] at h2
  obtain ⟨h3, h4⟩ := h2
  exact ⟨γ, h3, h4.le⟩

lemma period (i : ℤ) (τ : ℕ) : ((D.k * D.nm : ℕ) : ℤ) ∣ i + (τ * (D.k * D.nm) : ℕ) - i :=
  ⟨τ, by push_cast; ring⟩

lemma nm_dvd {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : (D.nm : ℤ) ∣ j - i :=
  (Dvd.intro_left (D.k : ℤ) (by push_cast; rfl)).trans h

/-- the end of the lifted path depends on `i` only modulo `n` -/
lemma IsEnd.congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) {φ ϑ : ℝ} {u : ℝ → ℍ}
    (hu : Y.IsEnd i φ ϑ u) : Y.IsEnd j φ ϑ u :=
  by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨h1, fun d => by rw [Y.p_congr (nm_dvd h)]; exact h2 d, ?_⟩
  have : Y.Φ j = Y.Φ i := funext fun z => Y.Φ_congr h z
  rw [this]; exact h3

/-- the relation of the lifted paths of a pair and of its image under `F^τ` -/
lemma end_rel_F {i : ℤ} {φ ϑ φ' : ℝ} {u u' : ℝ → ℍ} {τ : ℕ} {r : ℤ} (h : Y.IsEnd i φ ϑ u)
    (h' : Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ) u') (hr : 2 ^ τ * φ = φ' + r)
    {T : ℍ → ℍ} (hT : Continuous T) (hTp : ∀ z, Y.p i (T z) = Y.p i z)
    (hTΦ : ∀ z, T (Y.Φ i z) = Y.Φ i (tr r z)) (d : ℝ) :
    u d = D.J i (τ * (D.k * D.nm)) (T (u' (d - (τ * (D.k * D.nm) : ℕ)))) :=
  by
  have hc := period (D := D) i τ
  have :=
    Y.end_rel (m := τ * (D.k * D.nm)) h (h'.congr Y hc) (by rw [cr_mul]; exact hr) hT
      (fun z => by rw [Y.p_congr (nm_dvd hc)]; exact hTp z)
      (fun z => by rw [Y.Φ_congr hc, Y.Φ_congr hc]; exact hTΦ z) d
  rwa [D.J_congr (nm_dvd hc)] at this

/-- **The pulled-back path** of a pair -/
lemma exists_strand {i : ℤ} {φ ϑ φ' : ℝ} {u u' : ℝ → ℍ} {τ : ℕ} {r : ℤ} {K d : ℝ}
    (hK : 0 < K) (hφ : |φ| ≤ 1 / 2) (h : Y.IsEnd i φ ϑ u)
    (h' : Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ) u') (hr : 2 ^ τ * φ = φ' + r)
    (hlen : Y.len i φ' u' (d - (τ * (D.k * D.nm) : ℕ)) ≤ ENNReal.ofReal K) :
    ∃ (b : ℍ) (c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b),
      Strand Y τ K i φ c ∧ D.J i (τ * (D.k * D.nm)) b = u d :=
  by
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := Y.exists_deck i r
  obtain ⟨γ, h1, h2⟩ := Y.exists_adm hK hlen
  have h0 : Y.Φ i (pt (2 ^ τ * φ) sh) = T (Y.Φ i (pt φ' sh)) := by
    rw [hT3, tr_pt _ sh_pos, hr]
  refine
    ⟨_, (γ.map hT.upc).cast h0 rfl, ⟨hφ, ?_, fun t => ?_⟩,
      (Y.end_rel_F h h' hr hT.upc hT1 hT3 d).symm⟩
  · exact (var_map (fun z w => (hT2 z w).le) γ).trans h2
  · change Y.Adm (Y.p i (T (γ t))); rw [hT1]; exact h1 t

lemma locInj_F (i : ℤ) (τ : ℕ) (v : ℍ) :
    ∃ U ∈ 𝓝 (Y.p i (D.J i (τ * (D.k * D.nm)) v)), InjOn (f Y.c)^[τ * (D.k * D.nm)] U :=
  by
  have := Y.locInj_f i (τ * (D.k * D.nm)) v
  rwa [D.J_congr (nm_dvd (period (D := D) i τ))] at this

/-- deck transformations of the covering `q = π_i ∘ I_{τn}` of `X_a` -/
lemma deck_F (i : ℤ) (τ : ℕ) (z z' : ℍ)
    (h : Y.p i (D.J i (τ * (D.k * D.nm)) z) = Y.p i (D.J i (τ * (D.k * D.nm)) z')) :
    ∃ T : ℍ → ℍ,
      T z = z' ∧
        (∀ w, Y.p i (D.J i (τ * (D.k * D.nm)) (T w)) = Y.p i (D.J i (τ * (D.k * D.nm)) w)) ∧
          ∀ v w, dist (T v) (T w) = dist v w :=
  by
  have hqc : Continuous fun v => Y.p i (D.J i (τ * (D.k * D.nm)) v) :=
    (Y.p_cov i).hol.continuous.comp (D.J_hol i _).upc
  have h1 : Y.p i z = Y.p i z' := by rw [← Y.JF i τ z, ← Y.JF i τ z', h]
  obtain ⟨T, -, hT, -, hT1, -, hT2, -, -, hT3, -⟩ :=
    (Y.p_cov i).exists_iso (Y.p_cov i) h1.symm
  refine ⟨T, hT2, fun w => ?_, hT3⟩
  exact
    eq_of_locInj (q := (f Y.c)^[τ * (D.k * D.nm)]) (F := fun v =>
      Y.p i (D.J i (τ * (D.k * D.nm)) (T v))) (G := fun v =>
      Y.p i (D.J i (τ * (D.k * D.nm)) v)) (hqc.comp hT.upc) hqc
      (fun v => by rw [Y.JF, Y.JF, hT1]) (fun v => Y.locInj_F i τ _) (a := z)
      (by rw [hT2]; exact h.symm) w

/-- the lifted neighborhood of one index, with its area -/
lemma exists_area (hS : Schottky) :
    ∃ C₁ : ℝ,
      0 < C₁ ∧
        ∀ {C : ℝ} {D : Data C} {Y : Dyn D} {τ : ℕ} {K s δ ε₁ ε₂ C₀ Λ : ℝ} {g : ℤ → ℂ → ℂ},
          Setup Y τ K s δ ε₁ ε₂ C₀ g →
            ∀ {i : ℤ} {φ : ℝ} {b : ℍ} {c : Path (Y.Φ i (pt (2 ^ τ * φ) sh)) b},
              Strand Y τ K i φ c →
                1 ≤ Λ →
                  Λ ≤ dist (Y.Φ i (pt φ (sh / 2 ^ τ))) (D.J i (τ * (D.k * D.nm)) b) →
                    ∃ U : Set ℍ,
                      MeasurableSet U ∧
                        U ⊆ ball (D.J i (τ * (D.k * D.nm)) b) Λ ∧
                          (∀ x ∈ U,
                              ∃ z, D.J i (τ * (D.k * D.nm)) z = x ∧ ∃ t, dist z (c t) < 1) ∧
                            ENNReal.ofReal ((Λ - 1) ^ 2) ≤
                              ENNReal.ofReal (C₁ * K) * volume U :=
  by
  obtain ⟨C₁, hC₁, hone⟩ := one_index hS
  refine ⟨C₁, hC₁, fun {C D Y τ K s δ ε₁ ε₂ C₀ Λ g} H {i φ b c} S hΛ hd => ?_⟩
  have h :=
    hone (D.J i (τ * (D.k * D.nm))) (fun v => Y.p i (D.J i (τ * (D.k * D.nm)) v)) c K Λ
      (D.J_hol i _) (Y.dh_J_ne _ _) c.continuous H.hK S.var
      (fun z z' h => congrArg (Y.p i) h) (Y.deck_F i τ)
      (fun z z' ⟨t, ht⟩ ⟨t', ht'⟩ h => H.agree_same S ht ht' h) hΛ
      (by
        rw [c.source, c.target, Y.JF_Φ, dil_pt _ sh_pos,
          mul_div_cancel_left₀ _ (by positivity)];
        exact hd)
  rwa [c.target] at h

/--
the end of the arm is close to any point at distance `Λ` from `u`, if `u` is at distance at least
`log k + Λ` from the center
-/
lemma end_near {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 0 ≤ Λ) {η : ℂ} {u x : ℍ}
    (h : ‖ycay o u - η‖ ≤ A * (1 / D.k + (1 - ‖ycay o u‖)))
    (hu : Real.log D.k + Λ ≤ dist o u) (hx : dist u x ≤ Λ) :
    ‖η - ycay o x‖ ≤ (3 * A + 2) / D.k :=
  by
  have hk := D.k_pos
  have h7 : Real.exp (-Real.log D.k) = 1 / D.k := by
    rw [Real.exp_neg, Real.exp_log hk, one_div]
  have h8 := one_sub_norm_le u
  have h9 : Real.exp (-dist o u) ≤ 1 / D.k := by rw [← h7]; exact Real.exp_le_exp.2 (by linarith)
  have h10 := chord_le hx
  have h11 : Real.exp (Λ - dist o u) ≤ 1 / D.k := by
    rw [← h7]
    exact Real.exp_le_exp.2 (by linarith)
  have e : η - ycay o x = -(ycay o u - η) + (ycay o u - ycay o x) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h12 : A * (1 / D.k + (1 - ‖ycay o u‖)) ≤ A * (3 * (1 / D.k)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [show (3 * A + 2) / (D.k : ℝ) = A * (3 * (1 / D.k)) + 2 * (1 / D.k) by ring]
  linarith

/-- **[Jas26b, Lemma 9.4]**. `u i (d i)` is the end `u_i` of the lifted path of the pair `P_i =
(i, φ i, ϑ i)` at depth `d i ≥ a = τ n`; the image of `P_i` under `F^τ` is
`(i, φ', 2^{τn} ϑ i)` with `φ' ≡ 2^τ φ i` modulo `1`. The constants `B₀`, `C₁₁` depend only on the
constant `C` of Section 6 and the constant `C₈` of
(8.1). -/
theorem lemma_9_4 (hS : Schottky) (hGB : GaussBonnet) (hC : 1 ≤ C) {C₈ : ℝ} (hC₈ : 0 < C₈) :
    ∃ B₀ C₁₁ : ℝ, 2 ≤ B₀ ∧ 0 < C₁₁ ∧
    ∀ (D : Data C) (Y : Dyn D) (L : ℝ), Y.Sectors → Eq81 Y C₈ L → Real.log (10 * D.k) ≤ L →
    ∀ (K : ℝ) (τ : ℕ), 2 ≤ K → B₀ * (Real.log (2 * K) + Real.log L) ≤ τ →
    ∀ (φ ϑ d : ℕ → ℝ) (u : ℕ → ℝ → ℍ),
      (∀ i < D.k * D.nm, Y.IsPair i (φ i) (ϑ i) ∧ Y.IsEnd i (φ i) (ϑ i) (u i) ∧
        ((τ * (D.k * D.nm) : ℕ) : ℝ) ≤ d i ∧
      ∃ (φ' : ℝ) (r : ℤ) (u' : ℝ → ℍ),
        2 ^ τ * φ i = φ' + r ∧ Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ i) u' ∧
        Y.len i φ' u' (d i - (τ * (D.k * D.nm) : ℕ)) ≤ ENNReal.ofReal K) →
    ∃ i < D.k * D.nm, dist o (u i (d i)) ≤ Real.log D.k + C₁₁ * (1 + τ + √K) := by
  classical
  obtain ⟨B₀, hB₀, hset⟩ := exists_setup hS hC hC₈
  obtain ⟨C₁, hC₁, harea⟩ := exists_area hS
  obtain ⟨A, hA, h93⟩ := lemma_9_3a hC
  obtain ⟨M, hM⟩ := count_ends hC (3 * A + 2)
  obtain ⟨C₂, hC₂, hstart⟩ := dist_start hC
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C₁ * (M + 1) * (2 * π) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨B₀, C₂ + 2 + √Q, hB₀, by positivity, fun D Y L hsec h81 hL K τ hK hτ φ ϑ d u hall => ?_⟩
  obtain ⟨s, δ, ε₁, ε₂, C₀, g, H⟩ := hset D Y L K τ h81 hL hK hτ
  by_contra! hcon
  have hk := D.k_pos
  have hn : 0 < D.k * D.nm := D.n_pos
  have hKs : 0 ≤ √K := Real.sqrt_nonneg K
  have hQs : 0 ≤ √Q := Real.sqrt_nonneg Q
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 + √Q * √K := ⟨_, rfl⟩
  have hΛ1 : 2 ≤ Λ := by rw [hΛ]; nlinarith [mul_nonneg hQs hKs]
  have hfar : ∀ i < D.k * D.nm, Real.log D.k + C₂ * (1 + τ) + Λ ≤ dist o (u i (d i)) := by
    intro i hi
    refine le_trans ?_ (hcon i hi).le
    have h1 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    have h2 : 0 ≤ C₂ * √K := by positivity
    have h3 : 0 ≤ √Q * (1 + τ) := by positivity
    rw [hΛ]; nlinarith
  -- the strands
  have hstr : ∀ i < D.k * D.nm, ∃ (b : ℍ) (c : Path (Y.Φ i (pt (2 ^ τ * φ i) sh)) b),
      Strand Y τ K i (φ i) c ∧
      D.J i (τ * (D.k * D.nm)) b = u i (d i) := fun i hi => by
    obtain ⟨h1, h2, -, φ', r, u', h4, h5, h6⟩ := hall i hi
    exact Y.exists_strand (by linarith) (abs_le.2 ⟨h1.lo.le, h1.hi.le⟩) h2 h5 h4 h6
  choose b c hc hcb using hstr
  -- the areas
  have hU : ∀ i, ∀ hi : i < D.k * D.nm, ∃ U : Set ℍ, MeasurableSet U ∧ U ⊆ ball (u i (d i)) Λ ∧
      (∀ x ∈ U, ∃ z, D.J i (τ * (D.k * D.nm)) z = x ∧ ∃ t, dist z (c i hi t) < 1) ∧
      ENNReal.ofReal ((Λ - 1) ^ 2) ≤ ENNReal.ofReal (C₁ * K) * volume U := fun i hi => by
    have h := harea H (hc i hi) (Λ := Λ) (by linarith) (by
      rw [hcb i hi]
      have h1 := hstart D Y i (φ i) τ (hc i hi).small
      have h2 := hfar i hi
      linarith [dist_triangle o (Y.Φ i (pt (φ i) (sh / 2 ^ τ))) (u i (d i))])
    rwa [hcb i hi] at h
  choose! U hU1 hU2 hU3 hU4 using hU
  have hdvd : ∀ i < D.k * D.nm, ∀ j < D.k * D.nm,
      i ≠ j → ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ (i : ℤ) - j := by
    intro i hi j hj hij h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  have hsum := sum_areas hGB (S := Y.W) (by rw [Y.card_W]; exact two_le_n D) (n := D.k * D.nm)
    (fun i => Y.p i) (fun i => Y.cov' i) U hU1
    (fun i hi j hj x hx y hy hxy => by
      obtain ⟨z, rfl, t, ht⟩ := hU3 i hi x hx
      obtain ⟨z', rfl, t', ht'⟩ := hU3 j hj y hy
      by_cases hij : i = j
      · subst hij; exact ⟨rfl, H.agree_same (hc i hi) ht ht' hxy⟩
      · exact H.agree_diff (hdvd i hi j hj hij) (hc i hi) (hc j hj) ht ht' hxy) (M := M)
    (fun x T hT hx hP => by
      have hlt : ∀ i ∈ T, i < D.k * D.nm := fun i hi => Finset.mem_range.1 (hT hi)
      rw [← Finset.card_image_of_injective T (f := fun i : ℕ => (i : ℤ)) Nat.cast_injective]
      refine hM D _ (ycay o x) (fun i hi j hj => ?_) (fun i hi j hj hij => ?_) fun i hi => ?_
      · obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.1 hi; obtain ⟨j, hj0, rfl⟩ := Finset.mem_image.1 hj
        exact Y.vertex _ _ (congrFun (hP i hi0 j hj0) o)
      · obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.1 hi; obtain ⟨j, hj0, rfl⟩ := Finset.mem_image.1 hj
        exact hdvd j (hlt j hj0) i (hlt i hi0) fun h => hij (by rw [h])
      · obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.1 hi
        have hi' := hlt i hi0
        obtain ⟨h1, h2, h3, -⟩ := hall i hi'
        have hd0 : 0 ≤ d i := le_trans (Nat.cast_nonneg _) h3
        have h4 := h93 D Y hsec i _ _ _ h1 h2 (u i (d i))
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨d i, hd0, rfl⟩))))
        have h5 := hfar i hi'
        have h6 : 0 ≤ C₂ * (1 + (τ : ℝ)) := by positivity
        exact end_near (Λ := Λ) hA (by linarith) h4 (by linarith) (by
          rw [dist_comm]
          exact (mem_ball.1 (hU2 i hi' (hx i hi0))).le))
  -- the count
  rw [Y.card_W] at hsum
  have h1 : ∑ i ∈ Finset.range (D.k * D.nm), ENNReal.ofReal ((Λ - 1) ^ 2) ≤
      ENNReal.ofReal (C₁ * K) * ∑ i ∈ Finset.range (D.k * D.nm), volume (U i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => hU4 i (Finset.mem_range.1 hi)
  have hn1 : (1 : ℝ) ≤ (D.k * D.nm : ℕ) := by exact_mod_cast hn
  have h2 := h1.trans (mul_le_mul_right hsum _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by
      have := sub_nonneg.2 hn1; positivity)] at h2
  have h3 : (Λ - 1) ^ 2 ≤ Q * K := by
    have h4 : C₁ * K * (M * (2 * π * ((D.k * D.nm : ℕ) - 1))) ≤ (D.k * D.nm : ℕ) * (Q * K) := by
      rw [hQ]
      have h5 : 0 ≤ C₁ * K * (2 * π) := by positivity
      have h6 : (M : ℝ) * ((D.k * D.nm : ℕ) - 1) ≤ (M + 1) * (D.k * D.nm : ℕ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      nlinarith
    exact le_of_mul_le_mul_left (h2.trans h4) (by linarith)
  have h7 : Q * K < (Λ - 1) ^ 2 := by
    have h8 : √Q * √K = √(Q * K) := (Real.sqrt_mul hQ0.le K).symm
    have h9 := Real.sq_sqrt (show 0 ≤ Q * K by positivity)
    rw [hΛ, h8]; nlinarith [Real.sqrt_nonneg (Q * K)]
  linarith

end Dyn
end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

/-! ## Geodesics stay near paths with the same ends -/

lemma sinh_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh x ≤ 2 * x := by
  have h2 := tanh_le h0
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)] at h2
  have h3 : Real.cosh x ≤ 2 := (Real.cosh_le_exp_half_sq x).trans (by
    have h4 : Real.exp (x ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by nlinarith)
    have h5 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)])
  nlinarith

/-- directions from an interior point of a geodesic to its ends are opposite -/
lemma opposite {x y : ℍ} (h : dist x o + dist o y ≤ dist x y) (hx : ycay o x ≠ 0)
    (hy : ycay o y ≠ 0) : 2 ≤ ‖dir (ycay o x) - dir (ycay o y)‖ :=
  by
  obtain ⟨X, hX⟩ : ∃ X, X = ycay o x := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ycay o y := ⟨_, rfl⟩
  have h1 := chord_eq x y
  have nX : ‖X‖ = Real.tanh (dist x o / 2) := by rw [hX, norm_ycay]
  have nZ : ‖Z‖ = Real.tanh (dist o y / 2) := by rw [hZ, norm_ycay, dist_comm]
  rw [← hX] at hx; rw [← hZ] at hy
  rw [← hX, ← hZ] at h1 ⊢
  have p1 := norm_pos_iff.2 hx; have p2 := norm_pos_iff.2 hy
  have key : ‖X‖ + ‖Z‖ ≤ ‖X - Z‖ :=
    by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (norm_nonneg _) ?_
    rw [h1, nX, nZ]
    obtain ⟨α, hα⟩ : ∃ α, α = dist x o / 2 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = dist o y / 2 := ⟨_, rfl⟩
    rw [← hα, ← hβ]
    have hα0 : 0 ≤ α := by rw [hα]; positivity
    have hβ0 : 0 ≤ β := by rw [hβ]; positivity
    have h2 : Real.sinh (α + β) ≤ Real.sinh (dist x y / 2) :=
      Real.sinh_le_sinh.2 (by rw [hα, hβ]; linarith)
    have h3 : 0 ≤ Real.sinh (α + β) := Real.sinh_nonneg_iff.2 (by positivity)
    have c1 := Real.cosh_pos α; have c2 := Real.cosh_pos β
    have e1 : ∀ t, 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := fun t =>
      by
      have := Real.cosh_sq t; have h0 := Real.cosh_pos t
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
    have e2 :
      (Real.tanh α + Real.tanh β) ^ 2 =
        1 / Real.cosh α ^ 2 * (1 / Real.cosh β ^ 2) * Real.sinh (α + β) ^ 2 :=
      by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add]
      field_simp
    rw [e1, e1, e2]; gcongr
  have hd :
    ∀ {U V : ℂ}, U ≠ 0 → V ≠ 0 → ‖U‖ ≤ ‖V‖ → ‖U‖ + ‖V‖ ≤ ‖U - V‖ → 2 ≤ ‖dir U - dir V‖ :=
    by
    intro U V hU hV h1 h2
    have q1 := norm_pos_iff.2 hU
    have n1 : (‖U‖ : ℂ) ≠ 0 := by exact_mod_cast q1.ne'
    have n2 : (‖V‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hV
    have e : U - V = ‖U‖ * (dir U - dir V) - ((‖V‖ - ‖U‖ : ℝ) : ℂ) * dir V := by
      rw [dir, dir]; push_cast; field_simp; ring
    have hdV : ‖dir V‖ = 1 := by
      rw [dir, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hV)]
    rw [e] at h2
    have h3 := h2.trans (norm_sub_le _ _)
    rw [norm_mul, norm_mul, hdV, mul_one, norm_real, norm_real, norm_norm,
      Real.norm_of_nonneg (by linarith)] at h3
    exact le_of_mul_le_mul_left (by linarith) q1
  rcases le_total ‖X‖ ‖Z‖ with h2 | h2
  · exact hd hx hy h2 key
  · rw [norm_sub_rev]; exact hd hy hx h2 (by rw [norm_sub_rev]; linarith)

/--
A point of the geodesic is within distance `log (32 ℓ)` of any path of length `ℓ ≥ 1` with the
same ends.
-/
lemma near_geodesic {x y : ℍ} (γ : Path x y) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hv : eVariationOn γ univ ≤ ENNReal.ofReal ℓ) {m : ℍ}
    (hm : dist x m + dist m y ≤ dist x y) : ∃ t, dist m (γ t) ≤ Real.log (32 * ℓ) := by
  by_contra! hcon
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) m o
  obtain ⟨c, hc⟩ : ∃ c : unitInterval → ℍ, c = fun t => g • γ t := ⟨_, rfl⟩
  have hcd : ∀ s t, dist (c s) (c t) = dist (γ s) (γ t) := fun s t => by
    rw [hc]
    exact dist_smul _ _ _
  have hcm : ∀ t, Real.log (32 * ℓ) < dist o (c t) := fun t => by
    rw [← hg, hc, dist_smul]
    exact hcon t
  have hcc : Continuous c := by rw [hc]; exact (isometry_smul ℍ g).continuous.comp γ.continuous
  have hcv : eVariationOn c univ ≤ ENNReal.ofReal ℓ := by
    rw [hc]; exact (var_map (F := fun z => g • z) (fun z w => (dist_smul g z w).le) γ).trans hv
  obtain ⟨E, hE⟩ : ∃ E, E = 1 / (32 * ℓ) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE1 : E ≤ 1 / 32 := by rw [hE]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp : ∀ t, 1 - ‖ycay o (c t)‖ ≤ 2 * E := fun t => by
    refine (one_sub_norm_le _).trans ?_
    have : Real.exp (-dist o (c t)) ≤ Real.exp (-Real.log (32 * ℓ)) :=
      Real.exp_le_exp.2 (by linarith [hcm t])
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), ← one_div, ← hE] at this
    linarith
  have hlt : ∀ t, ‖ycay o (c t)‖ < 1 := fun t => norm_ycay_lt _ _
  have hsq : ∀ t, 0 ≤ 1 - ‖ycay o (c t)‖ ^ 2 ∧ 1 - ‖ycay o (c t)‖ ^ 2 ≤ 4 * E := fun t => by
    have := hexp t; have := hlt t; have := norm_nonneg (ycay o (c t)); constructor <;> nlinarith
  have hang := ang_of_var hcc (by linarith) hcv
    (h := fun t => ycay o (c t)) (A := 4 * E) (r₀ := 1 / 4)
    (by positivity) (by norm_num)
    (fun t => by linarith [hexp t]) fun s t hst => by
      have h0 := dist_nonneg (x := c s) (y := c t)
      refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
      rw [chord_eq]
      have h1 := sinh_le (x := dist (c s) (c t) / 2) (by positivity) (by linarith)
      have h2 : 0 ≤ Real.sinh (dist (c s) (c t) / 2) := Real.sinh_nonneg_iff.2 (by positivity)
      calc _ ≤ 4 * E * (4 * E) * dist (c s) (c t) ^ 2 := by
            have h3 : Real.sinh (dist (c s) (c t) / 2) ^ 2 ≤ dist (c s) (c t) ^ 2 :=
              pow_le_pow_left₀ h2 (by linarith) 2
            exact mul_le_mul (mul_le_mul (hsq s).2 (hsq t).2 (hsq t).1 (by positivity)) h3
              (by positivity) (by positivity)
        _ = _ := by ring
  have hyc : Continuous fun t => ycay o (c t) := by
    have h1 : Continuous fun t => (c t : ℂ) := UpperHalfPlane.continuous_coe.comp hcc
    exact (h1.sub continuous_const).div (h1.sub continuous_const) fun t => conj_sub_ne (c t) o
  have hne : ∀ t, ycay o (c t) ≠ 0 := fun t => norm_pos_iff.1 (by linarith [hexp t])
  have h1 := dir_of_ang hyc hne hang 0 1
  have h2 := opposite (x := c 0) (y := c 1) (by
    have e0 : c 0 = g • x := by rw [hc]; simp
    have e1 : c 1 = g • y := by rw [hc]; simp
    rw [e0, e1, ← hg, dist_smul, dist_smul, dist_smul]; exact hm) (hne 0) (hne 1)
  have h3 : 8 * (4 * E) * ℓ = 1 := by rw [hE]; field_simp; norm_num
  linarith

/-! ## Growth of maps to `ℂ \ {0, 1}` -/

/-- `log⁺` -/
noncomputable def lp (x : ℝ) : ℝ := Real.log (max 1 x)

lemma lp_nonneg (x : ℝ) : 0 ≤ lp x := Real.log_nonneg (le_max_left _ _)

lemma lp_mono {x y : ℝ} (h : x ≤ y) : lp x ≤ lp y :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)

lemma log_le_lp {x : ℝ} (h : 0 < x) : Real.log x ≤ lp x := Real.log_le_log h (le_max_right _ _)

/-- one step of length `1`: Schottky's theorem, and Harnack's inequality for `log |G|` -/
lemma growth_step (hS : Schottky) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ G : ℍ → ℂ,
          Hol G →
            (∀ z, G z ≠ 0 ∧ G z ≠ 1) →
              ∀ z z' : ℍ, dist z z' ≤ 1 → 1 + lp ‖G z‖ ≤ A * (1 + lp ‖G z'‖) :=
  by
  obtain ⟨S, hS'⟩ := schottkyH hS 1 (r := 3) (R := 4) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = Real.tanh 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.tanh (1 / 2) / T := ⟨_, rfl⟩
  have hT0 : 0 < T := hT ▸ tanh_pos one_pos
  have hT1 : T < 1 := hT ▸ Real.tanh_lt_one _
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (tanh_pos (by norm_num)).le hT0.le
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hT0, hT]; exact tanh_lt (by norm_num)
  have hq : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  refine
    ⟨1 + lp S + (1 + ρ) / (1 - ρ), by linarith [lp_nonneg S], fun G hG hne z z' hz => ?_⟩
  have hlz := lp_nonneg ‖G z‖; have hlz' := lp_nonneg ‖G z'‖; have hlS := lp_nonneg S
  by_cases hex : ∃ v, dist v z' < 2 ∧ ‖G v‖ ≤ 1
  · obtain ⟨v, hv1, hv2⟩ := hex
    have h1 :=
      hS' G hG v z (fun w _ => hne w) (by linarith [dist_triangle_right z v z']) hv2
    have h2 := lp_mono h1
    nlinarith [mul_nonneg hq (by linarith : 0 ≤ 1 + lp ‖G z'‖)]
  · push Not at hex
    have hTn : ‖(T : ℂ)‖ = T := by rw [norm_real, Real.norm_of_nonneg hT0.le]
    have hsm : ∀ u : ℂ, ‖u‖ < 1 → ‖(T : ℂ) * u‖ < T := fun u hu => by
      rw [norm_mul, hTn]
      exact mul_lt_of_lt_one_right hT0 hu
    obtain ⟨q, hqd⟩ : ∃ q : ℂ → ℂ, q = fun u => dk G z' (T * u) := ⟨_, rfl⟩
    have hq1 : ∀ u : ℂ, ‖u‖ < 1 → 1 < ‖q u‖ := fun u hu =>
      by
      obtain ⟨v, hv⟩ := exists_chart z' ((hsm u hu).trans hT1)
      rw [hqd]; simp only; rw [← hv, dk_ycay]
      exact
        hex v
          ((dist_lt_iff_ycay _ _ _).2
            (by rw [hv, show (2 : ℝ) / 2 = 1 by norm_num, ← hT]; exact hsm u hu))
    have hqdiff : DifferentiableOn ℂ q (ball 0 1) :=
      by
      rw [hqd]
      refine (dk_diff hG z').comp (by fun_prop) fun u hu => ?_
      rw [mem_ball_zero_iff]; exact (hsm u (by simpa using hu)).trans hT1
    obtain ⟨l, hl0, hl1, hl2⟩ :=
      MLC.Koebe.exists_log hqdiff fun u hu =>
        norm_pos_iff.1 (one_pos.trans (hq1 u (by simpa using hu)))
    have hq00 := hq1 0 (by simp)
    have hre : ∀ u : ℂ, ‖u‖ < 1 → (l u + (Real.log ‖q 0‖ : ℝ)).re = Real.log ‖q u‖ :=
      fun u hu => by
      have h1 := congrArg norm (hl2 u (by simpa using hu))
      have h2 := hq1 u hu
      rw [norm_exp, norm_div] at h1
      rw [add_re, ofReal_re, ← Real.log_exp (l u).re, h1,
        Real.log_div (by linarith) (by linarith)];
      ring
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ycay z' z / T := ⟨_, rfl⟩
    have hun : ‖u‖ ≤ ρ := by
      rw [hu, norm_div, hTn, hρ, norm_ycay]; exact div_le_div_of_nonneg_right (tanh_mono (by
          linarith)) hT0.le
    have hqu : q u = G z := by
      rw [hqd, hu]; simp only
      rw [mul_div_cancel₀ _ (by exact_mod_cast hT0.ne' : (T : ℂ) ≠ 0), dk_ycay]
    have hq0 : q 0 = G z' := by rw [hqd]; simp only; rw [mul_zero, dk_zero]
    have hH :=
      (MLC.Pick.harnack (h := fun u => l u + (Real.log ‖q 0‖ : ℝ))
          (fun u hu => ((hl1 u hu).differentiableAt.add_const _).differentiableWithinAt)
          (fun u hu => by rw [hre u hu]; exact Real.log_pos (hq1 u hu)) (u := u) (v := 0)
          (by linarith) (by simp)).1
    rw [hre u (by linarith), hre 0 (by simp), show MLC.Pick.φ 0 u = u by simp [MLC.Pick.φ],
      hqu, hq0] at hH
    have h1 : lp ‖G z‖ = Real.log ‖G z‖ := by
      rw [lp, max_eq_right (by rw [← hqu]; exact (hq1 u (by linarith)).le)]
    have h2 : lp ‖G z'‖ = Real.log ‖G z'‖ := by
      rw [lp, max_eq_right (by rw [← hq0]; exact hq00.le)]
    have h3 : (1 + ‖u‖) / (1 - ‖u‖) ≤ (1 + ρ) / (1 - ρ) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : lp ‖G z‖ ≤ lp ‖G z'‖ * ((1 + ρ) / (1 - ρ)) :=
      by
      rw [h1]; refine hH.trans ?_
      rw [h2] at hlz' ⊢; exact mul_le_mul_of_nonneg_left h3 hlz'
    nlinarith [mul_nonneg hlS hlz']

/-- a point at distance `1` on the way -/
lemma exists_step {z z' : ℍ} (h : 1 ≤ dist z z') :
    ∃ v, dist z v ≤ 1 ∧ dist v z' ≤ dist z z' - 1 :=
  by
  obtain ⟨γ, -, hγ⟩ := exists_geodesic z z'
  have hc : Continuous fun t : unitInterval => dist z (γ t) :=
    continuous_const.dist γ.continuous
  obtain ⟨t, ht⟩ : (1 : ℝ) ∈ range fun t : unitInterval => dist z (γ t) :=
    (isPreconnected_range hc).ordConnected.out ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨by simp, by simpa using h⟩
  exact ⟨γ t, ht.le, by linarith [hγ t]⟩

/-- **Growth**: `log⁺ |G|` grows at most exponentially with the hyperbolic distance. -/
lemma growth_lp (hS : Schottky) : ∃ A : ℝ, 1 ≤ A ∧ ∀ G : ℍ → ℂ, Hol G → (∀ z, G z ≠ 0 ∧ G z ≠ 1)
    → ∀ (N : ℕ) (z z' : ℍ), dist z z' ≤ N →
    1 + lp ‖G z‖ ≤ A ^ N * (1 + lp ‖G z'‖) := by
  obtain ⟨A, hA, h⟩ := growth_step hS
  refine ⟨A, hA, fun G hG hne N => ?_⟩
  induction N with
  | zero =>
    intro z z' hz
    have : z = z' := dist_le_zero.1 (by simpa using hz)
    simp [this]
  | succ N ih =>
    intro z z' hz
    have h0 : 0 ≤ 1 + lp ‖G z'‖ := by linarith [lp_nonneg ‖G z'‖]
    rcases le_or_gt 1 (dist z z') with h1 | h1
    · obtain ⟨v, hv1, hv2⟩ := exists_step h1
      have h2 := h G hG hne z v hv1
      have h3 := ih v z' (by push_cast at hz; linarith)
      calc _ ≤ A * (1 + lp ‖G v‖) := h2
        _ ≤ A * (A ^ N * (1 + lp ‖G z'‖)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = _ := by ring
    · refine (h G hG hne z z' h1.le).trans (mul_le_mul_of_nonneg_right ?_ h0)
      exact le_self_pow₀ hA (by omega)

end MLC.Short

namespace MLC.Short
open MLC.FinOrb MLC.Near MLC.Center

namespace Dyn
variable {C : ℝ} {D : Data C} (Y : Dyn D)

/-! ## Heights on a geodesic (proof of Proposition 9.5(b)) -/

/-- Points within distance `N` of an admissible point: heights and internal moduli. -/
lemma room_far (hS : Schottky) (hC : 1 ≤ C) :
    ∃ A E : ℝ,
      1 ≤ A ∧
        1 ≤ E ∧
          ∀ (D : Data C) (Y : Dyn D) (i : ℤ) (N : ℕ) (z z' : ℍ),
            Y.Adm (Y.p i z') →
              dist z z' ≤ N →
                Gr Y.c (Y.p i z) ≤ E * A ^ N ∧
                  ∀ j,
                    ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = Y.p i z → Real.exp (-(E * A ^ N)) ≤ ‖b‖ :=
  by
  obtain ⟨A, hA, hgr⟩ := growth_lp hS
  have hl2 : Real.log 2 ≤ 1 := log_two_le
  have hlC : 0 ≤ lp (8 * C) := lp_nonneg _
  have hlE : 0 ≤ lp (6 * Real.exp 1) := lp_nonneg _
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine
    ⟨A, (1 + lp (6 * Real.exp 1)) + (1 + lp (8 * C)) + 2 * Real.log 3 + Real.log 16, hA, by
      linarith, fun D Y i N z z' hadm hzz => ⟨?_, fun j b hb hbz => ?_⟩⟩
  · -- at infinity
    have hAN : 1 ≤ A ^ N := one_le_pow₀ hA
    obtain ⟨l, hl⟩ := Y.exists_big
    have hwl : 0 < ‖Y.w l‖ := by linarith
    have hwl' : Y.w l ≠ 0 := norm_pos_iff.1 hwl
    have h1 :=
      hgr (fun v => Y.p i v / Y.w l)
        ((Y.p_cov i).hol.post (g := fun w => w / Y.w l) fun _ => by fun_prop)
        (fun v =>
          ⟨div_ne_zero (fun h => (Y.p_cov i).maps v ⟨0, by rw [h, Y.w_zero]⟩) hwl', fun h =>
            (Y.p_cov i).maps v ⟨l, by rw [div_eq_one_iff_eq hwl'] at h; exact h.symm⟩⟩)
        N z z' hzz
    have h2 : ‖Y.p i z' / Y.w l‖ ≤ 6 * Real.exp 1 :=
      by
      rw [norm_div, div_le_iff₀ hwl]
      have := Y.norm_le_of_Gr hadm.1
      nlinarith [Real.exp_pos 1]
    have h3 := lp_mono h2
    have h4 : lp ‖Y.p i z / Y.w l‖ ≤ A ^ N * (1 + lp (6 * Real.exp 1)) :=
      by
      have :=
        mul_le_mul_of_nonneg_left
          (show 1 + lp ‖Y.p i z' / Y.w l‖ ≤ 1 + lp (6 * Real.exp 1) by linarith)
          (by linarith : 0 ≤ A ^ N)
      linarith
    have h5 := Gr_le Y.c (Y.p i z)
    have h6 : Lp (Y.p i z) ≤ lp ‖Y.p i z / Y.w l‖ + Real.log 3 :=
      by
      change Real.log (max 1 ‖Y.p i z‖) ≤ Real.log (max 1 ‖Y.p i z / Y.w l‖) + Real.log 3
      rw [← Real.log_mul (by positivity) (by norm_num)]
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · linarith [le_max_left 1 ‖Y.p i z / Y.w l‖]
      · have h7 : ‖Y.p i z‖ = ‖Y.p i z / Y.w l‖ * ‖Y.w l‖ := by
          rw [norm_div, div_mul_cancel₀ _ hwl.ne']
        rw [h7];
        exact mul_le_mul (le_max_right _ _) (Y.norm_w l) (norm_nonneg _) (by positivity)
    have h8 : Real.log (1 + ‖Y.c‖) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (by linarith [Y.norm_c])
    have h9 : 0 ≤ (1 + lp (8 * C) + Real.log 16) * A ^ N := by positivity
    have h10 : 2 * Real.log 3 ≤ 2 * Real.log 3 * A ^ N :=
      le_mul_of_one_le_right (by linarith) hAN
    nlinarith
  · -- at `w_j`
    have hAN : 1 ≤ A ^ N := one_le_pow₀ hA
    have hb0 : 0 < ‖b‖ :=
      norm_pos_iff.2 fun h => (Y.p_cov i).maps z ⟨j, by rw [← hbz, h, Y.B_zero]⟩
    have hEN : 0 ≤ (1 + lp (6 * Real.exp 1) + 2 * Real.log 3) * A ^ N := by positivity
    have hE16 : Real.log 16 ≤ Real.log 16 * A ^ N := le_mul_of_one_le_right hl16 hAN
    rw [← Real.le_log_iff_exp_le hb0]
    rcases le_or_gt (1 / 2) ‖b‖ with hbb | hbb
    · have h1 := Real.log_le_log (by norm_num) hbb
      rw [one_div, Real.log_inv] at h1
      have h2 : 1 ≤ (1 + lp (8 * C)) * A ^ N := by nlinarith
      nlinarith
    obtain ⟨l, hl, hsep⟩ := Y.sep j
    obtain ⟨r, hr⟩ : ∃ r, r = ‖deriv (Y.B j) 0‖ := ⟨_, rfl⟩
    have hr0 : 0 < r :=
      hr ▸
        norm_pos_iff.2
          (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (Y.B_diff j) (Y.B_inj j)
            (mem_ball_self one_pos))
    have h1 : r / 4 ≤ ‖Y.w l - Y.w j‖ :=
      by
      have :=
        Y.quarter_B j one_pos le_rfl (z := Y.w l) fun b hb h =>
          Y.B_disj j l hl b 0 hb (by simp) (by rw [h, Y.B_zero])
      rwa [one_mul, ← hr] at this
    have h2 : r / 8 ≤ ‖Y.p i z' - Y.w j‖ :=
      by
      have :=
        Y.quarter_B j (r := 1 / 2) (by norm_num) (by norm_num) (z := Y.p i z') fun b hb h =>
          by have := hadm.2 j b (by linarith) h; linarith
      rw [← hr] at this; linarith
    rw [← hr] at hsep
    have hwl : 0 < ‖Y.w l - Y.w j‖ := by linarith
    have hne : ∀ v, Y.p i v - Y.w j ≠ 0 := fun v h =>
      (Y.p_cov i).maps v ⟨j, (sub_eq_zero.1 h).symm⟩
    have hhol : Hol fun v => (Y.w l - Y.w j) / (Y.p i v - Y.w j) :=
      hol_div (Y.p_cov i).hol _ _ hne
    have h3 :=
      hgr _ hhol
        (fun v =>
          ⟨div_ne_zero (norm_pos_iff.1 hwl) (hne v), fun h =>
            (Y.p_cov i).maps v
              ⟨l, by rw [div_eq_one_iff_eq (hne v)] at h; linear_combination h⟩⟩)
        N z z' hzz
    have h4 : ‖(Y.w l - Y.w j) / (Y.p i z' - Y.w j)‖ ≤ 8 * C := by
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith
    have h5 := lp_mono h4
    have h6 :=
      mul_le_mul_of_nonneg_left
        (show 1 + lp ‖(Y.w l - Y.w j) / (Y.p i z' - Y.w j)‖ ≤ 1 + lp (8 * C) by linarith)
        (by linarith : 0 ≤ A ^ N)
    have h7 : ‖Y.p i z - Y.w j‖ ≤ 4 * (r * ‖b‖) :=
      by
      have := MLC.Koebe.growth (Y.B_diff j) (Y.B_inj j) hb
      rw [hbz, Y.B_zero, ← hr] at this
      refine this.trans ?_
      rw [div_le_iff₀ (by nlinarith)]
      have h10 : 1 / 4 ≤ (1 - ‖b‖) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h10 (mul_nonneg hr0.le (norm_nonneg b))
      linarith
    have h8 : 0 < ‖Y.p i z - Y.w j‖ := norm_pos_iff.2 (hne z)
    have h9 : 1 / (16 * ‖b‖) ≤ ‖(Y.w l - Y.w j) / (Y.p i z - Y.w j)‖ := by
      rw [norm_div, div_le_div_iff₀ (by positivity) h8]; nlinarith
    have h10 :=
      (Real.log_le_log (by positivity) h9).trans
        (log_le_lp (lt_of_lt_of_le (by positivity) h9))
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hb0.ne'] at h10
    nlinarith

/-- **Heights on the geodesic** with the same ends as an admissible path of length `ℓ`: at most a
fixed power of `ℓ`. The paper has the bound
`C (1 + K)`, from the cusp planes; a power suffices, as `τ ≥ B₀ log (2K)`. -/
lemma geodesic_heights (hS : Schottky) (hC : 1 ≤ C) : ∃ (H : ℝ) (a : ℕ), 1 ≤ H ∧ ∀ (D : Data C)
    (Y : Dyn D) (i : ℤ) {x y : ℍ} (γ : Path x y) (ℓ : ℝ),
    1 ≤ ℓ → eVariationOn γ univ ≤ ENNReal.ofReal ℓ → (∀ t, Y.Adm (Y.p i (γ t))) → ∀ m,
        dist x m + dist m y ≤ dist x y →
    Gr Y.c (Y.p i m) ≤ H * ℓ ^ a ∧ ∀ j, ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = Y.p i m → Real.exp (-(H * ℓ ^
        a)) ≤ ‖b‖ := by
  obtain ⟨A, E, hA, hE, hroom⟩ := room_far hS hC
  obtain ⟨a, ha⟩ : ∃ a : ℕ, Real.log A ≤ a := exists_nat_ge _
  refine ⟨E * (A * 32 ^ a), a, by
    have h1 : (1 : ℝ) ≤ 32 ^ a := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hE (one_le_mul_of_one_le_of_one_le hA h1),
        fun D Y i x y γ ℓ hℓ hv hadm m hm => ?_⟩
  obtain ⟨t, ht⟩ := near_geodesic γ hℓ hv hm
  have hlog : 0 ≤ Real.log (32 * ℓ) := Real.log_nonneg (by linarith)
  obtain ⟨h1, h2⟩ := hroom D Y i ⌈Real.log (32 * ℓ)⌉₊ m (γ t) (hadm t) (ht.trans (Nat.le_ceil _))
  have hA0 : 0 < A := by linarith
  have h3 : A ^ ⌈Real.log (32 * ℓ)⌉₊ ≤ A * 32 ^ a * ℓ ^ a := by
    have h4 : (⌈Real.log (32 * ℓ)⌉₊ : ℝ) ≤ Real.log (32 * ℓ) + 1 := (Nat.ceil_lt_add_one hlog).le
    calc A ^ ⌈Real.log (32 * ℓ)⌉₊ = Real.exp (⌈Real.log (32 * ℓ)⌉₊ * Real.log A) :=
        by rw [Real.exp_natCast_mul, Real.exp_log hA0]
      _ ≤ Real.exp (Real.log A + a * Real.log (32 * ℓ)) := Real.exp_le_exp.2 (by
          nlinarith [Real.log_nonneg hA])
      _ = A * 32 ^ a * ℓ ^ a := by rw [Real.exp_add, Real.exp_log hA0, Real.exp_natCast_mul,
          Real.exp_log (by positivity), mul_pow]; ring
  have h5 : E * A ^ ⌈Real.log (32 * ℓ)⌉₊ ≤ E * (A * 32 ^ a) * ℓ ^ a :=
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  exact ⟨h1.trans h5, fun j b hb hbz => (Real.exp_le_exp.2 (by linarith)).trans (h2 j b hb hbz)⟩

/-! ## Pulling back admissible paths -/

/-- the internal radius from modulus `1/2` outwards is admissible -/
lemma adm_radius (i : ℤ) (φ : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ sh) :
    Y.Adm (Y.p i (Y.Φ i (pt φ s))) :=
  by
  have hb := mem_ball_zero_iff.1 (ee_mem (pt φ s))
  rw [Y.Φ_p]
  refine ⟨by rw [Y.B_Gr i _ hb]; exact zero_le_one, fun j b hb1 h => ?_⟩
  by_cases hij : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i
  · rw [Y.B_congr hij] at h
    rw [Y.B_inj i (mem_ball_zero_iff.2 hb1) (ee_mem _) h, norm_ee, UpperHalfPlane.coe_im,
      pt_im hs]
    have h1 : 2 * π * s ≤ Real.log 2 := by
      rw [sh, le_div_iff₀ (by positivity)] at hs1; linarith
    calc
      (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · exact absurd h.symm (Y.B_disj i j hij _ _ hb hb1)

/-- pulling back by `F^τ` a point with height and cusp heights at most `E` -/
lemma adm_pull (i : ℤ) {τ : ℕ} {E : ℝ} (hE : 2 * E ≤ 2 ^ τ) {z : ℍ}
    (h1 : Gr Y.c (Y.p i z) ≤ E)
    (h2 : ∀ j, ∀ b : ℂ, ‖b‖ < 1 → Y.B j b = Y.p i z → Real.exp (-E) ≤ ‖b‖) :
    Y.Adm (Y.p i (D.J i (τ * (D.k * D.nm)) z)) :=
  by
  have hF := Y.JF i τ z
  have hp : (0 : ℝ) < 2 ^ τ := by positivity
  constructor
  · have h3 := Gr_iter Y.c (Y.p i (D.J i (τ * (D.k * D.nm)) z)) (τ * (D.k * D.nm))
    rw [hF] at h3
    have h4 : (2 : ℝ) ^ τ ≤ 2 ^ (τ * (D.k * D.nm)) :=
      pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right τ D.n_pos)
    have h5 :=
      mul_le_mul_of_nonneg_right h4 (Gr_nonneg Y.c (Y.p i (D.J i (τ * (D.k * D.nm)) z)))
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  · intro j b hb hbz
    rw [← hbz, Y.B_iter j _ hb, cr_mul,
      Y.B_congr (i := j) (j := j + (τ * (D.k * D.nm) : ℕ)) (period j τ)] at hF
    have h3 :=
      h2 j _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by positivity)) hF
    rw [norm_pow] at h3
    have h4 : Real.exp (-(E / 2 ^ τ)) ≤ ‖b‖ :=
      by
      refine le_of_pow_le_pow_left₀ (n := 2 ^ τ) (by positivity) (norm_nonneg _) ?_
      rw [← Real.exp_natCast_mul]; refine le_trans (le_of_eq ?_) h3
      congr 1; push_cast; field_simp
    have h5 := Real.add_one_le_exp (-(E / 2 ^ τ))
    have h6 : E / 2 ^ τ ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
    linarith

/-! ## Proposition 9.5 -/

lemma IsPair.congr {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) {φ ϑ : ℝ}
    (hu : Y.IsPair i φ ϑ) : Y.IsPair j φ ϑ :=
  ⟨hu.lo, hu.hi, hu.ne, hu.per, by rw [Y.B_congr h]; exact hu.land⟩

/-- the image of a pair under `F^τ`, in the same basin -/
lemma image_F {i : ℤ} {φ ϑ : ℝ} (h : Y.IsPair i φ ϑ) (τ : ℕ) :
    ∃ (φ' : ℝ) (r : ℤ) (u' : ℝ → ℍ),
      2 ^ τ * φ = φ' + r ∧
        Y.IsPair i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ) ∧
          Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm)) * ϑ) u' :=
  by
  obtain ⟨φ', r, h1, h2⟩ := h.image Y (τ * (D.k * D.nm))
  rw [cr_mul] at h2
  have h3 :=
    h1.congr Y (i := i + (τ * (D.k * D.nm) : ℕ)) (j := i)
      (by have := (period (D := D) i τ).neg_right; rwa [neg_sub] at this)
  obtain ⟨u', hu'⟩ := h3.exists_end Y
  exact ⟨φ', r, u', h2, h3, hu'⟩

/--
**One application of Lemma 9.4** (proof of Proposition 9.5(a)): some image of the pair under
`f^j`, `0 ≤ j < n`, has a short lifted path, and the
inverse lift takes this back to the pair, up to the difference `r` of the joins. -/
lemma undo {R : ℝ} {i : ℤ} {φ ϑ : ℝ} {u : ℝ → ℍ} (h : Y.IsPair i φ ϑ) (hu : Y.IsEnd i φ ϑ u)
    {j : ℕ} (hj : j < D.k * D.nm) {φ' : ℝ} {r : ℤ} {u' : ℝ → ℍ}
    (h' : Y.IsPair (i + j) φ' (2 ^ j * ϑ)) (hu' : Y.IsEnd (i + j) φ' (2 ^ j * ϑ) u')
    (hr : 2 ^ cr D i j * φ = φ' + r) {d : ℝ} (hd : dist o (u' (d - j)) ≤ R) :
    dist o (u d) ≤ R + 2 * dist o (Y.Φ (i + j) (pt 0 sh)) + 10 ∧
      (((D.k * D.nm : ℕ) : ℤ) ∣ i - 1 → dist o (u d) ≤ R) :=
  by
  have hJ : ∀ v, dist o (D.J (i + j) j v) ≤ dist o v := fun v => by
    have := schwarz_pick (D.J_hol (i + j) j) o v; rwa [D.J_o] at this
  have hlo := h.lo; have hhi := h.hi; have hlo' := h'.lo; have hhi' := h'.hi
  constructor
  · obtain ⟨T, hT, hT1, hT2, hT3⟩ := Y.exists_deck (i + j) r
    rw [Y.end_rel hu hu' hr hT.upc hT1 hT3 d]
    have hr1 : |(r : ℝ)| ≤ 1 :=
      by
      have h1 : |(r : ℝ)| < 2 := by
        have h2 := cr_le_one D i hj.le
        rw [abs_lt]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h3 | h3 <;> rw [h3] at hr <;>
              constructor <;>
            norm_num at hr <;>
          linarith
      have h4 : |r| < 2 := by exact_mod_cast h1
      have h5 : |r| ≤ 1 := by omega
      exact_mod_cast h5
    have e1 : dist (Y.Φ (i + j) (pt 0 sh)) (T (Y.Φ (i + j) (pt 0 sh))) ≤ 10 :=
      by
      rw [hT3, tr_pt _ sh_pos]
      refine (schwarz_pick (Y.Φ_hol _) _ _).trans ((dist_pt_le _ _ sh_pos).trans ?_)
      rw [div_le_iff₀ sh_pos, show (0 : ℝ) - (0 + r) = -r by ring, abs_neg];
      linarith [sh_ge]
    have e2 : dist (T (Y.Φ (i + j) (pt 0 sh))) (T o) = dist o (Y.Φ (i + j) (pt 0 sh)) := by
      rw [hT2, dist_comm]
    have e3 := dist_triangle4 o (Y.Φ (i + j) (pt 0 sh)) (T (Y.Φ (i + j) (pt 0 sh))) (T o)
    have e4 : dist (T o) (T (u' (d - j))) ≤ R := by rw [hT2]; exact hd
    linarith [hJ (T (u' (d - j))), dist_triangle o (T o) (T (u' (d - j)))]
  · intro hi
    rw [cr_one D hi hj, pow_zero, one_mul] at hr
    have hr0 : r = 0 :=
      by
      have h1 : |(r : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have :=
      Y.end_rel hu hu' (r := r) (T := id)
        (by rw [cr_one D hi hj, pow_zero, one_mul]; exact hr) continuous_id (fun z => rfl)
        (fun z => by
          rw [hr0]; simp only [id]; congr 1; apply UpperHalfPlane.ext
          rw [coe_tr]; simp)
        d
    rw [this]; exact (hJ _).trans hd

/-- **Proposition 9.5(a)**, deduced from the conclusion of Lemma 9.4 -/
theorem part_a (hC : 1 ≤ C) : ∃ C₁₄ : ℝ, 0 < C₁₄ ∧ ∀ (D : Data C) (Y : Dyn D) (K R x₁ x₂ : ℝ)
    (τ : ℕ), 0 ≤ x₁ →
    (∀ i φ ϑ u d, Y.IsPair i φ ϑ → Y.IsEnd i φ ϑ u → (D.k * D.nm : ℕ) * x₁ ≤ d → d ≤ (D.k * D.nm :
        ℕ) * x₂ → Y.len i φ u d ≤ ENNReal.ofReal K) →
    (∀ (φ ϑ d : ℕ → ℝ) (u : ℕ → ℝ → ℍ), (∀ i < D.k * D.nm, Y.IsPair i (φ i) (ϑ i)
        ∧ Y.IsEnd i (φ i) (ϑ i) (u i) ∧ ((τ * (D.k * D.nm) : ℕ) : ℝ) ≤ d i ∧
      ∃ (φ' : ℝ) (r : ℤ) (u' : ℝ → ℍ), 2 ^ τ * φ i = φ' + r ∧ Y.IsEnd i φ' (2 ^ (τ * (D.k * D.nm))
          * ϑ i) u' ∧
        Y.len i φ' u' (d i - (τ * (D.k * D.nm) : ℕ)) ≤ ENNReal.ofReal K) → ∃ i < D.k * D.nm,
            dist o (u i (d i)) ≤ R) →
    ∀ i φ ϑ u d, Y.IsPair i φ ϑ → Y.IsEnd i φ ϑ u → (D.k * D.nm : ℕ) * (x₁ + τ + 1)
        ≤ d → d ≤ (D.k * D.nm : ℕ) * x₂ →
      dist o (u d) ≤ R + C₁₄ * Real.log (2 * D.k) ∧ (((D.k * D.nm : ℕ) : ℤ) ∣ i - 1 → dist o (u d)
          ≤ R) := by
  obtain ⟨A, hA, harm⟩ := dist_arm hC
  refine ⟨2 * A + 12, by linarith, fun D Y K R x₁ x₂ τ hx₁ hlen h94 i φ ϑ u d hP hE hd1 hd2 => ?_⟩
  have hn : 0 < D.k * D.nm := D.n_pos
  have hnR : (0 : ℝ) < (D.k * D.nm : ℕ) := by exact_mod_cast hn
  have hnZ : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast hn
  -- the images `f^j`, one in each basin
  have hj : ∀ i' : ℕ, ∃ j : ℕ, j < D.k * D.nm ∧ ((D.k * D.nm : ℕ) : ℤ) ∣ i' - (i + j) :=
      fun i' => by
    obtain ⟨j, hj1, hj2⟩ := exists_rep D ((i' : ℤ) - i)
    exact ⟨j, hj1, by rwa [← sub_sub]⟩
  choose j hj1 hj2 using hj
  have himg : ∀ i' : ℕ, ∃ (φ' : ℝ) (r : ℤ) (u' : ℝ → ℍ), Y.IsPair (i + j i') φ' (2 ^ j i' * ϑ)
      ∧ 2 ^ cr D i (j i') * φ = φ' + r ∧
      Y.IsEnd (i + j i') φ' (2 ^ j i' * ϑ) u' := fun i' => by
    obtain ⟨φ', r, h1, h2⟩ := hP.image Y (j i')
    obtain ⟨u', hu'⟩ := h1.exists_end Y
    exact ⟨φ', r, u', h1, h2, hu'⟩
  choose φ' r u' hP' hr hE' using himg
  have hjR : ∀ i', (j i' : ℝ) ≤ (D.k * D.nm : ℕ) := fun i' => by exact_mod_cast (hj1 i').le
  obtain ⟨i', hi', hR⟩ := h94 φ' (fun i' => 2 ^ j i' * ϑ) (fun i' => d - j i') u' fun i' hi' => by
    have p1 := (hP' i').congr Y (hj2 i')
    have p2 := (hE' i').congr Y (hj2 i')
    obtain ⟨ψ, r', v, q1, q2, q3⟩ := Y.image_F p1 τ
    have h1 := hjR i'
    have h0 : (0 : ℝ) ≤ j i' := Nat.cast_nonneg _
    have h2 : ((τ * (D.k * D.nm) : ℕ) : ℝ) = (D.k * D.nm : ℕ) * τ := by push_cast; ring
    have h3 : 0 ≤ ((D.k * D.nm : ℕ) : ℝ) * x₁ := by positivity
    have h4 : ((D.k * D.nm : ℕ) : ℝ) * (x₁ + τ + 1) = (D.k * D.nm : ℕ) * x₁ + (D.k * D.nm : ℕ)
        * τ + (D.k * D.nm : ℕ) := by ring
    have h5 : 0 ≤ ((D.k * D.nm : ℕ) : ℝ) * τ := by positivity
    rw [h4] at hd1
    exact ⟨p1, p2, by rw [h2]; linarith, ψ, r', v, q1, q3, hlen _ _ _ _ _ q2 q3 (by
        rw [h2]; linarith) (by rw [h2]; linarith)⟩
  obtain ⟨g1, g2⟩ := Y.undo hP hE (hj1 i') (hP' i') (hE' i') (hr i') hR
  refine ⟨g1.trans ?_, g2⟩
  have h1 := harm D Y (i + j i')
  have hk : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have h2 : Real.log D.k ≤ Real.log (2 * D.k) := Real.log_le_log (by linarith) (by linarith)
  have h3 : 1 ≤ Real.log (2 * D.k) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  nlinarith

/-- **Proposition 9.5(b)**, deduced from a bound for the ends -/
theorem part_b (hS : Schottky) (hC : 1 ≤ C) : ∃ B C₂ : ℝ, 0 < B ∧ 1 ≤ C₂ ∧ ∀ (D : Data C)
    (Y : Dyn D) (K R : ℝ) (τ : ℕ), 2 ≤ K → B * Real.log (2 * K) ≤ τ →
    ∀ i φ ϑ u d φ' (r : ℤ) u', Y.IsPair i φ ϑ → Y.IsEnd i φ ϑ u → 2 ^ τ * φ = φ' + r → Y.IsEnd i
        φ' (2 ^ (τ * (D.k * D.nm)) * ϑ) u' → |φ'| ≤ 1 / 2 →
      Y.len i φ' u' (d - (τ * (D.k * D.nm) : ℕ)) ≤ ENNReal.ofReal K → dist o (u' (d - (τ * (D.k *
          D.nm) : ℕ))) ≤ R →
      Y.len i φ u d ≤ ENNReal.ofReal (τ + (R + Real.log D.k + C₂)) := by
  obtain ⟨H, a, hH, hgeo⟩ := geodesic_heights hS hC
  obtain ⟨A, hA, hstart⟩ := dist_start hC
  have hl2 := Real.log_pos one_lt_two
  have hlH : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  refine ⟨(Real.log (2 * H) + a + 1) / Real.log 2, A, by positivity, hA, fun D Y K R τ hK hτ i φ ϑ
      u d φ' r u' hP hE hr hE' hφ' hlen hR => ?_⟩
  have hlK : 1 ≤ Real.log (2 * K) := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith
      [Real.exp_one_lt_d9]
  have h2τ : 2 * (H * (2 * K) ^ a) ≤ 2 ^ τ := by
    have h1 : (Real.log (2 * H) + a + 1) * Real.log (2 * K) ≤ τ * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl2] at hτ; exact hτ
    have h2 : 2 * (H * (2 * K) ^ a) = Real.exp (Real.log (2 * H) + a * Real.log (2 * K)) := by
      rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_natCast_mul,
          Real.exp_log (by linarith)];
          ring
    have h3 : (2 : ℝ) ^ τ = Real.exp (τ * Real.log 2) := by rw [Real.exp_natCast_mul,
        Real.exp_log two_pos]
    rw [h2, h3, Real.exp_le_exp]; nlinarith
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := Y.exists_deck i r
  obtain ⟨γ, g1, g2⟩ := Y.exists_adm (by linarith) hlen
  -- the geodesic
  obtain ⟨ζ, z1, z2⟩ := exists_geodesic (Y.Φ i (pt φ' sh)) (u' (d - (τ * (D.k * D.nm) : ℕ)))
  have hJ := D.J_hol i (τ * (D.k * D.nm))
  have hs0 : 0 < sh / 2 ^ τ := div_pos sh_pos (by positivity)
  have e0 : Y.Φ i (pt φ (sh / 2 ^ τ)) = D.J i (τ * (D.k * D.nm)) (T (Y.Φ i (pt φ' sh))) := by
    rw [hT3, tr_pt _ sh_pos, ← hr, Y.JF_Φ, dil_pt _ sh_pos, mul_div_cancel_left₀ _ (by positivity)]
  have e1 : u d = D.J i (τ * (D.k * D.nm)) (T (u' (d - (τ * (D.k * D.nm) : ℕ)))) :=
      Y.end_rel_F hE hE' hr hT.upc hT1 hT3 d
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : Path (Y.Φ i (pt φ (sh / 2 ^ τ))) (u d), ζ' = (ζ.map (hJ.upc.comp
      hT.upc)).cast e0 e1 := ⟨_, rfl⟩
  have hζc : ∀ t, ζ' t = D.J i (τ * (D.k * D.nm)) (T (ζ t)) := fun t => by rw [hζ']; rfl
  obtain ⟨κ, k1, k2⟩ := exists_vertical φ sh_pos hs0
  have hle : sh / 2 ^ τ ≤ sh := div_le_self sh_pos.le (one_le_pow₀ one_le_two)
  have hlen1 : |Real.log sh - Real.log (sh / 2 ^ τ)| ≤ τ := by
    rw [Real.log_div sh_pos.ne' (by positivity), Real.log_pow, sub_sub_cancel, abs_of_nonneg (by
        positivity)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le
  have hdist : dist (Y.Φ i (pt φ' sh)) (u' (d - (τ * (D.k * D.nm) : ℕ))) ≤ R + Real.log D.k + A :=
      by
    have h1 := hstart D Y i φ' 0 hφ'
    rw [pow_zero, div_one, Nat.cast_zero, add_zero, mul_one] at h1
    linarith [dist_triangle_left (Y.Φ i (pt φ' sh)) (u' (d - (τ * (D.k * D.nm) : ℕ))) o]
  refine (iInf₂_le ((κ.map (Y.Φ_cont i)).trans ζ') fun t => ?_).trans ?_
  · have : ((κ.map (Y.Φ_cont i)).trans ζ') t ∈ range ((κ.map (Y.Φ_cont i)).trans ζ') := ⟨t, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · rw [Path.map_coe, Function.comp_apply]
      obtain ⟨b1, b2, b3⟩ := k2 s
      rw [min_eq_right hle] at b2; rw [max_eq_left hle] at b3
      have e : κ s = pt φ (κ s).im := UpperHalfPlane.ext (by
        rw [pt_coe (κ s).im_pos]
        exact Complex.ext b1 rfl)
      rw [e]; exact Y.adm_radius i φ (κ s).im_pos b3
    · rw [hζc]
      obtain ⟨b1, b2⟩ := hgeo D Y i γ (2 * K) (by linarith) g2 g1 (ζ s) (z2 s)
      rw [← hT1] at b1 b2
      exact Y.adm_pull i h2τ b1 b2
  · refine (var_trans _ _).trans ?_
    have hd0 := dist_nonneg (x := Y.Φ i (pt φ' sh)) (y := u' (d - (τ * (D.k * D.nm) : ℕ)))
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (hd0.trans hdist)]
    refine add_le_add ((var_map (schwarz_pick (Y.Φ_hol i)) κ).trans (k1.trans
        (ENNReal.ofReal_le_ofReal hlen1))) ?_
    have : (ζ' : unitInterval → ℍ) = (fun v => D.J i (τ * (D.k * D.nm)) (T v)) ∘ ζ := funext hζc
    rw [this]
    exact (var_map (fun z w => (schwarz_pick hJ _ _).trans (hT2 z w).le) ζ).trans (z1.trans
        (ENNReal.ofReal_le_ofReal hdist))

/-- the sum of the constants in Proposition 9.5(b) -/
lemma sum_const {B' C₁₁ Ca Cb L K τ lk l2k : ℝ} (hB' : 0 < B') (hC₁₁ : 0 < C₁₁)
    (hCa : 0 < Ca) (hCb : 1 ≤ Cb) (hK : 2 ≤ K) (hL0 : 0 < L) (hL1 : 1 ≤ Real.log L)
    (hτ3 : τ ≤ B' * (Real.log (2 * K) + Real.log L) + 1) (h1 : lk ≤ L) (h2 : l2k ≤ L) :
    τ + (lk + C₁₁ * (1 + τ + √K) + Ca * l2k + lk + Cb) ≤
      ((1 + C₁₁) * (4 * B' + 2) + 2 + Ca + Cb + C₁₁) * (L + √K) :=
  by
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  have f2 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have f3 : Real.log (2 * K) ≤ 4 * √K :=
    by
    have h4 : 2 * K ≤ Real.exp √K ^ 4 :=
      by
      have h5 := Real.add_one_le_exp √K
      have h6 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
      have h7 : (√K + 1) ^ 4 ≤ Real.exp √K ^ 4 := pow_le_pow_left₀ (by linarith) h5 4
      nlinarith [pow_nonneg hsK 3, pow_nonneg hsK 4]
    rw [← Real.exp_natCast_mul] at h4
    have := Real.log_le_log (by linarith) h4
    rw [Real.log_exp] at this; push_cast at this; exact this
  have f5 : 1 ≤ L := by have := Real.log_le_sub_one_of_pos hL0; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = L + √K := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * B' + 2 := ⟨_, rfl⟩
  have g1 : L ≤ S := by linarith
  have g2 : √K ≤ S := by linarith
  have g0 : Real.log (2 * K) + Real.log L ≤ 4 * S := by linarith
  have f4 : 1 + τ ≤ m * S :=
    by
    have := mul_le_mul_of_nonneg_left g0 hB'.le
    rw [hm]; nlinarith
  rw [← hS, ← hm]
  have k1 := mul_le_mul_of_nonneg_left (show 1 + τ + √K ≤ m * S + S by linarith) hC₁₁.le
  have k2 := mul_le_mul_of_nonneg_left (h2.trans g1) hCa.le
  have k3 := mul_le_mul_of_nonneg_left (f5.trans g1) (show 0 ≤ Cb by linarith)
  have e :
    ((1 + C₁₁) * m + 2 + Ca + Cb + C₁₁) * S =
      m * S + 2 * S + C₁₁ * (m * S + S) + Ca * S + Cb * S :=
    by ring
  rw [e]; linarith

/--
**[Jas26b, Proposition 9.5]**, with the constants `B₀`, `C₁₁` of Lemma 9.4 (which may be increased).
-/
theorem proposition_9_5 (hS : Schottky) (hGB : GaussBonnet) (hC : 1 ≤ C) {C₈ : ℝ}
    (hC₈ : 0 < C₈) :
    ∃ B₀ C₁₁ C₁₄ : ℝ,
      2 ≤ B₀ ∧
        0 < C₁₁ ∧
          0 < C₁₄ ∧
            ∀ (D : Data C) (Y : Dyn D) (L : ℝ),
              Y.Sectors →
                Eq81 Y C₈ L →
                  Real.log (10 * D.k) ≤ L →
                    ∀ (K : ℝ) (τ : ℕ),
                      2 ≤ K →
                        τ = ⌈B₀ * (Real.log (2 * K) + Real.log L)⌉₊ →
                          ∀ x₁ x₂ : ℝ,
                            0 ≤ x₁ →
                              (∀ i φ ϑ u d,
                                  Y.IsPair i φ ϑ →
                                    Y.IsEnd i φ ϑ u →
                                      (D.k * D.nm : ℕ) * x₁ ≤ d →
                                        d ≤ (D.k * D.nm : ℕ) * x₂ →
                                          Y.len i φ u d ≤ ENNReal.ofReal K) →
                                ∀ i φ ϑ u d,
                                  Y.IsPair i φ ϑ →
                                    Y.IsEnd i φ ϑ u →
                                      d ≤ (D.k * D.nm : ℕ) * x₂ →
                                        ((D.k * D.nm : ℕ) * (x₁ + τ + 1) ≤ d →
                                            dist o (u d) ≤
                                                Real.log D.k + C₁₁ * (1 + τ + √K) +
                                                  C₁₄ * Real.log (2 * D.k) ∧
                                              (((D.k * D.nm : ℕ) : ℤ) ∣ i - 1 →
                                                dist o (u d) ≤
                                                  Real.log D.k + C₁₁ * (1 + τ + √K))) ∧
                                          ((D.k * D.nm : ℕ) * (x₁ + 2 * τ + 1) ≤ d →
                                            Y.len i φ u d ≤
                                              ENNReal.ofReal (C₁₄ * (L + √K))) :=
  by
  obtain ⟨B₀, C₁₁, hB₀, hC₁₁, h94⟩ := lemma_9_4 hS hGB hC hC₈
  obtain ⟨Ca, hCa, ha⟩ := part_a hC
  obtain ⟨B, Cb, hB, hCb, hb⟩ := part_b hS hC
  obtain ⟨B', hB'⟩ : ∃ B', B' = B₀ + B := ⟨_, rfl⟩
  have hB'0 : 0 < B' := by linarith
  refine
    ⟨B', C₁₁, (1 + C₁₁) * (4 * B' + 2) + 2 + Ca + Cb + C₁₁, by linarith, hC₁₁, by
      positivity, fun D Y L hsec h81 hL K τ hK hτ x₁ x₂ hx₁ hlen => ?_⟩
  obtain ⟨hL0, hL1, hLk⟩ := log_ten_le D hL
  have hlK : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hτ0 : B' * (Real.log (2 * K) + Real.log L) ≤ τ := by rw [hτ]; exact Nat.le_ceil _
  have hτ1 : B₀ * (Real.log (2 * K) + Real.log L) ≤ τ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hτ0
  have hτ2 : B * Real.log (2 * K) ≤ τ :=
    by
    refine le_trans ?_ hτ0
    exact mul_le_mul (by linarith) (by linarith) hlK hB'0.le
  have hτ3 : (τ : ℝ) ≤ B' * (Real.log (2 * K) + Real.log L) + 1 := by
    rw [hτ]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hA :=
    ha D Y K (Real.log D.k + C₁₁ * (1 + τ + √K)) x₁ x₂ τ hx₁ hlen
      (h94 D Y L hsec h81 hL K τ hK hτ1)
  intro i φ ϑ u d hP hE hd2
  refine ⟨fun hd1 => ?_, fun hd1 => ?_⟩
  · obtain ⟨h1, h2⟩ := hA i φ ϑ u d hP hE hd1 hd2
    refine ⟨h1.trans ?_, h2⟩
    have hk : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
    have h3 : 0 ≤ Real.log (2 * D.k) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ (1 + C₁₁) * (4 * B' + 2) := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) h3)
  obtain ⟨φ', r, u', h1, h2, h3⟩ := Y.image_F hP τ
  have hnR : (0 : ℝ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  have e1 : ((τ * (D.k * D.nm) : ℕ) : ℝ) = (D.k * D.nm : ℕ) * τ := by push_cast; ring
  have e2 :
    ((D.k * D.nm : ℕ) : ℝ) * (x₁ + 2 * τ + 1) =
      (D.k * D.nm : ℕ) * (x₁ + τ + 1) + (D.k * D.nm : ℕ) * τ :=
    by ring
  have e3 :
    ((D.k * D.nm : ℕ) : ℝ) * (x₁ + τ + 1) =
      (D.k * D.nm : ℕ) * x₁ + (D.k * D.nm : ℕ) * τ + (D.k * D.nm : ℕ) :=
    by ring
  have hτn : 0 ≤ ((D.k * D.nm : ℕ) : ℝ) * τ := by positivity
  rw [e2] at hd1
  have hd3 : (D.k * D.nm : ℕ) * (x₁ + τ + 1) ≤ d - (τ * (D.k * D.nm) : ℕ) := by
    rw [e1]
    linarith
  have hd4 : d - (τ * (D.k * D.nm) : ℕ) ≤ (D.k * D.nm : ℕ) * x₂ := by rw [e1]; linarith
  have hR := (hA i φ' _ u' _ h2 h3 hd3 hd4).1
  have hlen' := hlen i φ' _ u' _ h2 h3 (by linarith) hd4
  refine
    (hb D Y K _ τ hK hτ2 i φ ϑ u d φ' r u' hP hE h1 h3 (abs_le.2 ⟨h2.lo.le, h2.hi.le⟩) hlen'
          hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hk : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  exact
    sum_const hB'0 hC₁₁ hCa hCb hK hL0 hL1 hτ3 hLk
      (le_trans (Real.log_le_log (by linarith) (by linarith)) hL)

end Dyn
end MLC.Short
