/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeDA

/-!
# The wake near its root

* `jan_closed`: **Janiszewski's separation theorem** in the form used here: if two closed sets
  have a connected intersection and neither separates `a` from `b`, their union does not (when the
  component of `a` is bounded). By a criterion of Eilenberg for two points (`joined_of_log`): `a`,
  `b` are not separated by `F` if `(z - a) / (z - b)` has a continuous logarithm on `F`;
* `near_conn`: two points of the wake that are near the root are joined in the wake near the root.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.MilS
open MLC.StarRot
open MLC.Crossing (rayG cut)
open MLC.Fib (PLands)

/--
if a connected set that contains `a`, `b` does not meet `F`, then `(z - a) / (z - b)` has a
logarithm on `F`
-/
lemma log_of_joined {F C : Set ℂ} (hF : IsClosed F) (hC : IsPreconnected C)
    (hd : Disjoint C F) {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ l : ℂ → ℂ, ContinuousOn l F ∧ ∀ z ∈ F, exp (l z) = (z - a) / (z - b) :=
  TauCeti.hasContinuousLogOn_iff.1
    (TauCeti.hasContinuousLogOn_sub_div_sub hF
      (hC.subset_connectedComponentIn ha hd.subset_compl_right hb))

/-- **A criterion of Eilenberg**, for two points -/
theorem joined_of_log {F : Set ℂ} (hF : IsClosed F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hbd : Bornology.IsBounded (connectedComponentIn Fᶜ a)) {l : ℂ → ℂ}
    (hl : ContinuousOn l F) (he : ∀ z ∈ F, exp (l z) = (z - a) / (z - b)) :
    b ∈ connectedComponentIn Fᶜ a := by
  by_contra hbV
  set V := connectedComponentIn Fᶜ a with hV
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ F := Near.frontier_comp hF a
  obtain ⟨h, hh⟩ :=
    ContinuousMap.exists_restrict_eq hF
      (⟨F.domRestrict l, continuousOn_iff_continuous_domRestrict.1 hl⟩ : C(F, ℂ))
  have hh' : ∀ z ∈ F, h z = l z := fun z hz => congrArg (fun q : C(F, ℂ) => q ⟨z, hz⟩) hh
  classical
  let g : ℂ → ℂ := fun z => if z ∈ V then exp (h z) * (z - b) else z - a
  have hg : Continuous g :=
    by
    refine continuous_if (fun z hz => ?_) (by fun_prop) (by fun_prop)
    have hzF := hfr hz
    have : z - b ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ hzF)
    rw [hh' z hzF, he z hzF, div_mul_cancel₀ _ this]
  obtain ⟨ρ, hρ⟩ := hbd.subset_ball a
  have hρ0 : 0 < ρ := by have := hρ haV; rw [mem_ball, dist_self] at this; exact this
  refine PlaneArcs.no_ext (p := a) hg (fun z => ?_) hρ0 fun z hz => ?_
  · by_cases h' : z ∈ V
    · simp only [g, ite_eq_left h'];
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => hbV (e ▸ h'))
    · simp only [g, ite_eq_right h']; exact sub_ne_zero.2 fun e => h' (e ▸ haV)
  · refine ite_eq_right fun h' => ?_
    have hball := hρ h'
    rw [mem_ball, dist_eq_norm, hz] at hball
    exact lt_irrefl _ hball

/-- **Janiszewski's separation theorem** -/
theorem jan_closed {F G C D : Set ℂ} (hF : IsClosed F) (hG : IsClosed G)
    (hi : IsPreconnected (F ∩ G)) (hC : IsPreconnected C) (hD : IsPreconnected D)
    (hCF : Disjoint C F) (hDG : Disjoint D G) {a b : ℂ} (haC : a ∈ C) (hbC : b ∈ C)
    (haD : a ∈ D) (hbD : b ∈ D)
    (hbd : Bornology.IsBounded (connectedComponentIn (F ∪ G)ᶜ a)) :
    b ∈ connectedComponentIn (F ∪ G)ᶜ a :=
  by
  obtain ⟨l, l1, l2⟩ :=
    TauCeti.hasContinuousLogOn_iff.1
      ((TauCeti.hasContinuousLogOn_iff.2 (log_of_joined hF hC hCF haC hbC)).union hF hG hi
        (TauCeti.hasContinuousLogOn_iff.2 (log_of_joined hG hD hDG haD hbD)))
  exact
    joined_of_log (hF.union hG)
      (fun h => h.elim (disjoint_left.1 hCF haC) (disjoint_left.1 hDG haD))
      (fun h => h.elim (disjoint_left.1 hCF hbC) (disjoint_left.1 hDG hbD)) hbd l1 l2

variable {Φ : ℂ → ℂ} {r : ℂ} {t t' : ℝ}

/--
**Near the root the wake is connected**: two points of one component of the complement of the two
rays, near the root, are joined near the root.
-/
theorem near_conn (hΦ : Crossing.ExtMap Φ) (hr : r ∈ M) (l1 : PLands Φ t r)
    (l2 : PLands Φ t' r) (b₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      δ ≤ ε ∧
        ∀ a ∈ connectedComponentIn (cut Φ t t' r)ᶜ b₀ ∩ ball r δ,
          ∀ b ∈ connectedComponentIn (cut Φ t t' r)ᶜ b₀ ∩ ball r δ,
            b ∈ connectedComponentIn (ball r ε \ cut Φ t t' r) a :=
  by
  have X := WakeD.param_ex hΦ
  have hcl := Crossing.isClosed_cut hΦ l1 l2
  set W := connectedComponentIn (cut Φ t t' r)ᶜ b₀ with hW
  have hWo : IsOpen W := hcl.isOpen_compl.connectedComponentIn
  obtain ⟨g, hg, hg1⟩ :
    ∃ g > 0, ∀ s ∈ Ioo (0 : ℝ) g, rayG Φ t s ∈ ball r ε ∧ rayG Φ t' s ∈ ball r ε :=
    by
    obtain ⟨g, hg, h⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1
        ((l1.eventually (ball_mem_nhds r hε)).and (l2.eventually (ball_mem_nhds r hε)))
    exact
      ⟨g, hg, fun s hs => h hs⟩
  -- The part of the rays above potential `g`.
  set U : Set ℂ := rayG Φ t '' Ici g ∪ rayG Φ t' '' Ici g with hU
  have hUc : U = cut Φ t t' r ∩ {z | g / 2 ≤ FinOrb.Gr z 0} :=
    by
    ext z; constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hs0 : 0 < s := hg.trans_le hs
        refine ⟨Or.inl (Or.inl ⟨s, hs0, rfl⟩), ?_⟩
        rw [mem_ofPred_eq, DynR.param_gr hΦ t hs0]
        linarith [mem_Ici.1 hs]
      · have hs0 : 0 < s := hg.trans_le hs
        exact
          ⟨Or.inl (Or.inr ⟨s, hs0, rfl⟩), by
            rw [mem_ofPred_eq, DynR.param_gr hΦ t' hs0]
            linarith [mem_Ici.1 hs]⟩
    · rintro ⟨(⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | h, h2⟩
      · rw [mem_ofPred_eq, DynR.param_gr hΦ t hs] at h2;
        exact Or.inl ⟨s, by rw [mem_Ici]; linarith, rfl⟩
      · rw [mem_ofPred_eq, DynR.param_gr hΦ t' hs] at h2;
        exact Or.inr ⟨s, by rw [mem_Ici]; linarith, rfl⟩
      · rw [mem_singleton_iff.1 h, mem_ofPred_eq, FinOrb.Gr_eq_zero hr] at h2; linarith
  have hUcl : IsClosed U := by
    rw [hUc]
    exact hcl.inter (isClosed_le continuous_const Btt.Gr0_cont)
  have hrU : r ∉ U := fun h => by
    rw [hUc] at h
    have hgr := h.2
    rw [mem_ofPred_eq, FinOrb.Gr_eq_zero hr] at hgr
    linarith
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.isOpen_iff.1 hUcl.isOpen_compl r hrU
  refine
    ⟨min δ₀ ε, lt_min hδ₀ hε, min_le_right _ _, fun a ha b hb => ?_⟩
  -- A path in the wake.
  have hj : JoinedIn W a b :=
    ((hWo.isConnected_iff_isPathConnected).1
          ⟨⟨a, ha.1⟩, isPreconnected_connectedComponentIn⟩).joinedIn
      a ha.1 b hb.1
  obtain ⟨γ, hγ⟩ := hj
  obtain ⟨R₀, hR₀⟩ :=
    ((isCompact_range γ.continuous).isBounded.union
          (isBounded_ball (x := r) (r := ε))).subset_ball
      0
  set R := max R₀ 1 with hR
  have hR1 : range γ ∪ ball r ε ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hRp : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set O : Set ℂ := (ball (0 : ℂ) R)ᶜ with hO
  have hOc : IsPreconnected O :=
    by
    have : O = exp '' (re ⁻¹' Ici (Real.log R)) :=
      by
      ext w;
      simp only [hO, mem_compl_iff, mem_ball_zero_iff, not_lt, mem_image, mem_preimage,
        mem_Ici]
      constructor
      · intro hw
        have h0 : 0 < ‖w‖ := hRp.trans_le hw
        exact
          ⟨log w, by rw [log_re]; exact Real.log_le_log hRp hw, exp_log (norm_pos_iff.1 h0)⟩
      · rintro ⟨ζ, hζ, rfl⟩
        rw [norm_exp]; exact (Real.log_le_iff_le_exp hRp).1 hζ
    rw [this]
    exact
      ((convex_Ici (Real.log R)).linear_preimage Complex.reLm).isPreconnected.image _
        continuous_exp.continuousOn
  have hray : ∀ θ : ℝ, IsPreconnected (rayG Φ θ '' Ici g ∪ O) := fun θ =>
    by
    obtain ⟨T, hT⟩ := X.inf (ball 0 R) isBounded_ball
    have h2 : rayG Φ θ (max T g) ∈ O :=
      hT θ _ (le_max_left _ _) (hg.trans_le (le_max_right _ _))
    exact
      IsPreconnected.union _ ⟨_, mem_Ici.2 (le_max_right T g), rfl⟩ h2
        (isPreconnected_Ici.image _ ((X.cray θ).mono fun s hs => hg.trans_le hs)) hOc
  have hUO : IsPreconnected (U ∪ O) :=
    by
    have h2 : (O : Set ℂ).Nonempty := ⟨(R : ℂ), by simp [hO, abs_of_pos hRp]⟩
    obtain ⟨o, ho⟩ := h2
    have e : U ∪ O = (rayG Φ t '' Ici g ∪ O) ∪ (rayG Φ t' '' Ici g ∪ O) := by
      ext z
      simp only [hU, mem_union]
      tauto
    rw [e];
    exact
      IsPreconnected.union o (Or.inr ho) (Or.inr ho) (hray t)
        (hray t')
  -- The two closed sets.
  have hint : (cut Φ t t' r ∪ O) ∩ ((ball r ε)ᶜ ∪ U) = U ∪ O :=
    by
    have hOB : O ⊆ (ball r ε)ᶜ := compl_subset_compl.2 (subset_union_right.trans hR1)
    ext z; constructor
    · rintro ⟨h2 | h2, h3⟩
      · rcases h3 with h3 | h3
        · left
          rcases h2 with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | h2
          · exact Or.inl ⟨s, not_lt.1 fun h => h3 (hg1 s ⟨hs, h⟩).1, rfl⟩
          · exact Or.inr ⟨s, not_lt.1 fun h => h3 (hg1 s ⟨hs, h⟩).2, rfl⟩
          · exact absurd (mem_ball_self hε) (by rw [mem_singleton_iff.1 h2] at h3; exact h3)
        · exact Or.inl h3
      · exact Or.inr h2
    · rintro (h2 | h2)
      · exact ⟨Or.inl (by rw [hUc] at h2; exact h2.1), Or.inr h2⟩
      · exact ⟨Or.inr h2, Or.inl (hOB h2)⟩
  have hun : ((cut Φ t t' r ∪ O) ∪ ((ball r ε)ᶜ ∪ U))ᶜ = ball r ε \ cut Φ t t' r :=
    by
    have hOB : O ⊆ (ball r ε)ᶜ := compl_subset_compl.2 (subset_union_right.trans hR1)
    have hUs : U ⊆ cut Φ t t' r := by rw [hUc]; exact inter_subset_left
    ext z
    simp only [mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
    exact
      ⟨fun h => ⟨h.2.1, h.1.1⟩, fun h =>
        ⟨⟨h.2, fun h' => hOB h' h.1⟩, h.1, fun h' => h.2 (hUs h')⟩⟩
  have hsub : ball r (min δ₀ ε) ⊆ ball r δ₀ := ball_subset_ball (min_le_left _ _)
  have key :=
    jan_closed (F := cut Φ t t' r ∪ O) (G := (ball r ε)ᶜ ∪ U) (C := range γ) (D :=
      ball r (min δ₀ ε)) (a := a) (b := b) (hcl.union isOpen_ball.isClosed_compl)
      (isOpen_ball.isClosed_compl.union hUcl) (by rw [hint]; exact hUO)
      (isPreconnected_range γ.continuous) (convex_ball _ _).isPreconnected
      (by
        rw [disjoint_left]; rintro _ ⟨s, rfl⟩ (h | h)
        · exact connectedComponentIn_subset _ _ (hγ s) h
        · exact h (hR1 (Or.inl ⟨s, rfl⟩)))
      (by
        rw [disjoint_left]; rintro z hz (h | h)
        · exact h (ball_subset_ball (min_le_right _ _) hz)
        · exact h1 (hsub hz) h)
      ⟨0, γ.source⟩ ⟨1, γ.target⟩ ha.2 hb.2
  rw [hun] at key
  exact key (isBounded_ball.subset ((connectedComponentIn_subset _ _).trans sdiff_subset))

end MLC.MilS
