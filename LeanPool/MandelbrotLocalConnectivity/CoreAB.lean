/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoreAA
public import LeanPool.MandelbrotLocalConnectivity.QSmallA
public import LeanPool.MandelbrotLocalConnectivity.CanonI
public import LeanPool.MandelbrotLocalConnectivity.FunnelFacts

/-!
# The convex core, part B: the ends (paper proof: `notes-review/CoreArea-proof.md`, Section 1)

`turn_hole`: turning number `-1` at a hole. `outer`: turning number `1` at the outer end, and the
lower part of its annular cover is a neighborhood of the ideal boundary of `U`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

namespace MLC.CoreA
open MLC.CoverFacts MLC.CanonProof
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul (FreeHtpy Ext)
open MLC.ArmLoop (wind wind_eq wind_const)

section
variable {Y : Set ℂ} {F : Filter ℂ} {P : ℂ → ℂ} {h : ℝ}

/-- the part of the domain outside a closed collar of an end is open -/
lemma low_open (A : AF Y F P h) (hY : IsOpen Y) (hF : ∀ w ∈ Y, Disjoint F (𝓝 w)) {t : ℝ}
    (ht : t < h) : IsOpen (Y \ P '' {z | 0 < z.im ∧ z.im ≤ t}) :=
  by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 (hF w hw.1)
  obtain ⟨ε, hε, h1⟩ := A.low O hO
  have hc := compact_band A.diff.continuousOn A.period hε ht
  have hwc : w ∉ P '' {z | ε ≤ z.im ∧ z.im ≤ t} := by
    rintro ⟨z, hz, rfl⟩; exact hw.2 ⟨z, ⟨hε.trans_le hz.1, hz.2⟩, rfl⟩
  filter_upwards [hY.mem_nhds hw.1, hO', hc.isClosed.isOpen_compl.mem_nhds hwc] with x x1 x2
    x3
  refine ⟨x1, ?_⟩
  rintro ⟨z, hz, rfl⟩
  by_cases hzε : z.im < ε
  · exact disjoint_left.1 hd (h1 z ⟨hz.1, hz.2.trans_lt ht⟩ hzε) x2
  · exact x3 ⟨z, ⟨not_lt.1 hzε, hz.2⟩, rfl⟩

/-- the image of an open subset of the strip is open -/
lemma image_open (A : AF Y F P h) {O : Set ℂ} (hO : IsOpen O) (hOS : O ⊆ S h) :
    IsOpen (P '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (A.strict (hOS hz)).map_nhds_eq (A.deriv_ne z (hOS hz))]
  exact image_mem_map (hO.mem_nhds hz)

/-- continuous lifts to a covering of a strip -/
lemma cov_lift (hc : ∃ hm : MapsTo P (S h) Y, IsCoveringMap hm.restrict) {C : Set ℂ}
    (hD : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C) (hgm : MapsTo g C Y) {y₀ : ℂ}
    (hy : y₀ ∈ C) {a : ℂ} (ha : a ∈ S h) (hPa : P a = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G C ∧ MapsTo G C (S h) ∧ (∀ y ∈ C, P (G y) = g y) ∧ G y₀ = a :=
  by
  classical
  obtain ⟨hm, cov⟩ := hc
  have : ContractibleSpace C := hD.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hD.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts
      (⟨fun y : C => (⟨g y, hgm y.property⟩ : ↥Y),
          (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
        C(C, ↥Y))
      (⟨y₀, hy⟩ : C) ⟨a, ha⟩ (Subtype.ext hPa)
  have h2 : ∀ y : C, P (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
  refine
    ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      (C.domRestrict fun y => if h : y ∈ C then (L ⟨y, h⟩ : ℂ) else 0) = fun y =>
        (L y : ℂ) :=
      by ext y; simp [Set.domRestrict]
    rw [this]; exact continuous_subtypeVal.comp L.continuous
  · simp only [hy, dite_true]; exact (L ⟨y, hy⟩).property
  · simp only [hy, dite_true]; rw [h2]
  · simp only [hy, dite_true]; rw [h1]

end

/-! ## 1. The holes -/

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ}

/-- the filters of the ends are disjoint from the points of the domain -/
lemma ends_disj (H : Holes U K) (e : Option (ZMod p)) :
    ∀ w ∈ U \ ⋃ i, K i, Disjoint (allF U K e) (𝓝 w) :=
  by
  intro w hw
  rcases e with _ | i
  · obtain ⟨C, c1, c2, c3⟩ := exists_compact_subset H.open' hw.1
    exact
      Filter.disjoint_iff.2
        ⟨Cᶜ, ⟨C, c3, c1, subset_rfl⟩, C,
          mem_of_superset (isOpen_interior.mem_nhds c2) interior_subset,
          disjoint_compl_left⟩
  · have h1 : w ∉ K i := fun h => hw.2 (mem_iUnion.2 ⟨i, h⟩)
    have h2 :=
      (SeparatedNhds.of_isCompact_isCompact (H.compact i) (isCompact_singleton (x := w))
          (disjoint_singleton_right.2 h1)).disjoint_nhdsSet
    rwa [nhdsSet_singleton] at h2

theorem turn_hole (H : Holes U K) (hR : Annul.ExtRiemann) {i : ZMod p} {h : ℝ} {P : ℂ → ℂ}
    (A : Height.AnnularCover U (⋃ i, K i) (K i) h P) : Turn P h (-1) :=
  by
  have hY := H.isOpen
  have hYc := H.preconn hR
  have hh := A.pos
  have hm := A.cover.choose
  have B := FunnelFacts.AC_of A hY ⟨⟨_, hm (mid_mem hh)⟩, hYc⟩
  have hdis : Disjoint (K i) (U \ ⋃ i, K i) :=
    disjoint_left.2 fun x hx h => h.2 (mem_iUnion.2 ⟨i, hx⟩)
  obtain ⟨φ, Θ, X⟩ := hR _ (H.compact i) (H.conn i) (H.full i) (H.nontriv i)
  have hKY : IsOpen (K i ∪ (U \ ⋃ i, K i)) :=
    by
    have h1 := (A.collar.nhd (h / 4) (by linarith) (by linarith)).union hY
    have h2 : K i ∪ P '' S (h / 4) ∪ (U \ ⋃ i, K i) = K i ∪ (U \ ⋃ i, K i) :=
      by
      rw [union_assoc]; congr 1
      exact union_eq_right.2 (by rintro _ ⟨z, hz, rfl⟩; exact hm (S_mono (by linarith) hz))
    rwa [h2] at h1
  exact
    turn_inner X (H.compact i) hh A.holo A.period B.deriv_ne (half_pos hh) (by linarith)
      A.collar.inj (fun z hz h => disjoint_left.1 hdis h (hm hz)) B.low fun q hq =>
      FunnelFacts.AC_turn B X hdis hKY hq

/-! ## 2. The outer end -/

/-- a Riemann map with a given center, and its inverse -/
lemma exists_riem (H : Holes U K) {c : ℂ} (hc : c ∈ U) :
    ∃ ψ χ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (ball 0 1) ∧
        MapsTo ψ (ball 0 1) U ∧
          ψ 0 = c ∧
            DifferentiableOn ℂ χ U ∧
              MapsTo χ U (ball 0 1) ∧
                (∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) ∧ ∀ w ∈ U, ψ (χ w) = w :=
  by
  obtain ⟨ω, a, hω⟩ := H.unif
  obtain ⟨g, g1, g2, g3, g4⟩ := hω.exists_inv
  set t := g c with ht
  have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.1 (g2 hc)
  have ht1' : ‖-t‖ < 1 := by rwa [norm_neg]
  have m1 : MapsTo (Pick.φ (-t)) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (Pick.φ_lt ht1' (mem_ball_zero_iff.1 hz))
  have m2 : MapsTo (Pick.φ t) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (Pick.φ_lt ht1 (mem_ball_zero_iff.1 hz))
  have mω : MapsTo ω (ball 0 1) U := fun z hz => hω.image ▸ mem_image_of_mem ω hz
  refine
    ⟨fun z => ω (Pick.φ (-t) z), fun w => Pick.φ t (g w),
      hω.diff.comp (Pick.φ_diff ht1') m1, fun z hz => mω (m1 hz), ?_,
      (Pick.φ_diff ht1).comp g1 g2, fun w hw => m2 (g2 hw), fun z hz => ?_, fun w hw => ?_⟩
  · beta_reduce; rw [MotionFacts.phi_self0]; exact g4 c hc
  · beta_reduce; rw [g3 _ (m1 hz)]; exact MotionFacts.phi_neg' ht1 (mem_ball_zero_iff.1 hz)
  · beta_reduce; rw [Pick.φ_neg ht1 (mem_ball_zero_iff.1 (g2 hw)), g4 w hw]

lemma ext_ball : Ext (closedBall (0 : ℂ) 1) id id :=
  by
  refine
    ⟨differentiableOn_id, fun w hw h => ?_, tendsto_id, tendsto_id, fun u hu => ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
  · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hw)
  · rw [mem_closedBall_zero_iff, not_le] at hu; exact hu

lemma compact_rad {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ball 0 1) :
    ∃ r : ℝ, 1 / 2 ≤ r ∧ r < 1 ∧ ∀ v ∈ C, ‖v‖ ≤ r :=
  by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, le_rfl, by norm_num, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
    exact
      ⟨max ‖x‖ (1 / 2), le_max_right _ _, max_lt (mem_ball_zero_iff.1 (h hx)) (by norm_num),
        fun v hv => le_max_of_le_left (hm hv)⟩

variable {h : ℝ} {P : ℂ → ℂ}

/--
the lower part of the outer annular cover is a neighborhood of the unit circle, in the coordinate
of the disk
-/
lemma outer_onto (H : Holes U K) (hR : Annul.ExtRiemann) (A : OuterCover U (⋃ i, K i) h P)
    {ψ χ : ℂ → ℂ} (ψd : DifferentiableOn ℂ ψ (ball 0 1)) (ψm : MapsTo ψ (ball 0 1) U)
    (χd : DifferentiableOn ℂ χ U) (χm : MapsTo χ U (ball 0 1))
    (χψ : ∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) (ψχ : ∀ w ∈ U, ψ (χ w) = w) {t : ℝ}
    (ht0 : 0 < t) (ht : t < h) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 → ∃ z ∈ S t, P z = ψ v :=
  by
  have hY := H.isOpen
  have B := AF.of_outer A hY (H.preconn hR)
  have hKc : IsCompact (⋃ i, K i) := isCompact_iUnion H.compact
  have hKU : (⋃ i, K i) ⊆ U := iUnion_subset H.sub
  have hΓ : IsCompact (P '' {z | t ≤ z.im ∧ z.im ≤ t}) :=
    compact_band B.diff.continuousOn B.period ht0 ht
  have hΓU : P '' {z | t ≤ z.im ∧ z.im ≤ t} ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact (B.maps
      ⟨ht0.trans_le hz.1, hz.2.trans_lt ht⟩).1
  obtain ⟨r, r1, r2, r3⟩ :=
    compact_rad
      ((hKc.union hΓ).image_of_continuousOn (χd.continuousOn.mono (union_subset hKU hΓU)))
      (by rintro _ ⟨x, hx, rfl⟩; exact χm (union_subset hKU hΓU hx))
  have hr0 : 0 < r := by linarith
  refine ⟨r, hr0, r2, ?_⟩
  have hA :=
    QcCompo.shell_conn 0 (isPreconnected_Ioo (a := r) (b := 1)) fun x hx =>
      (hr0.trans hx.1).le
  have o1 : IsOpen (ball (0 : ℂ) 1 ∩ ψ ⁻¹' (P '' S t)) :=
    ψd.continuousOn.isOpen_inter_preimage isOpen_ball
      (image_open B (isOpen_S t) (S_mono ht.le))
  have o2 :
    IsOpen (ball (0 : ℂ) 1 ∩ ψ ⁻¹' ((U \ ⋃ i, K i) \ P '' {z | 0 < z.im ∧ z.im ≤ t})) :=
    ψd.continuousOn.isOpen_inter_preimage isOpen_ball (low_open B hY (ends_disj H none) ht)
  have key : {w : ℂ | ‖w - 0‖ ∈ Ioo r 1} ⊆ ball (0 : ℂ) 1 ∩ ψ ⁻¹' (P '' S t) :=
    by
    refine hA.subset_left_of_subset_union o1 o2 ?_ ?_ ?_
    · refine disjoint_left.2 ?_
      rintro x ⟨-, z, hz, hzx⟩ ⟨-, -, h2⟩
      exact h2 ⟨z, ⟨hz.1, hz.2.le⟩, hzx⟩
    · intro v hv
      have hv' : r < ‖v‖ ∧ ‖v‖ < 1 := by
        have : ‖v - 0‖ ∈ Ioo r 1 := hv
        rwa [sub_zero] at this
      have hvb : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hv'.2
      have hnot : ψ v ∉ (⋃ i, K i) ∪ P '' {z | t ≤ z.im ∧ z.im ≤ t} := fun h =>
        by
        have := r3 _ (mem_image_of_mem χ h)
        rw [χψ v hvb] at this; linarith
      by_cases h1 : ψ v ∈ P '' {z | 0 < z.im ∧ z.im ≤ t}
      · obtain ⟨z, hz, he⟩ := h1
        rcases hz.2.lt_or_eq with h2 | h2
        · exact Or.inl ⟨hvb, z, ⟨hz.1, h2⟩, he⟩
        · exact absurd (Or.inr ⟨z, ⟨h2.ge, h2.le⟩, he⟩) hnot
      · exact Or.inr ⟨hvb, ⟨ψm hvb, fun h => hnot (Or.inl h)⟩, h1⟩
    · have hcb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball r2
      obtain ⟨ε, hε, h1⟩ :=
        A.low (ψ '' closedBall 0 r) (by rintro _ ⟨v, hv, rfl⟩; exact ψm (hcb hv))
          ((isCompact_closedBall _ _).image_of_continuousOn (ψd.continuousOn.mono hcb))
      set y := min (ε / 2) (t / 2) with hy
      have y0 : 0 < y := by positivity
      have yt : y < t := (min_le_right _ _).trans_lt (by linarith)
      have yε : y < ε := (min_le_left _ _).trans_lt (by linarith)
      have hzt : (y * I : ℂ) ∈ S t := by simpa using line_mem y0 yt 0
      have hz := S_mono ht.le hzt
      have hU := (B.maps hz).1
      have h2 := h1 _ hz (by simpa using yε)
      have h3 := χm hU
      refine ⟨χ (P (y * I)), ?_, h3, _, hzt, (ψχ _ hU).symm⟩
      change ‖χ (P (y * I)) - 0‖ ∈ Ioo r 1
      rw [sub_zero]
      refine ⟨?_, mem_ball_zero_iff.1 h3⟩
      by_contra! h4
      exact h2 ⟨_, mem_closedBall_zero_iff.2 h4, ψχ _ hU⟩
  intro v h1 h2
  exact (key (show ‖v - 0‖ ∈ Ioo r 1 by rw [sub_zero]; exact ⟨h1, h2⟩)).2

theorem outer_nhd (H : Holes U K) (hR : Annul.ExtRiemann) (A : OuterCover U (⋃ i, K i) h P)
    {t : ℝ} (ht0 : 0 < t) (ht : t < h) : ∃ C ⊆ U, IsCompact C ∧ U \ C ⊆ P '' S t :=
  by
  obtain ⟨c, hc⟩ := (H.conn 0).nonempty
  obtain ⟨ψ, χ, ψd, ψm, -, χd, χm, χψ, ψχ⟩ := exists_riem H (H.sub 0 hc)
  obtain ⟨r, r0, r1, hr⟩ := outer_onto H hR A ψd ψm χd χm χψ ψχ ht0 ht
  have hcb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball r1
  refine
    ⟨ψ '' closedBall 0 r, by rintro _ ⟨v, hv, rfl⟩; exact ψm (hcb hv),
      (isCompact_closedBall _ _).image_of_continuousOn (ψd.continuousOn.mono hcb),
      fun u hu => ?_⟩
  obtain ⟨z, hz, he⟩ :=
    hr (χ u) (by by_contra! h; exact hu.2 ⟨_, mem_closedBall_zero_iff.2 h, ψχ u hu.1⟩)
      (mem_ball_zero_iff.1 (χm hu.1))
  exact ⟨z, hz, by rw [he, ψχ u hu.1]⟩

theorem turn_outer (H : Holes U K) (hR : Annul.ExtRiemann) (A : OuterCover U (⋃ i, K i) h P)
    : Turn P h 1 := by
  have hh := A.pos
  have hY := H.isOpen
  have B := AF.of_outer A hY (H.preconn hR)
  obtain ⟨c, hc⟩ := (H.conn 0).nonempty
  obtain ⟨ψ, χ, ψd, ψm, ψ0, χd, χm, χψ, ψχ⟩ := exists_riem H (H.sub 0 hc)
  obtain ⟨r, r0, r1, hr⟩ := outer_onto H hR A ψd ψm χd χm χψ ψχ (t := h / 4) (by linarith)
      (by linarith)
  set Q : ℂ → ℂ := fun z => χ (P z) with hQ
  have Qm : MapsTo Q (S h) (ball 0 1) := fun z hz => χm (B.maps hz).1
  have Qd : DifferentiableOn ℂ Q (S h) := χd.comp A.holo fun z hz => (B.maps hz).1
  have ψQ : ∀ z ∈ S h, ψ (Q z) = P z := fun z hz => ψχ _ (B.maps hz).1
  have Q0 : ∀ z ∈ S h, Q z ≠ 0 := fun z hz h0 => (B.maps hz).2
    (by rw [← ψQ z hz, h0, ψ0]; exact mem_iUnion.2 ⟨0, hc⟩)
  have Qp : ∀ z ∈ S h, Q (z + 1) = Q z := fun z hz => by simp only [hQ]; rw [A.period z hz]
  have Sn : ∀ z ∈ S h, S h ∈ 𝓝 z := fun z hz => (isOpen_S h).mem_nhds hz
  have Qh : ∀ z ∈ S h, HasDerivAt Q (deriv Q z) z := fun z hz => (Qd.differentiableAt (Sn z
      hz)).hasDerivAt
  have Pder : ∀ z ∈ S h, deriv P z = deriv ψ (Q z) * deriv Q z := fun z hz => by
    have h1 := (ψd.differentiableAt (isOpen_ball.mem_nhds (Qm hz))).hasDerivAt.comp z (Qh z hz)
    exact (h1.congr_of_eventuallyEq (by filter_upwards [Sn z hz] with x hx using (ψQ x
        hx).symm)).deriv
  set R : ℂ → ℂ := fun z => (Q z)⁻¹ with hRd
  have Rh : ∀ z ∈ S h, HasDerivAt R (-deriv Q z / Q z ^ 2) z := fun z hz => (Qh z hz).fun_inv (Q0
      z hz)
  have Rd : DifferentiableOn ℂ R (S h) := fun z hz => (Rh z
      hz).differentiableAt.differentiableWithinAt
  have Rn : ∀ z ∈ S h, 1 < ‖R z‖ := fun z hz => by
    rw [hRd]; beta_reduce; rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 (Q0 z hz))).2
        (mem_ball_zero_iff.1 (Qm hz))
  have Q'0 : ∀ z ∈ S h, deriv Q z ≠ 0 := fun z hz h0 => B.deriv_ne z hz (by rw [Pder z hz, h0,
      mul_zero])
  have ψ'0 : ∀ v ∈ ball (0 : ℂ) 1, deriv ψ v ≠ 0 := fun v hv => Koebe.deriv_ne_zero_of_injOn
      isOpen_ball ψd (fun a ha b hb e => by rw [← χψ a ha, e, χψ b hb]) hv
  have R'0 : ∀ z ∈ S h, deriv R z ≠ 0 := fun z hz => by
    rw [(Rh z hz).deriv]; exact div_ne_zero (neg_ne_zero.2 (Q'0 z hz)) (pow_ne_zero _ (Q0 z hz))
  have Rp : ∀ z ∈ S h, R (z + 1) = R z := fun z hz => by simp only [hRd]; rw [Qp z hz]
  -- the surface in the coordinate `1 / χ`
  set Y' : Set ℂ := {w | 1 < ‖w‖} ∩ (fun w => ψ w⁻¹) ⁻¹' (U \ ⋃ i, K i) with hY'
  have invm : ∀ w ∈ {w : ℂ | 1 < ‖w‖}, w⁻¹ ∈ ball (0 : ℂ) 1 ∧ w ≠ 0 := fun w hw => by
    have h1 : (0 : ℝ) < ‖w‖ := one_pos.trans hw
    exact ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw, norm_pos_iff.1 h1⟩
  have hinv : ContinuousOn (fun w : ℂ => w⁻¹) {w | 1 < ‖w‖} := fun w hw => (continuousAt_inv₀
      (invm w hw).2).continuousWithinAt
  have hY'o : IsOpen Y' := (ψd.continuousOn.comp hinv fun w hw => (invm w
      hw).1).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm) hY
  have hr' : ∀ w : ℂ, ‖w‖ < r⁻¹ → 1 < ‖w‖ → ∃ z ∈ S (h / 4), R z = w := fun w h1 h2 => by
    obtain ⟨z, hz, he⟩ := hr w⁻¹ (by rw [norm_inv]; exact (lt_inv_comm₀ (one_pos.trans h2) r0).1 h1)
      (mem_ball_zero_iff.1 (invm w h2).1)
    refine ⟨z, hz, ?_⟩
    simp only [hRd, hQ]; rw [he, χψ _ (invm w h2).1, inv_inv]
  have Rm : MapsTo R (S h) Y' := fun z hz => ⟨Rn z hz,
    by rw [mem_preimage]; simp only [hRd]; rw [inv_inv, ψQ z hz]; exact B.maps hz⟩
  have hdis : Disjoint (closedBall (0 : ℂ) 1) Y' := disjoint_left.2 fun w h1 h2 => absurd
      (mem_closedBall_zero_iff.1 h1) (not_le.2 h2.1)
  have hKY : IsOpen (closedBall (0 : ℂ) 1 ∪ Y') := by
    have e : closedBall (0 : ℂ) 1 ∪ Y' = ball 0 r⁻¹ ∪ Y' := by
      have k : 1 < r⁻¹ := (one_lt_inv₀ r0).2 r1
      refine Subset.antisymm (union_subset_union_left _ (closedBall_subset_ball k))
          (union_subset (fun w hw => ?_) subset_union_right)
      by_cases h1 : ‖w‖ ≤ 1
      · exact Or.inl (mem_closedBall_zero_iff.2 h1)
      · obtain ⟨z, hz, rfl⟩ := hr' w (mem_ball_zero_iff.1 hw) (not_le.1 h1)
        exact Or.inr (Rm (S_mono (by linarith) hz))
    rw [e]; exact isOpen_ball.union hY'o
  have Ri : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), R z = R w → ∃ n : ℤ, w = z + n := fun z hz w hw e =>
      by
    have hz' := S_mono (h' := h) (by linarith) hz
    have hw' := S_mono (h' := h) (by linarith) hw
    exact A.inj z hz w hw (by rw [← ψQ z hz', ← ψQ w hw', inv_injective e])
  have low : ∀ O, IsOpen O → closedBall (0 : ℂ) 1 ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → R z ∈ O :=
      fun O hO hKO => by
    obtain ⟨η, hη, h1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hKO
    rw [thickening_closedBall hη zero_le_one] at h1
    have hs : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hcb : closedBall (0 : ℂ) (1 + η)⁻¹ ⊆ ball 0 1 := closedBall_subset_ball hs
    obtain ⟨ε, hε, h2⟩ := A.low (ψ '' closedBall 0 (1 + η)⁻¹)
      (by rintro _ ⟨v, hv, rfl⟩; exact ψm (hcb hv)) ((isCompact_closedBall _
      _).image_of_continuousOn (ψd.continuousOn.mono hcb))
    refine ⟨ε, hε, fun z hz hzε => h1 ?_⟩
    have h3 : (1 + η)⁻¹ < ‖Q z‖ := by
      by_contra! h4; exact h2 z hz hzε ⟨_, mem_closedBall_zero_iff.2 h4, ψQ z hz⟩
    rw [mem_ball_zero_iff]; simp only [hRd]; rw [norm_inv, add_comm]
    exact inv_lt_of_inv_lt₀ (by linarith) h3
  have C : AC (closedBall 0 1) Y' R h := by
    refine ⟨hh, Rd, Rm, R'0, Rp, fun w hw => ?_, fun D hD g hg hgm y₀ hy a ha hPa => ?_, low,
        ⟨h / 2, by linarith, fun z hz w hw h1 h2 => Ri z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩⟩, fun t ht => ?_⟩
    · obtain ⟨z, hz, he⟩ := B.surj _ hw.2
      refine ⟨z, hz, ?_⟩
      simp only [hRd, hQ]; rw [he, χψ _ (invm w hw.1).1, inv_inv]
    · obtain ⟨G, G1, G2, G3, G4⟩ := cov_lift A.cover hD (g := fun y => ψ (g y)⁻¹)
        (ψd.continuousOn.comp (hinv.comp hg fun y hy => (hgm hy).1) fun y hy => (invm _ (hgm
        hy).1).1) (fun y hy => (hgm hy).2) hy ha (by
        rw [← hPa]; simp only [hRd]; rw [inv_inv, ψQ a ha])
      refine ⟨G, G1, G2, fun y hy => ?_, G4⟩
      simp only [hRd, hQ]; rw [G3 y hy, χψ _ (invm _ (hgm hy).1).1, inv_inv]
    · obtain ⟨r', r0', r1', hr''⟩ := outer_onto H hR A ψd ψm χd χm χψ ψχ (t := min t (h / 2))
        (by positivity) ((min_le_right _ _).trans_lt (by linarith))
      refine ⟨ball 0 r'⁻¹, isOpen_ball, closedBall_subset_ball ((one_lt_inv₀ r0').2 r1'),
          fun w hw hw1 => ?_⟩
      have h2 : 1 < ‖w‖ := by rwa [mem_closedBall_zero_iff, not_le] at hw1
      obtain ⟨z, hz, he⟩ := hr'' w⁻¹ (by rw [norm_inv]; exact
        (lt_inv_comm₀ (one_pos.trans h2) r0').1 (mem_ball_zero_iff.1
        hw)) (mem_ball_zero_iff.1 (invm w h2).1)
      refine ⟨z, S_mono ((min_le_right _ _).trans (by linarith)) hz, hz.2.trans_le (min_le_left _
          _), ?_⟩
      simp only [hRd, hQ]; rw [he, χψ _ (invm w h2).1, inv_inv]
  have tr := fun q hq => FunnelFacts.AC_turn C ext_ball hdis hKY (q := q) hq
  obtain ⟨l, l1, l2, l3⟩ := turn_inner ext_ball (isCompact_closedBall _ _) hh Rd Rp R'0 (half_pos
      hh) (by linarith) Ri (fun z hz h1 => disjoint_left.1 hdis h1 (Rm hz)) low tr
  -- the logarithms of `R` and of `ψ'`
  have hne : (S h).Nonempty := ⟨_, mid_mem hh⟩
  have R0 : ∀ z ∈ S h, R z ≠ 0 := fun z hz => inv_ne_zero (Q0 z hz)
  obtain ⟨m, m1, m2⟩ := Lin.exists_log (isOpen_S h) (convex_S h) hne Rd R0
  obtain ⟨n, n1, n2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self
      one_pos⟩ (ψd.deriv isOpen_ball) ψ'0
  obtain ⟨F, f1, f2, f3⟩ := tr 0 (mem_closedBall_self zero_le_one)
  have m3 : ∀ z ∈ S h, m (z + 1) = m z - 2 * π * I := fun z hz => by
    have := ArmLoop.log_unique (S := S h) (convex_S h).isPreconnected (L₁ := m) (L₂ :=
        fun z => -(2 * π * I) * F z) m1.continuousOn (continuousOn_const.mul f1)
      (fun z hz => by rw [m2 z hz, ← sub_zero (R z), ← f2 z hz]; rfl) hz (one_mem hz)
    rw [f3 z hz] at this
    linear_combination this
  refine ⟨fun z => n (Q z) + π * I + l z - 2 * m z, (((n1.comp Qd Qm).add_const _).add l1).sub
      (m1.const_mul 2), fun z hz => ?_, fun z hz => ?_⟩
  · rw [exp_sub, exp_add, exp_add, n2 _ (Qm hz), l2 z hz, exp_pi_mul_I, two_mul, exp_add, m2 z hz,
      Pder z hz, (Rh z hz).deriv]
    have := Q0 z hz
    simp only [hRd]; field_simp
  · beta_reduce; rw [Qp z hz, l3 z hz, m3 z hz]; ring
end

end MLC.CoreA
