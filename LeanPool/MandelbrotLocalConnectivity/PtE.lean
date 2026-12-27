/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtD
public import LeanPool.MandelbrotLocalConnectivity.PtC

/-! # One bush: constants for the funnels, and transport by injective maps

Package B2/B4 of `notes-review/PartB-blueprint.md`.

* `collar_map`: a collar is carried by an injective holomorphic map; `full_image`: so is fullness;
* `exists_far`: points in no funnel are far from the boundary; `Bd.up`: the heights are bounded
  above.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-! ## 1. Injective holomorphic maps -/

lemma inj_open {W : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hi : InjOn f W)
    (hW : IsOpen W) : IsOpen (f '' W) :=
  by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hs : HasStrictDerivAt f (deriv f x) x :=
    (hf.analyticAt (hW.mem_nhds hx)).hasStrictDerivAt
  rw [← hs.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn hW hf hi hx)]
  exact image_mem_map (hW.mem_nhds hx)

lemma inv_holo {W : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hi : InjOn f W)
    (hW : IsOpen W) : DifferentiableOn ℂ (Function.invFunOn f W) (f '' W) :=
  by
  rintro _ ⟨x, hx, rfl⟩
  exact
    (Chart.hasDerivAt_invFunOn hW hf hi hx
        (Koebe.deriv_ne_zero_of_injOn hW hf hi hx)).differentiableAt.differentiableWithinAt

/-- a collar is carried by an injective holomorphic map -/
lemma collar_map {K : Set ℂ} {ρ : ℂ → ℂ} {H : ℝ} (C : Collar K ρ H) {W : Set ℂ}
    (hW : IsOpen W) (hK : K ⊆ W) (hρ : MapsTo ρ (S H) W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hi : InjOn f W) : Collar (f '' K) (fun z => f (ρ z)) H :=
  by
  refine
    ⟨C.compact.image_of_continuousOn (hf.continuousOn.mono hK),
      C.conn.image _ (hf.continuousOn.mono hK), hf.continuousOn.comp C.cont hρ,
      fun O hO ho => ?_, fun z hz => by rw [C.period z hz], fun z hz w hw e =>
      C.inj z hz w hw (hi (hρ hz) (hρ hw) e), fun z hz => ?_, fun t t0 th => ?_,
      fun O ho hKO => ?_⟩
  · have h1 : ρ '' O ⊆ W := by rintro _ ⟨z, hz, rfl⟩; exact hρ (hO hz)
    have := inj_open (hf.mono h1) (hi.mono h1) (C.opn O hO ho)
    rwa [image_image] at this
  · rintro ⟨w, hw, e⟩
    exact C.avoid z hz (hi (hK hw) (hρ hz) e ▸ hw)
  · have h1 : K ∪ ρ '' S t ⊆ W :=
      union_subset hK (by rintro _ ⟨z, hz, rfl⟩; exact hρ (S_mono th.le hz))
    have := inj_open (hf.mono h1) (hi.mono h1) (C.nhd t t0 th)
    rwa [image_union, image_image] at this
  · obtain ⟨ε, hε, h1⟩ :=
      C.low _ (hf.continuousOn.isOpen_inter_preimage hW ho) fun x hx =>
        ⟨hK hx, hKO (mem_image_of_mem f hx)⟩
    exact ⟨ε, hε, fun z hz h2 => (h1 z hz h2).2⟩

/--
**Fullness is carried by injective maps**, if the image lies in a full bounded part `Z` of the
range.
-/
lemma full_image {W Q Z : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W)
    (hi : InjOn f W) (hQ : IsCompact Q) (hQW : Q ⊆ W) (hQf : IsPreconnected Qᶜ)
    (h1 : f '' Q ⊆ Z) (h2 : Z ⊆ f '' W) (hZ : IsPreconnected Zᶜ)
    (hZb : Bornology.IsBounded Z) : IsPreconnected (f '' Q)ᶜ :=
  by
  set Q' := f '' Q with hQ'
  have cQ' : IsCompact Q' := hQ.image_of_continuousOn (hf.continuousOn.mono hQW)
  have oQ' : IsOpen Q'ᶜ := cQ'.isClosed.isOpen_compl
  obtain ⟨b, hb⟩ : (Zᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℂ ℂ (h ▸ hZb)
  have hbQ : b ∈ Q'ᶜ := fun h => hb (h1 h)
  have hZs : Zᶜ ⊆ connectedComponentIn Q'ᶜ b :=
    hZ.subset_connectedComponentIn hb (compl_subset_compl.2 h1)
  suffices h : ∀ x ∈ Q'ᶜ, x ∈ connectedComponentIn Q'ᶜ b
    by
    have e : Q'ᶜ = connectedComponentIn Q'ᶜ b :=
      Subset.antisymm h (connectedComponentIn_subset _ _)
    rw [e]; exact isPreconnected_connectedComponentIn
  intro x hx
  by_contra hno
  set B := connectedComponentIn Q'ᶜ x with hB
  have hxB : x ∈ B := mem_connectedComponentIn hx
  have hdis : ∀ y ∈ B, y ∉ connectedComponentIn Q'ᶜ b := fun y hy hy' =>
    hno (by rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]; exact hxB)
  have hBZ : B ⊆ Z := fun y hy => by by_contra h; exact hdis y hy (hZs h)
  have oB : IsOpen B := oQ'.connectedComponentIn
  have cB : IsClosed (Q' ∪ B) :=
    by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    have hyQ : y ∈ Q'ᶜ := fun h => hy (.inl h)
    refine
      mem_of_superset (oQ'.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyQ))
        fun w hw => ?_
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ hw h
    · exact
        hy
          (.inr (by
            rw [hB, connectedComponentIn_eq h, ← connectedComponentIn_eq hw]
            exact mem_connectedComponentIn hyQ))
  have kB : IsCompact (Q' ∪ B) :=
    Metric.isCompact_of_isClosed_isBounded cB (hZb.subset (union_subset h1 hBZ))
  have hsW : Q' ∪ B ⊆ f '' W := (union_subset h1 hBZ).trans h2
  set ψ := Function.invFunOn f W with hψ
  have ψf : ∀ w ∈ W, ψ (f w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  have kG : IsCompact (ψ '' (Q' ∪ B)) :=
    kB.image_of_continuousOn ((inv_holo hf hi hW).continuousOn.mono hsW)
  set G := W ∩ f ⁻¹' B with hG
  have oG : IsOpen G := hf.continuousOn.isOpen_inter_preimage hW oB
  have e1 : ψ '' (Q' ∪ B) = Q ∪ G := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hsW hy
      rw [ψf w hw]
      rcases hy with ⟨w', hw', e⟩ | hy
      · left; rwa [← hi (hQW hw') hw e]
      · exact .inr ⟨hw, hy⟩
    · rintro (h | h)
      · exact ⟨f w, .inl ⟨w, h, rfl⟩, ψf w (hQW h)⟩
      · exact ⟨f w, .inr h.2, ψf w h.1⟩
  rw [e1] at kG
  have hGQ : G ⊆ Qᶜ := fun w hw h => connectedComponentIn_subset _ _ hw.2 ⟨w, h, rfl⟩
  obtain ⟨w₀, hw₀, e₀⟩ := h2 (hBZ hxB)
  have hw₀B : w₀ ∈ f ⁻¹' B := by
    rw [mem_preimage, e₀]
    exact hxB
  have h3 :=
    hQf.subset_left_of_subset_union oG kG.isClosed.isOpen_compl
      (disjoint_left.2 fun w h h' => h' (.inr h))
      (fun w hw => by
        by_cases h : w ∈ G
        exacts [.inl h, .inr fun h' => h'.elim hw h])
      ⟨w₀, hGQ ⟨hw₀, hw₀B⟩, hw₀, hw₀B⟩
  have h4 : (univ : Set ℂ) ⊆ Q ∪ G := fun w _ => by
    by_cases h : w ∈ Q
    exacts [.inl h, .inr (h3 h)]
  exact NormedSpace.unbounded_univ ℂ ℂ (kG.isBounded.subset h4)

/-! ## 2. Constants for the funnels -/

/-- distance from the unit circle, seen from a point of a hole -/
lemma outer_far (K ρ : ℝ) (hK : 0 < K) (hρ : ρ < 1) :
    ∃ R < 1,
      ∀ (𝒦 : Set ℂ) (h : ℝ) (P : ℂ → ℂ),
        AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h →
          (∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n) →
            IsCompact 𝒦 →
              𝒦 ⊆ ball 0 1 →
                1 / K ≤ h →
                  ∀ x ∈ 𝒦, ‖x‖ ≤ ρ → ∀ y, ‖y‖ < 1 → y ∉ P '' S (h / 2) → ‖y‖ ≤ R :=
  by
  set t := 1 / (4 * K) with ht
  have t0 : 0 < t := by positivity
  set r := 1 / (1 + Real.exp (-(2 * π / t))) with hr
  have e0 := Real.exp_pos (-(2 * π / t))
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  obtain ⟨R, R1, hR⟩ := norm_le_of_dd (R := ρ) (S := Real.log ((1 + r) / (1 - r))) hρ
  refine ⟨R, R1, fun 𝒦 h P B hi hk hks hh x hx hxρ y hy hyP => hR x y hxρ hy ?_⟩
  have hx1 := mem_ball1.1 (hks hx)
  have hx' := norm_neg_lt hx1
  have hth : t < h / 2 :=
    by
    have : t = 1 / K / 4 := by rw [ht]; field_simp
    have h2 : 0 < 1 / K := by positivity
    linarith
  have hh0 := B.h_pos
  have B' := af_mob B hks hx1
  have Pn : ∀ z ∈ S h, ‖P z‖ < 1 := fun z hz => mem_ball1.1 (B.maps hz).1
  have h1 :=
    outer_dist B'
      (fun z hz w hw e =>
        hi z hz w hw
          (by
            have := congrArg (mob x) e
            rwa [mob_neg_mob hx1 (Pn z (S_mono (by linarith) hz)),
              mob_neg_mob hx1 (Pn w (S_mono (by linarith) hw))] at this))
      (hk.image_of_continuousOn ((differentiableOn_mob hx').continuousOn.mono hks))
      (by rintro _ ⟨w, hw, rfl⟩; exact mapsTo_mob hx' (hks hw)) ⟨x, hx, by simp [mob]⟩ t0
      hth (norm_mob_lt hx' hy)
      (by
        rintro ⟨z, hz, e⟩
        have := congrArg (mob x) e
        rw [mob_neg_mob hx1 (Pn z (S_mono (by linarith) hz)), mob_neg_mob hx1 hy] at this
        exact hyP ⟨z, S_mono hth.le hz, this⟩)
  have hm := norm_mob_lt hx' hy
  rw [dd_mob, dd, pd_zero]
  refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma strip_inj {P : ℂ → ℂ} {h : ℝ}
    (hi : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ n : ℤ, w = z + n) : InjOn P (Rc h) :=
  fun z hz w hw e => by
  obtain ⟨n, hn⟩ := hi z hz.2 w hw.2 e
  have h1 := congrArg Complex.re hn
  simp at h1
  have h2 := hz.1; have h3 := hw.1
  simp only [mem_preimage, mem_Ioo] at h2 h3
  have a1 : (n : ℝ) < 1 := by linarith
  have a2 : (-1 : ℝ) < n := by linarith
  have a3 : n < 1 := by exact_mod_cast a1
  have a4 : -1 < n := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn.symm

lemma exists_far_pair {A : Set ℂ} {δ : ℝ} (h0 : 0 < δ) (hd : δ ≤ diam A) :
    ∃ x ∈ A, ∃ y ∈ A, δ / 2 < ‖x - y‖ :=
  by
  by_contra! h
  have :=
    Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy =>
      (dist_eq_norm x y).trans_le (h x hx y hy)
  linarith

namespace Bd
variable {q : ℕ} [NeZero q] {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ}
  {h₀ : ℝ} {P₀ p : ℂ → ℂ} (H : Bd Y h P h₀ P₀ p) (hR : Annul.ExtRiemann)
include H hR

omit hR in
lemma ycpt : IsCompact (⋃ j, Y j) := isCompact_iUnion H.holes.compact
omit hR in
lemma ysub : (⋃ j, Y j) ⊆ ball 0 1 := iUnion_subset H.holes.sub
omit hR in
lemma ycont (j : ZMod q) : Cont (Y j) :=
  ⟨H.holes.compact j, H.holes.conn j, H.holes.full j, H.holes.nontriv j⟩

omit hR in
lemma hole_far {δ K : ℝ} (hK : 0 < K) (hh : ∀ j, 1 / K ≤ h j) {j : ZMod q}
    (hδ : δ ≤ diam (Y j)) {x y : ℂ} (hx : x ∈ Y j) (hy : y ∉ Fn Y h P h₀ P₀ (some j)) :
    1 / 2 * Real.exp (-(2 * π / (1 / (4 * K)))) * δ ≤ ‖y - x‖ :=
  by
  have h2 : 0 < 1 / K := by positivity
  have h3 : 1 / (4 * K) = 1 / K / 4 := by field_simp
  have h1 :=
    hole_dist (H.inner j) (t := 1 / (4 * K)) (by positivity) (by have := hh j; linarith) hx
      fun h4 => hy (D_mono (by have := hh j; linarith) h4)
  exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans h1

lemma hole_nhd (j : ZMod q) : IsOpen (Y j ∪ (ball 0 1 \ ⋃ j, Y j)) :=
  by
  have h1 := (H.fn_open hR (some j)).union H.holes.isOpen
  convert h1 using 1
  refine
    Subset.antisymm (union_subset_union_left _ subset_union_left)
      (union_subset (union_subset subset_union_left ?_) subset_union_right)
  rintro _ ⟨z, hz, rfl⟩; exact .inr ((H.af_in hR j).maps (half_sub (H.hpos (some j)) hz))

/-- the heights are bounded above -/
lemma up {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ j, δ ≤ diam (Y j)) (e : Option (ZMod q)) :
    allh h h₀ e ≤ 104 * π / δ := by
  have A := (H.sys hR).af e
  have hh := H.hpos e
  have hs : S (allh h h₀ e / 2) ⊆ S (allh h h₀ e) := half_sub hh
  have key :
    ∃ x y : ℂ,
      ‖x‖ < 1 ∧
        ‖y‖ < 1 ∧
          δ / 2 < ‖x - y‖ ∧
            ∀ t ∈ Ioo 0 (allh h h₀ e / 2),
              wind (cv (allP P P₀ e) t) x ≠ 0 ∧ wind (cv (allP P P₀ e) t) y ≠ 0 :=
    by
    rcases e with _ | j
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_far_pair hδ0 (hδ 0)
      have hw : ∀ x ∈ Y 0, ∀ t ∈ Ioo 0 (h₀ / 2), wind (cv P₀ t) x ≠ 0 := fun x hx t ht =>
        by
        obtain ⟨M, m1, m2, m3⟩ :=
          outer_log (H.af_out hR) H.outer.inj H.ycpt H.ysub (mem_iUnion.2 ⟨0, hx⟩)
        have ht' : t ∈ Ioo 0 h₀ := ⟨ht.1, by linarith [ht.1, ht.2]⟩
        have e1 : wind (cv P₀ t) x = 1 :=
          wind_of (n := 1) (L := fun s : ℝ => M (s + t * I)) (cv_cont m1 ht').continuousOn
            (fun s _ => m2 _ (line_mem ht' s))
            (by
              have := m3 _ (line_mem ht' 0)
              rw [show ((1 : ℝ) : ℂ) + t * I = ((0 : ℝ) : ℂ) + t * I + 1 by push_cast; ring,
                this];
              ring)
        rw [e1]; exact one_ne_zero
      exact
        ⟨x, y, mem_ball1.1 (H.holes.sub 0 hx), mem_ball1.1 (H.holes.sub 0 hy), hxy,
          fun t ht => ⟨hw x hx t ht, hw y hy t ht⟩⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_far_pair hδ0 (hδ j)
      have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, A.maps (Funnel.mid_mem hh)⟩
      have C := FunnelFacts.AC_of (H.inner j) H.holes.isOpen ⟨hne, H.holes.preconn hR⟩
      obtain ⟨φ, Θ, X⟩ :=
        hR _ (H.holes.compact j) (H.holes.conn j) (H.holes.full j) (H.holes.nontriv j)
      have hd : Disjoint (Y j) (ball 0 1 \ ⋃ j, Y j) :=
        disjoint_left.2 fun x h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)
      have hw : ∀ x ∈ Y j, ∀ t ∈ Ioo 0 (h j / 2), wind (cv (P j) t) x ≠ 0 :=
        fun x hx t ht =>
        by
        rw [AC_wind C X hd (H.hole_nhd hR j) hx ⟨ht.1, by linarith [ht.1, ht.2]⟩]
        norm_num
      exact
        ⟨x, y, mem_ball1.1 (H.holes.sub j hx), mem_ball1.1 (H.holes.sub j hy), hxy,
          fun t ht => ⟨hw x hx t ht, hw y hy t ht⟩⟩
  obtain ⟨x, y, hx, hy, hxy, hw⟩ := key
  have h1 :=
    ring_up (half_pos hh) (A.diff.mono hs) (fun z hz => (A.maps (hs hz)).1)
      (fun z hz => A.period z (hs hz))
      (strip_inj fun z hz w hw e' => (CoreA.embed (H.sys hR) hz hw e').2) hx hy
      (fun e' => by rw [e', sub_self, norm_zero] at hxy; linarith) hw
  have h2 : 26 * π / ‖x - y‖ ≤ 26 * π / (δ / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hxy.le
  have h3 : 26 * π / (δ / 2) = 104 * π / δ / 2 := by field_simp; ring
  linarith

end Bd

/-- **[Blueprint, 7.9]** points in no funnel are far from the boundary -/
lemma exists_far (K ρ δ : ℝ) (hK : 0 < K) (hρ : ρ < 1) (hδ : 0 < δ) :
    ∃ c > 0,
      ∀ (q : ℕ) [NeZero q] (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ)
        (h₀ : ℝ) (P₀ p : ℂ → ℂ),
        Annul.ExtRiemann →
          Bd Y h P h₀ P₀ p →
            (∀ j, 1 / K ≤ h j) →
              1 / K ≤ h₀ →
                (∀ j, δ ≤ diam (Y j)) →
                  (∀ j, ∀ x ∈ Y j, ‖x‖ ≤ ρ) →
                    ∀ a,
                      ‖a‖ < 1 →
                        (∀ e, a ∉ Fn Y h P h₀ P₀ e) → ball a c ⊆ ball 0 1 \ ⋃ j, Y j :=
  by
  obtain ⟨R, R1, hR'⟩ := outer_far K ρ hK hρ
  refine
    ⟨min (1 - R) (1 / 2 * Real.exp (-(2 * π / (1 / (4 * K)))) * δ),
      lt_min (by linarith) (by positivity),
      fun q _ Y h P h₀ P₀ p hR H hh hh₀ hd hx a ha hO b hb => ?_⟩
  rw [mem_ball, dist_eq_norm] at hb
  have b1 := hb.trans_le (min_le_left _ _)
  have b2 := hb.trans_le (min_le_right _ _)
  obtain ⟨x, hx0⟩ := (H.holes.conn 0).nonempty
  have a1 :=
    hR' _ _ _ (H.af_out hR) H.outer.inj H.ycpt H.ysub hh₀ x (mem_iUnion.2 ⟨0, hx0⟩)
      (hx 0 x hx0) a ha (hO none)
  refine ⟨mem_ball1.2 ?_, fun h1 => ?_⟩
  · have := norm_sub_norm_le b a; linarith
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    have := H.hole_far hK hh (hd j) hj (hO (some j))
    rw [norm_sub_rev] at this; linarith

end MLC.Pt
