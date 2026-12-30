/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnM
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The lift of a homeomorphism by a map of degree two

`notes-review/AL-blueprint-B.md`, T14, part 2.

* `ho_lift`: a proper open map `F : U' → U` of degree two is lifted by a homeomorphism `Θ'` of
  `U'` onto the plane with `Θ'² + d = Θ ∘ F`, if a branch `B` is given near a connected set `Y`
  through the critical point; and `Θ' = B` near `Y`.

The square root exists on the punctured disk by the homotopy lifting property, for the contraction
to a neighborhood of the critical point. It is onto, since its image is closed (`F` is proper) and
open; it is injective by counting: `w` and `-w`
have preimages, and `F` has at most two.
-/

public section

open Set Filter Topology Complex Metric Function

namespace MLC.Pn
open MLC.CanonProof

/-- three points in a set of at most two -/
lemma three_two {S : Set ℂ} (h : S.encard ≤ 2) {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False :=
  by
  have e : ({ a, b, c } : Set ℂ).encard = 3 := encard_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩
  have :=
    (encard_le_encard
          (show ({ a, b, c } : Set ℂ) ⊆ S by
            rintro x (rfl | rfl | rfl) <;> assumption)).trans
      h
  rw [e] at this; exact absurd this (by decide)

/-- **The square root on the punctured disk.** -/
theorem sqrt_ex {U' N : Set ℂ} {Ω G B : ℂ → ℂ} {x d : ℂ} (M : Ho U' Ω)
    (hG : ContinuousOn G U') (hx : x ∈ N) (hN : IsOpen N) (hNU : N ⊆ U')
    (hB : ContinuousOn B N) (hs : ∀ z ∈ N, f d (B z) = G z)
    (hz : ∀ z ∈ U', G z = d → z = x) :
    ∃ T : ℂ → ℂ, ContinuousOn T (U' \ { x }) ∧ ∀ z ∈ U' \ { x }, f d (T z) = G z :=
  by
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  have hxU := hNU hx
  obtain ⟨δ, d1, d2⟩ : ∃ δ > 0, ∀ w, ‖w‖ < δ → Λ (Ω x + w) ∈ N :=
    by
    have : (fun w => Λ (Ω x + w)) ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
      by
      refine
        (l1.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
          (hN.mem_nhds ?_)
      simpa [l3 x hxU] using hx
    obtain ⟨δ, d1, d2⟩ := Metric.mem_nhds_iff.1 this
    exact
      ⟨δ, d1, fun w hw => d2 (mem_ball_zero_iff.2 hw)⟩
        -- the contraction
  let A := ↥(U' \ { x })
  let sc : unitInterval × A → ℝ := fun q => q.1 + (1 - q.1) * (δ / (1 + ‖Ω q.2 - Ω x‖))
  have pos1 : ∀ w : ℂ, 0 < 1 + ‖w‖ := fun w => by positivity
  have cΩ : Continuous fun q : A => Ω q :=
    continuousOn_iff_continuous_domRestrict.1 (M.cont.mono sdiff_subset)
  have csc : Continuous sc :=
    by
    have h1 : Continuous fun q : unitInterval × A => ‖Ω q.2 - Ω x‖ :=
      ((cΩ.comp continuous_snd).sub continuous_const).norm
    exact
      (continuous_subtypeVal.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_const.div (continuous_const.add h1) fun q => (pos1 _).ne'))
  have sc0 : ∀ q, 0 < sc q := fun q =>
    by
    have h1 := q.1.property.1; have h2 := q.1.property.2
    have h3 : 0 < δ / (1 + ‖Ω q.2 - Ω x‖) := div_pos d1 (pos1 _)
    rcases h1.eq_or_lt with h | h
    · change 0 < (q.1 : ℝ) + (1 - q.1) * _; rw [← h]; linarith
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith) h3.le)
  let σ : unitInterval × A → ℂ := fun q => Λ (Ω x + sc q * (Ω q.2 - Ω x))
  have cσ : Continuous σ :=
    l1.comp
      (continuous_const.add
        ((continuous_ofReal.comp csc).mul ((cΩ.comp continuous_snd).sub continuous_const)))
  have hΩ : ∀ q : A, Ω q - Ω x ≠ 0 :=
      fun q h => q.property.2 (M.inj q.property.1 hxU (sub_eq_zero.1 h))
  have σU : ∀ q, σ q ∈ U' := fun q => (l2 _).1
  have σx : ∀ q, σ q ≠ x := fun q h =>
    by
    have h1 : Ω (σ q) = Ω x := by rw [h]
    rw [(l2 _).2, add_eq_left] at h1
    exact mul_ne_zero (ofReal_ne_zero.2 (sc0 q).ne') (hΩ q.2) h1
  have σ1 : ∀ q, σ (1, q) = q := fun q => by simp [σ, sc, l3 q q.property.1]
  have σ0 : ∀ q, σ (0, q) ∈ N := fun q =>
    by
    refine d2 _ ?_
    have : sc (0, q) = δ / (1 + ‖Ω q - Ω x‖) := by simp [sc]
    rw [this, norm_mul, norm_real, Real.norm_of_nonneg (div_pos d1 (pos1 _)).le,
      div_mul_eq_mul_div, div_lt_iff₀ (pos1 _)]
    nlinarith
  have hne : ∀ q, G (σ q) ∈ ({ d }ᶜ : Set ℂ) := fun q h => σx q (hz _ (σU q) h)
  have cov := (FinOrb.isCoveringMapOn_f d).isCoveringMap_restrictPreimage
  let H : C(unitInterval × A, ({ d }ᶜ : Set ℂ)) :=
    ⟨fun q => ⟨G (σ q), hne q⟩, (hG.comp_continuous cσ σU).subtype_mk hne⟩
  have hb : ∀ q : A, B (σ (0, q)) ∈ f d ⁻¹' ({ d }ᶜ : Set ℂ) := fun q => by
    rw [mem_preimage, hs _ (σ0 q)]; exact hne _
  let b : C(A, f d ⁻¹' { d }ᶜ) :=
    ⟨fun q => ⟨B (σ (0, q)), hb q⟩,
      (hB.comp_continuous (cσ.comp (by fun_prop)) σ0).subtype_mk hb⟩
  have h0 : ∀ q, H (0, q) = ({ d }ᶜ : Set ℂ).restrictPreimage (f d) (b q) := fun q =>
    Subtype.ext (hs _ (σ0 q)).symm
  let L := cov.liftHomotopy H b h0
  have hL : ∀ q, f d (L q) = G (σ q) := fun q =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H b h0) q)
  classical
  refine ⟨fun z => if h : z ∈ U' \ { x } then (L (1, ⟨z, h⟩) : ℂ) else 0, ?_, fun z h => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : A => (L (1, q) : ℂ) :=
      continuous_subtypeVal.comp (L.continuous.comp (by fun_prop))
    exact this.congr fun q => by simp only [domRestrict_apply]; rw [dite_eq_left q.property]
  · beta_reduce; rw [dite_eq_left h, hL, σ1]

/-- **The lift.** -/
theorem ho_lift {U U' Y N : Set ℂ} {Θ F B : ℂ → ℂ} {x d : ℂ} (hU' : ∃ ψ a, Unif ψ U' a)
    (M : Ho U Θ) (cF : ContinuousOn F U') (mF : MapsTo F U' U) (oF : ∀ O ⊆ U', IsOpen O → IsOpen
    (F '' O)) (two : ∀ w, {z ∈ U' | F z = w}.encard ≤ 2)
    (pF : ∀ A, IsCompact A → A ⊆ U → IsCompact (U' ∩ F ⁻¹' A)) (hN : IsOpen N) (hNU : N ⊆ U')
        (hY : IsPreconnected Y) (hYN : Y ⊆ N) (hB : ContinuousOn B N) (oB : ∀ O ⊆ N,
        IsOpen O → IsOpen (B '' O)) (hs : ∀ z ∈ N, f d (B z) = Θ (F z))
    (hx : x ∈ Y) (hx0 : B x = 0) : ∃ (T : ℂ → ℂ) (O : Set ℂ), Ho U' T ∧ (∀ z ∈ U', f d (T z) =
        Θ (F z)) ∧ IsOpen O ∧ Y ⊆ O ∧ O ⊆ N ∧ EqOn T B O := by
  obtain ⟨Ω, MΩ⟩ := ho_unif hU'
  have oU := MΩ.ou
  have hxN := hYN hx
  have hxU := hNU hxN
  have gx : Θ (F x) = d := by rw [← hs x hxN, hx0]; simp [f]
  have cG : ContinuousOn (fun z => Θ (F z)) U' := M.cont.comp cF mF
  have F_eq : ∀ {z w}, z ∈ U' → w ∈ U' → Θ (F z) = Θ (F w) → F z = F w := fun hz hw h => M.inj (mF
      hz) (mF hw) h
  -- the critical value has one preimage
  have uz : ∀ z ∈ U', Θ (F z) = d → z = x := fun z hz h => by
    by_contra hne
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation hne
    have k1 : B '' (O' ∩ N) ∈ 𝓝 (0 : ℂ) := (oB _ inter_subset_right (o2.inter hN)).mem_nhds ⟨x,
        ⟨o4, hxN⟩, hx0⟩
    have k2 : Θ '' (F '' (O ∩ U')) ∈ 𝓝 d := (M.opn _ (by rintro _ ⟨y, hy, rfl⟩; exact mF hy.2)
        (oF _ inter_subset_right (o1.inter oU))).mem_nhds ⟨F z, ⟨z, ⟨o3, hz⟩, rfl⟩, h⟩
    have t1 : Tendsto (fun w : ℂ => -w) (𝓝[≠] 0) (𝓝 0) :=
      by simpa using ((continuous_neg (G := ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun w : ℂ => f d w) (𝓝[≠] 0) (𝓝 d) := by
      have := (((CoverFacts.f_cont d)).tendsto 0).mono_left (nhdsWithin_le_nhds (s :=
          {0}ᶜ)); rwa [show f d 0 = d by simp [f]] at this
    obtain ⟨w, ⟨⟨b, hb, e1⟩, ⟨b', hb', e2⟩, ⟨_, ⟨y, hy, rfl⟩, e3⟩⟩, hw⟩ := ((show ∀ᶠ w in 𝓝[≠]
        (0 : ℂ), w ∈ B '' (O' ∩ N) from mem_nhdsWithin_of_mem_nhds k1).and ((t1.eventually k1).and
        (t2.eventually k2)) |>.and (show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ({0}ᶜ : Set ℂ)
        from self_mem_nhdsWithin)).exists
    have hw : w ≠ 0 := hw
    have g1 : Θ (F b) = f d w := by rw [← hs b hb.2]; exact congrArg (f d) e1
    have g2 : Θ (F b') = f d w := by rw [← hs b' hb'.2, e2]; simp [f]
    have e3 : Θ (F y) = f d w := e3
    have hbb : b ≠ b' := fun h => by
      have : w = -w := by rw [← e2, ← h]; exact e1.symm
      exact hw (self_eq_neg.1 this)
    exact three_two (two (F y)) (a := b) (b := b') (c := y) ⟨hNU hb.2, F_eq (hNU hb.2)
        hy.2 (g1.trans e3.symm)⟩ ⟨hNU hb'.2, F_eq (hNU hb'.2) hy.2 (g2.trans e3.symm)⟩ ⟨hy.2, rfl⟩
        hbb
      (fun h => disjoint_left.1 o5 hy.1 (h ▸ hb.1)) fun h => disjoint_left.1 o5 hy.1 (h ▸ hb'.1)
  obtain ⟨T₀, t1, t2⟩ := sqrt_ex (G := fun z => Θ (F z)) MΩ cG hxN hN hNU hB hs uz
  -- on the whole disk
  obtain ⟨T₁, c1, s1⟩ : ∃ T₁ : ℂ → ℂ, ContinuousOn T₁ U' ∧ ∀ z ∈ U', f d (T₁ z) = Θ (F z) := by
    classical
    have e0 : ∀ z ∈ U' \ {x}, (if z = x then 0 else T₀ z) = T₀ z := fun z hz => ite_eq_right hz.2
    have hs1 : ∀ z ∈ U', f d (if z = x then 0 else T₀ z) = Θ (F z) := fun z hz => by
      by_cases h : z = x
      · rw [ite_eq_left h, h, gx]; simp [f]
      · rw [ite_eq_right h]; exact t2 z ⟨hz, h⟩
    refine ⟨fun z => if z = x then 0 else T₀ z, fun z hz => ?_, hs1⟩
    by_cases h : z = x
    · subst h
      rw [ContinuousWithinAt, ite_eq_left rfl, tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun y => Real.sqrt ‖Θ (F y) - d‖) (𝓝[U'] z) (𝓝 0) := by
        have := ((cG z hz).sub (continuousWithinAt_const (b := d))).norm.sqrt
        simp only [ContinuousWithinAt, Pi.sub_apply, gx, sub_self, norm_zero, Real.sqrt_zero]
            at this; exact this
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← hs1 y hy]; generalize (if y = z then (0 : ℂ) else T₀ y) = u; simp [f]
    · have h1 : ContinuousOn (fun z => if z = x then 0 else T₀ z) (U' \ {x}) := t1.congr e0
      exact (h1.continuousAt ((oU.sdiff isClosed_singleton).mem_nhds ⟨hz, h⟩)).continuousWithinAt
  -- the sign
  obtain ⟨T, cT, sT, N', n1, n2, n3, n4⟩ : ∃ T : ℂ → ℂ, ContinuousOn T U' ∧ (∀ z ∈ U', f d (T z) =
      Θ (F z)) ∧ ∃ N', IsOpen N' ∧ Y ⊆ N' ∧ N' ⊆ N ∧ EqOn T B N' := by
    set N' := connectedComponentIn N x with hN'
    have n1 : IsOpen N' := hN.connectedComponentIn
    have n2 : Y ⊆ N' := hY.subset_connectedComponentIn hx hYN
    have n3 : N' ⊆ N := connectedComponentIn_subset _ _
    have pc := Short.isPreconnected_sdiff_singleton n1 isPreconnected_connectedComponentIn x
    have sq : ∀ z ∈ N', T₁ z ^ 2 = B z ^ 2 := fun z hz => by
      have := (s1 z (hNU (n3 hz))).trans (hs z (n3 hz)).symm
      simpa [f] using this
    have zx : T₁ x = 0 := by have := sq x (n2 hx); rwa [hx0, zero_pow two_ne_zero, sq_eq_zero_iff]
        at this
    rcases pc.eq_or_eq_neg_of_sq_eq (f := T₁) (g := B) (c1.mono fun z hz => hNU (n3 hz.1))
        (hB.mono fun z hz => n3 hz.1) (fun z hz => sq z hz.1) (fun {z} hz h => hz.2 (uz z (hNU (n3
        hz.1)) (by rw [← hs z (n3 hz.1), h]; simp [f]))) with h | h
    · refine ⟨T₁, c1, s1, N', n1, n2, n3, fun z hz => ?_⟩
      by_cases e : z = x
      · rw [e, zx, hx0]
      · exact h ⟨hz, e⟩
    · refine ⟨fun z => -T₁ z, c1.neg, fun z hz => by rw [← s1 z hz]; simp [f], N', n1, n2, n3,
        fun z hz => ?_⟩
      by_cases e : z = x
      · simp only [e, zx, hx0, neg_zero]
      · have := h ⟨hz, e⟩; simp only [this, Pi.neg_apply, neg_neg]
  have Tx : T x = 0 := (n4 (n2 hx)).trans hx0
  have T0 : ∀ z ∈ U', T z = 0 → z = x := fun z hz h => uz z hz (by rw [← sT z hz, h]; simp [f])
  -- `T` is proper
  have pT : ∀ A : Set ℂ, IsCompact A → IsCompact (U' ∩ T ⁻¹' A) := fun A hA => by
    obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
    have h1 := pF (Λ '' (f d '' A)) ((hA.image (CoverFacts.f_cont d)).image l1)
        (by rintro _ ⟨w, -, rfl⟩; exact (l2 w).1)
    have h2 : U' ∩ T ⁻¹' A = (U' ∩ F ⁻¹' (Λ '' (f d '' A))) ∩ T ⁻¹' A := by
      refine Subset.antisymm (fun z hz => ⟨⟨hz.1, _, ⟨_, hz.2, rfl⟩, by rw [sT z hz.1,
          l3 _ (mF hz.1)]⟩, hz.2⟩) fun z hz => ⟨hz.1.1, hz.2⟩
    rw [h2]
    exact h1.of_isClosed_subset ((cT.mono inter_subset_left).preimage_isClosed_of_isClosed
        h1.isClosed hA.isClosed) inter_subset_left
  have clT : ∀ O, IsOpen O → IsClosed (T '' (U' \ O)) := fun O hO => by
    refine isClosed_of_closure_subset fun w hw => ?_
    have h1 : IsCompact (T '' (U' \ O) ∩ closedBall w 1) := by
      have : T '' (U' \ O) ∩ closedBall w 1 = T '' ((U' ∩ T ⁻¹' closedBall w 1) \ O) := by
        ext v; constructor
        · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨z, ⟨⟨hz.1, h⟩, hz.2⟩, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, ⟨hz.1.1, hz.2⟩, rfl⟩, hz.1.2⟩
      rw [this]
      exact ((pT _ (isCompact_closedBall w 1)).diff hO).image_of_continuousOn (cT.mono fun z hz =>
          hz.1.1)
    refine (h1.isClosed.closure_subset ?_).1
    rw [inter_comm]
    exact closure_mono (inter_subset_inter_left _ ball_subset_closedBall)
        (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hw⟩)
  -- `T` is onto
  have opT : IsOpen (T '' (U' \ {x})) := isOpen_iff_mem_nhds.2 fun w => by
    rintro ⟨z, hz, rfl⟩
    have w0 : T z ≠ 0 := fun h => hz.2 (T0 z hz.1 h)
    set W := ball (T z) ‖T z‖ with hW
    have iW : ∀ u ∈ W, ∀ v ∈ W, f d u = f d v → u = v := fun u hu v hv h => by
      have h1 : u ^ 2 = v ^ 2 := by simpa [f] using h
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h2 => ?_
      rw [hW, mem_ball_iff_norm] at hu hv
      have h3 : T z + T z = -(u - T z) - (v - T z) := by rw [h2]; ring
      have h4 := congrArg norm h3
      have h5 := (norm_sub_le (-(u - T z)) (v - T z))
      rw [← h4, norm_neg, ← two_mul, norm_mul] at h5
      norm_num at h5; linarith
    have o1 : IsOpen ((U' \ {x}) ∩ T ⁻¹' W) := (cT.mono sdiff_subset).isOpen_inter_preimage
        (oU.sdiff isClosed_singleton) isOpen_ball
    have o2 : IsOpen (Θ '' (F '' ((U' \ {x}) ∩ T ⁻¹' W))) := M.opn _ (by
        rintro _ ⟨y, hy, rfl⟩; exact mF hy.1.1) (oF _ (fun y hy => hy.1.1) o1)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (norm_pos_iff.2 w0)), (o2.preimage
        (CoverFacts.f_cont d)).mem_nhds (show f d (T z) ∈ Θ '' (F '' ((U' \ {x}) ∩ T ⁻¹' W))
        from ⟨F z, ⟨z, ⟨hz, show T z ∈ W from mem_ball_self (norm_pos_iff.2 w0)⟩, rfl⟩,
        (sT z hz.1).symm⟩)] with v v1 v2
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := v2
    exact ⟨y, hy.1, iW _ hy.2 _ v1 ((sT y hy.1.1).trans e)⟩
  have clT' : IsClosed (T '' U') := by have := clT ∅ isOpen_empty; rwa [sdiff_empty] at this
  have sur : T '' U' = univ := by
    have pc : IsPreconnected ({0}ᶜ : Set ℂ) := by
      have := Short.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ (0 : ℂ)
      rwa [← compl_eq_univ_sdiff] at this
    obtain ⟨y, hy⟩ : (U' \ {x}).Nonempty := by
      obtain ⟨Λ, -, l2, -⟩ := MΩ.exists_inv
      refine ⟨Λ (Ω x + 1), (l2 _).1, fun h => ?_⟩
      have := (l2 (Ω x + 1)).2
      rw [mem_singleton_iff.1 h] at this
      simp at this
    have h1 : ({0}ᶜ : Set ℂ) ⊆ T '' (U' \ {x}) := by
      refine pc.subset_left_of_subset_union opT clT'.isOpen_compl (disjoint_compl_right.mono_left
          (image_mono sdiff_subset)) (fun w hw => ?_) ⟨T y, fun h => hy.2 (T0 y hy.1 h),
          mem_image_of_mem T hy⟩
      by_cases h : w ∈ T '' U'
      · obtain ⟨z, hz, rfl⟩ := h
        exact .inl ⟨z, ⟨hz, fun h => hw (by rw [mem_singleton_iff.1 h]; exact Tx)⟩, rfl⟩
      · exact .inr h
    refine eq_univ_of_forall fun w => ?_
    by_cases h : w = 0
    · exact ⟨x, hxU, Tx.trans h.symm⟩
    · exact image_mono sdiff_subset (h1 h)
  have inj : InjOn T U' := fun z hz z' hz' h => by
    by_contra hne
    by_cases h0 : T z = 0
    · exact hne ((T0 z hz h0).trans (T0 z' hz' (h ▸ h0)).symm)
    obtain ⟨y, hy, e⟩ : -T z ∈ T '' U' := by rw [sur]; trivial
    have e2 : Θ (F y) = Θ (F z) := by rw [← sT y hy, e, ← sT z hz]; simp [f]
    have e3 : Θ (F z') = Θ (F z) := by rw [← sT z' hz', ← h, sT z hz]
    have h1 : T y ≠ T z := by rw [e]; exact fun h => h0 (self_eq_neg.1 h.symm)
    exact three_two (two (F z)) (a := z) (b := z') (c := y) ⟨hz, rfl⟩ ⟨hz', F_eq hz' hz e3⟩ ⟨hy,
        F_eq hy hz e2⟩ hne (fun h' => h1 (h' ▸ rfl)) fun h' => h1 (by rw [h, h'])
  refine ⟨T, N', ⟨oU, cT, inj, fun O hO ho => ?_, sur⟩, sT, n1, n2, n3, n4⟩
  have : T '' O = (T '' (U' \ O))ᶜ := by
    rw [inj.image_sdiff_subset hO, sur, ← compl_eq_univ_sdiff, compl_compl]
  rw [this]; exact (clT O ho).isOpen_compl

end MLC.Pn
