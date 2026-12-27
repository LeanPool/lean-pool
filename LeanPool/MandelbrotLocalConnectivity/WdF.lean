/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Surface
public import LeanPool.MandelbrotLocalConnectivity.WdC
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# Sequences and masses of leaves crossing an annulus

The first part of Package F of `Bounds-blueprint.md`.

* `maxLemma` (`DL-depth.md`, Lemma 3): a level where `w n * lam ^ (-n)` is maximal. `prop6Core`:
  the end of the proof of Proposition 6, for a sequence of numbers.
* `mass_le`: leaves of disjoint rectangles that contain curves of `Γ` have total mass at most the
  width of `Γ`.
* `cross`: a curve of the disk `D` of a filled annular cover from `K'` to `∂D` contains a curve
  that crosses `D ∖ K'`. So the leaves of disjoint rectangles that do this have mass `≤ W(D ∖ K')
  = 1 / h` (`mass_cross`), and
  the vertical canonical rectangles have total width `≤ 1 / h` (`sum_XV_le`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Wd
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf

/-! ## 1. Sequences -/

/-- **`DL-depth.md`, Lemma 3.** `K₁` is a level that the sequence reaches, but not at `0`. -/
theorem maxLemma {w : ℕ → ℝ} {Δ lam K₁ : ℝ} (hΔ : 0 ≤ Δ) (hw : ∀ n, 0 ≤ w n) (hg : ∀ ε > 0,
    ∀ᶠ n in atTop, w n ≤ (Δ + ε) ^ n) (hl : max 1 Δ < lam) (h0 : w 0 < K₁) (hk : ∃ k, K₁ ≤ w k) :
    ∃ n ≥ 1, K₁ ≤ w n ∧ (∀ k < n, w k ≤ w n) ∧ ∀ i ≥ 1, w (n + i) ≤ lam ^ i * w n := by
  obtain ⟨l1, l2⟩ := max_lt_iff.1 hl
  have lp : 0 < lam := one_pos.trans l1
  obtain ⟨k, hk⟩ := hk
  have hK : 0 < K₁ := (hw 0).trans_lt h0
  -- `φ n = w n / lam ^ n → 0`
  have hφ : Tendsto (fun n => w n / lam ^ n) atTop (𝓝 0) := by
    have h1 : (Δ + (lam - Δ) / 2) / lam < 1 := by rw [div_lt_one lp]; linarith
    refine squeeze_zero' (.of_forall fun n => div_nonneg (hw n) (pow_pos lp n).le)
        ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) lp.le) h1)
    filter_upwards [hg ((lam - Δ) / 2) (by linarith)] with n hn
    rw [div_pow]; exact div_le_div_of_nonneg_right hn (pow_pos lp n).le
  have hpos : 0 < w k / lam ^ k := div_pos (hK.trans_le hk) (pow_pos lp k)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually_lt_const hpos)
  classical
  -- the maximum of `φ` over `{n | K₁ ≤ w n}`
  obtain ⟨n, hn, hmax⟩ := ((Finset.range (N + k + 1)).filter fun n => K₁ ≤ w n).exists_max_image
      (fun n => w n / lam ^ n) ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩⟩
  have hnK := (Finset.mem_filter.1 hn).2
  have hall : ∀ i, K₁ ≤ w i → w i / lam ^ i ≤ w n / lam ^ n := fun i hi => by
    by_cases h : i < N + k + 1
    · exact hmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hi⟩)
    · exact (hN i (by omega)).le.trans (hmax k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        omega), hk⟩))
  refine ⟨n, Nat.one_le_iff_ne_zero.2 fun h => absurd hnK (h ▸ not_le.2 h0), hnK, fun i hi => ?_,
      fun i _ => ?_⟩
  · by_cases h : K₁ ≤ w i
    · have h1 := hall i h
      rw [div_le_div_iff₀ (pow_pos lp _) (pow_pos lp _)] at h1
      have h2 : lam ^ i ≤ lam ^ n := pow_le_pow_right₀ l1.le hi.le
      exact le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_left h2 (hw n))) (pow_pos lp n)
    · exact (not_le.1 h).le.trans hnK
  · by_cases h : K₁ ≤ w (n + i)
    · have h1 := hall _ h
      rw [div_le_div_iff₀ (pow_pos lp _) (pow_pos lp _), pow_add] at h1
      exact le_of_mul_le_mul_right (by linarith) (pow_pos lp n)
    · exact ((not_le.1 h).le.trans hnK).trans (le_mul_of_one_le_left (hw n) (one_le_pow₀ l1.le))

/-- **The end of Proposition 6.** The step is only needed at the levels of `maxLemma`. -/
theorem prop6Core {w : ℕ → ℝ} {Δ lam C K₁ : ℝ} (hΔ : 0 ≤ Δ) (hw : ∀ n, 0 ≤ w n)
    (hg : ∀ ε > 0, ∀ᶠ n in atTop, w n ≤ (Δ + ε) ^ n) (hl : max 1 Δ < lam)
    (hC : max 2 lam < C / 6) (h0 : w 0 < K₁)
    (hs :
      ∀ n ≥ 1,
        K₁ ≤ w n →
          (∀ k < n, w k ≤ w n) →
            (∀ i ≥ 1, w (n + i) ≤ lam ^ i * w n) →
              ∃ WR, w n / 6 ≤ WR ∧ C * WR ≤ max (2 * w n) (w (n + 1))) :
    ∀ n, w n < K₁ := by
  by_contra! hk
  obtain ⟨n, hn, h1, h2, h3⟩ := maxLemma hΔ hw hg hl h0 hk
  obtain ⟨WR, h4, h5⟩ := hs n hn h1 h2 h3
  have hp : 0 < w n := ((hw 0).trans_lt h0).trans_le h1
  obtain ⟨c1, c2⟩ := max_lt_iff.1 hC
  have h6 : C * (w n / 6) ≤ C * WR := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h7 := h3 1 le_rfl
  rw [pow_one] at h7
  have h8 : 2 * w n < C / 6 * w n := mul_lt_mul_of_pos_right c1 hp
  have h9 : lam * w n < C / 6 * w n := mul_lt_mul_of_pos_right c2 hp
  rcases le_max_iff.1 h5 with h | h <;> linarith

/-! ## 2. The mass of leaves -/

/-- **Leaves of disjoint rectangles that contain curves of `Γ` have total mass `≤ W(Γ)`.** `E`
need not be measurable. -/
theorem mass_le {V : Set ℂ} {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} (R : Rects V X q)
    {E : Set (Fin m × ℝ)} {Γ : Set Cv}
    (h : ∀ ℓ ∈ E, ℓ ∈ Lv X → ∀ c, Leaf (q ℓ.1) ℓ.2 c → ∃ c' ∈ Γ, Part c' c) : lm X E ≤ pw Γ := by
  refine le_pw fun ρ hρ => ?_
  have ho : ∀ a, IsOpen (q a '' Bx (X a)) := fun a => open_img (isOpen_Bx _) (R.hol a)
      (fun z hz => MLC.Koebe.deriv_ne_zero_of_injOn (isOpen_Bx _) (R.hol a) (R.inj a) hz)
      (isOpen_Bx _) Subset.rfl
  have h1 : ∀ a, volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) ≤ ∫⁻ z in q a '' Bx (X a), ρ z ^ 2 :=
      fun a => by
    refine (leaf_lower (R.hol a) (R.inj a) inter_subset_right).trans ((pw_le (ρ :=
        (q a '' Bx (X a)).indicator ρ) ⟨hρ.1.indicator (ho a).measurableSet, ?_⟩).trans (le_of_eq
        ?_))
    · rintro c ⟨x, ⟨hx, hx'⟩, hc⟩
      obtain ⟨c', h2, h3⟩ := h _ hx hx' c hc
      refine ((hρ.2 c' h2).trans (h3.len_le ρ)).trans (Cv.len_mono c fun t ht => le_of_eq ?_)
      obtain ⟨c1, c2, c3⟩ := hc
      rw [c1, c2] at ht
      rw [c3 t ht, indicator_of_mem (mem_image_of_mem _ (bx_pt hx' ht))]
    · rw [← lintegral_indicator (ho a).measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ q a '' Bx (X a) <;> simp [hz]
  calc lm X E = ∑ a, volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) := by
        rw [lm, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [(measurableEmbedding_prodMk_left
            a).map_apply, Measure.restrict_apply' measurableSet_Ioo]
    _ ≤ ∑ a, ∫⁻ z in q a '' Bx (X a), ρ z ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = ∫⁻ z in ⋃ a, q a '' Bx (X a), ρ z ^ 2 := by rw [lintegral_iUnion (fun a => (ho
        a).measurableSet) fun a b hab => R.disj a b hab, tsum_fintype]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-! ## 3. Curves that cross -/

/-- the part of a curve over `(a, b)` -/
def rest (c : Cv) {a b : ℝ} (hab : a < b) (ha : c.a ≤ a) (hb : b ≤ c.b) : Cv where
  a := a
  b := b
  γ := c.γ
  γ' := c.γ'
  X := c.X
  lt := hab
  cont := c.cont.mono (Ioo_subset_Ioo ha hb)
  cnt := c.cnt
  der t ht := c.der t ⟨⟨ha.trans_lt ht.1.1, ht.1.2.trans_le hb⟩, ht.2⟩

lemma rest_part (c : Cv) {a b : ℝ} (hab : a < b) (ha : c.a ≤ a) (hb : b ≤ c.b) :
    Part (rest c hab ha hb) c :=
  ⟨Ioo_subset_Ioo ha hb, fun _ _ => rfl⟩

section filled
variable {U 𝒦 K D K' : Set ℂ} {h : ℝ} {P ρ E : ℂ → ℂ} (F : Fl.Filled U 𝒦 K h P D K' ρ E)
include F

/-- the cover `E` of `D ∖ K'`, lifting of curves -/
lemma filled_lift {a b : ℝ} {γ : ℝ → ℂ} (hab : a < b) (hγ : ContinuousOn γ (Ioo a b))
    (hm : ∀ t ∈ Ioo a b, γ t ∈ D \ K') :
    ∃ g : ℝ → ℂ, ContinuousOn g (Ioo a b) ∧ ∀ t ∈ Ioo a b, g t ∈ S h ∧ E (g t) = γ t :=
  by
  have hρ : ∀ t ∈ Ioo a b, ρ (γ t) ∈ U \ 𝒦 := fun t ht =>
    ⟨F.maps (hm t ht).1, fun h1 => (hm t ht).2 (F.pre ▸ ⟨(hm t ht).1, h1⟩)⟩
  have hC : Convex ℝ (Ioo a b ×ℂ ({0} : Set ℝ)) :=
    ((convex_Ioo a b).affine_preimage reLm.toAffineMap).inter
      ((convex_singleton 0).affine_preimage imLm.toAffineMap)
  have hre : MapsTo re (Ioo a b ×ℂ ({0} : Set ℝ)) (Ioo a b) := fun z hz => hz.1
  have hin : ∀ t ∈ Ioo a b, (t : ℂ) ∈ Ioo a b ×ℂ ({0} : Set ℝ) := fun t ht =>
    ⟨by simpa using ht, by simp⟩
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨z₀, hz₀, e₀⟩ := F.e_onto' (hm _ ht₀).1 (hm _ ht₀).2
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    F.ac.lift _ hC (fun z => ρ (γ z.re))
      ((F.holo.continuousOn.comp hγ fun t ht => (hm t ht).1).comp continuous_re.continuousOn
        hre)
      (fun z hz => hρ _ (hre hz)) _ (hin _ ht₀) z₀ hz₀
      (by rw [← F.e_lift z₀ hz₀, e₀, ofReal_re])
  have h1 : ContinuousOn (fun t : ℝ => G t) (Ioo a b) :=
    g1.comp continuous_ofReal.continuousOn hin
  refine ⟨fun t => G t, h1, fun t ht => ⟨g2 (hin t ht), ?_⟩⟩
  refine
    Fl.lift_uniq F.d_open isPreconnected_Ioo F.holo F.imm
      (F.e_holo.continuousOn.comp h1 fun t ht => g2 (hin t ht)) hγ
      (fun t ht => (F.e_maps (g2 (hin t ht))).1) (fun t ht => ?_) ht₀ ?_ ht
  · change ρ (E (G t)) = _
    rw [F.e_lift _ (g2 (hin t ht)), g3 _ (hin t ht), ofReal_re]
  · change E (G _) = _
    rw [g4, e₀]

/--
**A curve of `D` from `K'` to `∂D` contains a curve that crosses `D ∖ K'`.** It may come back to
`K'`.
-/
theorem cross (c : Cv) (hc : In c D) (h0 : Tendsto c.γ (𝓝[>] c.a) (𝓝ˢ K'))
    (h1 : ∀ Q ⊆ D, IsCompact Q → ∀ᶠ t in 𝓝[<] c.b, c.γ t ∉ Q) :
    ∃ c', Nontriv E h c' ∧ Part c' c := by
  -- the last time in `K'`
  obtain ⟨u, hu, hub, hoff, hlow⟩ :
    ∃ u, c.a ≤ u ∧ u < c.b ∧ (∀ t ∈ Ioo u c.b, c.γ t ∉ K') ∧ Tendsto c.γ (𝓝[>] u) (𝓝ˢ K') :=
    by
    set T : Set ℝ := {t | t ∈ Ioo c.a c.b ∧ c.γ t ∈ K'} with hT
    rcases T.eq_empty_or_nonempty with hT0 | hne
    · exact
        ⟨c.a, le_rfl, c.lt, fun t ht h2 => (hT0 ▸ (⟨ht, h2⟩ : t ∈ T) : t ∈ (∅ : Set ℝ)), h0⟩
    obtain ⟨v, hv, hv'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' c.lt).1 (h1 K' F.sub F.cpt)
    have hTv : ∀ t ∈ T, t ≤ v := fun t ht => not_lt.1 fun h2 => hv' ⟨h2, ht.1.2⟩ ht.2
    have hbd : BddAbove T := ⟨v, hTv⟩
    have hs : sSup T ∈ Ioo c.a c.b :=
      by
      obtain ⟨t, ht⟩ := hne
      exact ⟨ht.1.1.trans_le (le_csSup hbd ht), (csSup_le ⟨t, ht⟩ hTv).trans_lt hv⟩
    have hcs : ContinuousAt c.γ (sSup T) := c.cont.continuousAt (Ioo_mem_nhds hs.1 hs.2)
    have hsK : c.γ (sSup T) ∈ K' :=
      F.cpt.isClosed.mem_of_frequently_of_tendsto
        ((mem_closure_iff_frequently.1 (csSup_mem_closure hne hbd)).mono fun t ht => ht.2)
        hcs.tendsto
    exact
      ⟨sSup T, hs.1.le, hs.2, fun t ht h2 =>
        not_lt.2 (le_csSup hbd ⟨⟨hs.1.trans ht.1, ht.2⟩, h2⟩) ht.1,
        (hcs.tendsto.mono_left nhdsWithin_le_nhds).mono_right (nhds_le_nhdsSet hsK)⟩
  have hD : ∀ t ∈ Ioo u c.b, c.γ t ∈ D \ K' := fun t ht =>
    ⟨hc t ⟨hu.trans_lt ht.1, ht.2⟩, hoff t ht⟩
  obtain ⟨g, g1, g2⟩ := filled_lift F hub (c.cont.mono (Ioo_subset_Ioo hu le_rfl)) hD
  refine ⟨rest c hub hu le_rfl, ⟨g, ⟨g1, g2, ?_⟩, ?_⟩, rest_part _ _ _ _⟩
  · refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hub] with t ht using hx.trans (g2 t ht).1.1
    · obtain ⟨O, o1, o2, o3⟩ := F.e_near hx
      filter_upwards [Ioo_mem_nhdsGT hub, hlow (o1.mem_nhdsSet.2 o2)] with t ht h2
      obtain ⟨z, hz, hz', hz''⟩ := o3 _ h2 (hoff t ht)
      obtain ⟨k, hk⟩ := F.e_inj z hz (g t) (g2 t ht).1 (hz''.trans (g2 t ht).2.symm)
      rw [hk]; simpa using hz'
  · refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hQ : K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ x} ⊆ D :=
        union_subset F.sub
          (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps ⟨hz.1, hz.2.trans_lt hx⟩).1)
      filter_upwards [Ioo_mem_nhdsLT hub, h1 _ hQ (dn_cpt F hx)] with t ht h2
      by_contra! h3
      exact h2 (.inr ⟨g t, ⟨(g2 t ht).1.1, h3⟩, (g2 t ht).2⟩)
    · filter_upwards [Ioo_mem_nhdsLT hub] with t ht using (g2 t ht).1.2.trans hx

/-- **Leaves that contain a curve from `K'` to `∂D` have mass `≤ W(D ∖ K') = 1 / h`.** -/
theorem mass_cross {V : Set ℂ} {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} (R : Rects V X q)
    {A : Set (Fin m × ℝ)}
    (H :
      ∀ ℓ ∈ A,
        ℓ ∈ Lv X →
          ∀ c,
            Leaf (q ℓ.1) ℓ.2 c →
              ∃ c',
                Part c' c ∧
                  In c' D ∧
                    Tendsto c'.γ (𝓝[>] c'.a) (𝓝ˢ K') ∧
                      ∀ Q ⊆ D, IsCompact Q → ∀ᶠ t in 𝓝[<] c'.b, c'.γ t ∉ Q) :
    lm X A ≤ ENNReal.ofReal (1 / h) :=
  by
  refine
    (mass_le R (Γ := {c | Nontriv E h c}) fun ℓ hℓ hℓ' c hc => ?_).trans
      (nontriv_le' F.ac.h_pos F.e_holo (fun z hz => F.e_deriv hz) F.e_per)
  obtain ⟨c', h1, h2, h3, h4⟩ := H ℓ hℓ hℓ' c hc
  obtain ⟨c'', h5, h6⟩ := cross F c' h2 h3 h4
  exact ⟨c'', h5, h6.1.trans h1.1, fun t ht => (h6.2 ht).trans (h1.2 (h6.1 ht))⟩

/--
**The vertical canonical rectangles of `D ∖ ⋃ C i`, `C i ⊆ K'`, have total width `≤ W(D ∖ K')`.**
-/
theorem sum_XV_le {p : ℕ} [NeZero p] {C : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ}
    (Q : Canon D C lw Ce) (hC : ∀ i, C i ⊆ K') : ∑ a, Q.XV a ≤ 1 / h :=
  by
  have h1 :=
    mass_cross F Q.rv (A := Lv Q.XV) fun ℓ hℓ _ c hc =>
      by
      obtain ⟨c1, c2, c3⟩ := hc
      refine ⟨c, Part.refl c, fun t ht => ?_, ?_, fun A hA hA' => ?_⟩
      · rw [c1, c2] at ht; rw [c3 t ht]; exact (Q.rv.maps _ (bx_pt hℓ ht)).1
      · rw [c1]
        intro O hO
        obtain ⟨O', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hO
        change ∀ᶠ t in 𝓝[>] (0 : ℝ), c.γ t ∈ O
        filter_upwards [Ioo_mem_nhdsGT one_pos,
          Q.v_start ℓ.1 ℓ.2 hℓ O' o1 ((hC _).trans o2)] with t ht h2
        exact o3 (by rw [c3 t ht]; exact h2)
      · rw [c2]
        filter_upwards [Ioo_mem_nhdsLT one_pos, Q.v_end ℓ.1 ℓ.2 hℓ A hA hA'] with t ht h2
        rw [c3 t ht]; exact h2
  rw [lm_Lv Q.rv.nonneg] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (one_div_pos.2 F.ac.h_pos).le).1 h1
end filled

end MLC.Wd
