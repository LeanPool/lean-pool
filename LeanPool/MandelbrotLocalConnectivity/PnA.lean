/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdC
public import LeanPool.MandelbrotLocalConnectivity.SdG
public import LeanPool.MandelbrotLocalConnectivity.TwB
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-!
# Pieces of a curve that is cut by a closed set

`notes-review/AL-blueprint-A.md`, package B5: the part without dynamics. `E` is the set of the
times at which the curve is in the closed set; `Surf.Gap E c d`: `(c, d)` is a gap of `E`.

* `gaps_finite`: if each time in `E` has a neighbourhood that contains no bad gap, there are
  finitely many bad gaps. `last_visit`: the last time in `E`; after it, the curve is free.
* `exists_gap`: each free time between two times of `E` is in a gap.
* `land_lift`: **landing.** If a curve `g` tends to a compact set near which `φ` is injective and
  open, and `φ ∘ g` converges, then `g` converges.
* `piece`: **the piece of a curve between two flowers, in the annular covers of its two ends**: it
  is given by a change of covers `T` and a curve of the strip that converges to points of the two
  lines.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Sd

/-! ## 1. Gaps -/

/-- **Finitely many bad gaps.** -/
theorem gaps_finite {E : Set ℝ} (hE : IsCompact E) {Bad : ℝ → ℝ → Prop} (h : ∀ y ∈ E, ∃ ε > 0,
    ∀ c d, Gap E c d → Bad c d → c ∈ ball y ε → d ∉ ball y ε) : {w : ℝ × ℝ | Gap E w.1 w.2 ∧ Bad
    w.1 w.2}.Finite := by
  choose! ε h1 h2 using h
  -- bad gaps have a definite length
  obtain ⟨r, hr, h3⟩ : ∃ r > 0, ∀ y ∈ E, ∃ z ∈ E, ball y r ⊆ ball z (ε z) := by
    obtain ⟨r, hr, h3⟩ := lebesgue_number_lemma_of_metric (s := E) (c := fun z : E => ball (z : ℝ)
        (ε z)) hE (fun _ => isOpen_ball) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (h1 y hy)⟩
    exact ⟨r, hr, fun y hy => by obtain ⟨z, hz⟩ := h3 y hy; exact ⟨z, z.property, hz⟩⟩
  have h4 : ∀ c d, Gap E c d → Bad c d → c + r ≤ d := fun c d hg hb => by
    by_contra! h5
    obtain ⟨z, hz, h6⟩ := h3 c hg.1
    exact h2 z hz c d hg hb (h6 (mem_ball_self hr)) (h6 (by rw [mem_ball,
        Real.dist_eq, abs_of_pos (by linarith [hg.2.2.1])]; linarith))
  obtain ⟨a, b, hab⟩ : ∃ a b, E ⊆ Icc a b := by
    obtain ⟨a, ha⟩ := hE.bddBelow; obtain ⟨b, hb⟩ := hE.bddAbove
    exact ⟨a, b, fun y hy => ⟨ha hy, hb hy⟩⟩
  refine Finite.of_finite_image (f := Prod.fst) (finite_long hr (C := Prod.fst '' {w : ℝ × ℝ | Gap
      E w.1 w.2 ∧ Bad w.1 w.2}) (a := a) (b := b) ?_ ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩; exact hab hw.1.1
  · rintro _ ⟨⟨c, d⟩, hw, rfl⟩ _ ⟨⟨c', d'⟩, hw', rfl⟩ hlt
    refine (h4 c d hw.1 hw.2).trans (le_of_not_gt fun h5 => ?_)
    exact hw.1.2.2.2 c' ⟨hlt, h5⟩ hw'.1.1
  · rintro ⟨c, d⟩ hw ⟨c', d'⟩ hw' (rfl : c = c')
    rcases lt_trichotomy d d' with h5 | h5 | h5
    · exact absurd hw.1.2.1 (hw'.1.2.2.2 d ⟨hw.1.2.2.1, h5⟩)
    · rw [h5]
    · exact absurd hw'.1.2.1 (hw.1.2.2.2 d' ⟨hw'.1.2.2.1, h5⟩)

/-- **The last visit.** -/
theorem last_visit {E : Set ℝ} (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ m ∈ E, ∀ y, m < y → y ∉ E :=
  by
  obtain ⟨m, h1, h2⟩ := hE.exists_isGreatest hne
  exact ⟨m, h1, fun y hy h => not_le.2 hy (h2 h)⟩

/-- the gap around a free time -/
theorem exists_gap {E : Set ℝ} (hE : IsCompact E) {u v y : ℝ} (hu : u ∈ E) (hv : v ∈ E)
    (h1 : u < y) (h2 : y < v) (hy : y ∉ E) :
    ∃ c d, Gap E c d ∧ y ∈ Ioo c d ∧ u ≤ c ∧ d ≤ v :=
  by
  obtain ⟨c, c1, c2⟩ :=
    (hE.inter_right (isClosed_Iic (a := y))).exists_isGreatest ⟨u, hu, h1.le⟩
  obtain ⟨d, d1, d2⟩ :=
    (hE.inter_right (isClosed_Ici (a := y))).exists_isLeast ⟨v, hv, h2.le⟩
  have h3 : c < y := lt_of_le_of_ne c1.2 fun h => hy (h ▸ c1.1)
  have h4 : y < d := lt_of_le_of_ne d1.2 fun h => hy (h ▸ d1.1)
  refine
    ⟨c, d, ⟨c1.1, d1.1, h3.trans h4, fun z hz hzE => ?_⟩, ⟨h3, h4⟩, c2 ⟨hu, h1.le⟩,
      d2 ⟨hv, h2.le⟩⟩
  rcases le_total z y with h | h
  · exact not_lt.2 (c2 ⟨hzE, h⟩) hz.1
  · exact not_lt.2 (d2 ⟨hzE, h⟩) hz.2

/-! ## 2. Landing -/

/--
**Landing.** `φ` is injective on a neighbourhood `O` of the compact set `K'`, and open there.
-/
theorem land_lift {α : Type*} {l : Filter α} [l.NeBot] {φ : ℂ → ℂ} {O K' : Set ℂ}
    (hO : IsOpen O) (hK : IsCompact K') (hKO : K' ⊆ O) (hi : InjOn φ O)
    (hφ : ContinuousOn φ O) (ho : ∀ V ⊆ O, IsOpen V → IsOpen (φ '' V)) {g : α → ℂ}
    (hg : Tendsto g l (𝓝ˢ K')) {v : ℂ} (hv : Tendsto (fun t => φ (g t)) l (𝓝 v)) :
    ∃ w ∈ K', φ w = v ∧ Tendsto g l (𝓝 w) :=
  by
  have h0 : ∀ᶠ t in l, g t ∈ O :=
    hg
      (hO.mem_nhdsSet.2 hKO)
        -- a cluster point
  obtain ⟨w, hw, h1⟩ : ∃ w ∈ K', MapClusterPt w l g :=
    by
    by_contra! h
    have h2 : ∀ w ∈ K', ∃ V, IsOpen V ∧ w ∈ V ∧ ∀ᶠ t in l, g t ∉ V := fun w hw =>
      by
      have h3 := h w hw
      rw [mapClusterPt_iff_frequently] at h3; push Not at h3
      obtain ⟨s, hs, h4⟩ := h3
      obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 hs
      exact ⟨V, v2, v3, h4.mono fun t ht h5 => ht (v1 h5)⟩
    choose! V v1 v2 v3 using h2
    obtain ⟨s, hs, h5⟩ := hK.elim_nhds_subcover V fun w hw => (v1 w hw).mem_nhds (v2 w hw)
    have h6 : ∀ᶠ t in l, g t ∈ ⋃ w ∈ s, V w :=
      hg ((isOpen_biUnion fun w hw => v1 w (hs w hw)).mem_nhdsSet.2 h5)
    have h7 : ∀ᶠ t in l, ∀ w ∈ s, g t ∉ V w :=
      (Filter.eventually_all_finset s).2 fun w hw => v3 w (hs w hw)
    obtain ⟨t, h8, h9⟩ := (h6.and h7).exists
    obtain ⟨w, hw, h10⟩ := mem_iUnion₂.1 h8
    exact h9 w hw h10
  have h2 : φ w = v :=
    by
    have h3 : MapClusterPt (φ w) l (φ ∘ g) :=
      h1.continuousAt_comp (hφ.continuousAt (hO.mem_nhds (hKO hw)))
    have h4 : (𝓝 (φ w) ⊓ 𝓝 v).NeBot := NeBot.mono h3 (inf_le_inf_left _ hv)
    exact eq_of_nhds_neBot h4
  refine ⟨w, hw, h2, tendsto_def.2 fun s hs => ?_⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 hs
  have h4 : φ '' (V ∩ O) ∈ 𝓝 v :=
    (ho _ inter_subset_right (v2.inter hO)).mem_nhds ⟨w, ⟨v3, hKO hw⟩, h2⟩
  filter_upwards [hv h4, h0] with t ⟨z, hz, hz'⟩ ht
  exact v1 (hi hz.2 ht hz' ▸ hz.1)

/-! ## 3. A piece in the annular covers of its ends -/

/-- lifts of curves -/
lemma ac_curve {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) {I : Set ℝ}
    (hI : Convex ℝ I) {δ : ℝ → ℂ} (hδ : ContinuousOn δ I) (hm : MapsTo δ I Y) {t₀ : ℝ}
    (ht : t₀ ∈ I) {z : ℂ} (hz : z ∈ S h) (h0 : P z = δ t₀) :
    ∃ κ : ℝ → ℂ,
      ContinuousOn κ I ∧ MapsTo κ I (S h) ∧ (∀ t ∈ I, P (κ t) = δ t) ∧ κ t₀ = z :=
  by
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    A.lift (re ⁻¹' I) (hI.linear_preimage reLm) (fun w => δ w.re)
      (hδ.comp continuous_re.continuousOn fun w hw => hw) (fun w hw => hm hw) (t₀ : ℂ)
      (by simpa using ht) z hz (by simpa using h0)
  exact
    ⟨fun t => G t, g1.comp continuous_ofReal.continuousOn fun t ht => by simpa using ht,
      fun t ht => g2 (by simpa using ht), fun t ht => by
      simpa using g3 (t : ℂ) (by simpa using ht), g4⟩

/-- the start of a piece -/
lemma piece_start {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) (hd : Disjoint K Y)
    (hb : Bornology.IsBounded Y) {δ : ℝ → ℂ} (hδ : ContinuousOn δ (Ioo 0 1))
    (hm : MapsTo δ (Ioo 0 1) Y) {a : ℂ} (ha : a ∈ K) (hl : Tendsto δ (𝓝[>] 0) (𝓝 a)) :
    ∃ (κ : ℝ → ℂ) (s : ℝ),
      ContinuousOn κ (Ioo 0 1) ∧
        MapsTo κ (Ioo 0 1) (S h) ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, P (κ t) = δ t) ∧ Tendsto κ (𝓝[>] 0) (𝓝 (s : ℂ)) :=
  by
  obtain ⟨β, τ, b1, b2, b3, b4, b5, b6⟩ := lift_low A hd one_pos hδ hm ha hl
  have ht : τ / 2 ∈ Ioo 0 τ := ⟨by linarith, by linarith⟩
  have hs : Ioo 0 τ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right b2
  obtain ⟨κ, k1, k2, k3, k4⟩ := ac_curve A (convex_Ioo 0 1) hδ hm (hs ht) (b4 ht) (b5 _ ht)
  have e : ∀ t ∈ Ioo 0 τ, κ t = β t :=
    A.uniq isPreconnected_Ioo (k1.mono hs) b3 (k2.mono_left hs)
      (fun t ht => by rw [k3 t (hs ht), b5 t ht]) ht k4
  have e' : κ =ᶠ[𝓝[>] 0] β := by filter_upwards [Ioo_mem_nhdsGT b1] with t ht using e t ht
  have h1 : Tendsto (fun t => (κ t).im) (𝓝[>] 0) (𝓝 0) :=
    b6.congr' (e'.mono fun t ht => by simp only [ht])
  obtain ⟨s, hs'⟩ :=
    conv A hb one_pos k1 k2 h1
      (hl.congr'
        (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (k3 t ht).symm))
  exact ⟨κ, s, k1, k2, k3, hs'⟩

/-- **A piece**: a curve in `Y` from `K₁` to `K₂`. -/
theorem piece {K₁ K₂ Y : Set ℂ} {P₁ P₂ : ℂ → ℂ} {h₁ h₂ : ℝ} (A₁ : AC K₁ Y P₁ h₁)
    (A₂ : AC K₂ Y P₂ h₂) (d₁ : Disjoint K₁ Y) (d₂ : Disjoint K₂ Y)
    (hb : Bornology.IsBounded Y) {δ : ℝ → ℂ} (hδ : ContinuousOn δ (Icc 0 1))
    (hm : MapsTo δ (Ioo 0 1) Y) (h0 : δ 0 ∈ K₁) (h1 : δ 1 ∈ K₂) :
    ∃ (T T' : ℂ → ℂ) (_ : Lift P₁ P₂ h₁ h₂ T T') (κ : ℝ → ℂ) (s t : ℝ),
      ContinuousOn κ (Ioo 0 1) ∧
        MapsTo κ (Ioo 0 1) (S h₁) ∧
          (∀ y ∈ Ioo (0 : ℝ) 1, P₁ (κ y) = δ y) ∧
            Tendsto κ (𝓝[>] 0) (𝓝 (s : ℂ)) ∧
              Tendsto (fun y => T (κ y)) (𝓝[<] 1) (𝓝 (t : ℂ)) :=
  by
  have l0 : Tendsto δ (𝓝[>] 0) (𝓝 (δ 0)) :=
    (hδ 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
  have l1 : Tendsto δ (𝓝[<] 1) (𝓝 (δ 1)) :=
    (hδ 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Icc_self))
  have hc := hδ.mono Ioo_subset_Icc_self
  obtain ⟨κ, s, k1, k2, k3, k4⟩ := piece_start A₁ d₁ hb hc hm h0 l0
  obtain ⟨μ, t, m1, m2, m3, m4⟩ :=
    piece_start A₂ d₂ hb (δ := fun y => δ (1 - y))
      (hc.comp (by fun_prop) fun y hy => flip_mem hy) (fun y hy => hm (flip_mem hy)) h1
      (l1.comp flip_lt)
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨T, T', L, hT⟩ :=
    Tw.ac_lift A₁ A₂ (k2 hh) (m2 hh) (by rw [k3 _ hh, m3 _ hh]; norm_num)
  have e : ∀ y ∈ Ioo (0 : ℝ) 1, T (κ y) = μ (1 - y) :=
    A₂.uniq isPreconnected_Ioo (L.d.continuousOn.comp k1 k2)
      (m1.comp (by fun_prop) fun y hy => flip_mem hy) (fun y hy => L.m (k2 hy))
      (fun y hy => by rw [L.c _ (k2 hy), k3 y hy, m3 _ (flip_mem hy), sub_sub_cancel]) hh
      (by rw [hT]; norm_num)
  refine ⟨T, T', L, κ, s, t, k1, k2, k3, k4, (m4.comp flip_gt).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using (e y hy).symm

end MLC.Pn
