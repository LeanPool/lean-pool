/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnI

/-!
# Star metrics

`notes-review/AL-blueprint-A.md`, package B7; `AL-proof.md`, 8.1.

* `Nar b R δ u v`: the curve `δ` over `(u, v)` crosses the rectangle of `b` at distance `< 1` from
  one of its vertical sides. `nar_width`: these curves have width at most 4; `nar_mass`: the
  leaves with such a piece at the
  time `t` have mass at most `D.m * (2 ^ t * 4)`.
* `crs_wid`: an arc between two flowers is at least as wide as a side class with a curve in common.
* **`star_metrics`: the theorem.** One set `G` of leaves, of full mass up to the leaves without a
  complete lift and a constant `massS p q N`. The pieces of the leaves of `G` that lie in a star
  belong to the arcs of the rectangles;
  for each finite set of pairs (star, arc) at one time and all weights there is a measurable `L`
  with `∫ L² ≤ ∑ w² W` and `∑ w ≤ L ℓ`, the sum over any set of pieces of the leaf `ℓ` in these
  stars.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Sd MLC.Nc MLC.Tw MLC.Pw
  MLC.StarRot MLC.Prim

/-! ## 1. Curves near the vertical sides -/
section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ}

/-- the curve `δ` over `(u, v)` crosses the rectangle near a vertical side -/
def Nar (b : Arc P h) (R : Rec (CanonProof.up P₀ h₀ b)) (δ : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∃ ω : ℝ → ℂ,
    ContinuousOn ω (Ioo u v) ∧
      (∀ s ∈ Ioo u v, ω s ∈ Qd (b.wid - 2) ∧ P b.e (R.Φ (ω s + 1)) = δ s) ∧
        Ovr ω u v ∧
          ((∀ s ∈ Ioo u v, (ω s).re < 1) ∨ ∀ s ∈ Ioo u v, b.wid - 2 - 1 < (ω s).re)

omit [NeZero p] in
lemma Nar.congr {b : Arc P h} {R : Rec (CanonProof.up P₀ h₀ b)} {δ δ' : ℝ → ℂ} {u v : ℝ}
    (H : Nar b R δ u v) (e : ∀ s ∈ Ioo u v, δ s = δ' s) : Nar b R δ' u v :=
  by
  obtain ⟨ω, w1, w2, w3⟩ := H
  exact ⟨ω, w1, fun s hs => ⟨(w2 s hs).1, (w2 s hs).2.trans (e s hs)⟩, w3⟩

variable (T : Tower p U C fs is)
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i))
include T hA

theorem nar_width (b : Arc P h) (R : Rec (CanonProof.up P₀ h₀ b)) :
    pw {c : Cv | Nar b R c.γ c.a c.b} ≤ 4 :=
  by
  have L : Lf (ft fs 0 0) (P b.e) (U 0) (h b.e) (P b.e) :=
    ⟨(hA b.e).holo.continuousOn, fun z hz => ((hA b.e).cover.1 hz).1, fun _ _ => rfl⟩
  obtain ⟨d1, d2⟩ := shQ_d T hA R L
  set W := b.wid - 2 with hW
  set B : Set ℂ := (Ioo (-1) 1 ×ℂ Ioo 0 1) ∪ (Ioo (W - 1) (W + 1) ×ℂ Ioo 0 1) with hB
  have hBm : MeasurableSet B :=
    ((isOpen_Ioo.reProdIm isOpen_Ioo).union (isOpen_Ioo.reProdIm isOpen_Ioo)).measurableSet
  set Γ : Set Cv := {g | In g (Qd W) ∧ In g B ∧ Ovr g.γ g.a g.b} with hΓ
  have h1 : pw Γ ≤ 4 :=
    by
    refine
      (pw_le (Γ := Γ) (ρ := B.indicator fun _ => 1)
            ⟨measurable_const.indicator hBm, fun c hc => ovr_len hc.2.1 hc.2.2⟩).trans
        ?_
    have e : ∀ z, (B.indicator (fun _ => (1 : ℝ≥0∞)) z) ^ 2 = B.indicator (fun _ => 1) z :=
      fun z => by by_cases hz : z ∈ B <;> simp [hz]
    simp only [e]
    rw [lintegral_indicator hBm, setLIntegral_one]
    refine (measure_union_le _ _).trans ?_
    rw [vol_Bx', vol_Bx', ← ENNReal.ofReal_mul (by norm_num), ←
      ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    rw [show ((1 : ℝ) - -1) * (1 - 0) + (W + 1 - (W - 1)) * (1 - 0) = 4 by ring]; simp
  refine (w3 (Γ' := Γ) (isOpen_Qd W) d1 (by
            convert countable_empty using 1
            exact eq_empty_of_forall_notMem fun z hz => d2 z hz.1 hz.2)
          (fun g hg => hg.1) ?_).trans
      h1
  rintro c ⟨ω, w1, w2, w3, w4⟩
  refine
    ⟨c.lift (isOpen_Qd W) d1 d2 w1 w2, ⟨fun s hs => (w2 s hs).1, fun s hs => ?_, w3⟩, c,
      ⟨rfl, rfl, fun s hs => (w2 s hs).2.symm⟩, Part.refl c⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := (w2 s hs).1
  exact w4.imp (fun h => ⟨⟨k1, h s hs⟩, k3⟩) fun h => ⟨⟨h s hs, k2⟩, k3⟩

/--
the leaves with a piece at the time `t` that is near a vertical side of the rectangle of `b`
-/
def NarL {lw : ZMod p → ℝ} {Ce : ℝ} (D : Canon (U 0) (C 0) lw Ce) (fs is : ℕ → ℂ → ℂ)
    (b : Arc P h) (R : Rec (CanonProof.up P₀ h₀ b)) (t : ℕ) : Set (Fin D.m × ℝ) :=
  {ℓ |
    ℓ ∈ Lv D.XH ∧
      ∃ γ : ℝ → ℂ,
        ContinuousOn γ (Ioo 0 1) ∧
          MapsTo γ (Ioo 0 1) (U t) ∧
            (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 t (γ y) = lp D.qh (ℓ, y)) ∧
              ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ Nar b R (fun y => ft fs 0 t (γ y)) u v}

theorem nar_mass {lw : ZMod p → ℝ} {Ce : ℝ} (D : Canon (U 0) (C 0) lw Ce) (b : Arc P h)
    (R : Rec (CanonProof.up P₀ h₀ b)) (t : ℕ) :
    lm D.XH (NarL D fs is b R t) ≤ D.m * (2 ^ t * 4) :=
  by
  have I := imm0 T t
  have one : ∀ α, volume {y | (α, y) ∈ NarL D fs is b R t} ≤ 2 ^ t * 4 := fun α =>
    by
    set G : Set Cv := {g | In g (U t) ∧ Nar b R (fun y => ft fs 0 t (g.γ y)) g.a g.b} with
      hG
    have G1 : pw G ≤ 2 ^ t * 4 :=
      by
      refine
        (w4 (d := 2 ^ t) (Γ := G) (T.opn t) (ftH T t)
              (fun w => by have := T.f_fib 0 t w; rwa [zero_add] at this) fun g hg =>
              hg.1).trans
          ?_
      push_cast
      gcongr
      refine (pw_mono ?_).trans (nar_width T hA b R)
      rintro c ⟨g, ⟨-, g2⟩, h1, h2, h3⟩
      change Nar b R c.γ c.a c.b
      rw [← h1, ← h2]
      exact g2.congr fun s hs => (h3 s hs).symm
    refine
      (leaf_lower (D.rh.hol α) (D.rh.inj α) (X := {y | (α, y) ∈ NarL D fs is b R t})
            fun y hy => hy.1).trans
        (le_trans ?_ G1)
    refine w3 (Γ' := G) (T.opn t) I.holo (by
          convert countable_empty using 1
          exact eq_empty_of_forall_notMem fun z hz => I.imm z hz.1 hz.2)
        (fun g hg => hg.1) ?_
    rintro c ⟨y, ⟨-, γ, g1, g2, g3, u, v, hu, huv, hv, hn⟩, c1, c2, c3⟩
    have hs : Ioo u v ⊆ Ioo c.a c.b := by rw [c1, c2]; exact Ioo_subset_Ioo hu hv
    have g3' : ∀ s ∈ Ioo c.a c.b, ft is 0 t (γ s) = c.γ s := fun s hs => by
      rw [c1, c2] at hs; exact (g3 s hs).trans (c3 s hs).symm
    set k : Cv :=
      c.lift (T.opn t) I.holo I.imm (g := γ) (by rwa [c1, c2]) fun s hs =>
        ⟨by rw [c1, c2] at hs; exact g2 hs, g3' s hs⟩ with
      hk
    exact
      ⟨res k u v huv hs,
        ⟨fun s hs' => by have := hs hs'; rw [c1, c2] at this; exact g2 this, hn⟩,
        res c u v huv hs, ⟨rfl, rfl, fun s hs' => (g3' s (hs hs')).symm⟩, hs, fun s _ =>
        rfl⟩
  simp only [lm, FunLike.coe_sum, Finset.sum_apply]
  calc
    _ ≤ ∑ _α : Fin D.m, (2 ^ t * 4 : ℝ≥0∞) :=
      Finset.sum_le_sum fun α _ =>
        by
        rw [(measurableEmbedding_prodMk_left α).map_apply]
        exact (Measure.restrict_apply_le _ _).trans (one α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end

/-! ## 2. Arcs and side classes -/

/-- **An arc between two different flowers is at least as wide as a side class with a curve in
common.** -/
theorem crs_wid {p : ℕ} [NeZero p] {U : Set ℂ} {C : ZMod p → Set ℂ} {h : ZMod p → ℝ}
    {P : ZMod p → ℂ → ℂ} {x : ZMod p → ℤ → ℝ} (H : Holes U C) (hA : ∀ i, Height.AnnularCover U (⋃
    j, C j) (C i) (h i) (P i))
    {e : Arc P h} (hef : e.e ≠ e.f) {δ : ℝ → ℂ} (hδ : ContinuousOn δ (Icc 0 1)) (J : e.Joins δ)
        {b : SC P h x} (B : Crs b δ) : b.e ≠ b.f ∧ b.w ≤ ENNReal.ofReal e.wid := by
  obtain ⟨h₀, P₀, Sy⟩ := Fl.exists_sys H hA
  obtain ⟨κ, s, t, k1, k2, k3, -, -, k4, k5⟩ := B
  have k4' : Tendsto (fun y => (κ y).im) (𝓝[>] 0) (𝓝 0) :=
    by simpa [comp_def] using (continuous_im.tendsto _).comp k4
  have k5' : Tendsto (fun y => (b.T (κ y)).im) (𝓝[<] 1) (𝓝 0) :=
      by simpa [comp_def] using (continuous_im.tendsto _).comp k5
  rcases Sy.dich (e := some b.e) (f := some b.f) b.L with nt | ⟨hb, n, hn⟩
  · have j : (⟨b.e, b.f, b.T, b.T', b.L, nt⟩ : Arc P h).Joins δ := ⟨κ, k1, fun y hy => ⟨k2 hy,
      k3 y hy⟩, k4', k5'⟩
    have E := eqv_of_joins H hA j J
    refine ⟨fun h => hef ((E.1.symm.trans h).trans E.2.1), ?_⟩
    rw [← wid_eqv H hA E]
    refine (pw_mono fun c hc => ?_).trans (quad_width Sy QuadMap.quadMap (CanonProof.up P₀ h₀
        (⟨b.e, b.f, b.T, b.T', b.L, nt⟩ : Arc P h))).le
    obtain ⟨k1, ⟨s, -, k2⟩, t, -, k3⟩ := mem_sides.1 hc
    refine ⟨k1, ⟨_, rfl, tendsto_low.2 ⟨by simpa [comp_def]
            using (continuous_im.tendsto _).comp k2, ?_⟩⟩, _,
            rfl, tendsto_far.2 ⟨by have :=
            (continuous_im.tendsto _).comp k3; simp only [ofReal_im] at this; exact this, ?_⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT c.lt] with t ht using k1 t ht
    · filter_upwards [Ioo_mem_nhdsLT c.lt] with t ht using k1 t ht
  · exfalso
    have hb : b.e = b.f := Option.some.inj hb
    -- the ends of `δ`
    have start : ∀ {i : ZMod p} {δ g : ℝ → ℂ}, ContinuousOn δ (Icc 0 1) → (∀ y ∈ Ioo (0 : ℝ) 1,
        g y ∈ S (h i) ∧ P i (g y) = δ y) → Tendsto (fun y => (g y).im) (𝓝[>] 0) (𝓝 0)
        → δ 0 ∈ C i := fun {i δ g} d1 g2 g3 => by
      by_contra hn
      obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 ((H.compact i).disjoint_nhdsSet_nhds hn)
      obtain ⟨ε, h1, h2⟩ := (Sy.af (some i)).low O hO
      have h3 : Tendsto δ (𝓝[>] 0) (𝓝 (δ 0)) := (d1 0 ⟨le_rfl, zero_le_one⟩).mono_left
          (by rw [nhdsWithin_Icc_eq_nhdsGE one_pos]; exact nhdsWithin_mono _ Ioi_subset_Ici_self)
      obtain ⟨y, h4, h5, h6⟩ := ((g3.eventually_lt_const h1).and ((h3.eventually hO').and
          (Ioo_mem_nhdsGT one_pos))).exists
      exact disjoint_left.1 hd (h2 _ (g2 y h6).1 h4)
        (by change P i (g y) ∈ O'; rw [(g2 y h6).2]; exact h5)
    have uq : ∀ {i j : ZMod p} {w : ℂ}, w ∈ C i → w ∈ C j → i = j := fun {i j w} h1 h2 => by
      by_contra hne; exact disjoint_left.1 (H.disj i j hne) h1 h2
    have hr : ContinuousOn (fun y => δ (1 - y)) (Icc 0 1) := hδ.comp (by fun_prop)
        fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨g, g1, g2, g3, g4⟩ := J
    have e1 : e.e = b.e := uq (start hδ g2 g3) (start hδ (fun y hy => ⟨k2 hy, k3 y hy⟩) k4')
    have e2 : e.f = b.e := uq (start (g := fun y => e.T (g (1 - y))) hr (fun y hy => ⟨e.L.m (g2 _
        (one_sub_mem hy)).1, (e.L.c _ (g2 _ (one_sub_mem hy)).1).trans (g2 _ (one_sub_mem hy)).2⟩)
        (g4.comp tends_sub))
      (start (g := fun y => κ (1 - y)) hr (fun y hy => ⟨k2 (one_sub_mem hy), k3 _ (one_sub_mem
          hy)⟩) (by
        refine (k5'.comp tends_sub).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
        change (b.T (κ (1 - y))).im = _
        rw [hn _ (k2 (one_sub_mem hy))]; simp))
    exact hef (e1.trans e2.symm)

/-- different pieces of a curve are disjoint -/
lemma pcf_disj {p : ℕ} {F : ℂ → ℂ} {C : ZMod p → Set ℂ} {γ : ℝ → ℂ} {j j' : ℝ × ℝ}
    (h : PcF F C γ j.1 j.2) (h' : PcF F C γ j'.1 j'.2) (hne : j ≠ j') :
    Disjoint (Ioo j.1 j.2) (Ioo j'.1 j'.2) :=
  by
  obtain ⟨-, a1, -, ⟨i, a2⟩, ⟨i', a3⟩, a4⟩ := h
  obtain ⟨-, b1, -, ⟨k, b2⟩, ⟨k', b3⟩, b4⟩ := h'
  refine disjoint_left.2 fun y hy hy' => hne (Prod.ext ?_ ?_)
  · rcases lt_trichotomy j.1 j'.1 with h | h | h
    · exact absurd b2 (a4 _ ⟨h, hy'.1.trans hy.2⟩ k)
    · exact h
    · exact absurd a2 (b4 _ ⟨h, hy.1.trans hy'.2⟩ i)
  · rcases lt_trichotomy j.2 j'.2 with h | h | h
    · exact absurd a3 (b4 _ ⟨hy'.1.trans hy.2, h⟩ i')
    · exact h
    · exact absurd b3 (a4 _ ⟨hy.1.trans hy'.2, h⟩ k')

/-! ## 3. The theorem -/

/-- the constant: the mass of the leaves with a light piece or a piece near a vertical side
-/
noncomputable def massS (p q N : ℕ) : ℝ≥0∞ :=
  massC p q N 3 + (3 * p : ℕ) * ((N + 1 : ℕ) * ((3 * p : ℕ) * (2 ^ N * 4)))

lemma massS_ne_top (p q N : ℕ) : massS p q N ≠ ⊤ :=
  ENNReal.add_ne_top.2
    ⟨massC_ne_top N (by norm_num),
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.mul_ne_top (by simp) (by norm_num))))⟩

/-- **Star metrics.** `A a` is the arc of the rectangle `a` of the canonical diagram `D`. There is
one set `G` of leaves for all times `t ≤ N`, and for each leaf `ℓ ∈ G` a lift `l ℓ` by `ι^N`.
(1) For `t ≤ N - Lq p q` the curve `ι^s ∘ l ℓ` is a good leaf at the time `t`. (2) A piece in a
star, between two flowers, belongs to one of the arcs `A a`. (3) For each finite set `Σ` of pairs
(star point `y` at the time `t`,
rectangle `a` whose arc is in the star of `𝐟^t y`) and all weights `w` there is a measurable `L`
with `∫ L² ≤ ∑ w² W_a`, such that `L ℓ` is at least the sum of the weights over any set of pieces
of `ℓ ∈ G` in stars of `Σ`. -/
theorem star_metrics {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
    {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
    {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} (hq : 2 ≤ q) (Ne : Nest c r p q K a θ Z)
    (T : Tower p U C fs is) (hb : ∀ k, Bornology.IsBounded (U k)) (H : Pair c r K a θ (U 0) (U 1)
        (C 0) (C 1) (Θs 0) (Θs 1) (fs 0) (is 0)) (hM : ∀ t, Mrk K (U t) (C t) (Θs t)) (hs : ∀ t,
        ∀ z ∈ U t, (f c)^[t] (Θs t z) = Θs 0 (ft fs 0 t z))
    {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j)
        (C 0 i) (h i) (P i)) (hh : ∀ i, h i ≤ 1) (hp : ∀ i, 0 < h i) {lw : ZMod p → ℝ} {Ce : ℝ}
        {D : Canon (U 0) (C 0) lw Ce} {E : D.Quads h P} (HL : Listed E) (HC : Complete E)
    (hX : ∀ a, 0 < D.XH a) {A : Fin D.m → Arc P h} (hAr : ∀ a, Is E (A a) (a, true)) (N : ℕ) :
    ∃ G ⊆ Lv D.XH, lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ℓ ∉ G} ≤ lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬ Ct.Full is N D
        ℓ} + massS p q N ∧ ∃ l : Fin D.m × ℝ → ℝ → ℂ,
      (∀ ℓ ∈ G, (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 N (l ℓ y) = lp D.qh (ℓ, y)) ∧ ContinuousOn (l ℓ)
          (Icc 0 1) ∧ MapsTo (l ℓ) (Icc 0 1) (U N) ∧
        ∀ t s, t + s = N → Lq p q ≤ s → Nc.Leaf c r K a θ t (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)
            (fun y => ft is t s (l ℓ y)) (D.hs ℓ.1) (D.ht ℓ.1)) ∧
      ∀ t s, t + s = N → (∀ ℓ ∈ G, ∀ u v (e : Arc P h) y, PcF (ft fs 0 t) (C 0) (fun y => ft is t
          s (l ℓ y)) u v → e.e ≠ e.f → AtStar r Z (U t) (Θs 0) (ft fs 0 t) (fun y => ft is t s (l
          ℓ y)) u v e y → ∃ a, e.Rel hp (A a)) ∧
        ∀ (S : Finset (ℂ × Fin D.m)) (w : ℂ × Fin D.m → ℝ≥0∞), (∀ k ∈ S, k.1 ∈ U t ∧ Θs 0 (ft fs 0
            t k.1) ∈ Z ∧ ∃ κ, StarPath r Z (Θs 0) (A k.2) (Θs 0 (ft fs 0 t k.1)) κ) →
          ∃ L : Fin D.m × ℝ → ℝ≥0∞, Measurable L ∧ ∫⁻ ℓ, L ℓ ^ 2 ∂(lm D.XH) ≤ ∑ k ∈ S,
              w k ^ 2 * ENNReal.ofReal (D.XH k.2) ∧ ∀ ℓ ∈ G, ∀ (J : Finset (ℝ × ℝ))
              (k : ℝ × ℝ → ℂ × Fin D.m),
            (∀ j ∈ J, k j ∈ S ∧ PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l ℓ y))
                j.1 j.2 ∧ ∃ e : Arc P h, e.e ≠ e.f ∧ e.Rel hp (A (k j).2) ∧ AtStar r Z (U t)
                (Θs 0) (ft fs 0 t) (fun y => ft is t s (l ℓ y)) j.1 j.2 e (k j).1) →
              ∑ j ∈ J, w (k j) ≤ L ℓ := by
  classical
  obtain ⟨h, P, J, B, x, pt, R, g, rfl, rfl, F, al⟩ := aligned hq Ne T hb H hA
  obtain ⟨h₀, P₀, Sy⟩ := Fl.exists_sys (T.holes 0) hA
  have hR : ∀ a, Nonempty (Rec (CanonProof.up P₀ h₀ (A a))) := fun a => exists_rec Sy
      QuadMap.quadMap _
  let Ro := fun a => (hR a).some
  set NL : Set (Fin D.m × ℝ) := ⋃ a : Fin D.m, ⋃ t ∈ Finset.range (N + 1), NarL D fs is (A a)
      (Ro a) t with hNL
  have hNLm : lm D.XH NL ≤ (3 * p : ℕ) * ((N + 1 : ℕ) * ((3 * p : ℕ) * (2 ^ N * 4))) := by
    have hm : (D.m : ℝ≥0∞) ≤ (3 * p : ℕ) := by exact_mod_cast D.card
    calc lm D.XH NL ≤ ∑ a : Fin D.m, lm D.XH (⋃ t ∈ Finset.range (N + 1), NarL D fs is (A a)
        (Ro a) t) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : Fin D.m, ((N + 1 : ℕ) * ((3 * p : ℕ) * (2 ^ N * 4)) : ℝ≥0∞) := Finset.sum_le_sum
          fun a _ => by
          refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (((3 * p :
              ℕ) : ℝ≥0∞) * (2 ^ N * 4)) fun t ht => ?_).trans (by rw [Finset.card_range,
              nsmul_eq_mul]))
          refine (nar_mass T hA D (A a) (Ro a) t).trans ?_
          gcongr
          · exact one_le_two
          · have := Finset.mem_range.1 ht; omega
      _ ≤ _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr
  set G : Set (Fin D.m × ℝ) := {ℓ | ℓ ∈ Lv D.XH ∧ GoodL a fs is (Θs 0) h P B x q N 3 D ℓ ∧ ℓ ∉ NL}
      with hG
  have hl : ∀ ℓ : Fin D.m × ℝ, ∃ l : ℝ → ℂ, ℓ ∈ G → (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 N (l y) =
      lp D.qh (ℓ, y)) ∧ Good a U C fs is (Θs 0) h P B x q N 3 (D.hs ℓ.1) (D.ht ℓ.1) l := fun ℓ => by
    by_cases hℓ : ℓ ∈ G
    · obtain ⟨l, hl⟩ := hℓ.2.1; exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose l hl using hl
  refine ⟨G, fun ℓ hℓ => hℓ.1, ?_, l, fun ℓ hℓ => ?_, fun t s hN => ?_⟩
  · refine (measure_mono (t := {ℓ | ℓ ∈ Lv D.XH ∧ ¬ Ct.Full is N D ℓ} ∪ ({ℓ | ℓ ∈ Lv D.XH ∧
      Ct.Full is N D ℓ ∧ ¬ GoodL a fs is (Θs 0) h P B x q N 3 D ℓ} ∪ NL)) fun ℓ hℓ => ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add
          (mass_le F hh D N 3) hNLm))))
    by_cases hf : Ct.Full is N D ℓ
    · by_cases hn : ℓ ∈ NL
      · exact .inr (.inr hn)
      · exact .inr (.inl ⟨hℓ.1, hf, fun hg => hℓ.2 ⟨hℓ.1, hg, hn⟩⟩)
    · exact .inl ⟨hℓ.1, hf⟩
  · obtain ⟨h1, h2⟩ := hl ℓ hℓ
    refine ⟨h1, h2.cont, h2.maps, fun t s hN hL => Good.leaf (N := N) Ne.toNestP T h2 hN (hM t)
        (hs t) fun u v hp => ?_⟩
    obtain ⟨b, -, -, -, h1, h2⟩ := al N 3 (by norm_num) _ _ _ h2 t s hN hL u v hp
    exact ⟨_, h1, h2⟩
  have hNU : ∀ ℓ ∈ G, MapsTo (fun y => ft is t s (l ℓ y)) (Icc 0 1) (U t) ∧ ContinuousOn (fun y =>
      ft is t s (l ℓ y)) (Icc 0 1) := fun ℓ hℓ => by
    obtain ⟨-, h2⟩ := hl ℓ hℓ
    subst hN
    exact ⟨fun y hy => (T.imm t s).maps (h2.maps hy), (T.imm t s).holo.continuousOn.comp h2.cont
        h2.maps⟩
  -- the arcs of the pieces are wide
  have wide : ∀ ℓ ∈ G, ∀ u v (e : Arc (P 0) (h 0)) y, PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l
      ℓ y)) u v → e.e ≠ e.f → AtStar r Z (U t) (Θs 0) (ft fs 0 t) (fun y => ft is t s (l ℓ y))
      u v e y → 3 < e.wid := fun ℓ hℓ u v e y hpc hef At => by
    obtain ⟨b, b1, b2, b3, -⟩ := piece_class F (hl ℓ hℓ).2 hN hpc
    obtain ⟨m1, m2⟩ := hNU ℓ hℓ
    have hin : ∀ y ∈ Icc (0 : ℝ) 1, u + y * (v - u) ∈ Icc (0 : ℝ) 1 := fun y hy => aff_mem hpc.1
        hpc.2.1 hpc.2.2.1 hy
    obtain ⟨g, κ, χ, g1, g2, g3, g4, -, ⟨-, -, c3⟩, x1, -⟩ := At
    obtain ⟨n1, n2⟩ := crs_wid (T.holes 0) hA hef (δ := fun y => ft fs 0 t (ft is t s (l ℓ (u + y
        * (v - u))))) ((ftH T t).continuousOn.comp (m2.comp (by fun_prop) hin) fun y hy => m1 (hin
        y hy))
      ⟨g, g1, fun y hy => ⟨g2 hy, by rw [← c3 _ (g2 hy), x1 y hy]⟩, g3, g4⟩ b3
    have h3 := (b2.resolve_left fun h => n1 h.1).trans_le n2
    rwa [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
        norm_num)] at h3
  refine ⟨fun ℓ hℓ u v e y hpc hef At => rel_of_wide (T.holes 0) hA HL HC hX hp hAr ((by norm_num
      : (2 : ℝ) < 3).trans (wide ℓ hℓ u v e y hpc hef At)), fun S w hS => ?_⟩
  have hwX : ∀ a, (A a).wid - 2 = D.XH a := fun a => (hAr a).2.2.1.symm
  -- the sheets
  set S' := S.filter fun k => 3 ≤ (A k.2).wid ∧ (A k.2).e ≠ (A k.2).f with hS'
  have hχ : ∀ k : ℂ × Fin D.m, ∃ (χ : ℂ → ℂ) (κ : ℝ → ℂ), k ∈ S → StarPath r Z (Θs 0) (A k.2)
      (Θs 0 (ft fs 0 t k.1)) κ ∧ Lf (ft fs 0 t) (P 0 (A k.2).e) (U t) (h 0 (A k.2).e)
      χ ∧ χ (κ (1 / 2)) = k.1 := fun k => by
    by_cases hk : k ∈ S
    · obtain ⟨k1, k2, κ, X⟩ := hS k hk
      obtain ⟨χ, c1, c2⟩ := lf_exists T hA (X.maps half_mem) k1 ((hM 0).inj (by
          have := T.ft_maps 0 t (x := k.1) (by rwa [zero_add]); exact this)
          ((hA _).cover.1 (X.maps half_mem)).1 X.mid.symm)
      exact ⟨χ, κ, fun _ => ⟨X, c1, c2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose χ κ hχ using hχ
  obtain ⟨L, L1, L2, L3⟩ := star_len (T.opn t) (imm0 T t).holo (imm0 T t).imm D.rh S' (W :=
      fun k => (A k.2).wid - 2) (Q := fun k => shQ (Ro k.2).Φ (χ k))
    (fun k hk => by obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk; exact
            sheet_of T hA Sy (Ro k.2) k2 (hχ k k1).2.1) (fun k hk k' hk' hne => by
      obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
      obtain ⟨k1', k2', k3'⟩ := Finset.mem_filter.1 hk'
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      obtain ⟨X, c1, c2⟩ := hχ k k1
      obtain ⟨X', c1', c2'⟩ := hχ k' k1'
      have e1 : k.2 = k'.2 := rel_inj (T.holes 0) hA HL HC hX hp hAr (shQ_rel Sy hp (Ro k.2)
          (Ro k'.2) c1 c1' hz hz' e.symm)
      obtain ⟨y, i⟩ := k
      obtain ⟨y', i'⟩ := k'
      obtain rfl : i = i' := e1
      have e2 := shQ_pt T hA Sy (Ro i) c1 c1' hz hz' e.symm
      have e3 := mid_uniq Ne (hM 0) hA k3 (hS _ k1).2.1 (hS _ k1').2.1 X X'
      dsimp only at X X' e3
      rw [← e3] at X'
      have e4 := starMid Ne (hM 0) hA (hS _ k1).2.1 X X' k3
      refine hne (Prod.ext ?_ rfl)
      calc y = χ (y, i) (κ (y, i) (1 / 2)) := c2.symm
        _ = χ (y', i) (κ (y, i) (1 / 2)) := e2 (X.maps half_mem)
        _ = y' := by rw [e4]; exact c2') w
  refine ⟨L, L1, L2.trans ?_, fun ℓ hℓ J k hJ => ?_⟩
  · simp only [hwX]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · obtain ⟨m1, m2⟩ := hNU ℓ hℓ
    refine L3 ℓ hℓ.1 (fun y => ft is t s (l ℓ y)) (m2.mono Ioo_subset_Icc_self) (fun y hy => m1
        (Ioo_subset_Icc_self hy)) (fun y hy => ?_) J k (fun j hj => ⟨(hJ j hj).2.1.1,
        (hJ j hj).2.1.2.1, (hJ j hj).2.1.2.2.1⟩)
      (fun j hj j' hj' hne => pcf_disj (hJ j hj).2.1 (hJ j' hj').2.1 hne) fun j hj => ?_
    · rw [← (hl ℓ hℓ).1 y hy, ← hN, ft_add, zero_add]
    · obtain ⟨j1, j2, e, j3, j4, j5⟩ := hJ j hj
      obtain ⟨X, c1, c2⟩ := hχ (k j) j1
      have w1 := wide ℓ hℓ _ _ e _ j2 j3 j5
      rw [wid_rel (T.holes 0) hA hp j4] at w1
      have w2 : (A (k j).2).e ≠ (A (k j).2).f := by
        rcases j4 with j4 | j4
        · rw [← j4.1, ← j4.2.1]; exact j3
        · rw [show (A (k j).2).f = e.e from j4.1.symm, show (A (k j).2).e = e.f from j4.2.1.symm];
            exact j3.symm
      refine ⟨Finset.mem_filter.2 ⟨j1, w1.le, w2⟩, ?_⟩
      obtain ⟨ω, o1, o2, o3⟩ := at_lift Ne (hM 0) T hA Sy hp (Ro (k j).2) w2 (hS _ j1).2.1 X c1 c2
          j2.2.1 j5 j4
      by_contra hn
      refine hℓ.2.2 (mem_iUnion.2 ⟨(k j).2, mem_iUnion₂.2 ⟨t, Finset.mem_range.2 (by omega), hℓ.1,
          fun y => ft is t s (l ℓ y), m2.mono Ioo_subset_Icc_self, fun y hy => m1
          (Ioo_subset_Icc_self hy), fun y hy => ?_, j.1, j.2, j2.1, j2.2.1, j2.2.2.1,
        ω, o1, fun y hy => ⟨(o2 y hy).1, ?_⟩, o3, ?_⟩⟩)
      · rw [← (hl ℓ hℓ).1 y hy, ← hN, ft_add, zero_add]
      · refine Eq.trans ?_ (congrArg (ft fs 0 t) (o2 y hy).2)
        refine (c1.2.2 _ ((Ro (k j).2).q.m ?_)).symm
        rw [← rec_wid (Ro (k j).2)]; exact bx_shift.1 (o2 y hy).1
      · by_contra! hcon
        obtain ⟨⟨y1, y2, y3⟩, y4, y5, y6⟩ := hcon
        exact hn ⟨ω, o1, o2, o3, ⟨y1, y2, y3⟩, y4, y5, y6⟩

end MLC.Pn
