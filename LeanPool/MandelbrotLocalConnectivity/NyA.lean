/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcX

/-!
# `FirstOut` (10.1): a piece in another star next to an island of the star `z`

`notes-review/AL-blueprint-C.md`, section 3; `AL-proof.md`, 10.1.

* `end_isl`: a curve of a strip whose lift is near the island `A` at small heights ends at `A`.
* `bot_of_start`: a lift of a strip along a curve that starts on the island `i` starts at this
  island (`Bot`); `top_of_end`, the other end.
* `tch_of_at`: so a piece that starts or ends on the island `i` gives `Tch`.
* `pc_fin`: a leaf has only finitely many pieces in stars (their ends are at different flowers).
* `first_star`: the first piece not at `y₀` after a piece at `y₀` (or the last one before) starts
  (ends) on the island of a flower of `z`.
* `firstOut`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn

/-! ## 1. Curves of a strip at an island -/

/-- the affine curve along a piece tends to its ends -/
lemma aff_lim0 {γ : ℝ → ℂ} {s u : ℝ} (hsu : s < u) (hc : ContinuousOn γ (Icc s u)) :
    Tendsto (fun v => γ (s + v * (u - s))) (𝓝[>] 0) (𝓝 (γ s)) :=
  by
  have h1 : Tendsto (fun v : ℝ => s + v * (u - s)) (𝓝[>] 0) (𝓝[Icc s u] s) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun v : ℝ => s + v * (u - s) := by fun_prop
      exact (this.tendsto' 0 s (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
      exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  exact (hc s ⟨le_rfl, hsu.le⟩).tendsto.comp h1

lemma aff_lim1 {γ : ℝ → ℂ} {s u : ℝ} (hsu : s < u) (hc : ContinuousOn γ (Icc s u)) :
    Tendsto (fun v => γ (s + v * (u - s))) (𝓝[<] 1) (𝓝 (γ u)) :=
  by
  have h1 : Tendsto (fun v : ℝ => s + v * (u - s)) (𝓝[<] 1) (𝓝[Icc s u] u) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun v : ℝ => s + v * (u - s) := by fun_prop
      exact (this.tendsto' 1 u (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv
      exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  exact (hc u ⟨hsu.le, le_rfl⟩).tendsto.comp h1

/--
**a curve of the strip whose lift is close to the compact set `A` at small heights ends on `A`**
-/
lemma end_isl {Q : ℂ → ℂ} {Sx A : Set ℂ} {φ : ℂ → ℝ} (hA : IsCompact A)
    (hlow : ∀ O, IsOpen O → A ⊆ O → ∃ ε > 0, ∀ z ∈ Sx, φ z < ε → Q z ∈ O) {l : Filter ℝ}
    [l.NeBot] {g G : ℝ → ℂ} {x₀ : ℂ} (hφ : Tendsto (fun v => φ (g v)) l (𝓝 0))
    (hg : ∀ᶠ v in l, g v ∈ Sx ∧ Q (g v) = G v) (hG : Tendsto G l (𝓝 x₀)) : x₀ ∈ A :=
  by
  by_contra hx
  obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 (hA.disjoint_nhdsSet_nhds hx)
  obtain ⟨O₁, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hO
  obtain ⟨ε, e1, e2⟩ := hlow O₁ o1 o2
  obtain ⟨v, v1, v2, v3⟩ :=
    ((hφ.eventually_lt_const e1).and (hg.and (hG.eventually hO'))).exists
  exact disjoint_left.1 hd (o3 (v2.2 ▸ e2 _ v2.1 v1)) v3

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ} (T : Tower p U C fs is)
  (HL : Little U C L fs is)
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i))
  (ht : (t : ZMod p) = 0)
include T HL hA ht

/--
**a lift of the strip of `j` along a curve that starts on the island `i` starts at this island**
-/
theorem bot_of_start {i j : ZMod p} {χ : ℂ → ℂ} (hχ : Lf (ft fs 0 t) (P j) (U t) (h j) χ)
    {g G : ℝ → ℂ} {x₀ : ℂ} (g2 : ∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h j))
    (g3 : Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0))
    (x1 : ∀ v ∈ Ioo (0 : ℝ) 1, χ (g v) = G v) (hG : Tendsto G (𝓝[>] 0) (𝓝 x₀))
    (hx : x₀ ∈ Fl.Isl U C fs t i) : j = i ∧ Bot (Fl.Isl U C fs t i) χ (h j) :=
  by
  have hx0 : ft fs 0 t x₀ ∈ C 0 i := by have := isl_maps T t i hx; rwa [ht, add_zero] at this
  have hxU : x₀ ∈ U t := isl_sub T HL t i hx
  have hji : j = i := by
    by_contra hne
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
      SeparatedNhds.of_isCompact_isCompact ((T.holes 0).compact j) ((T.holes 0).compact i)
        ((T.holes 0).disj _ _ hne)
    obtain ⟨ε, e1, e2⟩ := (Sd.ac_of (T.holes 0) hA j).low O o1 o3
    have hc : Tendsto (fun v => ft fs 0 t (G v)) (𝓝[>] 0) (𝓝 (ft fs 0 t x₀)) :=
      ((ftH T t).continuousOn.continuousAt ((T.opn t).mem_nhds hxU)).tendsto.comp hG
    obtain ⟨v, v1, v2, v3⟩ :=
      ((g3.eventually_lt_const e1).and
          ((hc.eventually (o2.mem_nhds (o4 hx0))).and (Ioo_mem_nhdsGT one_pos))).exists
    have h1 := e2 _ (g2 v v3) v1
    rw [← hχ.2.2 _ (g2 v v3), x1 v v3] at h1
    exact disjoint_left.1 o5 h1 v2
  subst hji
  refine ⟨rfl, fun O hO hIO => ?_⟩
  obtain ⟨O₁, o1, o2, -, o4⟩ := isl_iso T HL ht j
  obtain ⟨O', W', w1, w2, w3, w4, w5⟩ :=
    trap' (T.opn t) (ftH T t).continuousOn (isl_cpt T HL t j) (isl_sub T HL t j) o1 o2 o4 hO
      hIO
  obtain ⟨ε, e1, e2⟩ := (Sd.ac_of (T.holes 0) hA j).low O' w1 w2
  obtain ⟨v, v1, v2, v3⟩ :=
    ((g3.eventually_lt_const e1).and
        ((hG.eventually (w3.mem_nhds (w4 hx))).and (Ioo_mem_nhdsGT one_pos))).exists
  have hT :=
    w5 (χ '' (S (h j) ∩ {z | z.im < ε})) (by rintro _ ⟨x, hx, rfl⟩; exact hχ.2.1 hx.1)
      (((CoverFacts.convex_S _).inter (convex_halfSpace_im_lt ε)).isPreconnected.image _
        (hχ.1.mono inter_subset_left))
      (by rintro _ ⟨x, hx, rfl⟩; rw [hχ.2.2 x hx.1]; exact e2 x hx.1 hx.2)
      ⟨G v, ⟨g v, ⟨g2 v v3, v1⟩, x1 v v3⟩, v2⟩
  exact ⟨ε, e1, fun z hz hz' => hT ⟨z, ⟨hz, hz'⟩, rfl⟩⟩

/-- the same at the other end of the arc `e` -/
theorem top_of_end {i : ZMod p} {e : CanonProof.Arc P h} {χ : ℂ → ℂ}
    (hχ : Lf (ft fs 0 t) (P e.e) (U t) (h e.e) χ) {g G : ℝ → ℂ} {x₁ : ℂ}
    (g2 : ∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h e.e))
    (g4 : Tendsto (fun v => (e.T (g v)).im) (𝓝[<] 1) (𝓝 0))
    (x1 : ∀ v ∈ Ioo (0 : ℝ) 1, χ (g v) = G v) (hG : Tendsto G (𝓝[<] 1) (𝓝 x₁))
    (hx : x₁ ∈ Fl.Isl U C fs t i) :
    e.f = i ∧
      ∀ O,
        IsOpen O →
          Fl.Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S (h e.e), (e.T z).im < ε → χ z ∈ O :=
  by
  have hχ' : Lf (ft fs 0 t) (P e.f) (U t) (h e.f) fun z => χ (e.T' z) :=
    ⟨hχ.1.comp e.L.d'.continuousOn e.L.m', fun z hz => hχ.2.1 (e.L.m' hz), fun z hz =>
      (hχ.2.2 _ (e.L.m' hz)).trans (e.L.symm.c z hz)⟩
  obtain ⟨k1, k2⟩ :=
    bot_of_start T HL hA ht hχ' (g := fun v => e.T (g (1 - v))) (G := fun v => G (1 - v))
      (fun v hv => e.L.m (g2 _ (one_sub_mem hv))) (g4.comp tends_sub)
      (fun v hv => by rw [e.L.l _ (g2 _ (one_sub_mem hv))]; exact x1 _ (one_sub_mem hv))
      (hG.comp tends_sub) hx
  refine ⟨k1, fun O hO hIO => ?_⟩
  obtain ⟨ε, e1, e2⟩ := k2 O hO hIO
  exact
    ⟨ε, e1, fun z hz hz' => by have := e2 _ (e.L.m hz) hz'; simpa only [e.L.l z hz] using this⟩

variable {c : ℂ} {r : ℝ → ℝ → ℂ} {Z : Set ℂ} {Θs : ℕ → ℂ → ℂ}

/-- **a piece in a star that starts or ends on the island `i` touches it** -/
theorem tch_of_at {γ : ℝ → ℂ} {s u : ℝ} (hsu : s < u) (hc : ContinuousOn γ (Icc s u))
    {e : CanonProof.Arc P h} {y : ℂ} {i : ZMod p}
    (H : AtStar r Z (U t) (Θs 0) (ft fs 0 t) γ s u e y)
    (hi : γ s ∈ Fl.Isl U C fs t i ∨ γ u ∈ Fl.Isl U C fs t i) : Tch r Z U C fs Θs t i y e :=
  by
  obtain ⟨g, κ, χ, -, g2, g3, g4, X, hχ, x1, x2⟩ := H
  refine ⟨κ, χ, X, hχ, x2, ?_⟩
  rcases hi with hi | hi
  · exact .inl (bot_of_start T HL hA ht hχ (fun v hv => g2 hv) g3 x1 (aff_lim0 hsu hc) hi).2
  · exact .inr (top_of_end T HL hA ht hχ (fun v hv => g2 hv) g4 x1 (aff_lim1 hsu hc) hi).2
end

/-! ## 2. The pieces in stars are finitely many -/

/-- intervals of length at least `δ` in `[0, 1]`, ordered as pieces are, are finitely many
-/
lemma fin_sep {W : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ w ∈ W, 0 ≤ w.1 ∧ w.1 + δ ≤ w.2 ∧ w.2 ≤ 1)
    (h2 : ∀ w ∈ W, ∀ w' ∈ W, w.1 ≤ w'.1 → w = w' ∨ w.2 ≤ w'.1) : W.Finite :=
  by
  have inj : InjOn (fun w : ℝ × ℝ => ⌊w.1 / δ⌋) W :=
    by
    have key : ∀ w ∈ W, ∀ w' ∈ W, w.1 ≤ w'.1 → ⌊w.1 / δ⌋ = ⌊w'.1 / δ⌋ → w = w' :=
      fun w hw w' hw' hle he =>
      by
      rcases h2 w hw w' hw' hle with e | e
      · exact e
      · exfalso
        have k1 : w.1 / δ + 1 ≤ w'.1 / δ := by
          rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right (by linarith [(h1 w hw).2.1])
              hδ.le
        have k2 := Int.floor_mono k1
        rw [Int.floor_add_one] at k2
        omega
    intro w hw w' hw' he
    rcases le_total w.1 w'.1 with hle | hle
    · exact key w hw w' hw' hle he
    · exact (key w' hw' w hw hle he.symm).symm
  refine Finite.of_finite_image ((Set.finite_Icc (0 : ℤ) ⌊1 / δ⌋).subset ?_) inj
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a1, a2, a3⟩ := h1 w hw
  exact
    ⟨Int.floor_nonneg.2 (div_nonneg a1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)⟩

/-- two pieces are equal or one comes after the other -/
lemma pcf_order {p : ℕ} {F : ℂ → ℂ} {C : ZMod p → Set ℂ} {γ : ℝ → ℂ} {s u s' u' : ℝ}
    (H : PcF F C γ s u) (H' : PcF F C γ s' u') (hle : s ≤ s') :
    (s = s' ∧ u = u') ∨ u ≤ s' :=
  by
  rcases lt_or_ge s' u with h1 | h1
  · obtain ⟨i, hi⟩ := H'.2.2.2.1
    rcases hle.lt_or_eq with h2 | h2
    · exact absurd hi (H.2.2.2.2.2 s' ⟨h2, h1⟩ i)
    · refine .inl ⟨h2, ?_⟩
      rcases lt_trichotomy u u' with h3 | h3 | h3
      · obtain ⟨k, hk⟩ := H.2.2.2.2.1
        exact absurd hk (H'.2.2.2.2.2 u ⟨h2 ▸ H.2.1, h3⟩ k)
      · exact h3
      · obtain ⟨k, hk⟩ := H'.2.2.2.2.1
        exact absurd hk (H.2.2.2.2.2 u' ⟨h2.symm ▸ H'.2.1, h3⟩ k)
  · exact .inr h1

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (T : Tower p U C fs is)
include T

/-- the flowers have a positive distance from each other -/
lemma flw_dist : ∃ d > 0, ∀ i j : ZMod p, i ≠ j → ∀ x ∈ C 0 i, ∀ y ∈ C 0 j, d ≤ dist x y :=
  by
  classical
  have key :
    ∀ ij : ZMod p × ZMod p,
      ∃ d > 0, ij.1 ≠ ij.2 → ∀ x ∈ C 0 ij.1, ∀ y ∈ C 0 ij.2, d ≤ dist x y :=
    by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨d, hd, hdis⟩ :=
        ((T.holes 0).disj _ _ hij).exists_thickenings ((T.holes 0).compact i)
          ((T.holes 0).compact j).isClosed
      refine ⟨d, hd, fun _ x hx y hy => ?_⟩
      by_contra hlt
      push Not at hlt
      exact
        disjoint_left.1 hdis (mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm]⟩)
          (self_subset_thickening hd _ hy)
  choose dd hdd using key
  refine
    ⟨Finset.univ.inf' Finset.univ_nonempty dd,
      (Finset.lt_inf'_iff _).2 fun ij _ => (hdd ij).1, fun i j hij x hx y hy => ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ (i, j))).trans ((hdd (i, j)).2 hij x hx y hy)

variable {q : ℕ} [NeZero q] {K : Pt p q → Set ℂ} {r : ℝ → ℝ → ℂ} {Z : Set ℂ} {Θ : ℂ → ℂ} {t : ℕ}

omit [NeZero q] in
/-- the ends of a piece in a star are at the two flowers of its arc -/
lemma at_ends (M : Mrk K (U 0) (C 0) Θ)
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {γ : ℝ → ℂ}
    {s u : ℝ} (hsu : s < u) (hc : ContinuousOn γ (Icc s u)) (hm : MapsTo γ (Icc s u) (U t))
    {e : CanonProof.Arc P h} {y : ℂ} (H : AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y) :
    ft fs 0 t (γ s) ∈ C 0 e.e ∧ ft fs 0 t (γ u) ∈ C 0 e.f :=
  by
  obtain ⟨g, κ, χ, -, g2, g3, g4, -, hχ, x1, -⟩ := H
  have hF : ∀ {x}, x ∈ U t → ContinuousAt (ft fs 0 t) x := fun hx =>
    (ftH T t).continuousOn.continuousAt ((T.opn t).mem_nhds hx)
  constructor
  · have k := (hF (hm ⟨le_rfl, hsu.le⟩)).tendsto.comp (aff_lim0 hsu hc)
    have :=
      joins_start M hA (j := e.e) (γ := fun v => ft fs 0 t (γ (s + v * (u - s)))) (g := g)
        (by simpa [ContinuousWithinAt, Function.comp_def] using k)
        (fun v hv => ⟨g2 hv, by rw [← hχ.2.2 _ (g2 hv), x1 v hv]⟩) g3
    simpa using this
  · have k := (hF (hm ⟨hsu.le, le_rfl⟩)).tendsto.comp ((aff_lim1 hsu hc).comp tends_sub)
    have :=
      joins_start M hA (j := e.f) (γ := fun v => ft fs 0 t (γ (s + (1 - v) * (u - s))))
        (g := fun v => e.T (g (1 - v)))
        (by simpa [ContinuousWithinAt, Function.comp_def] using k)
        (fun v hv =>
          ⟨e.L.m (g2 (one_sub_mem hv)), by
            rw [e.L.c _ (g2 (one_sub_mem hv)), ← hχ.2.2 _ (g2 (one_sub_mem hv)),
              x1 _ (one_sub_mem hv)]⟩)
        (g4.comp tends_sub)
    simpa using this

omit [NeZero q] in
/-- **a curve has only finitely many pieces in stars** -/
theorem pc_fin (M : Mrk K (U 0) (C 0) Θ)
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) (U t)) :
    {w : ℝ × ℝ |
        ∃ y,
          PcF (ft fs 0 t) (C 0) γ w.1 w.2 ∧
            Θ (ft fs 0 t y) ∈ Z ∧
              ∃ e : CanonProof.Arc P h,
                e.e ≠ e.f ∧ AtStar r Z (U t) Θ (ft fs 0 t) γ w.1 w.2 e y}.Finite :=
  by
  obtain ⟨d, hd, hdd⟩ := flw_dist T
  have hF : ContinuousOn (fun v => ft fs 0 t (γ v)) (Icc 0 1) :=
    (ftH T t).continuousOn.comp hc hm
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hF) d
      hd
  refine fin_sep hδ (fun w hw => ?_) fun w hw w' hw' hle => ?_
  · obtain ⟨y, hp, -, e, he, hat⟩ := hw
    refine ⟨hp.1, ?_, hp.2.2.1⟩
    have hsub : Icc w.1 w.2 ⊆ Icc 0 1 := Icc_subset_Icc hp.1 hp.2.2.1
    obtain ⟨k1, k2⟩ := at_ends T M hA hp.2.1 (hc.mono hsub) (fun v hv => hm (hsub hv)) hat
    by_contra hlt
    push Not at hlt
    have :=
      hδ' w.1 ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ w.2 ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
        (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hp.2.1])]; linarith)
    linarith [hdd _ _ he _ k1 _ k2]
  · obtain ⟨y, hp, -⟩ := hw
    obtain ⟨y', hp', -⟩ := hw'
    rcases pcf_order hp hp' hle with ⟨e1, e2⟩ | e
    · exact .inl (Prod.ext e1 e2)
    · exact .inr e
end

/-! ## 3. The first piece in another star -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z I : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/--
**The first piece not at `y₀`.** `γ` is a leaf of time `t`, `y₀` a star point over the inner
center `z`. If `γ` has a piece at `y₀` and one in another star, then it has a piece in another
star `y'` that starts
or ends on the island of a flower of `z`. -/
theorem first_star (N : Nest c r p q K a θ Z) (T : Tower p U C fs is)
    (HL : Little U C L fs is) (hM : ∀ t, Mrk K (U t) (C t) (Θs t))
    (hs : ∀ t, ∀ z ∈ U t, (f c)^[t] (Θs t z) = Θs 0 (ft fs 0 t z))
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i))
    (V : Lvl c r a θ Z I (Θs 0) (L 0)) {t : ℕ} (ht : (t : ZMod p) = 0)
    (hTm : Tm c K t (U 0) (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)) {γ : ℝ → ℂ} {j j' : ZMod p}
    (Y : Leaf c r K a θ t (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t) γ j j') {z : ℂ} (hz : z ∈ I)
    (hIZ : I ⊆ Z) {y₀ : ℂ} (hy₀ : y₀ ∈ U t) (hzc : Θs 0 (ft fs 0 t y₀) = z)
    (hy₀z : Θs t y₀ = z)
    (h₀ :
      ∃ (s u : ℝ) (e : CanonProof.Arc P h),
        PcF (ft fs 0 t) (C 0) γ s u ∧
          e.e ≠ e.f ∧ AtStar r Z (U t) (Θs 0) (ft fs 0 t) γ s u e y₀)
    (h₁ :
      ∃ (s u : ℝ) (e : CanonProof.Arc P h) (y : ℂ),
        PcF (ft fs 0 t) (C 0) γ s u ∧
          Θs 0 (ft fs 0 t y) ∈ Z ∧
            e.e ≠ e.f ∧ AtStar r Z (U t) (Θs 0) (ft fs 0 t) γ s u e y ∧ y ≠ y₀) :
    ∃ (s u : ℝ) (e : CanonProof.Arc P h) (y : ℂ),
      PcF (ft fs 0 t) (C 0) γ s u ∧
        Θs 0 (ft fs 0 t y) ∈ Z ∧
          e.e ≠ e.f ∧
            AtStar r Z (U t) (Θs 0) (ft fs 0 t) γ s u e y ∧
              y ≠ y₀ ∧
                ∃ i,
                  Gr.Adj r a θ Z z i ∧
                    (γ s ∈ Fl.Isl U C fs t i ∨ γ u ∈ Fl.Isl U C fs t i) :=
  by
  classical
  set SP' : ℝ × ℝ → ℂ → Prop := fun w y =>
    PcF (ft fs 0 t) (C 0) γ w.1 w.2 ∧
      Θs 0 (ft fs 0 t y) ∈ Z ∧
        ∃ e : CanonProof.Arc P h,
          e.e ≠ e.f ∧ AtStar r Z (U t) (Θs 0) (ft fs 0 t) γ w.1 w.2 e y with
    hSP
  set P₀ : Set (ℝ × ℝ) := {w | SP' w y₀} with hP₀
  set P₁ : Set (ℝ × ℝ) := {w | ∃ y, y ≠ y₀ ∧ SP' w y} with hP₁
  have hfin : {w : ℝ × ℝ | ∃ y, SP' w y}.Finite := pc_fin T (hM 0) hA Y.cont Y.maps
  have f₀ : P₀.Finite := hfin.subset fun w hw => ⟨y₀, hw⟩
  have f₁ : P₁.Finite := hfin.subset fun w hw => ⟨hw.choose, hw.choose_spec.2⟩
  have hz0 : Θs 0 (ft fs 0 t y₀) ∈ Z := hzc ▸ hIZ hz
  have n₀ : P₀.Nonempty := by obtain ⟨s, u, e, k1, k2, k3⟩ := h₀; exact ⟨(s, u), k1, hz0, e, k2, k3⟩
  have n₁ : P₁.Nonempty := by
    obtain ⟨s, u, e, y, k1, k2, k3, k4, k5⟩ := h₁
    exact ⟨(s, u), y, k5, k1, k2, e, k3, k4⟩
  have hsub : ∀ {w : ℝ × ℝ}, PcF (ft fs 0 t) (C 0) γ w.1 w.2 → Icc w.1 w.2 ⊆ Icc 0 1 :=
    fun hp => Icc_subset_Icc hp.1 hp.2.2.1
  have hit :
    ∀ {x : ℝ} {i : ZMod p}, ft fs 0 t (γ x) ∈ C 0 i → ft fs 0 t (γ x) ∈ ⋃ i, C 0 i :=
    fun hx =>
    mem_iUnion.2
      ⟨_, hx⟩
        -- the ends of a piece at `y₀` are at the islands of flowers of `z`
  have ends0 :
    ∀ w ∈ P₀,
      ∃ e : CanonProof.Arc P h,
        Gr.Adj r a θ Z z e.e ∧
          Gr.Adj r a θ Z z e.f ∧
            γ w.1 ∈ Fl.Isl U C fs t e.e ∧
              γ w.2 ∈ Fl.Isl U C fs t e.f ∧
                (∃ Q,
                    Lf (ft fs 0 t) (P e.e) (U t) (h e.e) Q ∧
                      Bot (Fl.Isl U C fs t e.e) Q (h e.e)) ∧
                  ∃ Q,
                    Lf (ft fs 0 t) (P e.f) (U t) (h e.f) Q ∧
                      Bot (Fl.Isl U C fs t e.f) Q (h e.f) :=
    by
    rintro w ⟨hp, -, e, he, hat⟩
    obtain ⟨g, κ, χ, -, g2, g3, g4, X, hχ, x1, x2⟩ := hat
    obtain ⟨a1, a2⟩ := adj_of_star N (hM 0) hA hz0 X he
    rw [hzc] at a1 a2
    have l1 := mem_lvl T HL hM hs V.maps hy₀ (by rw [hy₀z]; exact V.cen z hz _ a1)
    have l2 := mem_lvl T HL hM hs V.maps hy₀ (by rw [hy₀z]; exact V.cen z hz _ a2)
    obtain ⟨-, -, Pt, c1, c2, hLt⟩ := lifted_star N (hM 0) T hA HL ht V.fil he l1 l2 hz0 X
    have hEq : EqOn χ Pt (S (h e.e)) :=
      lf_uniq T hA hχ c1 (X.maps half_mem) (x2.trans c2.symm)
    have hc : ContinuousOn γ (Icc w.1 w.2) := Y.cont.mono (hsub hp)
    have ev :
      ∀ {l : Filter ℝ},
        Ioo 0 1 ∈ l → ∀ᶠ v in l, g v ∈ S (h e.e) ∧ Pt (g v) = γ (w.1 + v * (w.2 - w.1)) :=
      fun hl => by
      filter_upwards [hl] with v hv using ⟨g2 hv, (hEq (g2 hv)).symm.trans (x1 v hv)⟩
    refine
      ⟨e, a1, a2,
        end_isl (φ := fun z => z.im) (isl_cpt T HL t e.e) hLt.low g3
          (ev (Ioo_mem_nhdsGT one_pos)) (aff_lim0 hp.2.1 hc),
        end_isl (φ := fun z => (e.T z).im) (isl_cpt T HL t e.f) hLt.far g4
          (ev (Ioo_mem_nhdsLT one_pos)) (aff_lim1 hp.2.1 hc),
        ⟨Pt, c1, hLt.low⟩, fun z => Pt (e.T' z),
        ⟨c1.1.comp e.L.d'.continuousOn e.L.m', fun z hz => c1.2.1 (e.L.m' hz), fun z hz =>
          (c1.2.2 _ (e.L.m' hz)).trans (e.L.symm.c z hz)⟩,
        fun O hO hIO => ?_⟩
    obtain ⟨ε, e1, e2⟩ := hLt.far O hO hIO
    exact ⟨ε, e1, fun z hz hz' => e2 _ (e.L.m' hz) (by rwa [e.L.r z hz])⟩
  by_cases hc : ∃ w₀ ∈ P₀, ∃ w₁ ∈ P₁, w₀.2 ≤ w₁.1
  · -- the first piece not at `y₀` after a piece at `y₀`
    set M₁ : Set (ℝ × ℝ) := {w | w ∈ P₁ ∧ ∃ w₀ ∈ P₀, w₀.2 ≤ w.1} with hM₁
    obtain ⟨w₀, hw₀, w₁, hw₁, hle⟩ := hc
    obtain ⟨ws, ⟨hws, ws₀, hws₀, hle'⟩, hmin⟩ :=
      Set.exists_min_image M₁ (fun w => w.1) (f₁.subset fun w hw => hw.1)
        ⟨w₁, hw₁, w₀, hw₀, hle⟩
    set M₀ : Set (ℝ × ℝ) := {w | w ∈ P₀ ∧ w.2 ≤ ws.1} with hM₀
    obtain ⟨v₀, ⟨hv₀, hv₀le⟩, hmax⟩ :=
      Set.exists_max_image M₀ (fun w => w.2) (f₀.subset fun w hw => hw.1) ⟨ws₀, hws₀, hle'⟩
    obtain ⟨e₀, -, a2, -, i2, -, Q, hQ, hQb⟩ := ends0 v₀ hv₀
    obtain ⟨y', hy', hp', hz', e', he', hat'⟩ := hws
    have hp₀ := hv₀.1
    obtain ⟨-, k2, -⟩ :=
      side_isl N (hM 0) T hA HL ht hQ hQb Y (hp₀.1.trans hp₀.2.1.le) hv₀le
        (hp'.2.1.le.trans hp'.2.2.1) (hit hp₀.2.2.2.2.1.choose_spec)
        (hit hp'.2.2.2.1.choose_spec)
        (fun s u hs hu hp e y'' he hz'' hat =>
          by
          by_cases hy'' : y'' = y₀
          · subst hy''
            have := hmax (s, u) ⟨⟨hp, hz'', e, he, hat⟩, hu⟩
            linarith [hp.2.1]
          · have := hmin (s, u) ⟨⟨y'', hy'', hp, hz'', e, he, hat⟩, v₀, hv₀, hs⟩
            linarith [hp.2.1])
        (.inl i2)
    exact ⟨ws.1, ws.2, e', y', hp', hz', he', hat', hy', e₀.f, a2, .inl k2⟩
  · -- all pieces at `y₀` come after those in other stars: the last piece not at `y₀`
    push Not at hc
    have hF : ∀ z ∈ U t, ft fs 0 t z ∈ U 0 \ ⋃ i, C 0 i → deriv (ft fs 0 t) z ≠ 0 :=
      fun z hz h => ftD T hz h.2
    have hb : ∀ w₀ ∈ P₀, ∀ w₁ ∈ P₁, w₁.2 ≤ w₀.1 :=
      by
      intro w₀ hw₀ w₁ hw₁
      obtain ⟨y, hy, hp₁, hz₁, e₁, he₁, hat₁⟩ := hw₁
      obtain ⟨hp₀, -, e₀, he₀, hat₀⟩ := hw₀
      have same : w₀ = w₁ → False := fun hw =>
        by
        subst hw
        exact hy (at_uniq N hTm hF hA he₁ hz₁ hz0 hat₁ hat₀)
      rcases le_total w₀.1 w₁.1 with hle | hle
      · rcases pcf_order hp₀ hp₁ hle with ⟨k1, k2⟩ | k
        · exact (same (Prod.ext k1 k2)).elim
        · exact
            absurd k
              (not_le.2
                (hc w₀ ⟨hp₀, hz0, e₀, he₀, hat₀⟩ w₁ ⟨y, hy, hp₁, hz₁, e₁, he₁, hat₁⟩))
      · rcases pcf_order hp₁ hp₀ hle with ⟨k1, k2⟩ | k
        · exact (same (Prod.ext k1 k2).symm).elim
        · exact k
    obtain ⟨ws, hws, hmax⟩ := Set.exists_max_image P₁ (fun w => w.2) f₁ n₁
    obtain ⟨v₀, hv₀, hmin⟩ := Set.exists_min_image P₀ (fun w => w.1) f₀ n₀
    obtain ⟨e₀, a1, -, i1, -, ⟨Q, hQ, hQb⟩, -⟩ := ends0 v₀ hv₀
    have hws' := hws
    obtain ⟨y', hy', hp', hz', e', he', hat'⟩ := hws
    have hp₀ := hv₀.1
    obtain ⟨k1, -, -⟩ :=
      side_isl N (hM 0) T hA HL ht hQ hQb Y (hp'.1.trans hp'.2.1.le) (hb v₀ hv₀ ws hws')
        (hp₀.2.1.le.trans hp₀.2.2.1) (hit hp'.2.2.2.2.1.choose_spec)
        (hit hp₀.2.2.2.1.choose_spec)
        (fun s u hs hu hp e y'' he hz'' hat =>
          by
          by_cases hy'' : y'' = y₀
          · subst hy''
            have := hmin (s, u) ⟨hp, hz'', e, he, hat⟩
            linarith [hp.2.1]
          · have := hmax (s, u) ⟨y'', hy'', hp, hz'', e, he, hat⟩
            linarith [hp.2.1])
        (.inr i1)
    exact ⟨ws.1, ws.2, e', y', hp', hz', he', hat', hy', e₀.e, a1, .inr k1⟩

variable {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h} {b₀ q₁ t₀ : ℕ}

/-- **10.1** -/
theorem firstOut (W : Twr c r K a θ Z U C fs is Θs D E A) (S : Strs c r a θ Z I b₀ q₁ t₀)
    (HL : Little U C L fs is) (V : Lvl c r a θ Z I (Θs 0) (L 0)) {N : ℕ}
    {G : Set (Fin D.m × ℝ)} {l : Fin D.m × ℝ → ℝ → ℂ} (H : Gd W N G l) :
    FirstOut r a θ Z I U C fs is Θs A W.hp N G l :=
  by
  intro s t' _ hN hs z hz ℓ hℓ ⟨hne, κ, Xℓ⟩ y₀ hy₀ hy₀z w y b hw hyy
  have ht : ((s * p : ℕ) : ZMod p) = 0 := by simp
  have hfz : (f c)^[s * p] z = z := by
    rw [mul_comm, iterate_mul]
    exact iterate_fixed (S.fix z hz).2 s
  have hzc : Θs 0 (ft fs 0 (s * p) y₀) = z := by
    rw [← (W.tm (s * p)).semi y₀ hy₀, hy₀z, hfz]
  have Y := H.leaf (s * p) t' hN hs ℓ hℓ
  obtain ⟨a1, a2⟩ := adj_of_star W.nest (W.mrk 0) W.cov (S.sub hz) Xℓ hne
  have h₀ :=
    visit W.nest (W.tm (s * p)) W.cov Y hy₀ (by rw [hzc]; exact S.sub hz)
      (by rw [hy₀z]; exact sep_of_adj W.nest (S.sub hz) hne a1 a2)
  obtain ⟨p1, p2, e, he, hat, -⟩ := hw
  obtain ⟨s', u', e', y', k1, k2, k3, k4, k5, i, hi, hisl⟩ :=
    first_star W.nest W.tower HL W.mrk (fun t => (W.tm t).semi) W.cov V ht (W.tm (s * p)) Y
      hz S.sub hy₀ hzc hy₀z h₀ ⟨w.1, w.2, e, y, p1, p2, he, hat, hyy⟩
  obtain ⟨b', hb'⟩ := H.rel (s * p) t' hN ℓ hℓ (s', u') y' k1 k2 e' k3 k4
  refine ⟨(s', u'), y', b', hb', k5, i, hi, ?_⟩
  obtain ⟨q1, -, e'', -, at'', rel⟩ := hb'
  have hc : ContinuousOn (fun v => ft is (s * p) t' (l ℓ v)) (Icc s' u') :=
    Y.cont.mono (Icc_subset_Icc q1.1 q1.2.2.1)
  rcases rel with R | R
  · exact tch_of_at W.tower HL W.cov ht q1.2.1 hc (at''.eqv W.cov R) hisl
  · have R' :
      AtStar r Z (U (s * p)) (Θs 0) (ft fs 0 (s * p))
        (fun v => ft is (s * p) t' (l ℓ (s' + u' - v))) s' u' (A b') y' :=
      AtStar.rev W.hp (at''.eqv W.cov R)
    have hcr : ContinuousOn (fun v => ft is (s * p) t' (l ℓ (s' + u' - v))) (Icc s' u') :=
      hc.comp (f := fun v => s' + u' - v) (by fun_prop) fun v (hv : v ∈ Icc s' u') =>
        ⟨by linarith [hv.2], by linarith [hv.1]⟩
    refine
      tch_of_at (γ := fun v => ft is (s * p) t' (l ℓ (s' + u' - v))) W.tower HL W.cov ht
        q1.2.1 hcr R' ?_
    rcases hisl with h1 | h1
    · exact .inr (by simp only [add_sub_cancel_right]; exact h1)
    · exact .inl (by simp only [add_sub_cancel_left]; exact h1)
end
end MLC.Nc
