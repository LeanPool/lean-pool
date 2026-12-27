/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxE
public import LeanPool.MandelbrotLocalConnectivity.WyE

/-!
# Waves, E5, part C: the inclusion of the complements of two continua, in the strips

`A ⊆ A'` are continua in the open set `D`, with annular covers `P` (of `D ∖ A`, strip `S h'`) and
`E` (of `D ∖ A'`, strip `S h`).

* `up`, `low_cpt`: compact sets of `D` are the sets that stay away from the upper line;
* **`exists_et`**: the inclusion `D ∖ A' ⊆ D ∖ A` is a map of strips `η` with `P ∘ η = E`,
  univalent, of period 1, top to top (`Wy.Et η h h' 1`).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Wv MLC.Wy

variable {D A A' : Set ℂ} {P E : ℂ → ℂ} {h h' : ℝ}

lemma ac_open {K Y : Set ℂ} (B : AC K Y P h) {V : Set ℂ} (hV : IsOpen V) (hVS : V ⊆ S h) :
    IsOpen (P '' V) :=
  isOpen_iff_mem_nhds.2
    (by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := B.diff.analyticAt ((isOpen_S h).mem_nhds (hVS hz))
      rw [← h1.hasStrictDerivAt.map_nhds_eq (B.deriv_ne z (hVS hz))];
      exact image_mem_map (hV.mem_nhds hz))

/-- a compact set of `D` is not near the upper line -/
lemma up (B : AC A (D \ A) P h) (fib : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ i : ℤ, w = z + i)
    {L : Set ℂ} (hL : IsCompact L) (hLD : L ⊆ D) :
    ∃ ε > 0, ∀ z ∈ S h, P z ∈ L → z.im ≤ h - ε :=
  by
  have hh := B.h_pos
  obtain ⟨O, o1, o2, o3⟩ := B.onto (h / 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (hL.diff o1).elim_directed_cover
      (fun n : ℕ => P '' (S h ∩ {z | z.im < h - 1 / ((n : ℝ) + 1)}))
      (fun n =>
        ac_open B ((isOpen_S h).inter (isOpen_lt continuous_im continuous_const))
          inter_subset_left)
      (fun u hu =>
        by
        obtain ⟨z, hz, rfl⟩ := B.surj u ⟨hLD hu.1, fun h1 => hu.2 (o2 h1)⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz.2)
        exact mem_iUnion.2 ⟨n, z, ⟨hz, show z.im < h - 1 / ((n : ℝ) + 1) by linarith⟩, rfl⟩)
      (directed_of_isDirected_le fun m n hmn =>
        image_mono
          (inter_subset_inter_right _ fun z (hz : z.im < _) =>
            show z.im < _ from
              hz.trans_le
                (sub_le_sub_left
                  (one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
                    (add_le_add_left (Nat.cast_le.2 hmn) 1))
                  h)))
  refine ⟨min (1 / ((n : ℝ) + 1)) (h / 2), by positivity, fun z hz hzL => ?_⟩
  have im : ∀ w ∈ S h, P w = P z → z.im = w.im := fun w hw e => by
    obtain ⟨i, rfl⟩ := fib w hw z hz e; simp
  by_cases ho : P z ∈ O
  · obtain ⟨w, hw, h1, h2⟩ := o3 _ ho (B.maps hz).2
    rw [im w hw h2]; linarith [min_le_right (1 / ((n : ℝ) + 1)) (h / 2)]
  · obtain ⟨w, ⟨hw, h1⟩, h2⟩ := hn ⟨hzL, ho⟩
    have h1 : w.im < h - 1 / ((n : ℝ) + 1) := h1
    rw [im w hw h2]; linarith [min_le_left (1 / ((n : ℝ) + 1)) (h / 2)]

/-- the closed collars are compact -/
lemma low_cpt (hA : IsCompact A) (B : AC A (D \ A) P h) {s : ℝ} (hs : s < h) :
    IsCompact (A ∪ P '' {z | z ∈ S h ∧ z.im ≤ s}) := by
  classical
  refine isCompact_of_finite_subcover fun {ι} U hU hLU => ?_
  obtain ⟨t₁, h1⟩ := hA.elim_finite_subcover U hU (subset_union_left.trans hLU)
  obtain ⟨ε, e1, e2⟩ := B.low _ (isOpen_biUnion fun i _ => hU i) h1
  have hsub : Icc (0 : ℝ) 1 ×ℂ Icc ε s ⊆ {z | z ∈ S h ∧ z.im ≤ s} := fun z hz =>
    ⟨⟨e1.trans_le hz.2.1, hz.2.2.trans_lt hs⟩, hz.2.2⟩
  obtain ⟨t₂, h2⟩ :=
    ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
          (B.diff.continuousOn.mono fun z hz => (hsub hz).1)).elim_finite_subcover
      U hU ((image_mono hsub).trans (subset_union_right.trans hLU))
  refine ⟨t₁ ∪ t₂, ?_⟩
  rw [Finset.set_biUnion_union]
  rintro u (hu | ⟨z, ⟨hz, hzs⟩, rfl⟩)
  · exact .inl (h1 hu)
  by_cases he : z.im < ε
  · exact .inl (e2 z hz he)
  refine .inr (h2 ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨?_, ?_⟩, ?_⟩)
  · simp only [mem_preimage, add_re, intCast_re]; push_cast;
    exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩
  · simp only [mem_preimage, add_im, intCast_im, add_zero]; exact ⟨not_lt.1 he, hzs⟩
  · rw [Funnel.per_int (f := P) (c := 0) (fun z hz => by rw [B.period z hz, add_zero]) hz];
    ring

/-- the period is positive -/
lemma per_pos {η : ℂ → ℂ} (hh : 0 < h) {d : ℤ} (hol : DifferentiableOn ℂ η (S h))
    (maps : MapsTo η (S h) (S h')) (per : ∀ z ∈ S h, η (z + 1) = η z + d)
    (top : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, h - δ < z.im → h' - ε < (η z).im) : 0 < d :=
  by
  set Φ : ℂ → ℂ := fun w => -η (-(h : ℂ) * w + h * I) + h' * I with hΦ
  have im1 : ∀ w : ℂ, (-(h : ℂ) * w + h * I).im = h - h * w.im := fun w => by
    rw [add_im, neg_mul, neg_im, im_ofReal_mul, im_ofReal_mul, I_im]; ring
  have im2 : ∀ w : ℂ, (Φ w).im = h' - (η (-(h : ℂ) * w + h * I)).im := fun w => by
    simp only [hΦ]; rw [add_im, neg_im, im_ofReal_mul, I_im]; ring
  have mem : ∀ w : ℂ, w.im ∈ Ioo 0 1 → (-(h : ℂ) * w + h * I) ∈ S h := fun w hw =>
    by
    change 0 < _ ∧ _ < h
    rw [im1]; constructor <;> nlinarith [hw.1, hw.2, mul_pos hh hw.1]
  have b0 : (0 : ℝ) < 1 / h := by positivity
  obtain ⟨β, b1, b2, b3, -⟩ :=
    base_vals (Φ := Φ) (h := h') (a := -1) (b := 1 / h + 1)
      (((hol.comp (g := η) (f := fun w : ℂ => -(h : ℂ) * w + h * I) (by fun_prop)
              fun w (hw : w ∈ Ioo (-1 : ℝ) (1 / h + 1) ×ℂ Ioo 0 1) =>
              mem w hw.2).neg).add_const
        _)
      (fun w hw => by
        have := maps (mem w hw.2); rw [im2]
        exact ⟨by linarith [this.2], by linarith [this.1]⟩)
      (fun x hx => by
        refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
        obtain ⟨δ, d1, d2⟩ := top ε hε
        refine ⟨min 1 (δ / h), by positivity, fun {y} hy hd => ?_⟩
        have hy0 : 0 < y := hy
        rw [Real.dist_0_eq_abs, abs_of_pos hy0] at hd
        have hy1 : (x + y * I : ℂ).im = y := by simp
        have hm := mem (x + y * I) (by rw [hy1]; exact ⟨hy0, hd.trans_le (min_le_left _ _)⟩)
        have h2 :=
          d2 _ hm
            (by
              rw [im1, hy1]
              have := (lt_div_iff₀ hh).1 (hd.trans_le (min_le_right _ _))
              nlinarith)
        have h3 := (maps hm).2
        rw [Real.dist_0_eq_abs, im2, abs_of_pos (by linarith)]; linarith)
  have m0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) (1 / h + 1) := ⟨by norm_num, by positivity⟩
  have m1 : 1 / h ∈ Ioo (-1 : ℝ) (1 / h + 1) := ⟨by linarith, by linarith⟩
  have v :
    ∀ x : ℝ, Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (x : ℂ)) :=
    fun x =>
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, by filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy⟩
    have : ContinuousAt (fun y : ℝ => (x + y * I : ℂ)) 0 := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have l1 := (b3 _ m1).comp (v (1 / h))
  have l0 := ((b3 _ m0).comp (v 0)).add_const (d : ℂ)
  have e : β (1 / h) = β 0 + d :=
    by
    have :=
      tendsto_nhds_unique
        (l1.congr'
          (by
            filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
            have hm := mem ((1 / h : ℝ) + y * I) (by simpa using hy)
            have e1 :
              -(h : ℂ) * ((0 : ℝ) + y * I) + h * I =
                (-(h : ℂ) * ((1 / h : ℝ) + y * I) + h * I) + 1 :=
              by
              have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
              push_cast; field_simp; ring
            simp only [Function.comp, hΦ]
            rw [e1, per _ hm]; ring))
        l0
    exact_mod_cast this
  have := b1 m0 m1 b0
  rw [e] at this
  exact_mod_cast (by linarith : (0 : ℝ) < d)

/-- **The inclusion in the strips.** -/
theorem exists_et (hA' : IsCompact A') (hAA : A ⊆ A') (hA'D : A' ⊆ D) (hA : IsCompact A)
    (B : AC A' (D \ A') E h) (C : AC A (D \ A) P h') (fB : ∀ z ∈ S h, ∀ w ∈ S h, E z =
    E w → ∃ i : ℤ, w = z + i)
    (fC : ∀ z ∈ S h', ∀ w ∈ S h', P z = P w → ∃ i : ℤ, w = z + i) : ∃ η, Et η h h' 1 ∧ ∀ z ∈ S h,
        P (η z) = E z := by
  have hh := B.h_pos
  have hh' := C.h_pos
  have hE : MapsTo E (S h) (D \ A) := fun z hz => ⟨(B.maps hz).1, fun h1 => (B.maps hz).2 (hAA h1)⟩
  have m0 : ((h / 2 : ℝ) : ℂ) * I ∈ S h := by constructor <;> simp only [im_ofReal_mul, I_im,
      mul_one] <;> linarith
  obtain ⟨a, ha, ha'⟩ := C.surj _ (hE m0)
  obtain ⟨η, n1, n2, n3, n4⟩ := C.lift _ (convex_S h) E B.diff.continuousOn hE _ m0 a ha ha'
  have hol : DifferentiableOn ℂ η (S h) := C.lift_diff (isOpen_S h) B.diff n1 n2 n3
  have iP : ∀ z ∈ S h', ∀ n : ℤ, P (z + n) = P z := fun z hz n => by rw [Funnel.per_int (f :=
      P) (c := 0) (fun z hz => by rw [C.period z hz, add_zero]) hz]; ring
  have iE : ∀ z ∈ S h, ∀ n : ℤ, E (z + n) = E z := fun z hz n => by rw [Funnel.per_int (f :=
      E) (c := 0) (fun z hz => by rw [B.period z hz, add_zero]) hz]; ring
  -- the period
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ z ∈ S h, η (z + 1) = η z + d := by
    obtain ⟨d, hd⟩ := fC _ (n2 m0) _ (n2 (add_one_mem m0)) (by rw [n3 _ m0, n3 _ (add_one_mem m0),
        B.period _ m0])
    exact ⟨d, C.uniq (convex_S h).isPreconnected (f := fun z => η (z + 1)) (g := fun z => η z + d)
        (n1.comp (by fun_prop) fun z hz => add_one_mem hz) (n1.add continuousOn_const)
        (fun z hz => n2 (add_one_mem hz))
      (fun z hz => by rw [n3 _ (add_one_mem hz), B.period z hz, iP _ (n2 hz), n3 z hz]) m0 hd⟩
  have hdn : ∀ z ∈ S h, ∀ n : ℤ, η (z + n) = η z + n * d := fun z hz n => Funnel.per_int (f := η)
      (c := (d : ℂ)) hd hz n
  -- the top
  have top : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, h - δ < z.im → h' - ε < (η z).im := fun ε hε => by
    obtain ⟨δ, d1, d2⟩ := up B fB (low_cpt hA C (s := h' - ε) (by linarith)) (union_subset
        (hAA.trans hA'D) (by rintro _ ⟨z, hz, rfl⟩; exact (C.maps hz.1).1))
    refine ⟨δ, d1, fun z hz h1 => ?_⟩
    by_contra! h2
    exact absurd (d2 z hz (.inr ⟨η z, ⟨n2 hz, h2⟩, n3 z hz⟩)) (not_le.2 h1)
  have dpos := per_pos hh hol n2 hd top
  obtain ⟨ε₀, k1, k2⟩ := up C fC hA' hA'D
  -- the period is one
  have d1 : d = 1 := by
    set ε := min ε₀ h' with hε
    have hε0 : 0 < ε := lt_min k1 hh'
    set S' : Set ℂ := {w | h' - ε < w.im ∧ w.im < h'} with hS'
    have sS : S' ⊆ S h' := fun w hw => ⟨by linarith [hw.1, min_le_right ε₀ h'], hw.2⟩
    have sc : Convex ℝ S' := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    have hP : MapsTo P S' (D \ A') := fun w hw => ⟨(C.maps (sS hw)).1, fun h1 => by
        linarith [k2 w (sS hw) h1, hw.1, min_le_left ε₀ h']⟩
    set w₀ : ℂ := ((h' - ε / 2 : ℝ) : ℂ) * I
    have hw₀ : w₀ ∈ S' := by constructor <;> simp only [w₀, im_ofReal_mul, I_im, mul_one]
        <;> linarith
    have hw₁ : w₀ + 1 ∈ S' := by simpa [S'] using hw₀
    obtain ⟨z₀, hz₀, hz₀'⟩ := B.surj _ (hP hw₀)
    obtain ⟨ζ, z1, z2, z3, z4⟩ := B.lift _ sc P (C.diff.continuousOn.mono sS) hP _ hw₀ z₀ hz₀ hz₀'
    obtain ⟨k, hk⟩ := fC _ (sS hw₀) _ (n2 (z2 hw₀)) (by rw [n3 _ (z2 hw₀), z3 _ hw₀])
    have e1 : ∀ w ∈ S', η (ζ w) = w + k := C.uniq sc.isPreconnected (f := fun w => η (ζ w)) (g :=
        fun w => w + k) (n1.comp z1 z2) (by fun_prop) (fun w hw => n2 (z2 hw))
      (fun w hw => by rw [n3 _ (z2 hw), z3 w hw, iP _ (sS hw)]) hw₀ hk
    obtain ⟨e, he⟩ := fB _ (z2 hw₀) _ (z2 hw₁) (by rw [z3 _ hw₀, z3 _ hw₁, C.period _ (sS hw₀)])
    have e2 := e1 _ hw₁
    rw [he, hdn _ (z2 hw₀), e1 _ hw₀] at e2
    have e3 : (e : ℂ) * d = 1 := by linear_combination e2
    have e4 : e * d = 1 := by exact_mod_cast e3
    exact (Int.eq_one_or_neg_one_of_mul_eq_one' e4).elim (fun h => h.2) fun h => by omega
  subst d1
  refine ⟨η, ⟨hh, hh', one_pos, hol, fun z hz w hw h1 => ?_, n2, fun z hz => by
      simpa using hd z hz, top, ⟨ε₀, k1, fun w hw h1 => ?_⟩, ?_⟩, n3⟩
  · obtain ⟨n, rfl⟩ := fB z hz w hw (by rw [← n3 z hz, h1, n3 w hw])
    rw [hdn z hz] at h1
    have : (n : ℂ) = 0 := by push_cast at h1; linear_combination -h1
    rw [this, add_zero]
  · obtain ⟨z, hz, e⟩ := B.surj (P w) ⟨(C.maps hw).1, fun h2 => absurd (k2 w hw h2)
      (not_le.2 (by linarith))⟩
    obtain ⟨n, hn⟩ := fC _ (n2 hz) w hw (by rw [n3 z hz, e])
    exact ⟨z + n, add_mem hz n, by rw [hdn z hz, hn]; push_cast; ring⟩
  · obtain ⟨ε, e1, e2⟩ := up C fC (low_cpt hA' B (s := h / 2) (by linarith)) (union_subset hA'D
      (by rintro _ ⟨z, hz, rfl⟩; exact (B.maps hz.1).1))
    exact ⟨ε, e1, h / 2, by positivity, fun z hz h1 => e2 _ (n2 hz) (.inr ⟨z, ⟨hz, h1.le⟩,
        (n3 z hz).symm⟩)⟩

end MLC.Wr5
