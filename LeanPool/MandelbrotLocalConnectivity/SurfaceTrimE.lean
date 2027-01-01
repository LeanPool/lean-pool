/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-! ## 12. The kept leaves -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

lemma cont_leaf {m : ℕ} {X : Fin m → ℝ} {Z : Type*} [TopologicalSpace Z] {g : Fin m → ℂ → Z}
    {O : Fin m → Set ℂ} (hg : ∀ a, ContinuousOn (g a) (O a)) {y : ℝ}
    (hO : ∀ ℓ ∈ Lv X, ((ℓ.2 : ℂ) + y * I) ∈ O ℓ.1) :
    ContinuousOn (fun ℓ : Fin m × ℝ => g ℓ.1 (ℓ.2 + y * I)) (Lv X) :=
  by
  rintro ⟨a, x⟩ hℓ
  have h1 :
    ContinuousWithinAt (fun ℓ : Fin m × ℝ => g a (ℓ.2 + y * I)) (Lv X ∩ {ℓ | ℓ.1 = a})
      (a, x) :=
    by
    refine ContinuousWithinAt.comp (t := O a) (hg a _ (hO _ hℓ)) (by fun_prop) ?_
    rintro ⟨a', x'⟩ ⟨h2, h3⟩
    obtain rfl : a' = a := h3
    exact hO _ h2
  have h2 : {ℓ : Fin m × ℝ | ℓ.1 = a} ∈ 𝓝 (a, x) :=
    (isOpen_discrete { a }).preimage continuous_fst |>.mem_nhds rfl
  rw [continuousWithinAt_inter h2] at h1
  refine h1.congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with ℓ hℓ'
  rw [show ℓ.1 = a from hℓ']

/-- Conditions for all `y` in a set, each closed in `ℓ`, define a measurable set of leaves.
-/
lemma meas_forall {m : ℕ} {X : Fin m → ℝ} {Z : Type*} [TopologicalSpace Z]
    {f : Fin m × ℝ → ℝ → Z} {s : Set ℝ} {C : Set Z} (hC : IsClosed C)
    (hf : ∀ y ∈ s, ContinuousOn (fun ℓ => f ℓ y) (Lv X)) :
    MeasurableSet {ℓ | ℓ ∈ Lv X ∧ ∀ y ∈ s, f ℓ y ∈ C} :=
  by
  have h1 :
    ∀ y ∈ s, ∃ u : Set (Fin m × ℝ), IsClosed u ∧ (fun ℓ => f ℓ y) ⁻¹' C ∩ Lv X = u ∩ Lv X :=
    fun y hy => continuousOn_iff_isClosed.1 (hf y hy) C hC
  choose! u hu h2 using h1
  have h3 : {ℓ | ℓ ∈ Lv X ∧ ∀ y ∈ s, f ℓ y ∈ C} = Lv X ∩ ⋂ y ∈ s, u y :=
    by
    ext ℓ; simp only [mem_inter_iff, mem_iInter]
    refine and_congr_right fun hℓ => forall₂_congr fun y hy => ?_
    have := Set.ext_iff.1 (h2 y hy) ℓ
    simpa [hℓ] using this
  rw [h3]; exact meas_Lv.inter (isClosed_biInter hu).measurableSet

lemma cont_leaf₂ {m : ℕ} {X : Fin m → ℝ} {Z : Type*} [TopologicalSpace Z]
    {g : Fin m → ℂ → Z} {O : Fin m → Set ℂ} (hg : ∀ a, ContinuousOn (g a) (O a))
    (hO : ∀ ℓ ∈ Lv X, ∀ y ∈ Ioo (0 : ℝ) 1, ((ℓ.2 : ℂ) + y * I) ∈ O ℓ.1) :
    ContinuousOn (fun q : (Fin m × ℝ) × ℝ => g q.1.1 (q.1.2 + q.2 * I)) (Lv X ×ˢ Ioo 0 1) :=
  by
  rintro ⟨⟨a, x⟩, y⟩ hℓ
  have h1 :
    ContinuousWithinAt (fun q : (Fin m × ℝ) × ℝ => g a (q.1.2 + q.2 * I))
      ((Lv X ×ˢ Ioo 0 1) ∩ {q | q.1.1 = a}) ((a, x), y) :=
    by
    refine ContinuousWithinAt.comp (t := O a) (hg a _ (hO _ hℓ.1 _ hℓ.2)) (by fun_prop) ?_
    rintro ⟨⟨a', x'⟩, y'⟩ ⟨h2, h3⟩
    obtain rfl : a' = a := h3
    exact hO _ h2.1 _ h2.2
  have h2 : {q : (Fin m × ℝ) × ℝ | q.1.1 = a} ∈ 𝓝 ((a, x), y) :=
    (isOpen_discrete { a }).preimage (continuous_fst.comp continuous_fst) |>.mem_nhds rfl
  rw [continuousWithinAt_inter h2] at h1
  refine h1.congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq'
  rw [show q.1.1 = a from hq']

/--
Projection along a compact interval: the leaves that meet a closed condition over `[u, v]` form a
measurable set.
-/
lemma meas_exists {m : ℕ} {X : Fin m → ℝ} {Z : Type*} [TopologicalSpace Z]
    {f : Fin m × ℝ → ℝ → Z}
    (hf : ContinuousOn (fun q : (Fin m × ℝ) × ℝ => f q.1 q.2) (Lv X ×ˢ Ioo 0 1)) {C : Set Z}
    (hC : IsClosed C) {u v : ℝ} (hu : 0 < u) (hv : v < 1) :
    MeasurableSet {ℓ | ℓ ∈ Lv X ∧ ∃ y ∈ Icc u v, f ℓ y ∈ C} :=
  by
  let g : Lv X × Icc u v → Z := fun q => f q.1 q.2
  have hg : Continuous g :=
    hf.comp_continuous (f := fun q : Lv X × Icc u v => ((q.1 : Fin m × ℝ), (q.2 : ℝ)))
      (by fun_prop) fun q => ⟨q.1.property, hu.trans_le q.2.property.1, q.2.property.2.trans_lt hv⟩
  have h1 : IsClosed (Prod.fst '' (g ⁻¹' C)) :=
    isClosedMap_fst_of_compactSpace _ (hC.preimage hg)
  have h2 :
    {ℓ | ℓ ∈ Lv X ∧ ∃ y ∈ Icc u v, f ℓ y ∈ C} = Subtype.val '' (Prod.fst '' (g ⁻¹' C)) :=
    by
    ext ℓ; constructor
    · rintro ⟨h3, y, hy, h4⟩; exact ⟨⟨ℓ, h3⟩, ⟨(⟨ℓ, h3⟩, ⟨y, hy⟩), h4, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨ℓ', h3⟩, ⟨y, hy⟩⟩, h4, rfl⟩, rfl⟩; exact ⟨h3, y, hy, h4⟩
  rw [h2]; exact meas_Lv.subtype_image h1.measurableSet

lemma cont_lp :
    ContinuousOn (fun q : (Fin D.m × ℝ) × ℝ => lp D.qh (q.1, q.2)) (Lv D.XH ×ˢ Ioo 0 1) :=
  cont_leaf₂ (g := D.qh) (O := fun a => Bx (D.XH a)) (fun a => (D.rh.hol a).continuousOn)
    fun _ hℓ _ hy => leaf_mem hℓ hy

lemma cont_zt (E : D.Quads h P) :
    ContinuousOn (fun q : (Fin D.m × ℝ) × ℝ => E.zt q.1 q.2) (Lv D.XH ×ˢ Ioo 0 1) :=
  cont_leaf₂ (g := fun a => E.Φ (a, true)) (O := fun a => Qd (D.XH a))
    (fun a => (E.hol (a, true)).continuousOn) fun _ hℓ _ hy => Bx_sub_Qd _ (leaf_mem hℓ hy)

/-- Only finitely many leaves meet a finite set. -/
lemma finite_leaves {W : Set ℂ} (hW : W.Finite) :
    {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo (0 : ℝ) 1, lp D.qh (ℓ, y) ∈ W}.Finite :=
  by
  have hinj :
    InjOn (fun q : (Fin D.m × ℝ) × ℝ => lp D.qh (q.1, q.2)) (Lv D.XH ×ˢ Ioo 0 1) :=
    by
    rintro ⟨⟨a, x⟩, y⟩ ⟨h1, h2⟩ ⟨⟨a', x'⟩, y'⟩ ⟨h1', h2'⟩ h3
    have h4 := leaf_mem h1 h2
    have h4' := leaf_mem h1' h2'
    obtain rfl : a = a' := by
      by_contra hne
      exact disjoint_left.1 (D.rh.disj a a' hne) ⟨_, h4, rfl⟩ ⟨_, h4', h3.symm⟩
    have h5 := D.rh.inj a h4 h4' h3
    have h6 : x = x' := by simpa using congrArg re h5
    have h7 : y = y' := by simpa using congrArg im h5
    rw [h6, h7]
  have h1 :
    ((Lv D.XH ×ˢ Ioo 0 1) ∩
        (fun q : (Fin D.m × ℝ) × ℝ => lp D.qh (q.1, q.2)) ⁻¹' W).Finite :=
    Finite.of_finite_image (hW.subset (by rintro _ ⟨q, hq, rfl⟩; exact hq.2))
      (hinj.mono inter_subset_left)
  exact (h1.image Prod.fst).subset fun ℓ ⟨h2, y, hy, h3⟩ => ⟨(ℓ, y), ⟨⟨h2, hy⟩, h3⟩, rfl⟩

lemma lm_finite {A : Set (Fin D.m × ℝ)} (hA : A.Finite) : lm D.XH A = 0 :=
  by
  rw [lm_apply hA.measurableSet]
  exact
    Finset.sum_eq_zero fun a _ =>
      measure_mono_null inter_subset_left
        ((hA.preimage (f := Prod.mk a) (fun x _ y _ h => congrArg Prod.snd h)).measure_zero
          _)

/--
the leaf stays near its initial ideal interval below `y₁`, near its final one above `y₂`, and away
from the disks in between
-/
def Mid (E : D.Quads h P) (t₀ η y₁ y₂ : ℝ) : Set (Fin D.m × ℝ) :=
  {ℓ |
    ℓ ∈ Lv D.XH ∧
      (∀ y ∈ Ioc 0 y₁, (E.zt ℓ y).im ≤ t₀ / 2) ∧
        (∀ y ∈ Ico y₂ 1, (E.M' (ℓ.1, true) (E.zt ℓ y)).im ≤ t₀ / 2) ∧
          ∀ y ∈ Icc y₁ y₂, ∀ j, lp D.qh (ℓ, y) ∉ Vt K P η j}

lemma M'_zt (E : D.Quads h P) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    E.M' (ℓ.1, true) (E.zt ℓ y) =
      E.Φ (ℓ.1, false) (((D.XH ℓ.1 - ℓ.2 : ℝ) : ℂ) + ((1 - y : ℝ) : ℂ) * I) :=
  by
  have h1 : E.Ψ (ℓ.1, true) (E.zt ℓ y) = ℓ.2 + y * I :=
    E.Ψ_Φ (ℓ.1, true) (Bx_sub_Qd _ (leaf_mem hℓ hy))
  rw [Canon.Quads.M', h1]
  change E.Φ (ℓ.1, false) _ = _
  congr 1; simp only [rot]; push_cast; ring

lemma meas_Mid (E : D.Quads h P) (T : Strips R U h P) {t₀ η y₁ y₂ : ℝ}
    (H : ThinAt R U h P t₀) (hη : 0 < η) (hη' : η ≤ t₀) (h1 : 0 < y₁) (h12 : y₁ < y₂)
    (h2 : y₂ < 1) : MeasurableSet (Mid E t₀ η y₁ y₂) :=
  by
  have hm :
    ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → ∀ ℓ ∈ Lv D.XH, ((ℓ.2 : ℂ) + y * I) ∈ Qd (D.XH ℓ.1) :=
    fun hy ℓ hℓ => Bx_sub_Qd _ (leaf_mem hℓ hy)
  have e1 :=
    meas_forall (X := D.XH) (f := fun ℓ y => (E.zt ℓ y).im) (s := Ioc 0 y₁) (C :=
      Iic (t₀ / 2)) isClosed_Iic fun y hy =>
      continuous_im.comp_continuousOn
        (cont_leaf (g := fun a => E.Φ (a, true)) (O := fun a => Qd (D.XH a))
          (fun a => (E.hol (a, true)).continuousOn) (hm ⟨hy.1, by linarith [hy.2]⟩))
  have e2 :=
    meas_forall (X := D.XH) (f := fun ℓ y => (E.M' (ℓ.1, true) (E.zt ℓ y)).im) (s :=
      Ico y₂ 1) (C := Iic (t₀ / 2)) isClosed_Iic fun y hy =>
      continuous_im.comp_continuousOn
        (cont_leaf (g := fun a w => E.M' (a, true) (E.Φ (a, true) w)) (O := fun a =>
          Qd (D.XH a))
          (fun a =>
            (E.cont_M' (a, true)).comp (E.hol (a, true)).continuousOn
              (E.bij (a, true)).mapsTo)
          (hm ⟨by linarith [hy.1], hy.2⟩))
  have hV : IsClosed (⋃ j, Vt K P η j)ᶜ :=
    (isOpen_iUnion fun j => (T.cov j).collar.nhd η hη (by linarith [H.lt j])).isClosed_compl
  have e3 :=
    meas_forall (X := D.XH) (f := fun ℓ y => lp D.qh (ℓ, y)) (s := Icc y₁ y₂) hV fun y hy =>
      cont_leaf (g := D.qh) (O := fun a => Bx (D.XH a)) (fun a => (D.rh.hol a).continuousOn)
        fun ℓ hℓ => leaf_mem hℓ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  convert (e1.inter e2).inter e3 using 1
  ext ℓ
  simp only [Mid, mem_ofPred_eq, mem_inter_iff, mem_Iic, mem_compl_iff, mem_iUnion,
    not_exists]
  tauto

/--
**The exceptional leaves have small mass** ([Jas26a, 3.2]: "for `ε` small, outside an exceptional
set of leaves of mass less than 1").
-/
theorem exists_kept (E : D.Quads h P) (T : Strips R U h P) {t₀ η₀ : ℝ}
    (H : ThinAt R U h P t₀) (hη₀ : 0 < η₀) (hη₀' : η₀ ≤ t₀) :
    ∃ η > 0,
      η ≤ η₀ ∧
        ∃ L : Set (Fin D.m × ℝ),
          MeasurableSet L ∧
            L ⊆ Lv D.XH ∧
              (lm D.XH).real Lᶜ ≤ 1 ∧
                ∀ ℓ ∈ L, ∃ y₁ y₂, 0 < y₁ ∧ y₁ < y₂ ∧ y₂ < 1 ∧ ℓ ∈ Mid E t₀ η y₁ y₂ :=
  by
  let ε : ℕ → ℝ := fun m => η₀ / (m + 1)
  have hε : ∀ m, 0 < ε m := fun m => by positivity
  have hε' : ∀ m, ε m ≤ η₀ := fun m =>
    div_le_self hη₀.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let G : ℕ → Set (Fin D.m × ℝ) := fun m =>
    ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < 1 },
      Mid E t₀ (ε m) q.val.1 q.val.2
  have hGm : ∀ m, MeasurableSet (G m) := fun m =>
    .iUnion fun q => meas_Mid E T H (hε m) ((hε' m).trans hη₀') q.property.1 q.property.2.1
        q.property.2.2
  have hmono : Monotone G := fun m m' hmm =>
    iUnion_mono fun q ℓ hℓ =>
      ⟨hℓ.1, hℓ.2.1, hℓ.2.2.1, fun y hy j hj =>
        hℓ.2.2.2 y hy j
          (Strips.Vt_mono
            (div_le_div_of_nonneg_left hη₀.le (by positivity)
              (by
                have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
                linarith))
            j hj)⟩
  have hU : Lv D.XH ⊆ ⋃ m, G m := by
    intro ℓ hℓ
    have hℓ' : 0 < ℓ.2 ∧ ℓ.2 < D.XH ℓ.1 := hℓ
    have ht : 0 < t₀ / 2 := by have := H.pos; positivity
    obtain ⟨r₁, hr₁, e1⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 ((zt_zero E hℓ).eventually_lt_const ht)
    have e2 :=
      (E.leaf_start (ℓ.1, false) (D.XH ℓ.1 - ℓ.2)
            ⟨by linarith, by change _ < D.XH ℓ.1 + 1; linarith⟩).eventually_lt_const
        ht
    obtain ⟨r₂, hr₂, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e2
    have hr₁' : (0 : ℝ) < r₁ := hr₁
    have hr₂' : (0 : ℝ) < r₂ := hr₂
    obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < min r₁ (1 / 2) by positivity)
    obtain ⟨q₂, h3, h4⟩ :=
      exists_rat_btwn
        (show max (1 - r₂) (1 / 2) < (1 : ℝ) from max_lt (by linarith) (by norm_num))
    rw [lt_min_iff] at h2
    rw [max_lt_iff] at h3
    have hc : IsCompact ((fun y => lp D.qh (ℓ, y)) '' Icc (q₁ : ℝ) q₂) :=
      isCompact_Icc.image_of_continuousOn fun y hy =>
        (leaf_diff hℓ
            ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
    have e3 :
      ∀ j,
        ∃ δ > 0,
          ∀ z ∈ S (h j / 2),
            z.im < δ → P j z ∈ ((fun y => lp D.qh (ℓ, y)) '' Icc (q₁ : ℝ) q₂)ᶜ :=
      fun j =>
      (T.cov j).collar.low _ hc.isClosed.isOpen_compl
        (by
          rintro x hx ⟨y, hy, rfl⟩
          exact
            (leaf_U hℓ ⟨by linarith [hy.1], by linarith [hy.2]⟩).2 (mem_iUnion.2 ⟨j, hx⟩))
    choose δ hδ e3 using e3
    obtain ⟨δ₀, hδ₀, e4⟩ := Strips.exists_min hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (η₀ / δ₀)
    have e5 : ε m < δ₀ := by
      rw [div_lt_iff₀ hδ₀] at hm
      change η₀ / (m + 1) < δ₀
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    refine
      mem_iUnion.2
        ⟨m,
          mem_iUnion.2
            ⟨⟨(q₁, q₂), h1, by linarith, h4⟩, hℓ, fun y hy =>
              (e1 ⟨hy.1, by linarith [hy.2]⟩ : _ < _).le, fun y hy => ?_, fun y hy j hj =>
              ?_⟩⟩
    · rw [M'_zt E hℓ ⟨by linarith [hy.1], hy.2⟩]
      exact (e2 ⟨by linarith [hy.2], by linarith [hy.1]⟩ : _ < _).le
    · rcases hj with hj | ⟨w, hw, hj⟩
      · exact (leaf_U hℓ ⟨by linarith [hy.1], by linarith [hy.2]⟩).2 (mem_iUnion.2 ⟨j, hj⟩)
      · exact
          e3 j w ⟨hw.1, hw.2.trans_le (by linarith [hε' m, H.lt j])⟩
            (hw.2.trans (e5.trans_le (e4 j))) ⟨y, hy, hj.symm⟩
  have hlim :=
    tendsto_measure_iInter_atTop (μ := lm D.XH) (s := fun m => (G m)ᶜ)
      (fun m => (hGm m).compl.nullMeasurableSet)
      (fun m m' hmm => compl_subset_compl.2 (hmono hmm)) ⟨0, measure_ne_top _ _⟩
  have h0 : lm D.XH (⋂ m, (G m)ᶜ) = 0 :=
    by
    refine
      measure_mono_null (t := (Lv D.XH)ᶜ)
        (by rw [← compl_iUnion]; exact compl_subset_compl.2 hU) ?_
    rw [lm_apply meas_Lv.compl]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show {x | (a, x) ∈ (Lv D.XH)ᶜ} ∩ Ioo 0 (D.XH a) = ∅ from
        eq_empty_of_forall_notMem fun x hx => hx.1 hx.2,
      measure_empty]
  rw [h0] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const one_pos).exists
  refine
    ⟨ε m, hε m, hε' m, G m, hGm m, iUnion_subset fun q ℓ hℓ => hℓ.1, ?_, fun ℓ hℓ => ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm.le)
  · obtain ⟨q, hq⟩ := mem_iUnion.1 hℓ
    exact ⟨_, _, q.property.1, q.property.2.1, q.property.2.2, hq⟩

theorem true_end (E : D.Quads h P) (T : Strips R U h P) (hn : (n : ZMod p) = 0)
    {t₀ η t a b y₁ y₂ : ℝ} (H : Fine R hn U h P t₀ η t) {ℓ : Fin D.m × ℝ}
    (hℓ : ℓ ∈ Mid E t₀ η y₁ y₂) (Z : Trim R hn E t₀ η t ℓ a b)
    (hb : F^[n] (lp D.qh (ℓ, b)) ∈ U) :
    InDisk R P t (R.prim hn (D.ht ℓ.1)) (lp D.qh (ℓ, b)) ∧
      (E.M' (ℓ.1, true) (E.zt ℓ b)).im < η :=
  by
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨Z.a_pos.trans Z.lt, Z.b_lt⟩
  have ht0 := H.thin.pos
  obtain ⟨j, h3, h4, h5⟩ := Z.stop.resolve_left (not_not.2 hb)
  have h6 : lp D.qh (ℓ, b) ∈ Vt K P η j :=
    H.prim j _ h3 (Strips.Vc_sub_Vt (by linarith [H.pos]) j h4)
  have hzm := zt_mem E hℓ.1 hbI
  have h7 : y₂ < b := by
    by_contra hcon
    push Not at hcon
    rcases le_or_gt y₁ b with h8 | h8
    · exact hℓ.2.2.2 b ⟨h8, hcon⟩ j h6
    · have h9 := hℓ.2.1 b ⟨hbI.1, h8.le⟩
      rw [← P_zt E hℓ.1 hbI] at h6
      have h10 := (T.low H.thin (by linarith [H.η_le]) ⟨hzm.1, by linarith⟩).1 h6
      linarith [h5 h10.1]
  have h8 := hℓ.2.2.1 b ⟨h7.le, hbI.2⟩
  have hM := E.M'_mem (ℓ.1, true) hzm
  have h9 : P (D.ht ℓ.1) (E.M' (ℓ.1, true) (E.zt ℓ b)) = lp D.qh (ℓ, b) :=
    (E.P_M' (ℓ.1, true) hzm).trans (P_zt E hℓ.1 hbI)
  rw [← h9] at h6
  obtain ⟨rfl, h10⟩ :=
    (T.low H.thin (by linarith [H.η_le]) (z := E.M' (ℓ.1, true) (E.zt ℓ b)) (i := D.ht ℓ.1)
          ⟨hM.1, by linarith⟩).1
      h6
  exact ⟨⟨h3, h4⟩, h10⟩

/-! ### Measurability of the ends of the trimmed lifts -/

section MeasTrim
variable (E : D.Quads h P) (T : Strips R U h P) (hn : (n : ZMod p) = 0) {t₀ η t : ℝ}
  (H : Fine R hn U h P t₀ η t)
include T H

omit [NeZero p] in
lemma PR_closed (j : ZMod p) : IsClosed (PR R hn P t j) :=
  by
  have hs : Vc K P t j ⊆ R.W j ∩ U :=
    (Strips.Vc_sub_Vt (by linarith [H.le_η, H.η_le, H.pos]) j).trans (H.thin.sub j)
  exact
    Strips.closed_part (R.prim hn j)
      (T.compact_Vc H.thin H.pos (by linarith [H.le_η, H.η_le, H.pos]) j)
      (hs.trans inter_subset_left)

lemma PR_low {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (h1 : lp D.qh (ℓ, y) ∈ PR R hn P t (D.hs ℓ.1)) (h2 : (E.zt ℓ y).im < t₀) :
    (E.zt ℓ y).im ≤ η :=
  by
  have h3 : lp D.qh (ℓ, y) ∈ Vt K P η (D.hs ℓ.1) :=
    H.prim _ _ h1.1 (Strips.Vc_sub_Vt (by linarith [H.pos]) _ h1.2)
  rw [← P_zt E hℓ hy] at h3
  exact
    ((T.low H.thin (by linarith [H.le_η, H.η_le, H.pos]) ⟨(zt_mem E hℓ hy).1, h2⟩).1
          h3).2.le

omit H in
/-- the leaves that stay in `U_N` up to the height `q` -/
lemma meas_dom {q : ℝ} (hq : q < 1) :
    MeasurableSet {ℓ | ℓ ∈ Lv D.XH ∧ ∀ s ∈ Ioc 0 q, lp D.qh (ℓ, s) ∈ F^[n] ⁻¹' U} :=
  by
  classical
  have hUo : IsClosed (F^[n] ⁻¹' U)ᶜ :=
    (T.hU.preimage (R.dbl.cont.iterate n)).isClosed_compl
  have h1 :
    {ℓ | ℓ ∈ Lv D.XH ∧ ∀ s ∈ Ioc 0 q, lp D.qh (ℓ, s) ∈ F^[n] ⁻¹' U} =
      Lv D.XH \
        ⋃ m : ℕ,
          {ℓ |
            ℓ ∈ Lv D.XH ∧
              ∃ y ∈ Icc (1 / ((m : ℝ) + 1)) q, lp D.qh (ℓ, y) ∈ (F^[n] ⁻¹' U)ᶜ} :=
    by
    ext ℓ; constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun h4 => ?_⟩
      obtain ⟨m, -, y, hy, h5⟩ := mem_iUnion.1 h4
      exact h5 (h3 y ⟨lt_of_lt_of_le (by positivity) hy.1, hy.2⟩)
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun s hs => ?_⟩
      by_contra h4
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs.1
      exact h3 (mem_iUnion.2 ⟨m, h2, s, ⟨hm.le, hs.2⟩, h4⟩)
  rw [h1]; exact meas_Lv.diff (.iUnion fun m => meas_exists cont_lp hUo (by positivity) hq)

lemma meas_aT (r : ℝ) : MeasurableSet {ℓ | ℓ ∈ Lv D.XH ∧ r < aT R hn E t₀ t ℓ} :=
  by
  have ht := H.pos
  have hUo : IsOpen (F^[n] ⁻¹' U) :=
    T.hU.preimage
      (R.dbl.cont.iterate n)
  -- The condition at one height, for the leaves of one rectangle.
  have hc : ∀ a : Fin D.m, MeasurableSet {ℓ : Fin D.m × ℝ | ℓ.1 = a} := fun a =>
    (measurableSet_singleton a).preimage measurable_fst
  have h1 :
    {ℓ | ℓ ∈ Lv D.XH ∧ r < aT R hn E t₀ t ℓ} =
      ⋃ a : Fin D.m,
        ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ r < q.1 ∧ (q.2 : ℝ) < 1 },
          {ℓ : Fin D.m × ℝ | ℓ.1 = a} ∩
            ({ℓ | ℓ ∈ Lv D.XH ∧ ∀ s ∈ Ioc (0 : ℝ) q.val.2, lp D.qh (ℓ, s) ∈ F^[n] ⁻¹' U} ∩
              {ℓ |
                ℓ ∈ Lv D.XH ∧
                  ∃ y ∈ Icc (q.val.1 : ℝ) q.val.2,
                    (lp D.qh (ℓ, y), E.zt ℓ y) ∈ PR R hn P t (D.hs a) ×ˢ (im ⁻¹' Iic η)}) :=
    by
    ext ℓ
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hℓ, h2⟩
      obtain ⟨e1, e2, -⟩ := exists_trim E hℓ T hn H
      obtain ⟨y, hy, hry⟩ := exists_lt_of_lt_csSup e1 h2
      have hγ := (leaf_diff hℓ hy.1).continuousAt
      obtain ⟨ε, hε, h3⟩ :=
        Metric.eventually_nhds_iff.1
          (hγ.eventually_mem (hUo.mem_nhds (hy.2.1 y ⟨hy.1.1, le_rfl⟩)))
      obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn (show max r 0 < y from max_lt hry hy.1.1)
      obtain ⟨q₂, h6, h7⟩ :=
        exists_rat_btwn (show y < min (y + ε) 1 from lt_min (by linarith) hy.1.2)
      rw [max_lt_iff] at h4
      rw [lt_min_iff] at h7
      refine
        ⟨ℓ.1, ⟨(q₁, q₂), h4.2, h4.1, h7.2⟩, rfl, ⟨hℓ, fun s hs => ?_⟩, hℓ, y,
          ⟨h5.le, h6.le⟩, hy.2.2.1, PR_low E T hn H hℓ hy.1 hy.2.2.1 hy.2.2.2⟩
      rcases le_or_gt s y with h8 | h8
      · exact hy.2.1 s ⟨hs.1, h8⟩
      · exact
          h3 (by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have := hs.2
            simp only at this
            linarith)
    · rintro ⟨a, ⟨⟨q₁, q₂⟩, h3, h4, h5⟩, rfl, ⟨hℓ, h6⟩, -, y, hy, h7, h8⟩
      obtain ⟨e1, e2, -⟩ := exists_trim E hℓ T hn H
      simp only at h3 h4 h5 h6 hy
      have h8' : (E.zt ℓ y).im ≤ η := h8
      exact
        ⟨hℓ,
          (h4.trans_le hy.1).trans_le
            (le_csSup e2
              ⟨⟨h3.trans_le hy.1, hy.2.trans_lt h5⟩, fun s hs =>
                h6 s ⟨hs.1, hs.2.trans hy.2⟩, h7, by linarith [H.le_η, H.η_le]⟩)⟩
  rw [h1]
  refine .iUnion fun a => .iUnion fun q => (hc a).inter ((meas_dom T q.property.2.2).inter ?_)
  exact
    meas_exists (f := fun ℓ y => (lp D.qh (ℓ, y), E.zt ℓ y)) (cont_lp.prodMk (cont_zt E))
      ((PR_closed T hn H _).prod (isClosed_Iic.preimage continuous_im)) q.property.1 q.property.2.2

lemma meas_bT (r : ℝ) : MeasurableSet {ℓ | ℓ ∈ Lv D.XH ∧ bT R hn E t₀ t ℓ < r} :=
  by
  have hUo : IsClosed (F^[n] ⁻¹' U)ᶜ :=
    (T.hU.preimage (R.dbl.cont.iterate n)).isClosed_compl
  have hC : IsClosed ((F^[n] ⁻¹' U)ᶜ ∪ ⋃ j, PR R hn P t j) :=
    hUo.union (isClosed_iUnion_of_finite fun j => PR_closed T hn H j)
  have h1 :
    {ℓ | ℓ ∈ Lv D.XH ∧ bT R hn E t₀ t ℓ < r} =
      ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ (q.2 : ℝ) < r ∧ (q.2 : ℝ) < 1 },
        ({ℓ |
            ℓ ∈ Lv D.XH ∧
              ∃ y ∈ Icc (q.val.1 : ℝ) q.val.2,
                lp D.qh (ℓ, y) ∈ (F^[n] ⁻¹' U)ᶜ ∪ ⋃ j, PR R hn P t j} \
          {ℓ | ℓ ∈ Lv D.XH ∧ ¬aT R hn E t₀ t ℓ < q.val.1}) :=
    by
    ext ℓ
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hℓ, h2⟩
      obtain ⟨-, -, e1, e2, e3⟩ := exists_trim E hℓ T hn H
      obtain ⟨y, hy, hry⟩ := exists_lt_of_csInf_lt e1 h2
      obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn hy.1.1
      obtain ⟨q₂, h6, h7⟩ := exists_rat_btwn (show y < min r 1 from lt_min hry hy.1.2)
      rw [lt_min_iff] at h7
      exact
        ⟨⟨(q₁, q₂), e3.a_pos.trans h4, h7.1, h7.2⟩, ⟨hℓ, y, ⟨h5.le, h6.le⟩, hy.2⟩, fun h8 =>
          h8.2 h4⟩
    · rintro ⟨⟨⟨q₁, q₂⟩, h3, h4, h5⟩, ⟨hℓ, y, hy, h6⟩, h7⟩
      obtain ⟨-, -, e1, e2, e3⟩ := exists_trim E hℓ T hn H
      simp only at h3 h4 h5 hy
      have h8 : aT R hn E t₀ t ℓ < q₁ := by by_contra h8; exact h7 ⟨hℓ, h8⟩
      exact
        ⟨hℓ,
          (csInf_le e2 ⟨⟨h8.trans_le hy.1, hy.2.trans_lt h5⟩, h6⟩).trans_lt
            (hy.2.trans_lt h4)⟩
  rw [h1]
  refine
    MeasurableSet.iUnion fun q =>
      MeasurableSet.diff (meas_exists cont_lp hC q.property.1 q.property.2.2) ?_
  have h2 :
    {ℓ | ℓ ∈ Lv D.XH ∧ ¬aT R hn E t₀ t ℓ < q.val.1} =
      Lv D.XH ∩
        ⋂ m : ℕ, {ℓ | ℓ ∈ Lv D.XH ∧ (q.val.1 : ℝ) - 1 / ((m : ℝ) + 1) < aT R hn E t₀ t ℓ} :=
    by
    ext ℓ; simp only [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨h3, fun m => ⟨h3, ?_⟩⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [not_lt.1 h4]
    · rintro ⟨h3, h4⟩
      refine ⟨h3, fun h5 => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h5)
      linarith [(h4 m).2]
  rw [h2]; exact meas_Lv.inter (.iInter fun m => meas_aT E T hn H _)

end MeasTrim

/-! ## 13. Lifts of gaps -/

namespace Strips
variable (T : Strips R U h P)
include T

omit [NeZero p] in
/-- Lifts through the universal covering `P i`. -/
lemma lift_P {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (i : ZMod p)
    {J : Set E'} (hJ : Convex ℝ J) (hJo : IsOpen J) {γ : E' → ℂ} (hγ : ContinuousOn γ J)
    (hm : ∀ y ∈ J, γ y ∈ U \ ⋃ j, K j) {c : E'} (hc : c ∈ J) {z : ℂ} (hz : z ∈ S (h i))
    (hzc : P i z = γ c) :
    ∃ φ : E' → ℂ,
      ContinuousOn φ J ∧ (∀ y ∈ J, φ y ∈ S (h i)) ∧ (∀ y ∈ J, P i (φ y) = γ y) ∧ φ c = z :=
  by
  classical
  obtain ⟨hm', hcov⟩ := (T.cov i).cover
  obtain ⟨G, h1, h2⟩ :=
    exists_lift₀ hcov hJ hJo
      ⟨fun y : J => (⟨γ y, hm y y.property⟩ : ↥(U \ ⋃ j, K j)),
        (continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _⟩
      ⟨c, hc⟩ (e := ⟨z, hz⟩) (Subtype.ext hzc)
  refine
    ⟨fun y => if hy : y ∈ J then (G ⟨y, hy⟩).val else z, ?_, fun y hy => ?_, fun y hy => ?_,
      ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact
      (continuous_subtypeVal.comp G.continuous).congr fun y => by simp [Set.domRestrict]
  · simp only [hy, dite_true]; exact (G ⟨y, hy⟩).property
  · simp only [hy, dite_true]; exact congrArg Subtype.val (h2 ⟨y, hy⟩)
  · simp [hc, h1]

omit [NeZero p] in
lemma P_unique {A : Type*} [TopologicalSpace A] (i : ZMod p) {s : Set A}
    (hs : IsPreconnected s) {φ ψ : A → ℂ} (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s)
    (hφm : ∀ y ∈ s, φ y ∈ S (h i)) (hψm : ∀ y ∈ s, ψ y ∈ S (h i))
    (he : ∀ y ∈ s, P i (φ y) = P i (ψ y)) {c : A} (hc : c ∈ s) (h0 : φ c = ψ c) :
    EqOn φ ψ s := by
  obtain ⟨hm', hcov⟩ := (T.cov i).cover
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have h3 :=
    hcov.eq_of_comp_eq (g₁ := fun y : s => (⟨φ y, hφm y y.property⟩ : S (h i))) (g₂ := fun y : s =>
      ⟨ψ y, hψm y y.property⟩) ((continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _)
      ((continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _)
      (by funext y; exact Subtype.ext (he y y.property)) ⟨c, hc⟩ (Subtype.ext h0)
  exact fun y hy => congrArg Subtype.val (congrFun h3 ⟨y, hy⟩)

theorem exists_covers (hDC : Pseudo.DiskChart) {t₀ : ℝ} (H : ThinAt R U h P t₀) :
    Nonempty (Covers R h P t₀) :=
  by
  choose Q h1 h2 h3 k h4 h5 h6 h7 using T.exists_Q hDC H
  exact ⟨⟨Q, k, h1, h2, h3, h4, h5, h6, h7⟩⟩

end Strips

omit [NeZero p] in
lemma disk_over (Y : R.Disk) {z : ℂ} (hz : z ∈ Y.val.2) : F^[n] z ∈ R.W Y.val.1 := by
  obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1] at hz;
  exact (connectedComponentIn_subset _ _ hz : z ∈ F^[n] ⁻¹' R.W Y.val.1)

omit [NeZero p] in
lemma disk_open (Y : R.Disk) : IsOpen Y.val.2 := by
  obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1]
  exact ((R.nbds.cell _).isOpen.preimage (R.dbl.cont.iterate n)).connectedComponentIn

omit [NeZero p] in
lemma disk_comp (Y : R.Disk) {z : ℂ} (hz : z ∈ Y.val.2) :
    Y.val.2 = connectedComponentIn (F^[n] ⁻¹' R.W Y.val.1) z :=
  by
  obtain ⟨u, hu, h1⟩ := Y.property
  have h2 := hz
  rw [← h1] at h2
  exact h1.symm.trans (connectedComponentIn_eq h2)

omit [NeZero p] in
/-- Disks that share a point coincide. -/
lemma disk_unique {Y Y' : R.Disk} {z : ℂ} (h1 : z ∈ Y.val.2) (h2 : z ∈ Y'.val.2) : Y = Y' := by
  have h3 : Y.val.1 = Y'.val.1 := by
    by_contra hne; exact disjoint_left.1 (R.nbds.disj _ _ hne) (disk_over Y h1) (disk_over Y' h2)
  refine Subtype.ext (Prod.ext h3 ?_)
  rw [disk_comp Y h1, disk_comp Y' h2, h3]

section Gaps
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (H : Fine R hn U h P t₀ η t)
include T H

omit T in
omit [NeZero p] in
lemma Fine.Vc_sub (j : ZMod p) : Vc K P t j ⊆ R.W j ∩ U :=
  (Strips.Vc_sub_Vt (by linarith [H.le_η, H.η_le, H.pos]) j).trans (H.thin.sub j)

omit T in
omit [NeZero p] in
/-- a point is in some closed thin disk iff its image is -/
lemma inDisk_iff {z : ℂ} : (∃ Y, InDisk R P t Y z) ↔ F^[n] z ∈ ⋃ j, Vc K P t j := by
  constructor
  · rintro ⟨Y, -, h2⟩; exact mem_iUnion.2 ⟨_, h2⟩
  · intro h1
    obtain ⟨j, h1⟩ := mem_iUnion.1 h1
    have h2 := (H.Vc_sub j h1).1
    exact ⟨R.disk j z h2, mem_connectedComponentIn (F := F^[n] ⁻¹' R.W j) h2, h1⟩

omit H T [NeZero p] in
lemma mem_base {z : ℂ} (h1 : F^[n] z ∈ U) (h2 : ∀ Y, ¬InDisk R P t Y z)
    (H : Fine R hn U h P t₀ η t) : F^[n] z ∈ U \ ⋃ j, K j :=
  by
  refine ⟨h1, fun h3 => ?_⟩
  obtain ⟨j, h3⟩ := mem_iUnion.1 h3
  obtain ⟨Y, hY⟩ := (inDisk_iff H).2 (mem_iUnion.2 ⟨j, .inl h3⟩)
  exact h2 Y hY

omit [NeZero p] in
/-- An end of a gap lies on the boundary circle of its disk. -/
lemma bdry (C : Covers R h P t₀) {γ : ℝ → ℂ} {y₀ : ℝ} (hγ : ContinuousAt γ y₀) {Y : R.Disk}
    (hY : InDisk R P t Y (γ y₀)) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 y₀)
    (hfree : ∀ᶠ y in l, ∀ Y', ¬InDisk R P t Y' (γ y)) :
    ∃ z ∈ S (h Y.val.1), z.im = t ∧ C.Q Y z = γ y₀ :=
  by
  have ht := H.pos
  have h1 := H.le_η
  have h2 := H.η_le
  have hS0 : S t₀ ⊆ S (h Y.val.1) := S_mono (by linarith [H.thin.lt Y.val.1, H.thin.pos])
  have hnot : F^[n] (γ y₀) ∉ Vt K P t Y.val.1 := fun h3 =>
    by
    have ho : IsOpen (Y.val.2 ∩ F^[n] ⁻¹' Vt K P t Y.val.1) :=
      (disk_open Y).inter
        (((T.cov _).collar.nhd t ht (by linarith [H.thin.lt Y.val.1])).preimage
          (R.dbl.cont.iterate n))
    obtain ⟨y, hy, hy'⟩ :=
      (hfree.and (hl (hγ.eventually_mem (ho.mem_nhds ⟨hY.1, h3⟩)))).exists
    exact hy Y ⟨hy'.1, Strips.Vt_sub_Vc _ hy'.2⟩
  have hT : γ y₀ ∉ Tn F K n := fun h3 =>
    hnot (.inl ((R.nbds.inter Y.val.1).subset ⟨disk_over Y hY.1, h3⟩))
  have h4 : γ y₀ ∈ C.Q Y '' S t₀ := by
    rw [C.low Y t₀ H.thin.pos le_rfl]; exact ⟨⟨hY.1, Strips.Vc_sub_Vt (by linarith) _ hY.2⟩, hT⟩
  obtain ⟨z, hz, h5⟩ := h4
  have h6 : P Y.val.1 z = F^[n] (γ y₀) := by rw [← h5, C.g_Q Y z (hS0 hz)]
  have h7 := ((T.low_c H.thin (by linarith) hz).1 (h6 ▸ hY.2)).2
  refine ⟨z, hS0 hz, le_antisymm h7 (le_of_not_gt fun h8 => hnot ?_), h5⟩
  rw [← h6]; exact .inr ⟨z, ⟨hz.1, h8⟩, rfl⟩

omit [NeZero p] H in
/-- Lifts of a curve in `U_N \ g⁻¹(𝒦)` to the annular cover at the disk where it starts. -/
lemma lift_Q (C : Covers R h P t₀) {γ : ℝ → ℂ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hJo : IsOpen J) (hγ : ContinuousOn γ J) (hm : ∀ y ∈ J, F^[n] (γ y) ∈ U \ ⋃ j, K j)
    {Y : R.Disk} {c : ℝ} (hc : c ∈ J) {z : ℂ} (hz : z ∈ S (h Y.val.1)) (hzc : C.Q Y z = γ c) :
    ∃ φ, LiftOn h C.Q Y γ J φ ∧ φ c = z :=
  by
  obtain ⟨φ, h1, h2, h3, h4⟩ :=
    T.lift_P Y.val.1 hJ hJo ((R.dbl.cont.iterate n).comp_continuousOn hγ) hm hc hz
      (by rw [← C.g_Q Y z hz, hzc]; rfl)
  refine ⟨φ, ⟨h1, h2, ?_⟩, h4⟩
  exact
    lift_unique (Strips.cov' R) hJ.isPreconnected ((C.cont Y).comp h1 h2) hγ
      (fun y hy => (C.g_Q Y _ (h2 y hy)).trans (h3 y hy))
      (fun y hy => by rw [C.g_Q Y _ (h2 y hy), h3 y hy]; exact (hm y hy).2) hc
      (by rw [h4, hzc])

omit [NeZero p] in
/--
**Trivial or not**: the lift of a gap ends on the circle where it starts, and then the disk is the
same, or it ends high.
-/
lemma gap_end (C : Covers R h P t₀) {γ : ℝ → ℂ} {d : ℝ} (hγ : ContinuousAt γ d)
    {Y Y' : R.Disk} (hY' : InDisk R P t Y' (γ d)) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 d)
    (hfree : ∀ᶠ y in l, ∀ Y', ¬InDisk R P t Y' (γ y)) {w : ℂ} (hw : w ∈ S (h Y.val.1))
    (hwd : C.Q Y w = γ d) : (Y' = Y ∧ w.im = t) ∨ h Y.val.1 - η < w.im :=
  by
  have ht := H.pos
  have h1 := H.le_η
  have h2 := H.η_le
  have hP : P Y.val.1 w = F^[n] (γ d) := by rw [← hwd, C.g_Q Y w hw]
  have h3 : P Y.val.1 w ∈ Vc K P t Y'.val.1 := hP ▸ hY'.2
  rcases H.sep _ _ w hw (Strips.Vc_sub_Vt (by linarith) _ h3) with h4 | h4
  · left
    have hw0 : w ∈ S t₀ := ⟨hw.1, by linarith⟩
    obtain ⟨h5, h6⟩ := (T.low_c H.thin (by linarith) hw0).1 h3
    have h7 : γ d ∈ Y.val.2 :=
      by
      have : C.Q Y w ∈ C.Q Y '' S t₀ := ⟨w, hw0, rfl⟩
      rw [C.low Y t₀ H.thin.pos le_rfl, hwd] at this; exact this.1.1
    have h8 := disk_unique hY'.1 h7
    subst h8
    obtain ⟨z, hz, hzt, hzd⟩ := bdry T H C hγ hY' hl hfree
    have h9 : P Y'.val.1 z = P Y'.val.1 w := by rw [← C.g_Q _ z hz, hzd, hP]
    refine ⟨rfl, ?_⟩
    rw [← hzt];
    exact
      (T.cov _).collar.height ⟨hz.1, by rw [hzt]; linarith [H.thin.lt Y'.val.1]⟩
        (S_mono (H.thin.lt _).le hw0) h9
  · exact .inr h4

omit [NeZero p] T H in
/-- Near a point of a disk the curve meets no other disk. -/
lemma near_disk {γ : ℝ → ℂ} {y₀ : ℝ} (hγ : ContinuousAt γ y₀) {Y : R.Disk}
    (hY : InDisk R P t Y (γ y₀)) : ∀ᶠ y in 𝓝 y₀, ∀ Y', InDisk R P t Y' (γ y) → Y' = Y :=
  (hγ.eventually_mem ((disk_open Y).mem_nhds hY.1)).mono fun _ hy _ hY' =>
    disk_unique hY'.1 hy

/--
The first segment of a trimmed lift is not trivial: a path in `U_N` that is trivial at the primary
disk is trivial in `U \ 𝒦`.
-/
lemma triv_low (E : D.Quads h P) (C : Covers R h P t₀) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hz : (E.zt ℓ a).im < η) {ψ : ℝ → ℂ}
    (hψ : LiftOn h C.Q (R.prim hn (D.hs ℓ.1)) (fun y => lp D.qh (ℓ, y)) (Icc a b) ψ)
    (h1 : (ψ a).im = t) (h2 : (ψ b).im = t) : (E.zt ℓ b).im < η :=
  by
  have ht := H.pos
  have g1 := H.le_η
  have g2 := H.η_le
  set i := D.hs ℓ.1
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hQm : ∀ z ∈ S (h i), C.Q (R.prim hn i) z ∈ U \ ⋃ j, K j := fun z hz =>
    by
    have h3 := T.maps i hz
    have h4 : F^[n] (C.Q (R.prim hn i) z) = P i z := C.g_Q (R.prim hn i) z hz
    rw [← h4] at h3
    exact
      ⟨T.sub h3.1, fun h5 => by
        obtain ⟨j, h5⟩ := mem_iUnion.1 h5
        exact h3.2 (R.cyc.sub_Tn n j h5)⟩
  obtain ⟨e, e1, e2, e3, e4⟩ :=
    T.lift_P i (Strips.convex_S (h i)) (isOpen_S _) (C.cont (R.prim hn i)) hQm
      (hψ.mem a haI) (zt_mem E hℓ (hsub haI))
      (by rw [P_zt E hℓ (hsub haI)]; exact (hψ.eq a haI).symm)
        -- `e` maps the low part to the low part
  have hS2 : S (2 * t) ⊆ S (h i) := S_mono (by linarith [H.thin.lt i, H.thin.pos])
  have hev : ∀ z ∈ S (2 * t), P i (e z) ∈ Vt K P η i := fun z hz =>
    by
    rw [e3 z (hS2 hz)]
    have h3 : C.Q (R.prim hn i) z ∈ C.Q (R.prim hn i) '' S (2 * t) := ⟨z, hz, rfl⟩
    rw [C.low _ (2 * t) (by linarith) (by linarith)] at h3
    exact H.prim i _ h3.1.1 h3.1.2
  have hψa : ψ a ∈ S (2 * t) := ⟨(hψ.mem a haI).1, by linarith⟩
  have hψb : ψ b ∈ S (2 * t) := ⟨(hψ.mem b hbI).1, by linarith⟩
  have h5 : (e (ψ b)).im < η := by
    by_contra hcon
    push Not at hcon
    have hpc : IsPreconnected ((fun z => (e z).im) '' S (2 * t)) :=
      (Strips.convex_S _).isPreconnected.image _
        (continuous_im.comp_continuousOn (e1.mono hS2))
    obtain ⟨z, hz', h6⟩ :=
      hpc.ordConnected.out ⟨_, hψa, rfl⟩ ⟨_, hψb, rfl⟩
        (show η ∈ Icc _ _ from ⟨by simp only; rw [e4]; exact hz.le, hcon⟩)
    have h7 :=
      ((T.low H.thin (by linarith) (z := e z) (i := i)
              ⟨(e2 z (hS2 hz')).1, by simp only at h6; rw [h6]; linarith⟩).1
          (hev z hz')).2
    simp only at h6; linarith
  have h6 :=
    T.P_unique i isPreconnected_Icc (e1.comp hψ.cont hψ.mem) ((zt_cont E hℓ).mono hsub)
      (fun y hy => e2 _ (hψ.mem y hy)) (fun y hy => zt_mem E hℓ (hsub hy))
      (fun y hy => by
        rw [comp_apply, e3 _ (hψ.mem y hy), P_zt E hℓ (hsub hy)]
        exact hψ.eq y hy)
      haI (by rw [comp_apply, e4]) hbI
  rw [← h6]; exact h5

end Gaps

/-! ## 14. The walk of one leaf -/

/-- The data of `SegData` for one leaf. -/
structure Walk (R : Frame F x₀ K n) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (U : Set ℂ)
    {t₀ : ℝ} (C : Covers R h P t₀) (η t : ℝ) (γ : ℝ → ℂ) (a b : ℝ) where
  /-- The number of segments in the walk of the leaf. -/
  N : ℕ
  N_pos : 0 < N
  /-- The initial height of each segment. -/
  c : ℕ → ℝ
  /-- The terminal height of each segment. -/
  d : ℕ → ℝ
  c_zero : c 0 = a
  le_c : ∀ i < N, a ≤ c i
  c_lt_d : ∀ i < N, c i < d i
  d_le : ∀ i < N, d i ≤ b
  d_le_c : ∀ i, i + 1 < N → d i ≤ c (i + 1)
  /-- The disk from which a segment starts. -/
  src : ℕ → R.Disk
  /-- The disk in which a segment ends, when its endpoint lies in a disk. -/
  tgt : ℕ → Option R.Disk
  src_mem : ∀ i < N, InDisk R P t (src i) (γ (c i))
  tgt_mem : ∀ i < N, ∀ Y, tgt i = some Y → InDisk R P t Y (γ (d i))
  tgt_none : ∀ i < N, tgt i = none → i + 1 = N ∧ d i = b ∧ F^[n] (γ b) ∉ U
  tgt_esc : ∀ i, i + 1 = N → F^[n] (γ b) ∉ U → tgt i = none
  tgt_src : ∀ i, i + 1 < N → tgt i = some (src (i + 1))
  free : ∀ i < N, ∀ y ∈ Ioo (c i) (d i), ∀ Y, ¬InDisk R P t Y (γ y)
  pass :
    ∀ i,
      i + 1 < N → ∀ y ∈ Icc (d i) (c (i + 1)), ∀ Y, InDisk R P t Y (γ y) → Y = src (i + 1)
  pass_last : ∀ i, i + 1 = N → ∀ y ∈ Icc (d i) b, ∀ Y, InDisk R P t Y (γ y) → tgt i = some Y
  triv :
    ∀ i < N,
      ∀ u v Y,
        d i ≤ u →
          u < v →
            v ≤ (if i + 1 < N then c (i + 1) else b) →
              InDisk R P t Y (γ u) →
                InDisk R P t Y (γ v) →
                  (∀ y ∈ Ioo u v, ∀ Y', ¬InDisk R P t Y' (γ y)) →
                    ∃ ψ, LiftOn h C.Q Y γ (Icc u v) ψ ∧ (ψ u).im = t ∧ (ψ v).im = t
  /-- The height interval over which the strip lift for each segment is used. -/
  J : ℕ → Set ℝ
  J_open : ∀ i, IsOpen (J i)
  J_sub : ∀ i < N, Ico (c i) (d i) ⊆ J i ∧ J i ⊆ Ioo 0 1
  J_end : ∀ i < N, (tgt i).isSome → d i ∈ J i
  /-- The lift of the leaf to the covering strip for each segment. -/
  lift : ℕ → ℝ → ℂ
  lift_on : ∀ i < N, LiftOn h C.Q (src i) γ (J i) (lift i)
  lift_start : ∀ i < N, (lift i (c i)).im = t
  lift_end : ∀ i < N, (tgt i).isSome → h (src i).val.1 - η < (lift i (d i)).im

/-- `(c, d)` is a gap of the passages in `[a, b]` that is not trivial. -/
def NT (R : Frame F x₀ K n) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) {t₀ : ℝ}
    (C : Covers R h P t₀) (t : ℝ) (γ : ℝ → ℂ) (b c d : ℝ) : Prop :=
  c < d ∧
    d ≤ b ∧
      (∀ y ∈ Ioo c d, ∀ Y, ¬InDisk R P t Y (γ y)) ∧
        ∃ Y,
          InDisk R P t Y (γ c) ∧
            (((∀ Y', ¬InDisk R P t Y' (γ d)) ∧ d = b) ∨
              ((∃ Y', InDisk R P t Y' (γ d)) ∧
                ¬∃ ψ, LiftOn h C.Q Y γ (Icc c d) ψ ∧ (ψ c).im = t ∧ (ψ d).im = t))

section WalkProof
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ}
  (H : Fine R hn U h P t₀ η t) (C : Covers R h P t₀)
include T H

/-- Lift of a gap, over an open interval. -/
lemma gap_lift {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1)) {c d : ℝ} (hc : 0 < c)
    (hcd : c < d) (hd : d < 1) (hU : ∀ y ∈ Ico c d, F^[n] (γ y) ∈ U)
    (hfree : ∀ y ∈ Ioo c d, ∀ Y, ¬InDisk R P t Y (γ y)) {Y : R.Disk}
    (hY : InDisk R P t Y (γ c)) :
    ∃ (J : Set ℝ) (φ : ℝ → ℂ),
      IsOpen J ∧
        Ico c d ⊆ J ∧
          J ⊆ Ioo 0 1 ∧
            ((∃ Y', InDisk R P t Y' (γ d)) → d ∈ J) ∧
              LiftOn h C.Q Y γ J φ ∧ (φ c).im = t :=
  by
  classical
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have hcI : c ∈ Ioo (0 : ℝ) 1 := ⟨hc, hcd.trans hd⟩
  have hdI : d ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans hcd, hd⟩
  have hγa : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt γ y := fun y hy =>
    hγ.continuousAt (isOpen_Ioo.mem_nhds hy)
  have hbo : IsOpen (F^[n] ⁻¹' (U \ ⋃ j, K j)) := T.isOpen_base.preimage hg
  have hfr : ∀ᶠ y in 𝓝[>] c, ∀ Y, ¬InDisk R P t Y (γ y) :=
    (show ∀ᶠ y in 𝓝[>] c, y ∈ Ioo c d from Ioo_mem_nhdsGT hcd).mono hfree
  have hfl : ∀ᶠ y in 𝓝[<] d, ∀ Y, ¬InDisk R P t Y (γ y) :=
    (show ∀ᶠ y in 𝓝[<] d, y ∈ Ioo c d from Ioo_mem_nhdsLT hcd).mono hfree
  obtain ⟨z, hz, hzt, hzc⟩ := bdry T H C (hγa c hcI) hY nhdsWithin_le_nhds hfr
  have hcb : γ c ∈ F^[n] ⁻¹' (U \ ⋃ j, K j) := by
    rw [← hzc, mem_preimage, C.g_Q Y z hz]; exact T.maps _ hz
  have hin : ∀ y ∈ Ioo c d, γ y ∈ F^[n] ⁻¹' (U \ ⋃ j, K j) := fun y hy =>
    mem_base (hU y ⟨hy.1.le, hy.2⟩) (hfree y hy) H
  obtain ⟨ε, hε, hε1⟩ :=
    Metric.eventually_nhds_iff.1
      (((hγa c hcI).eventually_mem (hbo.mem_nhds hcb)).and (isOpen_Ioo.mem_nhds hcI))
  by_cases hd' : ∃ Y', InDisk R P t Y' (γ d)
  · obtain ⟨Y', hY'⟩ := hd'
    obtain ⟨z', hz', -, hzd⟩ := bdry T H C (hγa d hdI) hY' nhdsWithin_le_nhds hfl
    have hdb : γ d ∈ F^[n] ⁻¹' (U \ ⋃ j, K j) := by
      rw [← hzd, mem_preimage, C.g_Q Y' z' hz']; exact T.maps _ hz'
    obtain ⟨δ, hδ, hδ1⟩ :=
      Metric.eventually_nhds_iff.1
        (((hγa d hdI).eventually_mem (hbo.mem_nhds hdb)).and
          (isOpen_Ioo.mem_nhds hdI))
    have hJ :
      ∀ y ∈ Ioo (c - ε) (d + δ), γ y ∈ F^[n] ⁻¹' (U \ ⋃ j, K j) ∧ y ∈ Ioo (0 : ℝ) 1 :=
      fun y hy => by
      rcases le_or_gt y c with h1 | h1
      · exact
          hε1 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1])
      · rcases lt_or_ge y d with h2 | h2
        · exact ⟨hin y ⟨h1, h2⟩, by linarith, by linarith⟩
        · exact
            hδ1
              (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.2])
    obtain ⟨φ, h1, h2⟩ :=
      lift_Q T C (convex_Ioo (c - ε) (d + δ)) isOpen_Ioo
        (hγ.mono fun y hy => (hJ y hy).2) (fun y hy => (hJ y hy).1) (c := c)
        ⟨by linarith, by linarith⟩ hz hzc
    exact
      ⟨_, φ, isOpen_Ioo, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        fun y hy => (hJ y hy).2, fun _ => ⟨by linarith, by linarith⟩, h1, by
        rw [h2, hzt]⟩
  · have hJ :
      ∀ y ∈ Ioo (c - ε) d, γ y ∈ F^[n] ⁻¹' (U \ ⋃ j, K j) ∧ y ∈ Ioo (0 : ℝ) 1 :=
      fun y hy => by
      rcases le_or_gt y c with h1 | h1
      · exact
          hε1 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1])
      · exact ⟨hin y ⟨h1, hy.2⟩, by linarith, by linarith [hy.2]⟩
    obtain ⟨φ, h1, h2⟩ :=
      lift_Q T C (convex_Ioo (c - ε) d) isOpen_Ioo (hγ.mono fun y hy => (hJ y hy).2)
        (fun y hy => (hJ y hy).1) (c := c) ⟨by linarith, hcd⟩ hz hzc
    exact
      ⟨_, φ, isOpen_Ioo, fun y hy => ⟨by linarith [hy.1], hy.2⟩, fun y hy =>
        (hJ y hy).2, fun h => absurd h hd', h1, by rw [h2, hzt]⟩

/--
Non-trivial gaps have a definite length, by compactness; so there are finitely many. This takes
the place of transversality.
-/
lemma finite_NT {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1)) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (hU : ∀ y ∈ Ico a b, F^[n] (γ y) ∈ U)
    (hbU : (∀ Y, ¬InDisk R P t Y (γ b)) → F^[n] (γ b) ∉ U) :
    {c | a ≤ c ∧ ∃ d, NT R h P C t γ b c d}.Finite :=
  by
  have ht := H.pos
  have g1 := H.le_η
  have g2 := H.η_le
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hμ : ContinuousOn (fun y => F^[n] (γ y)) (Icc a b) :=
    hg.comp_continuousOn (hγ.mono hsub)
  have hVc : IsClosed (⋃ j, Vc K P t j) :=
    isClosed_iUnion_of_finite fun j => (T.compact_Vc H.thin ht (by linarith) j).isClosed
  have hVo : IsOpen (⋃ j, Vt K P (t₀ / 2) j) :=
    isOpen_iUnion fun j => (T.cov j).collar.nhd _ (by linarith) (by linarith [H.thin.lt j])
  have hE : IsCompact (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' ⋃ j, Vc K P t j) :=
    isCompact_Icc.of_isClosed_subset (hμ.preimage_isClosed_of_isClosed isClosed_Icc hVc)
      inter_subset_left
  have hG : IsClosed (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' (⋃ j, Vt K P (t₀ / 2) j)ᶜ) :=
    hμ.preimage_isClosed_of_isClosed isClosed_Icc hVo.isClosed_compl
  obtain ⟨r, hr, hr1⟩ :=
    Metric.exists_pos_forall_lt_edist hE hG
      (disjoint_left.2 fun y hy hy' =>
        hy'.2
          (by
            obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
            exact mem_iUnion.2 ⟨j, Strips.Vc_sub_Vt (by linarith) j hj⟩))
  -- Every non-trivial gap contains a point far from the disks.
  have key :
    ∀ c d,
      a ≤ c → NT R h P C t γ b c d → ∃ y ∈ Ioc c d, F^[n] (γ y) ∉ ⋃ j, Vt K P (t₀ / 2) j :=
    by
    rintro c d hac ⟨hcd, hdb, hfree, Y, hY, hd⟩
    rcases hd with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · refine ⟨d, ⟨hcd, le_rfl⟩, fun h3 => hbU h1 ?_⟩
      obtain ⟨j, h3⟩ := mem_iUnion.1 h3;
      exact (H.thin.sub j (Strips.Vt_mono (by linarith) j h3)).2
    · obtain ⟨J, φ, hJo, hJ1, hJ2, hJ3, hφ, hφc⟩ :=
        gap_lift T H C hγ (by linarith) hcd (by linarith)
          (fun y hy => hU y ⟨by linarith [hy.1], by linarith [hy.2]⟩) hfree hY
      have hdJ := hJ3 h1
      obtain ⟨Y', hY'⟩ := h1
      have hIJ : Icc c d ⊆ J := fun y hy =>
        by
        rcases hy.2.lt_or_eq with h | rfl
        · exact hJ1 ⟨hy.1, h⟩
        · exact hdJ
      have hend :=
        gap_end T H C (hγ.continuousAt (isOpen_Ioo.mem_nhds (hJ2 hdJ))) hY' (l := 𝓝[<] d)
          nhdsWithin_le_nhds
          ((show ∀ᶠ y in 𝓝[<] d, y ∈ Ioo c d from Ioo_mem_nhdsLT hcd).mono hfree)
          (hφ.mem d hdJ) (hφ.eq d hdJ)
      rcases hend with ⟨-, h3⟩ | h3
      · exact
          absurd
            ⟨φ,
              ⟨hφ.cont.mono hIJ, fun y hy => hφ.mem y (hIJ hy), fun y hy =>
                hφ.eq y (hIJ hy)⟩,
              hφc, h3⟩
            h2
      · obtain ⟨y, hy, hy'⟩ :=
          intermediate_value_Icc hcd.le (continuous_im.comp_continuousOn (hφ.cont.mono hIJ))
            (show t₀ / 2 ∈ Icc _ _ from
              ⟨by simp only [comp_apply]; rw [hφc]; linarith, by
                simp only [comp_apply]
                linarith [H.thin.lt Y.val.1]⟩)
        simp only [comp_apply] at hy'
        refine
          ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; rw [hφc] at hy'; linarith), hy.2⟩,
            fun h4 => ?_⟩
        obtain ⟨j, h4⟩ := mem_iUnion.1 h4
        rw [← hφ.eq y (hIJ hy), C.g_Q Y _ (hφ.mem y (hIJ hy))] at h4
        have :=
          ((T.low H.thin (by linarith [H.thin.pos])
                  ⟨(hφ.mem y (hIJ hy)).1, by linarith [H.thin.pos]⟩).1
              h4).2
        linarith
  refine
    finite_long (a := a) (b := b) (r := r) (by exact_mod_cast hr)
      (fun c hc => ⟨hc.1, by obtain ⟨-, d, hd⟩ := hc; exact hd.1.le.trans hd.2.1⟩) ?_
  rintro c ⟨hac, d, hd⟩ c' ⟨hac', d', hd'⟩ hcc
  obtain ⟨y, hy, hyV⟩ := key c d hac hd
  have h1 : d ≤ c' :=
    le_of_not_gt fun h1 => by
      obtain ⟨-, -, -, Y, hY, -⟩ := hd'
      exact hd.2.2.1 c' ⟨hcc, h1⟩ Y hY
  obtain ⟨hcd, hdb, -, Y, hY, -⟩ := hd
  have h2 :=
    hr1 c ⟨⟨hac, hcd.le.trans hdb⟩, (inDisk_iff H).1 ⟨Y, hY⟩⟩ y
      ⟨⟨by linarith [hy.1], hy.2.trans hdb⟩, hyV⟩
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg, Real.dist_eq,
    abs_of_neg (by linarith [hy.1])] at h2
  linarith [hy.2]

end WalkProof

end MLC.Surf
