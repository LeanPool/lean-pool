/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtP
public import LeanPool.MandelbrotLocalConnectivity.CtJ

/-!
# The escaping leaves form a measurable set

For the lifts `Γ` of the leaves (`Ct.Lifts`): the lifted leaves are disjoint curves
(`Lifts.inj_γ`), so only finitely many of them meet a finite set (`Lifts.finite_hit`); the set
`Γ.Esc` is measurable (`Lifts.meas_Esc`);
the last height at which a leaf is in a closed set is a measurable function (`Lifts.meas_last`).
The height `s` where the lift ends is only lower semicontinuous, so all conditions are over `{ℓ |
q < s ℓ}`, `q` rational.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf

/-- As `Surf.meas_exists`, over any measurable set of leaves. -/
lemma meas_exists' {m : ℕ} {W : Set (Fin m × ℝ)} (hW : MeasurableSet W) {Z : Type*}
    [TopologicalSpace Z] {f : Fin m × ℝ → ℝ → Z} {u v : ℝ}
    (hf : ContinuousOn (fun q : (Fin m × ℝ) × ℝ => f q.1 q.2) (W ×ˢ Icc u v)) {C : Set Z}
    (hC : IsClosed C) : MeasurableSet {ℓ | ℓ ∈ W ∧ ∃ y ∈ Icc u v, f ℓ y ∈ C} :=
  by
  let g : W × Icc u v → Z := fun q => f q.1 q.2
  have hg : Continuous g :=
    hf.comp_continuous (f := fun q : W × Icc u v => ((q.1 : Fin m × ℝ), (q.2 : ℝ)))
      (by fun_prop) fun q => ⟨q.1.property, q.2.property⟩
  have h1 : IsClosed (Prod.fst '' (g ⁻¹' C)) :=
    isClosedMap_fst_of_compactSpace _ (hC.preimage hg)
  have h2 :
    {ℓ | ℓ ∈ W ∧ ∃ y ∈ Icc u v, f ℓ y ∈ C} = Subtype.val '' (Prod.fst '' (g ⁻¹' C)) :=
    by
    ext ℓ; constructor
    · rintro ⟨h3, y, hy, h4⟩; exact ⟨⟨ℓ, h3⟩, ⟨(⟨ℓ, h3⟩, ⟨y, hy⟩), h4, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨ℓ', h3⟩, ⟨y, hy⟩⟩, h4, rfl⟩, rfl⟩; exact ⟨h3, y, hy, h4⟩
  rw [h2]; exact hW.subtype_image h1.measurableSet

/-- the leaves are disjoint curves -/
lemma lp_inj {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ}
    (D : Canon U K lw Ce) : InjOn (Surf.lp D.qh) (Lv D.XH ×ˢ Ioo 0 1) :=
  by
  rintro ⟨⟨a, x⟩, y⟩ ⟨h1, h2⟩ ⟨⟨a', x'⟩, y'⟩ ⟨h1', h2'⟩ h3
  have h4 := leaf_mem h1 h2
  have h4' := leaf_mem h1' h2'
  obtain rfl : a = a' := by
    by_contra hne
    exact disjoint_left.1 (D.rh.disj a a' hne) ⟨_, h4, rfl⟩ ⟨_, h4', h3.symm⟩
  have h5 := D.rh.inj a h4 h4' h3
  have h6 := congrArg re h5
  have h7 := congrArg im h5
  rw [re_pt, re_pt] at h6
  rw [im_pt, im_pt] at h7
  exact Prod.ext (Prod.ext rfl h6) h7

namespace Lifts
variable {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ}
  {D : Canon U K lw Ce} {φ : ℂ → ℂ} {V : Set ℂ} {K' : ZMod p → Set ℂ} (Γ : Lifts D φ V K')

/-- the points of the lifted leaves -/
def Dom : Set ((Fin D.m × ℝ) × ℝ) := {z | z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo 0 (Γ.s z.1)}

lemma Dom_iff (z : (Fin D.m × ℝ) × ℝ) : z ∈ Γ.Dom ↔ (z.1.2 + z.2 * I : ℂ) ∈ Γ.O z.1.1 := by
  constructor
  · intro h; exact Γ.mem_O h.1 h.2
  · intro h
    have h1 := Γ.leaf_O h
    simp only [re_pt, im_pt] at h1
    exact h1

lemma near_fst (a : Fin D.m) (w : (Fin D.m × ℝ) × ℝ) (h : w.1.1 = a) : ∀ᶠ z in 𝓝 w, z.1.1 = a :=
  ((isOpen_discrete {a}).preimage (continuous_fst.comp continuous_fst)).mem_nhds h

lemma isOpen_Dom : IsOpen Γ.Dom :=
  by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  have h1 := (Γ.Dom_iff w).1 hw
  have hc : Continuous fun z : (Fin D.m × ℝ) × ℝ => (z.1.2 + z.2 * I : ℂ) := by fun_prop
  filter_upwards [near_fst w.1.1 w rfl,
    hc.continuousAt.eventually_mem ((Γ.dom w.1.1).mem_nhds h1)] with z h2 h3
  rw [Γ.Dom_iff, h2]; exact h3

lemma cont_γ : ContinuousOn Γ.γ Γ.Dom := fun w hw =>
  by
  have h1 := (Γ.Dom_iff w).1 hw
  have hc : Continuous fun z : (Fin D.m × ℝ) × ℝ => (z.1.2 + z.2 * I : ℂ) := by fun_prop
  have h0 : ContinuousOn (Γ.q w.1.1) (Γ.O w.1.1) := (Γ.hol w.1.1).continuousOn
  have h2 : ContinuousAt (fun z : (Fin D.m × ℝ) × ℝ => Γ.q w.1.1 (z.1.2 + z.2 * I)) w :=
    ContinuousAt.comp (g := Γ.q w.1.1) (f := fun z : (Fin D.m × ℝ) × ℝ =>
      (z.1.2 + z.2 * I : ℂ)) (h0.continuousAt ((Γ.dom w.1.1).mem_nhds h1)) hc.continuousAt
  refine (h2.congr ?_).continuousWithinAt
  filter_upwards [near_fst w.1.1 w rfl] with z h3
  rw [← h3]; exact Γ.q_vert z.1 z.2

lemma Dom_sub {z : (Fin D.m × ℝ) × ℝ} (hz : z ∈ Γ.Dom) : z ∈ Lv D.XH ×ˢ Ioo (0 : ℝ) 1 :=
  ⟨hz.1, hz.2.1, hz.2.2.trans_le (Γ.s_mem _ hz.1).2⟩

lemma inj_γ : InjOn Γ.γ Γ.Dom := fun z hz w hw h => by
  refine lp_inj D (Γ.Dom_sub hz) (Γ.Dom_sub hw) ?_
  have h1 := Γ.lift z.1 hz.1 z.2 hz.2
  have h2 := Γ.lift w.1 hw.1 w.2 hw.2
  rw [← h1, ← h2]; exact congrArg φ h

/-- Only finitely many lifted leaves meet a finite set. -/
lemma finite_hit {W : Set ℂ} (hW : W.Finite) :
    {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo 0 (Γ.s ℓ), Γ.γ (ℓ, y) ∈ W}.Finite :=
  by
  have h1 : (Γ.Dom ∩ Γ.γ ⁻¹' W).Finite :=
    Finite.of_finite_image (hW.subset (by rintro _ ⟨q, hq, rfl⟩; exact hq.2))
      (Γ.inj_γ.mono inter_subset_left)
  exact (h1.image Prod.fst).subset fun ℓ ⟨h2, y, hy, h3⟩ => ⟨(ℓ, y), ⟨⟨h2, hy⟩, h3⟩, rfl⟩

/-- the leaves whose lift goes higher than `q` -/
lemma meas_lt {q : ℝ} (hq : 0 < q) : MeasurableSet {ℓ | ℓ ∈ Lv D.XH ∧ q < Γ.s ℓ} := by
  have h1 : {ℓ | ℓ ∈ Lv D.XH ∧ q < Γ.s ℓ} = (fun ℓ => (ℓ, q)) ⁻¹' Γ.Dom := by
    ext ℓ; exact ⟨fun h => ⟨h.1, hq, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [h1]; exact (Γ.isOpen_Dom.preimage (by fun_prop)).measurableSet

/-- the leaves whose lift goes higher than `v` and meets `A` over `[u, v]` -/
lemma meas_hit {A : Set ℂ} (hA : IsClosed A) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    MeasurableSet {ℓ | ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ v < Γ.s ℓ} ∧ ∃ y ∈ Icc u v, Γ.γ (ℓ, y) ∈ A} :=
  meas_exists' (f := fun ℓ y => Γ.γ (ℓ, y)) (Γ.meas_lt hv)
    (Γ.cont_γ.mono fun _ hz => ⟨hz.1.1, hu.trans_le hz.2.1, hz.2.2.trans_lt hz.1.2⟩) hA

/-- compact exhaustion of an open set -/
lemma exhaust {V : Set ℂ} (hV : IsOpen V) :
    ∃ A : ℕ → Set ℂ,
      (∀ m, IsCompact (A m) ∧ A m ⊆ V) ∧ ∀ B ⊆ V, IsCompact B → ∃ m, B ⊆ A m :=
  by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let E : CompactExhaustion V := default
  refine
    ⟨fun m => Subtype.val '' E m, fun m =>
      ⟨(E.isCompact m).image continuous_subtypeVal, by rintro _ ⟨z, -, rfl⟩; exact z.property⟩,
      fun B hB hBc => ?_⟩
  have h1 : IsCompact (Subtype.val ⁻¹' B : Set V) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hB]; exact hBc
  obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact h1
  exact ⟨m, fun z hz => ⟨⟨z, hB hz⟩, hm hz, rfl⟩⟩

/-- **The escaping leaves form a measurable set.** -/
theorem meas_Esc (hV : IsOpen V) : MeasurableSet Γ.Esc :=
  by
  obtain ⟨A, h1, h2⟩ := exhaust hV
  have h3 :
    Γ.Esc =
      ⋂ m : ℕ,
        ⋃ q : { q : ℚ // (0 : ℝ) < q },
          ({ℓ | ℓ ∈ Lv D.XH ∧ (q.val : ℝ) < Γ.s ℓ} \
            ⋃ r : { r : ℚ // (0 : ℝ) < r },
              {ℓ |
                ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (r.val : ℝ) < Γ.s ℓ} ∧
                  ∃ y ∈ Icc (q.val : ℝ) r.val, Γ.γ (ℓ, y) ∈ A m}) :=
    by
    ext ℓ
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨hℓ, h4⟩ m
      obtain ⟨b, hb, h5⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h4 (A m) (h1 m).2 (h1 m).1)
      obtain ⟨q, h6, h7⟩ :=
        exists_rat_btwn (show max b 0 < Γ.s ℓ from max_lt hb (Γ.s_mem ℓ hℓ).1)
      rw [max_lt_iff] at h6
      refine ⟨⟨q, h6.2⟩, ⟨hℓ, h7⟩, fun h8 => ?_⟩
      obtain ⟨r, h9, y, hy, h10⟩ := mem_iUnion.1 h8
      exact h5 ⟨h6.1.trans_le hy.1, hy.2.trans_lt h9.2⟩ h10
    · intro h4
      obtain ⟨_, h5, _⟩ := h4 0
      refine ⟨h5.1, fun B hB hBc => ?_⟩
      obtain ⟨m, hm⟩ := h2 B hB hBc
      obtain ⟨q, h6, h7⟩ := h4 m
      filter_upwards [Ioo_mem_nhdsLT h6.2] with y hy hyB
      obtain ⟨r, h8, h9⟩ := exists_rat_btwn hy.2
      exact
        h7
          (mem_iUnion.2
            ⟨⟨r, (q.property.trans hy.1).trans h8⟩, ⟨h6.1, h9⟩, y, ⟨hy.1.le, h8.le⟩, hm hyB⟩)
  rw [h3]
  exact
    .iInter fun m =>
      .iUnion fun q =>
        (Γ.meas_lt q.property).diff (.iUnion fun r => Γ.meas_hit (h1 m).1.isClosed q.property
            r.property)

/-- the heights at which the lift is in `A` -/
def Vs (A : Set ℂ) (ℓ : Fin D.m × ℝ) : Set ℝ := {y | y ∈ Ioo 0 (Γ.s ℓ) ∧ Γ.γ (ℓ, y) ∈ A}

/-- **The last visit to a closed set is a measurable function of the leaf.** -/
theorem meas_last {A : Set ℂ} (hA : IsClosed A) {L : Set (Fin D.m × ℝ)}
    (hL : MeasurableSet L) (hLv : L ⊆ Lv D.XH) (hne : ∀ ℓ ∈ L, (Γ.Vs A ℓ).Nonempty) :
    Measurable (L.indicator fun ℓ => sSup (Γ.Vs A ℓ)) :=
  by
  classical
  refine measurable_of_Ioi fun r => ?_
  have h1 :
    (L.indicator fun ℓ => sSup (Γ.Vs A ℓ)) ⁻¹' Ioi r =
      (L ∩ {ℓ | r < sSup (Γ.Vs A ℓ)}) ∪ (Lᶜ ∩ {_ℓ | r < 0}) :=
    by ext ℓ; by_cases hℓ : ℓ ∈ L <;> simp [hℓ]
  rw [h1]
  refine MeasurableSet.union ?_ (hL.compl.inter (.const _))
  have h2 :
    L ∩ {ℓ | r < sSup (Γ.Vs A ℓ)} =
      L ∩
        ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ r < q.1 ∧ (0 : ℝ) < q.2 },
          {ℓ |
            ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (q.val.2 : ℝ) < Γ.s ℓ} ∧
              ∃ y ∈ Icc (q.val.1 : ℝ) q.val.2, Γ.γ (ℓ, y) ∈ A} :=
    by
    ext ℓ
    refine and_congr_right fun hℓ => ?_
    rw [mem_iUnion]
    constructor
    · intro h3
      obtain ⟨y, hy, hry⟩ := exists_lt_of_lt_csSup (hne ℓ hℓ) h3
      obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn (show max r 0 < y from max_lt hry hy.1.1)
      obtain ⟨q₂, h6, h7⟩ := exists_rat_btwn hy.1.2
      rw [max_lt_iff] at h4
      exact ⟨⟨(q₁, q₂), h4.2, h4.1, hy.1.1.trans h6⟩, ⟨hLv hℓ, h7⟩, y, ⟨h5.le, h6.le⟩, hy.2⟩
    · rintro ⟨⟨⟨q₁, q₂⟩, h3, h4, h5⟩, h6, y, hy, h7⟩
      exact
        (h4.trans_le hy.1).trans_le
          (le_csSup ⟨Γ.s ℓ, fun z hz => hz.1.2.le⟩
            ⟨⟨h3.trans_le hy.1, hy.2.trans_lt h6.2⟩, h7⟩)
  rw [h2]
  exact hL.inter (.iUnion fun q => Γ.meas_hit hA q.property.1 q.property.2.2)

end Lifts
end MLC.Ct
