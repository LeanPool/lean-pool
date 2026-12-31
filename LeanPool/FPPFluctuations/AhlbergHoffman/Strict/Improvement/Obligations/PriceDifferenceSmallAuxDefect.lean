/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxLink
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxMeasure

/-!
# Helpers for `priceDifference_small`: the truncated price difference and the gain of a resampling

`Phi` is the truncated price difference `f = min (2a + Δ, (L₊ + a - L₋)₊)` of the two row prices. It
is monotone in the
weights of the family `E`, and replacing a high weight of an edge of a near-minimizing admissible
crossing of the lower
row by a low weight increases it by almost `Δ` (`Phi_saving`). Hence the gain `defect Phi` is at
least `k (Δ - ε)` when
the near-minimizer has `k` high edges in the family (`defect_ge`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The geometric hypotheses on the family `E`: it misses the strips of `G` and of the two walls,
and no admissible
crossing of the upper row uses one of its edges. -/
structure Geom (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j : ℤ) (E : Set Edge) : Prop where
  disjG : StripDisj g n E (longRoad g n)
  disjA : StripDisj g n E (gridRoad g n φ (true, j))
  disjB : StripDisj g n E (gridRoad g n φ (true, j + 1))
  up : ∀ {u v : ℤ × ℤ} (γ : grid.Walk u v), IsAdmissibleCrossing g n φ j (primaryRow j true) γ →
    ∀ e ∈ E, e.val ∉ γ.edges

/-- The truncated price difference of the two rows of the column `j`. -/
noncomputable def Phi (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (a Δ : ℝ) (w : World π.U (Bool × ℤ)) : ℝ
:=
  trunc (2 * a + Δ) ((gRow π φ j true w).toReal + a) (gRow π φ j false w)

theorem Phi_nonneg (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ)
    (w : World π.U (Bool × ℤ)) : 0 ≤ Phi π φ j a Δ w :=
  trunc_nonneg (by linarith) _ _

theorem Phi_le (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ)
    (w : World π.U (Bool × ℤ)) : Phi π φ j a Δ w ≤ 2 * a + Δ :=
  trunc_le (by linarith) _ _

theorem measurable_Phi (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (a Δ : ℝ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (Phi π φ j a Δ) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have h1 := CrossingCostAbsMeanAux.measurable_gRow π φ j true
  have h2 := CrossingCostAbsMeanAux.measurable_gRow π φ j false
  exact (measurable_trunc (2 * a + Δ)).comp ((h1.ereal_toReal.add_const a).prodMk h2)

section Row

variable (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {E : Set Edge} (hE : Geom g n φ j E)
  {w : World π.U (Bool × ℤ)} (hA : RoadOK π E (gridRoad g n φ (true, j)) w)
  (hB : RoadOK π E (gridRoad g n φ (true, j + 1)) w)

include hE hA hB

/-- The upper row price does not depend on the weights of `E`. -/
theorem gRow_true_agree {w'' : World π.U (Bool × ℤ)} (h : AgreeOff E w'' w) :
    gRow π φ j true w'' = gRow π φ j true w := by
  by_cases hn : gNode π φ j w = none ∨ gNode π φ (j + 1) w = none
  · rw [gRow_top π φ j true hE.disjG hE.disjA hE.disjB hn h,
      gRow_top π φ j true hE.disjG hE.disjA hE.disjB hn (w'' := w) ⟨rfl, fun _ _ => rfl⟩]
  · push Not at hn
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨⟨g1, w1⟩, e1⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨⟨g2, w2⟩, e2⟩ := Option.ne_none_iff_exists'.mp h2
    obtain ⟨C, hC⟩ := gRow_decomp π φ j true hE.disjG hA hB e1 e2
    rw [hC w'' h, hC w ⟨rfl, fun _ _ => rfl⟩,
      link_eq_of_disjoint π φ j (primaryRow j true) hA hB h hE.up]

/-- The lower row price is monotone in the weights of `E`. -/
theorem gRow_false_le {w'' : World π.U (Bool × ℤ)} (h : AgreeOff E w'' w) (hle : ∀ e, w''.1 e ≤ w.1
e) :
    gRow π φ j false w'' ≤ gRow π φ j false w := by
  by_cases hn : gNode π φ j w = none ∨ gNode π φ (j + 1) w = none
  · rw [gRow_top π φ j false hE.disjG hE.disjA hE.disjB hn h,
      gRow_top π φ j false hE.disjG hE.disjA hE.disjB hn (w'' := w) ⟨rfl, fun _ _ => rfl⟩]
  · push Not at hn
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨⟨g1, w1⟩, e1⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨⟨g2, w2⟩, e2⟩ := Option.ne_none_iff_exists'.mp h2
    obtain ⟨C, hC⟩ := gRow_decomp π φ j false hE.disjG hA hB e1 e2
    rw [hC w'' h, hC w ⟨rfl, fun _ _ => rfl⟩]
    refine add_le_add le_rfl ?_
    exact link_le_of_walkCost_le π φ j (primaryRow j false) hA hB h fun a a' γ _ =>
      walkCost_le_of_le hle γ

/-- The truncated price difference does not decrease when weights of `E` decrease. -/
theorem Phi_mono {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) {w'' : World π.U (Bool × ℤ)} (h : AgreeOff E
w'' w)
    (hle : ∀ e, w''.1 e ≤ w.1 e) : Phi π φ j a Δ w ≤ Phi π φ j a Δ w'' := by
  unfold Phi
  rw [gRow_true_agree π φ j hE hA hB h]
  exact trunc_anti (by linarith) _ (gRow_false_le π φ j hE hA hB h hle)

/-- A near-minimizing admissible crossing of the lower row that uses a high edge of `E` gives, when
that weight is
replaced by a low one, a gain of at least `Δ - ε` in the truncated price difference. -/
theorem Phi_saving {a Δ ε : ℝ} (hΔ : 0 < Δ) {bHi ℓ : ℝ≥0} (hℓ : (ℓ : ℝ) + Δ = bHi)
    {g1 w1 g2 w2 : ℤ} (h1 : gNode π φ j w = some (g1, w1)) (h2 : gNode π φ (j + 1) w = some (g2,
    w2))
    {ℓ₀ : ℝ} (hlink : link π φ j (primaryRow j false) w = (ℓ₀ : EReal))
    (hband : |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ a)
    (x y : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 x)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 y))
    (hγ : IsAdmissibleCrossing g n φ j (primaryRow j false) γ)
    (hcand : linkCost π φ j (primaryRow j false) w x y γ < ℓ₀ + ε) (e₀ : Edge)
    (hedge : e₀.val ∈ γ.edges) (hhigh : bHi < w.1 e₀) (hε0 : 0 ≤ ε)
    {w'' : World π.U (Bool × ℤ)} (h : AgreeOff E w'' w) (hle : ∀ e, w''.1 e ≤ w.1 e)
    (hlow : (w''.1 e₀ : ℝ) ≤ ℓ) :
    Phi π φ j a Δ w + (Δ - ε) ≤ Phi π φ j a Δ w'' := by
  obtain ⟨C, hC⟩ := gRow_decomp π φ j false hE.disjG hA hB h1 h2
  have hw : gRow π φ j false w = ((C + ℓ₀ : ℝ) : EReal) := by
    rw [hC w ⟨rfl, fun _ _ => rfl⟩, hlink, ← EReal.coe_add]
  set δ : ℝ≥0 := w.1 e₀ - w''.1 e₀ with hδdef
  have hδ : w''.1 e₀ + δ ≤ w.1 e₀ := (add_tsub_cancel_of_le (hle e₀)).le
  have hδΔ : Δ ≤ (δ : ℝ) := by
    rw [hδdef, NNReal.coe_sub (hle e₀)]
    have : (bHi : ℝ) < w.1 e₀ := by exact_mod_cast hhigh
    linarith
  have hsave := link_saving π φ j (primaryRow j false) hA hB h hle e₀ δ hδ x y γ hγ hedge
  have hrow : gRow π φ j false w'' ≤ ((C + ℓ₀ - (Δ - ε) : ℝ) : EReal) := by
    rw [hC w'' h]
    calc (C : EReal) + link π φ j (primaryRow j false) w''
        ≤ (C : EReal) + ((linkCost π φ j (primaryRow j false) w x y γ - (δ : ℝ) : ℝ) : EReal) :=
          add_le_add le_rfl hsave
      _ = ((C + (linkCost π φ j (primaryRow j false) w x y γ - (δ : ℝ)) : ℝ) : EReal) :=
          (EReal.coe_add _ _).symm
      _ ≤ ((C + ℓ₀ - (Δ - ε) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have hLm : (gRow π φ j false w).toReal = C + ℓ₀ := by rw [hw, EReal.toReal_coe]
  rw [hLm] at hband
  obtain ⟨hb1, hb2⟩ := abs_le.mp hband
  unfold Phi
  rw [gRow_true_agree π φ j hE hA hB h, hw]
  exact trunc_saving hΔ (by linarith) (by linarith) (by linarith) hrow


omit hE hA hB in
theorem integral_ge_of_ae_ge {ν : Measure ℝ≥0} [IsProbabilityMeasure ν] {G : ℝ≥0 → ℝ} (hG :
Integrable G ν)
    {c : ℝ} (h : ∀ᵐ u ∂ν, c ≤ G u) : c ≤ ∫ u, G u ∂ν := by
  calc c = ∫ _u, c ∂ν := by simp
    _ ≤ ∫ u, G u ∂ν := integral_mono_ae (integrable_const c) hG h

section Defect

variable {ι : Type} [Fintype ι] [DecidableEq ι] {emb : ι → Edge}

omit [Fintype ι] hE hA hB in
theorem integrable_Phi_setW (hemb : Function.Injective emb) {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ)
    (w : World π.U (Bool × ℤ)) (i : ι) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    Integrable (fun u => Phi π φ j a Δ (setW emb w i u)) ν := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hm : Measurable (fun u : ℝ≥0 => Phi π φ j a Δ (setW emb w i u)) :=
    (measurable_Phi π φ j a Δ).comp ((measurable_setW hemb i).comp measurable_prodMk_left)
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * a + Δ) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg π φ j ha hΔ _)]
  exact Phi_le π φ j ha hΔ _

omit [Fintype ι] hE hA hB in
/-- Each summand of the gain of the low resamplings is nonnegative. -/
theorem summand_nonneg (hemb : Function.Injective emb) (hE : Geom g n φ j (Set.range emb))
    (hA : RoadOK π (Set.range emb) (gridRoad g n φ (true, j)) w)
    (hB : RoadOK π (Set.range emb) (gridRoad g n φ (true, j + 1)) w) {a Δ : ℝ} (ha : 0 < a) (hΔ : 0
    < Δ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {bHi ℓ : ℝ≥0} (hℓ : (ℓ : ℝ) + Δ = bHi)
    (hL : 0 < F (Set.Iic ℓ)) (i : ι) :
    0 ≤ Set.indicator {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)}
      (fun w => (∫ u, Phi π φ j a Δ (setW emb w i u) ∂(lowLaw F ℓ)) - Phi π φ j a Δ w) w := by
  have := isProbabilityMeasure_lowLaw F hL
  have hℓb : ℓ ≤ bHi := by
    have : (ℓ : ℝ) ≤ bHi := by linarith
    exact_mod_cast this
  by_cases hi : bHi < w.1 (emb i)
  · have hmem : w ∈ {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)} := hi
    rw [Set.indicator_of_mem hmem]
    have hae : ∀ᵐ u ∂(lowLaw F ℓ), Phi π φ j a Δ w ≤ Phi π φ j a Δ (setW emb w i u) := by
      filter_upwards [ae_lowLaw_le F ℓ] with u hu
      exact Phi_mono π φ j hE hA hB ha.le hΔ.le (agreeOff_setW emb w i u)
        (setW_le hemb w i (hu.trans (hℓb.trans hi.le)))
    have := integral_ge_of_ae_ge (integrable_Phi_setW π φ j hemb ha.le hΔ.le w i (lowLaw F ℓ)) hae
    linarith
  · have hmem : w ∉ {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)} := hi
    rw [Set.indicator_of_notMem hmem]

omit hE hA hB in
theorem defect_nonneg (hemb : Function.Injective emb) (hE : Geom g n φ j (Set.range emb))
    (hA : RoadOK π (Set.range emb) (gridRoad g n φ (true, j)) w)
    (hB : RoadOK π (Set.range emb) (gridRoad g n φ (true, j + 1)) w) {a Δ : ℝ} (ha : 0 < a) (hΔ : 0
    < Δ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {bHi ℓ : ℝ≥0} (hℓ : (ℓ : ℝ) + Δ = bHi)
    (hL : 0 < F (Set.Iic ℓ)) : 0 ≤ defect emb F bHi ℓ (Phi π φ j a Δ) w :=
  Finset.sum_nonneg fun i _ => summand_nonneg π φ j hemb hE hA hB ha hΔ F hℓ hL i

omit hE hA hB in
/-- If for every `ε` the near-minimizing admissible crossings of the lower row use at least `k` high
edges of the
family, the gain of the low resamplings is at least `k Δ`. -/
theorem defect_ge (hemb : Function.Injective emb) (hE : Geom g n φ j (Set.range emb)) {a Δ : ℝ} (ha
: 0 < a)
    (hΔ : 0 < Δ) (F : Measure ℝ≥0) [IsProbabilityMeasure F] {bHi ℓ : ℝ≥0} (hℓ : (ℓ : ℝ) + Δ = bHi)
    (hL : 0 < F (Set.Iic ℓ))
    {g1 w1 g2 w2 : ℤ} (h1 : gNode π φ j w = some (g1, w1)) (h2 : gNode π φ (j + 1) w = some (g2,
    w2))
    {ℓ₀ : ℝ} (hlink : link π φ j (primaryRow j false) w = (ℓ₀ : EReal))
    (hband : |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ a)
    (hA : RoadOK π (Set.range emb) (gridRoad g n φ (true, j)) w)
    (hB : RoadOK π (Set.range emb) (gridRoad g n φ (true, j + 1)) w) {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ ε : ℝ, 0 < ε → ε ≤ Δ → ∃ T : Finset ι, k ≤ T.card ∧ ∀ i ∈ T, bHi < w.1 (emb i) ∧
      ∃ (x y : ℤ) (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 x)
        ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 y)),
        IsAdmissibleCrossing g n φ j (primaryRow j false) γ ∧
        linkCost π φ j (primaryRow j false) w x y γ < ℓ₀ + ε ∧ (emb i).val ∈ γ.edges) :
    k * Δ ≤ defect emb F bHi ℓ (Phi π φ j a Δ) w := by
  have := isProbabilityMeasure_lowLaw F hL
  have hℓb : ℓ ≤ bHi := by
    have : (ℓ : ℝ) ≤ bHi := by linarith
    exact_mod_cast this
  set G : ι → ℝ := fun i => Set.indicator {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)}
    (fun w => (∫ u, Phi π φ j a Δ (setW emb w i u) ∂(lowLaw F ℓ)) - Phi π φ j a Δ w) w with hG
  have hdef : defect emb F bHi ℓ (Phi π φ j a Δ) w = ∑ i, G i := rfl
  -- a high weight stays above the low draws
  have hle : ∀ i (u : ℝ≥0), bHi < w.1 (emb i) → u ≤ ℓ → ∀ e, (setW emb w i u).1 e ≤ w.1 e := by
    intro i u hi hu
    exact setW_le hemb w i (hu.trans (hℓb.trans hi.le))
  have hG0 : ∀ i, 0 ≤ G i := by
    intro i
    by_cases hi : bHi < w.1 (emb i)
    · have hmem : w ∈ {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)} := hi
      simp only [hG, Set.indicator_of_mem hmem]
      have hae : ∀ᵐ u ∂(lowLaw F ℓ), Phi π φ j a Δ w ≤ Phi π φ j a Δ (setW emb w i u) := by
        filter_upwards [ae_lowLaw_le F ℓ] with u hu
        exact Phi_mono π φ j hE hA hB ha.le hΔ.le (agreeOff_setW emb w i u) (hle i u hi hu)
      have := integral_ge_of_ae_ge (integrable_Phi_setW π φ j hemb ha.le hΔ.le w i (lowLaw F ℓ)) hae
      linarith
    · have hmem : w ∉ {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)} := hi
      simp only [hG, Set.indicator_of_notMem hmem, le_refl]
  have hε : ∀ ε : ℝ, 0 < ε → ε ≤ Δ → k * (Δ - ε) ≤ ∑ i, G i := by
    intro ε hε0 hεΔ
    obtain ⟨T, hTk, hT'⟩ := hT ε hε0 hεΔ
    have hGT : ∀ i ∈ T, Δ - ε ≤ G i := by
      intro i hiT
      obtain ⟨hi, x, y, γ, hγ, hcand, hedge⟩ := hT' i hiT
      have hmem : w ∈ {w : World π.U (Bool × ℤ) | bHi < w.1 (emb i)} := hi
      simp only [hG, Set.indicator_of_mem hmem]
      have hae : ∀ᵐ u ∂(lowLaw F ℓ), Phi π φ j a Δ w + (Δ - ε) ≤ Phi π φ j a Δ (setW emb w i u) :=
      by
        filter_upwards [ae_lowLaw_le F ℓ] with u hu
        refine Phi_saving π φ j hE hA hB hΔ hℓ h1 h2 hlink hband x y γ hγ hcand
          (emb i) hedge hi hε0.le (agreeOff_setW emb w i u) (hle i u hi hu) ?_
        rw [setW_emb_self hemb]
        exact_mod_cast hu
      have := integral_ge_of_ae_ge (integrable_Phi_setW π φ j hemb ha.le hΔ.le w i (lowLaw F ℓ)) hae
      linarith
    calc k * (Δ - ε) ≤ (T.card : ℝ) * (Δ - ε) := mul_le_mul_of_nonneg_right hTk (by linarith)
      _ = ∑ _i ∈ T, (Δ - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, G i := Finset.sum_le_sum hGT
      _ ≤ ∑ i, G i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => hG0 i)
  rw [hdef]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := min Δ (δ / (k + 1)) with hεdef
  have hε0 : 0 < ε := lt_min hΔ (by positivity)
  have hεΔ : ε ≤ Δ := min_le_left _ _
  have hεδ : ε ≤ δ / (k + 1) := min_le_right _ _
  have h1 := hε ε hε0 hεΔ
  have h3 : k * ε ≤ δ := by
    calc k * ε ≤ k * (δ / (k + 1)) := mul_le_mul_of_nonneg_left hεδ hk
      _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  nlinarith

end Defect

end Row

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
