/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.WindowEvents

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The cells of Dauvergne–Zhang §4

For a window `[z - ℓ, z]` and an error `e`, `branchCell z ℓ e` is the set of
`((f₁, f₂), (h₁, h₂))` such that the window contains an `e`-near maximizer of `h₁ + f₁`, one of
`h₂ + f₂`, and `h₁ - h₂` is not constant on it. It is measurable, and:
* `exists_branchCell`: if `A₁ ∩ A₂ ∩ D₁₂` is nonempty and the maximizers are localized in
  `[-Q, Q]`, then one of finitely many grid cells occurs (the union bound of DZ Proposition 3.11);
* `branchCell_subset_window`: for `h₁ = B₁` and `h₂ = B₁ + sup_{y ≤ ·} (B₂ - B₁)` (up to
  constants), a cell with small oscillations forces `E₁′ ∩ E₂′ ∩ E₃′` around `z`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Branching

/-- `x` is an `e`-near maximizer of `h + f` for some `x ∈ [a, b]`. -/
@[expose] def nearMaxOn (a b e : ℝ) : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {p | ∃ x ∈ Icc a b, ∀ u, p.1 u + p.2 u ≤ p.1 x + p.2 x + e}

theorem isClosed_nearMaxOn (a b e : ℝ) : IsClosed (nearMaxOn a b e) := by
  set S : Set ((C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc a b) :=
    {q | ∀ u, q.1.1 u + q.1.2 u ≤ q.1.1 q.2 + q.1.2 q.2 + e}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    refine isClosed_iInter fun u => ?_
    have hx : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc a b => (q.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have h1 : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc a b => q.1.1 :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc a b => q.1.2 :=
      continuous_snd.comp continuous_fst
    exact isClosed_le (((continuous_eval_const u).comp h1).add ((continuous_eval_const u).comp h2))
      (((h1.eval hx).add (h2.eval hx)).add continuous_const)
  have e1 : nearMaxOn a b e = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(p, ⟨x, hx⟩), h, rfl⟩
    · rintro ⟨⟨_, x⟩, h, rfl⟩
      exact ⟨x, x.property, h⟩
  rw [e1]
  exact isClosedMap_fst_of_compactSpace S hS

/-- `h₁ - h₂` is not constant on `[a, b]`. -/
@[expose] def notConstOn (a b : ℝ) : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {p | ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, p.1 u - p.2 u ≠ p.1 v - p.2 v}

theorem isOpen_notConstOn (a b : ℝ) : IsOpen (notConstOn a b) := by
  have e1 : notConstOn a b = ⋃ u ∈ Icc a b, ⋃ v ∈ Icc a b,
      {p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 u - p.2 u ≠ p.1 v - p.2 v} := by
    ext p; simp only [notConstOn, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e1]
  have hc (u : ℝ) : Continuous fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.1 u - p.2 u :=
    ((continuous_eval_const u).comp continuous_fst).sub
      ((continuous_eval_const u).comp continuous_snd)
  exact isOpen_biUnion fun u _ => isOpen_biUnion fun v _ => isOpen_ne_fun (hc u) (hc v)

/-- The cell event for the window `[z - ℓ, z]` and error `e`. -/
@[expose] def branchCell (z ℓ e : ℝ) : Set ((C(ℝ, ℝ) × C(ℝ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ))) :=
  {p | (p.2.1, p.1.1) ∈ nearMaxOn (z - ℓ) z e ∧ p.2 ∈ notConstOn (z - ℓ) z ∧
    (p.2.2, p.1.2) ∈ nearMaxOn (z - ℓ) z e}

theorem measurableSet_branchCell (z ℓ e : ℝ) : MeasurableSet (branchCell z ℓ e) := by
  let P := (C(ℝ, ℝ) × C(ℝ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ))
  let leftReadout (p : P) := (p.2.1, p.1.1)
  let rightReadout (p : P) := (p.2.2, p.1.2)
  change MeasurableSet (leftReadout ⁻¹' nearMaxOn (z - ℓ) z e ∩
    (Prod.snd ⁻¹' notConstOn (z - ℓ) z ∩ rightReadout ⁻¹' nearMaxOn (z - ℓ) z e))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
      (isClosed_nearMaxOn _ _ _).measurableSet
  · exact measurable_snd (isOpen_notConstOn _ _).measurableSet
  · exact ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
      (isClosed_nearMaxOn _ _ _).measurableSet

/-- The `n`-th grid point for localization radius `Q` and mesh `w`. -/
@[expose] noncomputable def gridPoint (Q w : ℝ) (n : ℕ) : ℝ := -Q + (n + 2) * w

/-- **Covering by cells.** `Aᵢ` is the `w`-neighbourhood of the near maximizers of `Hᵢ + fᵢ`, `D`
the `w`-neighbourhood of the points where `H₁ - H₂` is not locally constant. -/
theorem exists_branchCell {H₁ H₂ : ℝ → ℝ} {f₁ f₂ h₁ h₂ : C(ℝ, ℝ)} {Q w e : ℝ} (hw : 0 < w)
    (e₁ : ∀ x, h₁ x = H₁ x - H₁ 0) (e₂ : ∀ x, h₂ x = H₂ x - H₂ 0)
    (b₁ : BddAbove (range fun x => h₁ x + f₁ x)) (b₂ : BddAbove (range fun x => h₂ x + f₂ x))
    (hfar : ∀ x, Q ≤ |x| → h₁ x + f₁ x + e < h₁ 0 + f₁ 0)
    (hne : (Metric.thickening w {x | (⨆ z, H₁ z + f₁ z) - e < H₁ x + f₁ x} ∩
      Metric.thickening w {x | (⨆ z, H₂ z + f₂ z) - e < H₂ x + f₂ x} ∩
      Metric.thickening w {x | ∀ ε > 0, ∃ z ∈ Ioo (x - ε) (x + ε),
        H₁ x - H₂ x ≠ H₁ z - H₂ z}).Nonempty) :
    ∃ n < ⌊2 * Q / w + 2⌋₊ + 1, ((f₁, f₂), (h₁, h₂)) ∈ branchCell (gridPoint Q w n) (5 * w) e := by
  obtain ⟨x₀, ⟨hA₁, hA₂⟩, hD⟩ := hne
  rw [Metric.mem_thickening_iff] at hA₁ hA₂ hD
  obtain ⟨x₁, hx₁, d₁⟩ := hA₁
  obtain ⟨x₂, hx₂, d₂⟩ := hA₂
  obtain ⟨x₃, hx₃, d₃⟩ := hD
  obtain ⟨x₄, hx₄, hne₄⟩ := hx₃ w hw
  rw [Real.dist_eq, abs_lt] at d₁ d₂ d₃
  have near {H : ℝ → ℝ} {f h : C(ℝ, ℝ)} {x : ℝ} (eh : ∀ x, h x = H x - H 0)
      (b : BddAbove (range fun x => h x + f x)) (hx : (⨆ z, H z + f z) - e < H x + f x) (u : ℝ) :
      h u + f u ≤ h x + f x + e := by
    obtain ⟨B, hB⟩ := b
    have hb : BddAbove (range fun z => H z + f z) := by
      refine ⟨B + H 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have := hB ⟨z, rfl⟩
      simp only [eh] at this
      dsimp only
      linarith
    have := le_ciSup hb u
    rw [eh, eh]
    linarith
  have n₁ := near e₁ b₁ hx₁
  have n₂ := near e₂ b₂ hx₂
  have hQ₁ : |x₁| < Q := by
    by_contra hc
    linarith [hfar x₁ (not_lt.1 hc), n₁ 0]
  rw [abs_lt] at hQ₁
  have hpos : 0 ≤ (x₀ + Q + w) / w := div_nonneg (by linarith [d₁.1]) hw.le
  have hn1 := Nat.floor_le hpos
  have hn2 := Nat.lt_floor_add_one ((x₀ + Q + w) / w)
  set n := ⌊(x₀ + Q + w) / w⌋₊
  rw [le_div_iff₀ hw] at hn1
  rw [div_lt_iff₀ hw] at hn2
  have mem {x : ℝ} (hl : x₀ - 2 * w ≤ x) (hr : x ≤ x₀ + 2 * w) :
      x ∈ Icc (gridPoint Q w n - 5 * w) (gridPoint Q w n) := by
    unfold gridPoint
    constructor <;> linarith
  refine ⟨n, ?_, ⟨x₁, mem (by linarith) (by linarith), n₁⟩,
    ⟨x₃, mem (by linarith) (by linarith), x₄, mem (by linarith [hx₄.1]) (by linarith [hx₄.2]), ?_⟩,
    ⟨x₂, mem (by linarith) (by linarith), n₂⟩⟩
  · rw [Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    rw [div_le_iff₀ hw, add_mul, div_mul_cancel₀ _ hw.ne']
    linarith [d₁.2]
  · change h₁ x₃ - h₂ x₃ ≠ h₁ x₄ - h₂ x₄
    rw [e₁, e₂, e₁, e₂]
    intro h
    exact hne₄ (by linarith)

/-- Paths with oscillation at most `e` on `[-ℓ, 0]`. -/
@[expose] def smallOsc (ℓ e : ℝ) : Set C(ℝ, ℝ) := {f | ∀ x ∈ Icc (-ℓ) 0, |f x| ≤ e}

/-- **A cell forces the window events.** Here `h₁ = B₁ + c₁` and
`h₂ = B₁ + sup_{y ≤ ·}(B₂ - B₁) + c₂`. -/
theorem branchCell_subset_window {B₁ B₂ h₁ h₂ f₁ f₂ : C(ℝ, ℝ)} {c₁ c₂ z ℓ e : ℝ} (he : 0 < e)
    (hb : ∀ x : ℝ, BddAbove (range fun y : Iic x => B₂ y - B₁ y))
    (e₁ : ∀ x, h₁ x = B₁ x + c₁)
    (e₂ : ∀ x, h₂ x = B₁ x + (⨆ y : Iic x, (B₂ y - B₁ y)) + c₂)
    (o₁ : branchCenter z B₁ ∈ smallOsc ℓ e) (o₂ : branchCenter z B₂ ∈ smallOsc ℓ e)
    (p₁ : branchCenter z f₁ ∈ smallOsc ℓ e) (p₂ : branchCenter z f₂ ∈ smallOsc ℓ e)
    (hcell : ((f₁, f₂), (h₁, h₂)) ∈ branchCell z ℓ e) :
    branchCenter z B₁ + branchCenter z f₁ ∈ belowOn (-1) 1 (6 * e) ∧
      branchCenter z B₂ - branchCenter z B₁ ∈ belowOn (-1) 0 (6 * e) ∧
      branchCenter z B₂ + branchCenter z f₂ ∈ belowOn 0 1 (6 * e) := by
  obtain ⟨⟨x₁, hx₁, n₁⟩, ⟨u, hu, v, hv, huv⟩, ⟨x₂, hx₂, n₂⟩⟩ := hcell
  have osc {f : C(ℝ, ℝ)} (h : branchCenter z f ∈ smallOsc ℓ e) {x : ℝ} (hx : x ∈ Icc (z - ℓ) z) :
      |f x - f z| ≤ e := by
    have := h (x - z) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [branchCenter_apply, add_sub_cancel] at this
  set g : ℝ → ℝ := fun y => B₂ y - B₁ y
  set s : ℝ → ℝ := fun x => ⨆ y : Iic x, g y
  have les {q x : ℝ} (hq : q ≤ x) : g q ≤ s x := le_ciSup (hb x) ⟨q, hq⟩
  have sle {x B : ℝ} (h : ∀ q ≤ x, g q ≤ B) : s x ≤ B :=
    haveI : Nonempty (Iic x) := ⟨⟨x, le_rfl⟩⟩
    ciSup_le fun q => h q q.property
  have gnear {q : ℝ} (hq : q ∈ Icc (z - ℓ) z) : g q ≤ g z + 2 * e := by
    have a1 := (abs_le.1 (osc o₂ hq)).2
    have a2 := (abs_le.1 (osc o₁ hq)).1
    change B₂ q - B₁ q ≤ B₂ z - B₁ z + 2 * e
    linarith
  -- The running supremum increases inside the window, so it is attained there.
  have hrun : ∀ q ≤ z, g q ≤ g z + 2 * e := by
    have main {a b : ℝ} (ha : a ∈ Icc (z - ℓ) z) (hb' : b ∈ Icc (z - ℓ) z) (hab : a ≤ b)
        (hne : s a ≠ s b) : ∀ q ≤ z, g q ≤ g z + 2 * e := by
      obtain ⟨p, hp, hpa⟩ : ∃ p ≤ b, s a < g p := by
        by_contra hcon
        push Not at hcon
        exact hne (le_antisymm (sle fun q hq => les (hq.trans hab)) (sle hcon))
      have hap : a < p := by
        by_contra h
        exact absurd (les (not_lt.1 h)) (not_le.2 hpa)
      intro q hq
      rcases le_total q a with h | h
      · exact (les h).trans (hpa.le.trans (gnear ⟨ha.1.trans hap.le, hp.trans hb'.2⟩))
      · exact gnear ⟨ha.1.trans h, hq⟩
    have hs : s u ≠ s v := by
      intro h
      apply huv
      change h₁ u - h₂ u = h₁ v - h₂ v
      rw [e₁, e₂, e₁, e₂]
      change B₁ u + c₁ - (B₁ u + s u + c₂) = B₁ v + c₁ - (B₁ v + s v + c₂)
      rw [h]; ring
    rcases le_total u v with h | h
    · exact main hu hv h hs
    · exact main hv hu h hs.symm
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change B₁ (z + x) - B₁ z + (f₁ (z + x) - f₁ z) < 6 * e
    have h := n₁ (z + x)
    simp only [e₁] at h
    have a1 := (abs_le.1 (osc o₁ hx₁)).2
    have a2 := (abs_le.1 (osc p₁ hx₁)).2
    linarith
  · change B₂ (z + x) - B₂ z - (B₁ (z + x) - B₁ z) < 6 * e
    have h := hrun (z + x) (by linarith [hx.2])
    change B₂ (z + x) - B₁ (z + x) ≤ B₂ z - B₁ z + 2 * e at h
    linarith
  · change B₂ (z + x) - B₂ z + (f₂ (z + x) - f₂ z) < 6 * e
    have h := n₂ (z + x)
    simp only [e₂] at h
    change B₁ (z + x) + s (z + x) + c₂ + f₂ (z + x) ≤ B₁ x₂ + s x₂ + c₂ + f₂ x₂ + e at h
    have h1 : B₂ (z + x) - B₁ (z + x) ≤ s (z + x) := les le_rfl
    have h2 : s x₂ ≤ B₂ z - B₁ z + 2 * e := sle fun q hq => hrun q (hq.trans hx₂.2)
    have a1 := (abs_le.1 (osc o₁ hx₂)).2
    have a2 := (abs_le.1 (osc p₂ hx₂)).2
    linarith

end KPZIdentification.DZ.Branching

end
