/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Shift.Explore.Arrival
import LeanPool.FPPFluctuations.Shift.Explore.FirstHit
import LeanPool.FPPFluctuations.Shift.Explore.Geometry
import LeanPool.FPPFluctuations.Array.Locality
import LeanPool.FPPFluctuations.Strip.Metric

/-! The search metric fills unrevealed neighborhoods with the upper density bound. -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory

namespace FPPFluctuations.Shift

open Strip

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The subarray visited by the search. -/
abbrev ExplorationIndex (n : ℝ) := {i : ℤ × ℤ // relevantCell n i}

/-- Unexplored neighborhoods after a finite history of indices. -/
def explorationUnseen {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) :
    Set (Pt 1) :=
  ⋃ i : {i : ℤ × ℤ // relevantCell n i ∧ i ∉ range (Subtype.val ∘ prev)}, cellK n i

theorem explorationUnseen_closed {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) :
    IsClosed (explorationUnseen prev) :=
  exploration_isClosed_union n {i | relevantCell n i ∧ i ∉ range (Subtype.val ∘ prev)}

theorem explorationUnseen_subset {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) :
    explorationUnseen prev ⊆ strip n := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact hi.2

theorem explorationUnseen_mem {n : ℝ} {k : ℕ} {prev : Fin k → ExplorationIndex n}
    {i : ExplorationIndex n} (hi : i ∉ range prev) {x : Pt 1} (hx : x ∈ cellK n i) :
    x ∈ explorationUnseen prev := by
  refine mem_iUnion.mpr ⟨⟨i, i.property, ?_⟩, hx⟩
  rintro ⟨j, hj⟩
  exact hi ⟨j, Subtype.ext hj⟩

theorem explorationIndex_infinite (n : ℝ) (hn : 0 ≤ n) : Infinite (ExplorationIndex n) := by
  let f (j : ℤ) : ExplorationIndex n := ⟨(0, j), pt 0 j,
    self_subset_cthickening (δ := 2) _ (by simp [Array.cell, pt, Pt.tr_mk, EuclideanSpace.single]),
      pt_zero_mem_strip hn _⟩
  apply Infinite.of_injective f
  intro i j h
  exact congrArg (fun x : ExplorationIndex n => x.val.2) h

/-- Fixed good filler contents outside the revealed cells. -/
def explorationFill {n : ℝ} {Ξ : Type*} (d : Ξ) {k : ℕ} (prev : Fin k → ExplorationIndex n)
    (v : Fin k → Ξ) (i : ℤ × ℤ) : Ξ := by
  classical
  let hits := Finset.univ.filter fun j => (prev j).val = i
  exact if h : hits.Nonempty then v (hits.min' h) else d

private theorem explorationFill_cases {n : ℝ} {Ξ : Type*} (d : Ξ) {k : ℕ}
    (prev : Fin k → ExplorationIndex n) (i : ℤ × ℤ) :
    (fun v => explorationFill d prev v i) = (fun _ => d) ∨
      ∃ j : Fin k, (prev j).val = i ∧ (fun v => explorationFill d prev v i) = fun v => v j := by
  classical
  let hits := Finset.univ.filter fun j => (prev j).val = i
  by_cases h : hits.Nonempty
  · refine Or.inr ⟨hits.min' h, (Finset.mem_filter.mp (Finset.min'_mem hits h)).2, ?_⟩
    funext v
    exact dite_eq_left h
  · exact Or.inl (funext fun v => dite_eq_right h)

theorem explorationFill_eq {n : ℝ} {Ξ : Type*} (d : Ξ) {k : ℕ} (prev : Fin k → ExplorationIndex n)
    (ξ : ℤ × ℤ → Ξ) {i : ℤ × ℤ} (hi : i ∈ range (Subtype.val ∘ prev)) :
    explorationFill d prev (fun j => ξ (prev j)) i = ξ i := by
  classical
  obtain ⟨j, hj⟩ := hi
  let hits := Finset.univ.filter fun l => (prev l).val = i
  have hh : hits.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have he : (prev (hits.min' hh)).val = i := (Finset.mem_filter.mp (Finset.min'_mem hits hh)).2
  exact (dite_eq_left hh).trans (congrArg ξ he)

theorem explorationFill_good {n : ℝ} {Ξ : Type*} {G : Set Ξ} {d : Ξ} (hd : d ∈ G)
    {k : ℕ} (prev : Fin k → ExplorationIndex n) (v : Fin k → Ξ) (hv : ∀ j, v j ∈ G) :
    ∀ i, explorationFill d prev v i ∈ G := by
  intro i
  rcases explorationFill_cases d prev i with he | ⟨j, _, he⟩
  · exact (congrFun he v).symm ▸ hd
  · exact (congrFun he v).symm ▸ hv j

theorem explorationFill_measurable {n : ℝ} {Ξ : Type*} [MeasurableSpace Ξ] (d : Ξ)
    {k : ℕ} (prev : Fin k → ExplorationIndex n) :
    Measurable (explorationFill d prev) := by
  apply measurable_pi_iff.mpr
  intro i
  rcases explorationFill_cases d prev i with he | ⟨j, _, he⟩
  · exact he.symm ▸ measurable_const
  · exact he.symm ▸ measurable_pi_apply j

open scoped Classical in
/-- The search density depends on the history and its contents alone. -/
def explorationDensity (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel) (M : ℝ)
    (d : A.Ξ) {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) (v : Fin k → A.Ξ)
    (x : Pt 1) : ℝ :=
  if x ∈ explorationUnseen prev then M else X.ρ (A.glue (explorationFill d prev v)) x

theorem explorationDensity_measurable (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel)
    (M : ℝ) (d : A.Ξ) {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) :
    Measurable (Function.uncurry (explorationDensity X A M d prev)) := by
  exact Measurable.ite ((explorationUnseen_closed prev).measurableSet.preimage measurable_snd)
    measurable_const (X.measurable_ρ.comp
      ((A.measurable_glue.comp ((explorationFill_measurable d prev).comp measurable_fst)).prodMk
        measurable_snd))

theorem explorationDensity_bounds (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel)
    {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (d : A.Ξ) {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n) (v : Fin k → A.Ξ) :
    DensityBounds m M (explorationDensity X A M d prev v) := by
  have hmM := ((hX (A.glue fun _ => d) (pt 0 0)).1).trans
    (hX (A.glue fun _ => d) (pt 0 0)).2
  refine ⟨hm, (explorationDensity_measurable X A M d prev).comp
    (measurable_const.prodMk measurable_id), ?_, ?_⟩
  · intro x
    unfold explorationDensity
    split_ifs
    · exact hmM
    · exact (hX _ _).1
  · intro x
    unfold explorationDensity
    split_ifs
    · rfl
    · exact (hX _ _).2

theorem explorationDensity_eq_off (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel)
    (M : ℝ) {d : A.Ξ} (hd : d ∈ A.goodCell) {n : ℝ} {k : ℕ} (prev : Fin k → ExplorationIndex n)
    (ξ : ℤ × ℤ → A.Ξ) (hξ : ∀ i, ξ i ∈ A.goodCell) :
    ∀ x ∈ strip n, x ∉ explorationUnseen prev →
      X.ρ (A.glue ξ) x = explorationDensity X A M d prev (fun j => ξ (prev j)) x := by
  intro x hs hx
  rw [explorationDensity, ite_eq_right hx]
  refine A.density_eq_of_agree X hξ (explorationFill_good hd prev _ (fun j => hξ (prev j))) x ?_
  intro i hi
  have hK := exploration_cellK_of_near hs hi
  refine (explorationFill_eq d prev ξ ?_).symm
  by_contra hn
  exact hx (mem_iUnion.mpr ⟨⟨i, ⟨x, hK⟩, hn⟩, hK⟩)

/-- Spatial starting point of the designated source. -/
def explorationSource (a b : ℝ) (l : Bool) : Pt 1 := pt 0 (if l then a else b)

/-- Starting time of the designated source. -/
def explorationOffset (c : ℝ) (l : Bool) : ℝ := if l then 0 else c

/-- The weighted arrival of one source to one candidate cell. -/
def explorationScore {n : ℝ} (M : ℝ) (ρ : Pt 1 → ℝ) (a b c : ℝ)
    (p : ExplorationIndex n × Bool) : ℝ :=
  explorationCellTime M ρ n (explorationSource a b p.2) p.1 + explorationOffset c p.2

theorem explorationScore_finite {m M n : ℝ} {ρ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (hn : 0 ≤ n) (a b c t : ℝ) :
    {p : ExplorationIndex n × Bool | explorationScore M ρ a b c p ≤ t}.Finite := by
  let S (l : Bool) := {i : ℤ × ℤ | relevantCell n i ∧
    explorationCellTime M ρ n (explorationSource a b l) i ≤ t - explorationOffset c l}
  have hS (l : Bool) : (S l).Finite :=
    exploration_cellTime_sublevel_finite hρ _ (pt_zero_mem_strip hn _) _
  have hf : (fun p : ExplorationIndex n × Bool => (p.1.val, p.2)).Injective := by
    intro p q hp
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun r : (ℤ × ℤ) × Bool =>
      r.2) hp)
  refine (((hS true).union (hS false)).prod (Set.toFinite (Set.univ : Set Bool))).preimage
    hf.injOn |>.subset ?_
  intro p hp
  have he : p.1.val ∈ S p.2 := ⟨p.1.property, le_sub_iff_add_le.mpr hp⟩
  refine ⟨?_, mem_univ _⟩
  cases h : p.2
  · exact Or.inr (h ▸ he)
  · exact Or.inl (h ▸ he)

theorem exploration_original_min {m M n : ℝ} {ρ σ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (hσ : DensityBounds m M σ) (hn : 0 ≤ n)
    (a b c : ℝ) {k : ℕ} (prev : Fin k → ExplorationIndex n)
    (hupper : ∀ x ∈ strip n, ρ x ≤ σ x)
    (hag : ∀ x ∈ strip n, x ∉ explorationUnseen prev → ρ x = σ x)
    (p : ExplorationIndex n × Bool)
    (hmin : ∀ q : ExplorationIndex n × Bool, q.1 ∉ range prev →
      explorationScore M σ a b c p ≤ explorationScore M σ a b c q) :
    ∀ q : ExplorationIndex n × Bool, q.1 ∉ range prev →
      explorationScore M ρ a b c p ≤ explorationScore M ρ a b c q := by
  let d := explorationScore M σ a b c p
  have hp' : explorationScore M ρ a b c p ≤ d := by
    obtain ⟨x, hx, he⟩ := exploration_cellTime_attain hσ _ (pt_zero_mem_strip hn _) p.1.property
    apply add_le_add_left
    calc
      _ ≤ stripDist M ρ n (explorationSource a b p.2) x :=
        exploration_cellTime_le hρ _ (pt_zero_mem_strip hn _) hx
      _ ≤ stripDist M σ n (explorationSource a b p.2) x :=
        exploration_stripDist_mono hσ hupper (pt_zero_mem_strip hn _) hx.2
      _ = _ := he
  intro q hq
  let z := explorationSource a b q.2
  let off := explorationOffset c q.2
  obtain ⟨y, hy, hey⟩ := exploration_cellTime_attain hρ z (pt_zero_mem_strip hn _) q.1.property
  have hd : ∀ x ∈ explorationUnseen prev, d - off ≤ stripDist M σ n z x := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    let j : ExplorationIndex n := ⟨i, i.property.1⟩
    have hj : j ∉ range prev := by
      rintro ⟨l, hl⟩
      exact i.property.2 ⟨l, congrArg Subtype.val hl⟩
    exact sub_le_iff_le_add.mpr ((hmin (j, q.2) hj).trans
      (add_le_add (exploration_cellTime_le hσ z (pt_zero_mem_strip hn _) hi) le_rfl))
  have hl := exploration_stripDist_bound_of_firstHit hρ hσ (explorationUnseen_closed prev)
    (explorationUnseen_subset prev) hag (pt_zero_mem_strip hn _) (d - off) hd y
    (explorationUnseen_mem hq hy)
  change d - off ≤ stripDist M ρ n z y at hl
  rw [hey] at hl
  exact hp'.trans (sub_le_iff_le_add.mp hl)

end FPPFluctuations.Shift
