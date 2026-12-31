/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-!
# Helpers for `blockWalk_measurable`: measurability of countable-valued maps

Source: Part V, Sections 3.2 and 4.3. Lattice walks form a countable type, and measurability into
`Option AnyWalk`
(with the discrete `σ`-algebra) is handled by selecting on countably many measurable keys.

* the discrete `σ`-algebras on `AnyWalk`, `Option α` and `List α` (scoped instances);
* `measurable_bind`: `Option.bind` with a measurable key and a measurable continuation for each
value;
* `measurable_occSegment`: the segment of a measurable family of parametrized walks between
measurable occurrence indices
  is a measurable `Option AnyWalk`; this uses that a lattice walk is determined by its support
  (`segDecode`, `occSegment_eq_decode`);
* `measurable_mapM`, `measurable_chainWalk`: lists and chains of measurable walks.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

/-! ### Discrete `σ`-algebras on countable types -/

/-- The discrete `σ`-algebra on the lattice walks. -/
scoped instance (priority := high) instSpaceAnyWalk : MeasurableSpace AnyWalk := ⊤

scoped instance (priority := high) instSingletonAnyWalk : MeasurableSingletonClass AnyWalk :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The discrete `σ`-algebra on options of countable types. -/
scoped instance instSpaceOption {α : Type*} : MeasurableSpace (Option α) := ⊤

scoped instance instSingletonOption {α : Type*} :
    @MeasurableSingletonClass (Option α) instSpaceOption :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The discrete `σ`-algebra on lists of countable types. -/
scoped instance instSpaceList {α : Type*} : MeasurableSpace (List α) := ⊤

scoped instance instSingletonList {α : Type*} :
    @MeasurableSingletonClass (List α) instSpaceList :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Lattice walks between two given vertices form a countable type. -/
instance instCountableWalk (a b : ℤ × ℤ) : Countable (grid.Walk a b) :=
  SimpleGraph.Walk.support_injective.countable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A function of two measurable maps into countable discrete types is measurable. -/
theorem measurable_comp₂ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A) (hB : Measurable B) (Φ : α → β → γ) :
    Measurable (fun x => Φ (A x) (B x)) :=
  (measurable_of_countable (fun p : α × β => Φ p.1 p.2)).comp (hA.prodMk hB)

/-- `Option.bind` with a measurable key and a measurable continuation for each value of the key. -/
theorem measurable_bind {α β : Type*} [Countable α]
    [MeasurableSpace (Option β)] {A : Ω → Option α} (hA : Measurable A) {F : α → Ω → Option β}
    (hF : ∀ a, Measurable (F a)) :
    Measurable (fun x => (A x).bind (fun a => F a x)) := by
  refine copyMeasurable_select (k := A) hA (F := fun o x => o.bind (fun a => F a x)) ?_
  intro o
  cases o with
  | none => exact measurable_const
  | some a => exact hF a

/-- `Option.map` with a measurable key. -/
theorem measurable_map {α β : Type*} [Countable α]
    [MeasurableSpace (Option β)] {A : Ω → Option α} (hA : Measurable A) (F : α → β) :
    Measurable (fun x => (A x).map F) := by
  refine copyMeasurable_select (k := A) hA (F := fun o _ => o.map F) ?_
  intro o
  exact measurable_const

/-! ### Lattice walks are determined by their support -/

/-- The support of an `AnyWalk` determines it (the endpoints are the first and last entries). -/
theorem anyWalk_eq_of_support {w w' : AnyWalk} (h : w.2.2.support = w'.2.2.support) : w = w' := by
  obtain ⟨a, b, γ⟩ := w
  obtain ⟨a', b', γ'⟩ := w'
  simp only at h
  have ha : a = a' := by
    have h' : a :: γ.support.tail = a' :: γ'.support.tail := by
      rw [SimpleGraph.Walk.cons_tail_support, SimpleGraph.Walk.cons_tail_support]
      exact h
    exact (List.cons.inj h').1
  have hb : b = b' := by
    have h1 := γ.getLast_support
    have h2 := γ'.getLast_support
    simp only [h] at h1
    rw [h1] at h2
    exact h2
  exact PrimaryBlockWalkLocalAux.anyWalk_ext γ γ' ha hb h

/-- The list of vertices visited by the segment of `p` between the occurrence indices `a` and `b`.
-/
def segList (p : ParametrizedWalk) (a b : ℤ) : List (ℤ × ℤ) :=
  (List.range ((b - a).toNat + 1)).map fun j : ℕ => p.val.1 (a + (j : ℤ))

open Classical in
/-- Decoding a list of vertices into a lattice walk (a fixed choice; unique by
`anyWalk_eq_of_support`).
-/
noncomputable def segDecode (a b : ℤ) (L : List (ℤ × ℤ)) : Option AnyWalk :=
  if a ≤ b then (if h : ∃ w : AnyWalk, w.2.2.support = L then some (Classical.choose h) else
    none) else none

/-- The segment of a parametrized walk is decoded from the list of its vertices. -/
theorem occSegment_eq_decode (p : ParametrizedWalk) (a b : ℤ) :
    occSegment p a b = segDecode a b (segList p a b) := by
  classical
  by_cases hab : a ≤ b
  · have hex : ∃ w : AnyWalk, w.2.2.support = segList p a b := by
      refine ⟨⟨p.val.1 a, p.val.1 b,
          (occWalk p a (b - a).toNat).copy rfl (congrArg p.val.1 (by omega))⟩,
        ?_⟩
      simp only [SimpleGraph.Walk.support_copy, PrimaryBlockWalkLocalAux.occWalk_support, segList]
    simp only [segDecode, hab, ite_true, hex, dite_true]
    simp only [occSegment, hab, dite_true]
    congr 1
    exact anyWalk_eq_of_support (by
      rw [(Classical.choose_spec hex)]
      simp only [SimpleGraph.Walk.support_copy, PrimaryBlockWalkLocalAux.occWalk_support, segList])
  · simp [segDecode, occSegment, hab]

/-- A list of measurable vertex maps is a measurable list. -/
theorem measurable_range_map {α : Type*} [Countable α] [MeasurableSpace α]
  [MeasurableSingletonClass α]
    (v : ℕ → Ω → α) (hv : ∀ j, Measurable (v j)) (K : ℕ) :
    Measurable (fun x => (List.range K).map fun j => v j x) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    have := measurable_comp₂ ih (hv K) (fun l a => l ++ [a])
    convert this using 2 with x
    rw [List.range_succ, List.map_append]
    rfl

/-- The segment of a measurable family of parametrized walks between fixed occurrence indices is
measurable.
-/
theorem measurable_occSegment_const {R : Ω → ParametrizedWalk} (hR : Measurable (fun x =>
    (R x).val))
    (a b : ℤ) : Measurable (fun x => occSegment (R x) a b) := by
  have hl : Measurable (fun x => segList (R x) a b) := by
    unfold segList
    refine measurable_range_map (fun j x => (R x).val.1 (a + (j : ℤ))) (fun j => ?_) _
    exact Roads.measurable_walkVertex hR measurable_const
  have := (measurable_of_countable (segDecode a b)).comp hl
  convert this using 2 with x
  exact occSegment_eq_decode _ _ _

/-- The segment of a measurable family of parametrized walks between measurable occurrence indices
is measurable.
-/
theorem measurable_occSegment {R : Ω → ParametrizedWalk} (hR : Measurable (fun x => (R x).val))
    {a b : Ω → ℤ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => occSegment (R x) (a x) (b x)) :=
  copyMeasurable_select (k := fun x => (a x, b x)) (ha.prodMk hb)
    (F := fun ab x => occSegment (R x) ab.1 ab.2) (fun ab => measurable_occSegment_const hR ab.1
      ab.2)

/-! ### Lists and chains -/

/-- The monadic map over a list of measurable maps is measurable. -/
theorem measurable_mapM {ι α : Type*} [Countable α]
    (G : ι → Ω → Option α) (hG : ∀ i, Measurable (G i)) (l : List ι) :
    Measurable (fun x => l.mapM (fun i => G i x)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have := measurable_bind (hG a) (F := fun b x => (l.mapM (fun i => G i x)).bind fun bs =>
      some (b :: bs))
      (fun b => measurable_bind ih (fun bs => measurable_const))
    convert this using 2 with x
    simp [List.mapM_cons]

/-- The chain of walks `f t, f (t + 1), …` of measurable walks is measurable. -/
theorem measurable_chainWalk (f : ℤ → Ω → Option AnyWalk) (hf : ∀ i, Measurable (f i)) (t : ℤ) (k :
  ℕ) :
    Measurable (fun x => chainWalk (fun i => f i x) t k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    cases k with
    | zero => exact hf t
    | succ k =>
      have := measurable_bind ih (F := fun u x => ((f (t + ((k + 1 : ℕ) : ℤ)) x).bind fun v =>
        u.append? v))
        (fun u => measurable_bind (hf _) (fun v => measurable_const))
      exact this

end AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux
