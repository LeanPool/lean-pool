/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunDegree
public import LeanPool.InducedSunEncodings.SunExpand

/-!
# From an ordered compatible cycle to its unique model

The graph and the bans are the concrete Inc and Paired of the expanded
ring. The edge set is the image of the enumerated labels. Membership in
this set implies validity even though Edge allows out-of-range coordinates.
Uniqueness concerns the model representing this edge set. Other cycles of
the same graph may represent other models.
-/

@[expose] public section
namespace SunContract
open SunFormula SunSelection SunExpand

variable {q r k l : Nat} {F : Formula q r}
  {x : Fin k → Vertex F} {e : Fin k → Edge q r}

/-- The incidence bound includes unused, invalid coordinates vacuously. -/
theorem capacity (F : Formula q r) : SunCycle.AtMostTwo (Inc F) :=
  incidence_bound F

theorem matching (F : Formula q r) : SunCycle.Matching (Paired F) :=
  ⟨fun _ _ hp => paired_symm F hp, paired_irrefl F,
    fun _ _ _ hp hq => paired_unique F hp hq⟩

theorem selected_valid (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    ∀ a, SunDegree.Used e a → Valid F a := by
  rintro a ⟨i, rfl⟩
  exact inc_valid (h.ends i).1

/-- The two-label description of the selected star is exactly AtTwo. -/
theorem selected_zero_two (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    ZeroTwo F (SunDegree.Used e) :=
  fun v => SunDegree.selectedStar (capacity F) h v

/-- Ordered avoidance applies at distinct positions. At one position
a forbidden pair would violate irreflexivity of the concrete pairing. -/
theorem selected_avoids (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    AvoidPairs F (SunDegree.Used e) := by
  rintro a b hp ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have ne : i ≠ j := by
    intro he
    subst j
    exact paired_irrefl F (e i) hp
  exact h.avoids i j ne hp

/-- Every ordered compatible cycle selects a nonempty legal edge set. -/
theorem legal_of_cycle (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    Legal F (SunDegree.Used e) := by
  let i : Fin k := ⟨0, by have := h.size; omega⟩
  exact ⟨selected_valid h, ⟨e i, i, rfl⟩, selected_zero_two h, selected_avoids h⟩

/-- The model is unique even among all assignments whose canonical
expansion is this edge set, without assuming that competitor satisfies F. -/
theorem unique_model (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    ∃ a : Assignment q, Satisfies F a ∧ SunDegree.Used e = modelEdges F a ∧
      ∀ a', SunDegree.Used e = modelEdges F a' → a' = a :=
  (edge_set_iff_model F (SunDegree.Used e)).mp (legal_of_cycle h)

/-- A selected branch can be detected anywhere along its path. -/
theorem branch_used (h : SunCycle.Compatible (Inc F) (Paired F) x e)
    (b : Branch q r) :
    (∃ i, (e i).branch = b) ↔ compress (SunDegree.Used e) b := by
  have eq := (SunExpand.contract (legal_of_cycle h)).1
  constructor
  · rintro ⟨i, hi⟩
    have sel : expand F (compress (SunDegree.Used e)) (e i) := by
      rw [eq]
      exact ⟨i, rfl⟩
    rw [← hi]
    exact sel.2
  · intro hb
    change SunDegree.Used e ⟨b, 0⟩ at hb
    obtain ⟨i, hi⟩ := hb
    exact ⟨i, congrArg Edge.branch hi⟩

/-- Executable extraction. It only inspects branch names in the given
traversal, including variable branches for variables absent from clauses. -/
def decode (e : Fin k → Edge q r) : Assignment q :=
  fun j => (List.finRange k).any (fun i => decide ((e i).branch = .varPath j true))

theorem decode_true (e : Fin k → Edge q r) (j : Fin q) :
    decode e j = true ↔ ∃ i, (e i).branch = .varPath j true := by
  simp only [decode, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]

theorem decoded (h : SunCycle.Compatible (Inc F) (Paired F) x e) :
    Satisfies F (decode e) ∧ SunDegree.Used e = modelEdges F (decode e) ∧
      ∀ a', SunDegree.Used e = modelEdges F a' → a' = decode e := by
  obtain ⟨a, hs, he, hu⟩ := unique_model h
  have selected_eq : compress (SunDegree.Used e) = selected a (canonical F a) := by
    rw [he]
    exact compress_expand F (selected a (canonical F a))
  have eq : decode e = a := by
    funext j
    have flag := (decode_true e j).trans (branch_used h (.varPath j true))
    rw [selected_eq] at flag
    change (decode e j = true ↔ a j = true) at flag
    exact (by decide : ∀ u v : Bool, (u = true ↔ v = true) → u = v) _ _ flag
  rw [eq]
  exact ⟨hs, he, hu⟩

/-- Every clause branch present in the cycle is identified by the first
true occurrence, including clauses with repeated literals. -/
theorem clause_branch (h : SunCycle.Compatible (Inc F) (Paired F) x e)
    (j : Fin r) (p : Pos) :
    (∃ i, (e i).branch = .clausePath j p) ↔ IsFirst (decode e) (F j) p := by
  have cert := decoded h
  have eq : compress (SunDegree.Used e) = selected (decode e) (canonical F (decode e)) := by
    rw [cert.2.1]
    exact compress_expand F _
  have hb := branch_used h (.clausePath j p)
  rw [eq] at hb
  change ((∃ i, (e i).branch = .clausePath j p) ↔ canonical F (decode e) j = p) at hb
  have first : IsFirst (decode e) (F j) (canonical F (decode e) j) :=
    firstTrue_spec (decode e) (F j) (cert.1 j)
  constructor
  · intro hp
    exact (hb.mp hp) ▸ first
  · intro hp
    exact hb.mpr (first_unique first hp)

/-- The output depends only on the selected edge set, so neither the
choice of starting vertex nor a reversal can change it. -/
theorem decode_eq_of_same_set {y : Fin l → Vertex F} {d : Fin l → Edge q r}
    (h : SunCycle.Compatible (Inc F) (Paired F) x e)
    (g : SunCycle.Compatible (Inc F) (Paired F) y d)
    (he : SunDegree.Used e = SunDegree.Used d) : decode e = decode d :=
  (decoded g).2.2 (decode e) (he.symm.trans (decoded h).2.1)

/-- The same conclusion when the graph's labels are restricted at the
type level to valid edges. Forgetting validity changes no incidences. -/
theorem valid_cycle {d : Fin k → {a : Edge q r // Valid F a}}
    (h : SunCycle.Compatible (fun a : {a : Edge q r // Valid F a} => Inc F a.val)
      (fun a b => Paired F a.val b.val) x d) :
    SunCycle.Compatible (Inc F) (Paired F) x (fun i => (d i).val) :=
  ⟨h.size, h.vertices, h.ends, h.avoids⟩

theorem valid_cycle_model {d : Fin k → {a : Edge q r // Valid F a}}
    (h : SunCycle.Compatible (fun a : {a : Edge q r // Valid F a} => Inc F a.val)
      (fun a b => Paired F a.val b.val) x d) :
    let g := fun i => (d i).val
    Legal F (SunDegree.Used g) ∧ Satisfies F (decode g) ∧
      SunDegree.Used g = modelEdges F (decode g) ∧
      ∀ a', SunDegree.Used g = modelEdges F a' → a' = decode g :=
  ⟨legal_of_cycle (valid_cycle h), decoded (valid_cycle h)⟩

end SunContract
