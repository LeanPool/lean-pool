/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Grid

/-!
# Enumeration of the equality family

All cardinalities are evaluated by separating the label sums from
the sums over copies. In particular the number of copies stays a
variable throughout, including when the copy type is empty.
-/

namespace MaxInd.Grid

variable {V W : Type}

/-- Each index occurs exactly once in the standard enumeration of Fin. -/
public theorem sz_fin_single (n : Nat) (x : Fin n) :
    sz (List.finRange n) (fun y => y = x) = 1 := by
  have hn : (List.finRange n).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    rw [List.getElem_finRange hi, List.getElem_finRange hj] at he
    exact congrArg Fin.val he
  exact sz_singleton_mem _ hn x (List.mem_finRange x)

private theorem sz_cons (x : V) (L : List V) (P : V → Prop) :
    sz (x :: L) P = gate (P x) 1 + sz L P := by
  unfold sz
  rw [tot_cons]

private theorem sz_append (L K' : List V) (P : V → Prop) :
    sz (L ++ K') P = sz L P + sz K' P := by
  induction L with
  | nil => simp [sz]
  | cons x L ih =>
    simp only [List.cons_append, sz_cons, ih, Nat.add_assoc]

private theorem sz_map (L : List V) (F : V → W) (P : W → Prop) :
    sz (L.map F) P = sz L (fun x => P (F x)) := by
  induction L with
  | nil => simp [sz]
  | cons x L ih => simp only [List.map_cons, sz_cons, ih]

private theorem sz_flatMap (L : List V) (F : V → List W) (P : W → Prop) :
    sz (L.flatMap F) P = tot L (fun x => sz (F x) P) := by
  induction L with
  | nil => simp [sz]
  | cons x L ih =>
    simp only [List.flatMap_cons, sz_append, ih, tot_cons]

/-- Factoring out a restriction on a label leaves a count on copies. -/
private theorem sz_restrict (L : List V) (p : Prop) (P : V → Prop) :
    sz L (fun x => p ∧ P x) = gate p (sz L P) := by
  unfold sz
  simp only [gate_and, tot_gate_const]

private theorem sz_const (L : List V) (p : Prop) :
    sz L (fun _ => p) = gate p L.length := by
  by_cases h : p <;> simp [gate, h]

private theorem sz_vertices (t : Nat) (P : Vertex t → Prop) :
    sz (vertices t) P =
      tot tags (fun i => tot tags (fun j =>
        sz (List.finRange t) (fun k => P (.grid i j k)))) +
      tot tags (fun a =>
        sz (List.finRange (20*t)) (fun k => P (.side false a k))) +
      tot tags (fun a =>
        sz (List.finRange (20*t)) (fun k => P (.side true a k))) := by
  simp only [vertices, grids, sides, sz_append, sz_flatMap, sz_map]

/-- Vertex equality fixes all labels and the copy index. The two
constructor types and the two Boolean sides have disjoint support. -/
public theorem enum_one (t : Nat) (x : Vertex t) :
    sz (vertices t) (fun y => y = x) = 1 := by
  rw [sz_vertices]
  cases x with
  | grid i j k =>
    simp [sz_restrict, sz_fin_single, tot_gate_const, tot_gate, tags]
  | side b a k =>
    cases b <;> simp [sz_restrict, sz_fin_single, tot_gate, tags]

/-- A bound on singleton multiplicities suffices even without a
decidable-equality instance for the vertex type. -/
private theorem nodup_of_at_most_one (L : List V)
    (h : ∀ x, sz L (fun y => y = x) ≤ 1) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have ht : L.Nodup := by
      apply ih
      intro x
      have hx := h x
      rw [sz_cons] at hx
      omega
    apply List.nodup_cons.mpr
    refine ⟨?_, ht⟩
    intro ha
    have ha1 := h a
    rw [sz_cons, gate_yes (rfl : a = a), sz_singleton_mem L ht a ha] at ha1
    omega

public theorem enum_nodup (t : Nat) : (vertices t).Nodup := by
  apply nodup_of_at_most_one
  intro x
  simp only [enum_one, Nat.le_refl]

public theorem enum_cover (t : Nat) : ∀ x, x ∈ vertices t := by
  intro x
  by_cases h : x ∈ vertices t
  · exact h
  · have h0 := sz_singleton_absent (vertices t) x h
    rw [enum_one] at h0
    contradiction

public theorem enum_length (t : Nat) : (vertices t).length = 384*t := by
  rw [← sz_univ (vertices t), sz_vertices]
  simp only [sz_univ, tags, List.length_finRange, tot_const]
  omega

/-- Each chosen pair of row and column labels carries precisely t copies. -/
public theorem rect_size (t : Nat) (P Q : K → Prop) :
    sz (vertices t) (rect P Q) = sz tags P * sz tags Q * t := by
  rw [sz_vertices]
  simp [rect, sz_const, gate_and, tot_gate_const, tot_gate, Nat.mul_assoc]

/-- Each chosen label in one fixed clique carries 20t copies. -/
public theorem side_size (t : Nat) (b : Bool) (P : K → Prop) :
    sz (vertices t) (part b P) = sz tags P * (20*t) := by
  rw [sz_vertices]
  cases b <;> simp [part, sz_const, tot_gate]

end MaxInd.Grid
