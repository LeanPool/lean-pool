/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxRegularDef
public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-!
# Cutting a regular alternating walk at a repeated label

The interior of the first piece has even size. Reversing it swaps the
parities of its internal visits and keeps the other piece fixed.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a s t : Fin n} {u v : List (Fin n)}

private theorem chooseParity (hs : s ∈ u) : s ∈ evens u ∨ s ∈ odds u :=
  List.mem_append.mp ((alt_perm u).mem_iff.mpr hs)

private theorem flipFirst (a : Fin n) (hu : u.length % 2 = 0) :
    odds u.reverse = (evens u).reverse := by
  have len : (a :: u).length % 2 = 1 := by
    rw [List.length_cons]
    omega
  have rev : u.reverse.length % 2 = 0 := by simpa using hu
  have h := odds_reverse_odd (a :: u) len
  rw [List.reverse_cons, odds_append_even _ _ rev, odds_cons, odds_cons,
    evens_nil, List.append_nil] at h
  exact h

private theorem flipSecond (a : Fin n) (hu : u.length % 2 = 0) :
    evens u.reverse = (odds u).reverse := by
  have rev : u.reverse.length % 2 = 0 := by simpa using hu
  have h := congrArg List.reverse (flipFirst a rev)
  simpa only [List.reverse_reverse] using h.symm

/-- In the two pieces the same global parity has opposite local indices. -/
private theorem parityApart (hu : u.length % 2 = 0)
    (p : Regular c a (u ++ a :: v)) :
    Apart (odds u) (evens v) ∧ Apart (evens u) (odds v) := by
  have he := p.even
  have ho := p.odd
  rw [evens_cons, odds_append_even _ _ hu, odds_cons] at he
  rw [odds_cons, evens_append_even _ _ hu, evens_cons] at ho
  have de := (List.nodup_append.mp (List.nodup_cons.mp he).2).2.2
  have do' := (List.nodup_append.mp ho).2.2
  exact ⟨fun x hx hy => de x hx x hy rfl,
    fun x hx hy => do' x hx x (List.mem_cons_of_mem _ hy) rfl⟩

private theorem noCommon (hu : u.length % 2 = 0)
    (p : Regular c a (u ++ a :: v)) (q : Regular c a (u.reverse ++ a :: v)) :
    Apart u v := by
  have rev : u.reverse.length % 2 = 0 := by simpa using hu
  obtain ⟨pe, po⟩ := parityApart hu p
  obtain ⟨qe, qo⟩ := parityApart rev q
  rw [flipFirst a hu] at qe
  rw [flipSecond a hu] at qo
  intro s hs ht
  rcases chooseParity hs with se | so <;> rcases chooseParity ht with te | to'
  · exact qe s (List.mem_reverse.mpr se) te
  · exact po s se to'
  · exact pe s so te
  · exact qo s (List.mem_reverse.mpr so) to'

/-- Equal local parities put the visits on opposite global shores. -/
private theorem crosses (hu : u.length % 2 = 0)
    (p : Regular c a (u ++ a :: v)) (ne : s ≠ t) (pos : 0 < c (edge s t))
    (same : (s ∈ evens u ∧ t ∈ evens v) ∨ (s ∈ odds u ∧ t ∈ odds v)) :
    edge s t ∈ walk a (u ++ a :: v) a := by
  have used := p.uses
  simp only [evens_cons, odds_cons, odds_append_even _ _ hu, evens_append_even _ _ hu,
    List.mem_cons, List.mem_append] at used
  rcases same with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [edge_comm s t] at pos ⊢
    exact used t (.inr (.inr ht)) s (.inl hs) ne.symm pos
  · exact used s (.inr (.inl hs)) t (.inr (.inr ht)) ne pos

private theorem forcedEdge (hu : u.length % 2 = 0)
    (p : Regular c a (u ++ a :: v)) (q : Regular c a (u.reverse ++ a :: v))
    (hs : s ∈ u) (ht : t ∈ v) (ne : s ≠ t) (pos : 0 < c (edge s t)) :
    edge s t ∈ walk a u a ++ walk a v a := by
  have rev : u.reverse.length % 2 = 0 := by simpa using hu
  have direct := crosses hu p ne pos
  have flipped := crosses rev q ne pos
  rw [walk_split] at direct
  rw [flipFirst a hu, flipSecond a hu, walk_split, walk_reverse] at flipped
  simp only [List.mem_reverse, List.mem_append] at flipped ⊢
  rcases chooseParity hs with se | so <;> rcases chooseParity ht with te | to'
  · exact List.mem_append.mp (direct (.inl ⟨se, te⟩))
  · exact flipped (.inr ⟨se, to'⟩)
  · exact flipped (.inl ⟨so, te⟩)
  · exact List.mem_append.mp (direct (.inr ⟨so, to'⟩))

private theorem endpointsInside (sn : s ≠ a) (tn : t ≠ a)
    (he : edge s t ∈ walk a u a) : s ∈ u ∧ t ∈ u := by
  have pair := walk_mem he
  unfold edge at pair
  split at pair <;> simp [sn, tn] at pair
  · exact pair
  · exact pair.symm

/-- Cutting at the two root visits gives disjoint interiors with no support
edge between them. The capacity hypothesis is kept on the concatenated walks. -/
theorem separated_cut (hu : u.length % 2 = 0) (hv : v.length % 2 = 0)
    (cap : Fits (fun e => min (c e) 2) (walk a u a ++ walk a v a))
    (p : Regular c a (u ++ a :: v)) (q : Regular c a (u.reverse ++ a :: v)) :
    Separated c a u v := by
  have apart := noCommon hu p q
  refine ⟨hu, hv, cap, ?_⟩
  intro s hs sn t ht tn
  have ne : s ≠ t := fun eq => apart t (eq ▸ hs) ht
  refine ⟨ne, ?_⟩
  suffices absent : ¬ 0 < c (edge s t) by omega
  intro pos
  rcases List.mem_append.mp (forcedEdge hu p q hs ht ne pos) with first | second
  · exact apart t (endpointsInside sn tn first).2 ht
  · exact apart s hs (endpointsInside sn tn second).1

end DegreeBox
end
