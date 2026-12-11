/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41QuotientSeats

/-! Count the actual arbitrary literal row by padding its identity quotient.
The bijection remembers every unused coordinate independently. -/

@[expose] public section
namespace C173.Call41

open Call05 (verts goodAdj spectral_entries)
open Call35 (Atom Row feasibleAtom feasible_row_iff feasibleCount nativeSites identityPairs)

/-- All literal admissible site assignments, retaining the exact native
enumeration and allowing repetition of physical site images. -/
def admitted {n : Nat} (adj : Nat → Nat → Bool) (r : Row (Fin n)) :
    List (Fin n → Nat) :=
  (nativeSites n).filter (fun f ↦ r.all (feasibleAtom adj f))

/-- Padding choices are fixed at zero on live seats and are completely free
on unused seats. The sentinel is not a constraint on the actual maps. -/
noncomputable def padding {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) :
    List (Fin 4 → Nat) := by
  classical
  exact boxes 4 (fun k ↦ if live r hn k then [0] else verts)

private theorem mem_admitted {n : Nat} (adj : Nat → Nat → Bool) (r : Row (Fin n))
    (f : Fin n → Nat) : f ∈ admitted adj r ↔
    (∀ i, f i ∈ verts) ∧
    (∀ i j, identityPairs r i j → f i = f j) ∧
    (∀ i j, Atom.pair .adjacency i j ∈ r → adj (f i) (f j) = true) := by
  simp only [admitted, nativeSites_eq_boxes, List.mem_filter, mem_boxes, feasible_row_iff]
  rfl

private theorem mem_padding {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) (g : Fin 4 → Nat) :
    g ∈ padding r hn ↔ ∀ k, (live r hn k → g k = 0) ∧ (¬live r hn k → g k ∈ verts) := by
  classical
  rw [padding, mem_boxes]
  apply forall_congr'
  intro k
  by_cases hk : live r hn k <;> simp [hk]

/-- Explicit product enumeration used by the forward/inverse padding maps. -/
def paired (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a ↦ ys.map (fun b ↦ (a,b))

private theorem mem_paired (p : α × β) (xs : List α) (ys : List β) :
    p ∈ paired xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨a,b⟩ := p
  simp [paired]

private theorem paired_length (xs : List α) (ys : List β) :
    (paired xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [paired]
  | cons a xs ih =>
    simp only [paired, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    rw [ih, Nat.add_comm]

private theorem paired_nodup (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup) :
    (paired xs ys).Nodup := by
  rw [paired, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun a _ ↦ ?_, (List.nodup_iff_pairwise_ne.1 hx).imp ?_⟩
  · rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 hy).imp (fun h e ↦ h (congrArg Prod.snd e))
  · intro a b h p hp q hq e
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hq
    exact h (congrArg Prod.fst e)

/-- Merge an original feasible row assignment and independent padding into
a four-coordinate mask assignment. -/
noncomputable def fill {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (f : Fin n → Nat) (p : Fin 4 → Nat) (k : Fin 4) : Nat := by
  classical
  exact if hk : live r hn k then f (Classical.choose hk) else p k

private theorem fill_seat {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (f : Fin n → Nat) (p : Fin 4 → Nat)
    (hf : ∀ i j, identityPairs r i j → f i = f j) (i : Fin n) :
    fill r hn f p (seat r hn i) = f i := by
  classical
  have h : live r hn (seat r hn i) := ⟨i,rfl⟩
  rw [fill, dite_eq_left h]
  exact congrArg (Quot.lift f hf) ((seat_eq_iff r hn _ _).1 (Classical.choose_spec h))

/-- Recover the independent padding coordinates from a full assignment. -/
noncomputable def sparse {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (g : Fin 4 → Nat) (k : Fin 4) : Nat := by
  classical
  exact if live r hn k then 0 else g k

private theorem verts_mem {i : Nat} (hi : i ∈ verts) : i < 16 := List.mem_range.1 hi
private theorem zero_mem : 0 ∈ verts := by decide
private theorem verts_nodup : verts.Nodup := List.nodup_range

private theorem rowAssignments_nodup {n : Nat} (adj : Nat → Nat → Bool) (r : Row (Fin n)) :
    (admitted adj r).Nodup := by
  rw [admitted, nativeSites_eq_boxes]
  exact List.Pairwise.filter _ (boxes_nodup _ (fun _ ↦ verts_nodup))

private theorem padding_nodup {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) :
    (padding r hn).Nodup := by
  classical
  rw [padding]
  apply boxes_nodup
  intro k
  by_cases hk : live r hn k <;> simp [hk, verts_nodup]

/-- The exact isolated-seat multiplier is nonzero; choose site zero on each
unoccupied seat. -/
theorem padding_length_pos {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) :
    0 < (padding r hn).length := by
  have h : (fun _ ↦ (0:Nat)) ∈ padding r hn :=
    (mem_padding r hn _).2 (fun _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ zero_mem⟩)
  exact List.length_pos_of_mem h

private theorem mask_mem {n : Nat} (adj : Nat → Nat → Bool) (r : Row (Fin n)) (hn : n ≤ 4)
    (g : Fin 4 → Nat) :
    g ∈ (boxes 4 (fun _ ↦ verts)).filter (acceptsMask adj (rowMask r hn)) ↔
      (∀ k, g k ∈ verts) ∧ acceptsMask adj (rowMask r hn) g = true := by
  simp only [List.mem_filter, mem_boxes]

private theorem goodSymm (adj : Nat → Nat → Bool) (good : goodAdj adj = true)
    (g : Fin 4 → Nat) (hg : ∀ k, g k ∈ verts) :
    ∀ i j, adj (g i) (g j) = adj (g j) (g i) :=
  fun i j ↦ (spectral_entries good (verts_mem (hg i)) (verts_mem (hg j))).2.2.1

/-- Exact natural-number readback for every loop-free literal row, including
generated rows, with the independent isolated-seat padding multiplier. -/
theorem homFour_eq_literal_mul_padding {n : Nat} (adj : Nat → Nat → Bool)
    (good : goodAdj adj = true) (r : Row (Fin n)) (hn : n ≤ 4) (hl : ¬hasLoop r hn) :
    Call32.homFour adj (rowMask r hn) =
      feasibleCount adj (nativeSites n) r * (padding r hn).length := by
  classical
  rw [homFour_eq_box_count]
  change _ = (admitted adj r).length * (padding r hn).length
  rw [← paired_length]
  apply Eq.symm
  refine length_of_enumeration_bijection _ _ (fun p ↦ fill r hn p.1 p.2)
    (paired_nodup _ _ (rowAssignments_nodup adj r) (padding_nodup r hn))
    (List.Pairwise.filter _ (boxes_nodup _ (fun _ ↦ verts_nodup))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hf,hp⟩ := (mem_paired p _ _).1 hp
    obtain ⟨hfV,hfI,hfA⟩ := (mem_admitted adj r _).1 hf
    have hV : ∀ k, fill r hn p.1 p.2 k ∈ verts := by
      intro k
      by_cases hk : live r hn k
      · rw [fill, dite_eq_left hk]
        exact hfV _
      · rw [fill, dite_eq_right hk]
        exact ((mem_padding r hn _).1 hp k).2 hk
    refine (mask_mem adj r hn _).2 ⟨hV, (rowMask_original r hn adj _
      (goodSymm adj good _ hV) hl).2 ?_⟩
    intro i j hij
    rw [fill_seat r hn _ _ hfI i, fill_seat r hn _ _ hfI j]
    exact hfA i j hij
  · intro g hg
    obtain ⟨hV,hgA⟩ := (mask_mem adj r hn g).1 hg
    let f := fun i ↦ g (seat r hn i)
    refine ⟨(f,sparse r hn g), (mem_paired _ _ _).2 ⟨?_,?_⟩, ?_⟩
    · refine (mem_admitted adj r f).2 ⟨fun i ↦ hV _,?_,?_⟩
      · intro i j hij
        exact congrArg g ((seat_eq_iff r hn i j).2 (Quot.sound hij))
      · exact (rowMask_original r hn adj g (goodSymm adj good g hV) hl).1 hgA
    · apply (mem_padding r hn _).2
      intro k
      exact ⟨fun hk ↦ by simp only [sparse, ite_eq_left hk], fun hk ↦ by
        simpa only [sparse, ite_eq_right hk] using hV k⟩
    · funext k
      change fill r hn f (sparse r hn g) k = g k
      by_cases hk : live r hn k
      · rw [fill, dite_eq_left hk]
        exact congrArg g (Classical.choose_spec hk)
      · rw [fill, dite_eq_right hk, sparse, ite_eq_right hk]
  · intro p hq q hq' he
    obtain ⟨hpF,hpP⟩ := (mem_paired p _ _).1 hq
    obtain ⟨hqF,hqP⟩ := (mem_paired q _ _).1 hq'
    apply Prod.ext
    · funext i
      have hh := congrFun he (seat r hn i)
      rw [fill_seat r hn _ _ ((mem_admitted adj r _).1 hpF).2.1,
        fill_seat r hn _ _ ((mem_admitted adj r _).1 hqF).2.1] at hh
      exact hh
    · funext k
      by_cases hk : live r hn k
      · rw [((mem_padding r hn _).1 hpP k).1 hk, ((mem_padding r hn _).1 hqP k).1 hk]
      · have hh := congrFun he k
        simpa only [fill, dite_eq_right hk] using hh

/-- Every quotient loop contributes exactly zero to an irreflexive native
graph, without an injective-site or distinct-occurrence assumption. -/
theorem literal_count_of_loop {n : Nat} (adj : Nat → Nat → Bool)
    (good : goodAdj adj = true) (r : Row (Fin n)) (hn : n ≤ 4) (hl : hasLoop r hn) :
    feasibleCount adj (nativeSites n) r = 0 := by
  change (admitted adj r).length = 0
  have hnil : ∀ f, f ∉ admitted adj r := by
    intro f hf
    obtain ⟨hV,hI,hA⟩ := (mem_admitted adj r _).1 hf
    obtain ⟨i,j,hij,hs⟩ := hl
    have he := congrArg (Quot.lift f hI) ((seat_eq_iff r hn i j).1 hs)
    have ha := hA i j hij
    change f i = f j at he
    rw [he, (spectral_entries good (verts_mem (hV j)) (verts_mem (hV j))).1] at ha
    cases ha
  cases h : admitted adj r with
  | nil => rfl
  | cons f fs => exact (hnil f (h ▸ List.mem_cons_self)).elim

end C173.Call41
