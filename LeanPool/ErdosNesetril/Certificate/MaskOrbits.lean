/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.FiniteOrbits
public import LeanPool.ErdosNesetril.Certificate.AdjacencyPartition

/-! Relabelling active graph masks gives an action of the finite permutation
group. The orbit traversal is therefore exhaustive and picks the minimum
mask in each isomorphism class. -/

@[expose] public section

namespace EN.Certificate

variable {n : Fin 6}

/-- Equip an active mask with trivial mark and leaf data for adjacency arguments. -/
def dummy (m : ActiveMask n) : LabelledPattern (n.val + 2) :=
  ⟨m, (0, 0), (0, 0), fun _ => 0⟩

/-- Relabel a mask by a permutation of its active positions. -/
def permuteMask (m : ActiveMask n) (p : Equiv.Perm (Fin (n.val + 2))) : ActiveMask n :=
  Stability.encodeMask fun i j => maskAdj m (p.symm i) (p.symm j)

theorem permuteMask_adj (m : ActiveMask n) (p : Equiv.Perm (Fin (n.val + 2))) (i j : Fin (n.val
    + 2)) :
    maskAdj (permuteMask m p) i j = maskAdj m (p.symm i) (p.symm j) :=
  Stability.encodeMask_correct _ (fun _ _ => adjacent_comm (dummy m) ..) (fun i => by
    simp [LabelledPattern.adjacent]) i j

theorem permuteMask_refl (m : ActiveMask n) : permuteMask m (Equiv.refl _) = m := by
  apply mask_eq_of_adj_eq (S := dummy (permuteMask m (Equiv.refl _))) (T := dummy m)
  funext i j
  exact permuteMask_adj m (Equiv.refl _) i j

theorem permuteMask_trans (m : ActiveMask n) (p q : Equiv.Perm (Fin (n.val + 2))) :
    permuteMask (permuteMask m p) q = permuteMask m (p.trans q) := by
  apply mask_eq_of_adj_eq (S := dummy (permuteMask (permuteMask m p) q))
    (T := dummy (permuteMask m (p.trans q)))
  funext i j
  change maskAdj (permuteMask (permuteMask m p) q) i j = _
  rw [permuteMask_adj, permuteMask_adj]
  exact (permuteMask_adj m (p.trans q) i j).symm

/-- List the labelled masks obtained from the given mask by vertex permutations. -/
def maskOrbit (m : ActiveMask n) : List (ActiveMask n) :=
  (permsOfList (List.finRange (n.val + 2))).map (permuteMask m)

private theorem mem_maskOrbit (m t : ActiveMask n) :
    t ∈ maskOrbit m ↔ ∃ p : Equiv.Perm (Fin (n.val + 2)), permuteMask m p = t := by
  unfold maskOrbit
  simp only [List.mem_map]
  exact ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ =>
    ⟨p, mem_permsOfList_of_mem (fun i _ => List.mem_finRange i), h⟩⟩

/-- Minimum masks, generated without a supplied list of graphs. -/
def representativeMasks (n : Fin 6) : List (ActiveMask n) :=
  orbitRepresentatives maskOrbit (List.finRange _)

/-- Every mask is isomorphic to a selected representative, whose numerical
mask is minimal among all its labellings. -/
theorem representativeMasks_spec (n : Fin 6) :
    (∀ m : ActiveMask n, ∃ r ∈ representativeMasks n,
      ∃ p : Equiv.Perm (Fin (n.val + 2)), permuteMask r p = m) ∧
    (∀ r ∈ representativeMasks n, ∀ p : Equiv.Perm (Fin (n.val + 2)), r ≤ permuteMask r p) := by
  have hrefl (m : ActiveMask n) : m ∈ maskOrbit m :=
    (mem_maskOrbit m m).mpr ⟨Equiv.refl _, permuteMask_refl m⟩
  have hsymm (a b : ActiveMask n) (h : b ∈ maskOrbit a) : a ∈ maskOrbit b := by
    obtain ⟨p, rfl⟩ := (mem_maskOrbit a b).mp h
    exact (mem_maskOrbit _ _).mpr ⟨p.symm, by rw [permuteMask_trans, Equiv.self_trans_symm,
      permuteMask_refl]⟩
  have htrans (a b c : ActiveMask n) (h₁ : b ∈ maskOrbit a) (h₂ : c ∈ maskOrbit b) :
      c ∈ maskOrbit a := by
    obtain ⟨p, rfl⟩ := (mem_maskOrbit a b).mp h₁
    obtain ⟨q, rfl⟩ := (mem_maskOrbit _ c).mp h₂
    exact (mem_maskOrbit _ _).mpr ⟨p.trans q, (permuteMask_trans a p q).symm⟩
  have sorted : (List.finRange (2 ^ ((n.val + 2).choose 2))).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    simp only [List.getElem_finRange, List.length_finRange, Fin.le_def]
    exact fun _ _ _ _ h => h.le
  obtain ⟨hcover, hmin⟩ := orbitRepresentatives_spec maskOrbit hrefl hsymm htrans
    (List.finRange _) sorted List.mem_finRange
  exact ⟨fun m => let ⟨r, hr, hm⟩ := hcover m; ⟨r, hr, (mem_maskOrbit r m).mp hm⟩,
    fun r hr p => hmin r hr _ ((mem_maskOrbit r _).mpr ⟨p, rfl⟩)⟩

private theorem relabel_mask (T : LabelledPattern (n.val + 2))
    (p : Equiv.Perm (Fin (n.val + 2))) :
    (relabel T p).mask = permuteMask T.mask p := by
  unfold relabel permuteMask
  dsimp only
  split <;> rfl

/-- The first component of the key is exactly the transported graph mask. -/
theorem key_head (T : LabelledPattern (n.val + 2)) (p : Equiv.Perm (Fin (n.val + 2))) :
    (T.key p).head? = some (permuteMask T.mask p).val := by
  have h := relabel_key T p (Equiv.refl _)
  rw [Equiv.trans_refl] at h
  rw [← h]
  simp only [LabelledPattern.key, Equiv.refl_apply, List.cons_append, List.head?_cons]
  rw [key_mask_refl, relabel_mask]

theorem key_cons (T : LabelledPattern (n.val + 2)) (p : Equiv.Perm (Fin (n.val + 2))) :
    T.key p = (permuteMask T.mask p).val :: (T.key p).tail := by
  have h := key_head T p
  cases hkey : T.key p with
  | nil => simp [hkey] at h
  | cons m t =>
    have hm : m = (permuteMask T.mask p).val := by simpa only [hkey, List.head?_cons,
      Option.some.injEq] using h
    simp [hm]

theorem valid_mask_min (T : LabelledPattern (n.val + 2)) (h : T.valid)
    (p : Equiv.Perm (Fin (n.val + 2))) : T.mask ≤ permuteMask T.mask p := by
  have hp := h.2.2.2.2.2.2.2 p
  rw [key_cons T (Equiv.refl _), key_cons T p, permuteMask_refl] at hp
  change T.mask.val ≤ (permuteMask T.mask p).val
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact List.head_le_of_lt hlt
  · exact (congrArg (List.headD · 0) heq).le

/-- Every canonical pattern has a graph mask among the minimum representatives. -/
theorem valid_mask_rep (T : LabelledPattern (n.val + 2)) (h : T.valid) :
    T.mask ∈ representativeMasks n := by
  obtain ⟨m, hm, p, eq⟩ := (representativeMasks_spec n).1 T.mask
  have hle : m ≤ T.mask := eq ▸ (representativeMasks_spec n).2 m hm p
  have hge : T.mask ≤ m := by
    have he : permuteMask T.mask p.symm = m := by
      rw [← eq, permuteMask_trans, Equiv.self_trans_symm, permuteMask_refl]
    exact he ▸ valid_mask_min T h p.symm
  rwa [le_antisymm hle hge] at hm

end EN.Certificate
