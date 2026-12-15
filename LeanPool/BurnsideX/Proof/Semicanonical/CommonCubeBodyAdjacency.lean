/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # A body-changing common face cannot acquire a gap in its labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- An injective relabelling preserves either direction of a single toggle. -/
theorem image_signed_toggle {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (T : Finset α) (i : α) :
    (if i ∈ T then T.erase i else insert i T).image f =
      if f i ∈ T.image f then (T.image f).erase (f i) else insert (f i) (T.image f) := by
  have hmem : f i ∈ T.image f ↔ i ∈ T := by
    constructor
    · intro h
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
      exact hf heq ▸ hk
    · intro h
      exact Finset.mem_image.mpr ⟨i, h, rfl⟩
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, ite_eq_left (hmem.mpr hi), Finset.image_erase hf]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hmem.mp h)), Finset.image_insert]

/-- A common-label insertion becomes exactly one signed toggle after
rebasing, including when that label is already in the new base face. -/
theorem rebased_image_insert_eq_toggle {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (base : Finset β) (T : Finset α)
    (i : α) (hi : i ∉ T) :
    base ∆ (insert i T).image f =
      if f i ∈ base ∆ T.image f then (base ∆ T.image f).erase (f i)
        else insert (f i) (base ∆ T.image f) := by
  have hnot : f i ∉ T.image f := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
    exact hi (hf heq ▸ hk)
  ext x
  by_cases hx : x = f i
  · subst x
    by_cases hbase : f i ∈ base <;>
      simp [Finset.image_insert, Finset.mem_symmDiff, hnot, hbase]
  · by_cases hmem : f i ∈ base ∆ T.image f <;>
      simp [Finset.image_insert, hmem, Finset.mem_symmDiff, hx]

/-- A base change commutes with a signed toggle in either orientation. -/
theorem symmDiff_signed_toggle {α : Type*} [DecidableEq α]
    (base S : Finset α) (i : α) :
    base ∆ (if i ∈ S then S.erase i else insert i S) =
      if i ∈ base ∆ S then (base ∆ S).erase i else insert i (base ∆ S) := by
  ext x
  by_cases hx : x = i
  · subst x
    by_cases hi : i ∈ S <;> by_cases hb : i ∈ base <;>
      simp [hi, hb, Finset.mem_symmDiff]
  · by_cases hi : i ∈ S <;> by_cases hmem : i ∈ base ∆ S <;>
      simp [hi, hmem, Finset.mem_symmDiff, hx]

/-- The actual common mask toggle is preserved after relabelling and
rebasing, including erase faces. -/
theorem rebased_image_toggle_eq_toggle {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (base : Finset β) (T : Finset α) (i : α) :
    base ∆ (if i ∈ T then T.erase i else insert i T).image f =
      if f i ∈ base ∆ T.image f then (base ∆ T.image f).erase (f i)
        else insert (f i) (base ∆ T.image f) := by
  rw [image_signed_toggle f hf]
  exact symmDiff_signed_toggle base (T.image f) (f i)

/-- If common corners have the same actual bodies, changing a body at one
corner forces the corresponding labels to be neighbours in any other
family whose nonadjacent toggles preserve bodies. No admissibility or
winner decision is assumed. -/
theorem neighbour_of_common_cube_body_change {α : Type*} {N M K : ℕ}
    (oldBody : Finset (Fin N) → Fin N → α)
    (newBody : Finset (Fin M) → Fin M → α)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hnew : Function.Injective newIndex) (base : Finset (Fin M))
    (hmarks : ∀ (T : Finset (Fin K)) (j : Fin K), oldBody (T.image oldIndex) (oldIndex j) =
      newBody (base ∆ T.image newIndex) (newIndex j))
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      newBody (if i ∈ S then S.erase i else insert i S) j = newBody S j)
    (T : Finset (Fin K)) (i j : Fin K) (hi : i ∉ T) (hne : i ≠ j)
    (hchange : oldBody ((insert i T).image oldIndex) (oldIndex j) ≠
      oldBody (T.image oldIndex) (oldIndex j)) :
    (newIndex i).val + 1 = (newIndex j).val ∨
      (newIndex j).val + 1 = (newIndex i).val := by
  by_contra hnot
  apply hchange
  rw [hmarks, hmarks, rebased_image_insert_eq_toggle newIndex hnew base T i hi]
  exact hlocal _ _ _ (fun heq => hne (hnew heq)) hnot

/-- The same adjacency conclusion for a toggle in either orientation. -/
theorem neighbour_of_common_cube_body_toggle_change {α : Type*} {N M K : ℕ}
    (oldBody : Finset (Fin N) → Fin N → α)
    (newBody : Finset (Fin M) → Fin M → α)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hnew : Function.Injective newIndex) (base : Finset (Fin M))
    (hmarks : ∀ (T : Finset (Fin K)) (j : Fin K), oldBody (T.image oldIndex) (oldIndex j) =
      newBody (base ∆ T.image newIndex) (newIndex j))
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      newBody (if i ∈ S then S.erase i else insert i S) j = newBody S j)
    (T : Finset (Fin K)) (i j : Fin K) (hne : i ≠ j)
    (hchange : oldBody ((if i ∈ T then T.erase i else insert i T).image oldIndex) (oldIndex j) ≠
      oldBody (T.image oldIndex) (oldIndex j)) :
    (newIndex i).val + 1 = (newIndex j).val ∨
      (newIndex j).val + 1 = (newIndex i).val := by
  by_cases hi : i ∈ T
  · apply neighbour_of_common_cube_body_change oldBody newBody oldIndex newIndex hnew base
      hmarks hlocal (T.erase i) i j (Finset.notMem_erase i T) hne
    simpa only [Finset.insert_erase hi, ite_eq_left hi] using Ne.symm hchange
  · apply neighbour_of_common_cube_body_change oldBody newBody oldIndex newIndex hnew base
      hmarks hlocal T i j hi hne
    simpa only [ite_eq_right hi] using hchange

/-- Every continuing row of an actual scan remains an adjacent row in a
common family whenever its two labels are present there. Otherwise the
corresponding other-family toggle preserves the body and cannot cross the
scan threshold. The whole actual processing mask is retained. -/
theorem rank_scan_common_continuation_preserves_successor {m n r N M K : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {a t : ℕ} {ha : a + 1 < N} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b threshold g mask W)
    (newBodyLength : Finset (Fin M) → Fin M → ℕ)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : StrictMono oldIndex) (hnew : StrictMono newIndex) (base : Finset (Fin M))
    (hmarks : ∀ (T : Finset (Fin K)) (j : Fin K),
      (signedOcc (T.image oldIndex) (oldIndex j)).2.1.length =
        newBodyLength (base ∆ T.image newIndex) (newIndex j))
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      newBodyLength (if i ∈ S then S.erase i else insert i S) j = newBodyLength S j)
    (T : Finset (Fin K)) (hmask : T.image oldIndex = mask)
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t)
    (i j : Fin K) (hi : (oldIndex i).val = a + q)
    (hj : (oldIndex j).val = a + q + 1) :
    (newIndex i).val + 1 = (newIndex j).val := by
  have hijOld : oldIndex i < oldIndex j := by
    change (oldIndex i).val < (oldIndex j).val
    omega
  have hij : i < j := hold.lt_iff_lt.mp hijOld
  have hcross := hScan.rows q hq hqt
  dsimp only at hcross
  have hiFin : oldIndex i = ⟨a + q, by have := hScan.end_bound; omega⟩ := Fin.ext hi
  have hjFin : oldIndex j = ⟨a + q + 1, by have := hScan.end_bound; omega⟩ := Fin.ext hj
  have hchange :
      (signedOcc ((if j ∈ T then T.erase j else insert j T).image oldIndex) (oldIndex
          i)).2.1.length ≠
        (signedOcc (T.image oldIndex) (oldIndex i)).2.1.length := by
    rw [image_signed_toggle oldIndex hold.injective, hmask, hiFin, hjFin]
    intro heq
    rw [heq] at hcross
    exact (not_lt_of_ge hcross.1) hcross.2
  have hadj := neighbour_of_common_cube_body_toggle_change
    (fun S k => (signedOcc S k).2.1.length) newBodyLength oldIndex newIndex hnew.injective
    base hmarks hlocal T j i (ne_of_gt hij) hchange
  have hlt := hnew hij
  change (newIndex i).val < (newIndex j).val at hlt
  omega

/-- An uninterrupted interval of common old labels, whose successive
images remain successive, has one fixed offset in the other family. -/
theorem common_ordered_interval_position_of_preserved_successors {N M K : ℕ}
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : Function.Injective oldIndex) (a t : ℕ) (first : Fin K)
    (hfirst : (oldIndex first).val = a + 1)
    (hcovered : ∀ q, 1 ≤ q → q < t → ∃ k, (oldIndex k).val = a + q)
    (hsuccessors : ∀ i j, a + 1 ≤ (oldIndex i).val → (oldIndex j).val ≤ a + t →
      (oldIndex i).val + 1 = (oldIndex j).val →
        (newIndex i).val + 1 = (newIndex j).val) :
    ∀ q, 1 ≤ q → q ≤ t → ∀ k, (oldIndex k).val = a + q →
      (newIndex k).val = (newIndex first).val + (q - 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq hqt k hk
    by_cases hone : q = 1
    · subst q
      have heq : k = first := hold (Fin.ext (hk.trans hfirst.symm))
      rw [heq]
      omega
    · obtain ⟨previous, hprevious⟩ := hcovered (q - 1) (by omega) (by omega)
      have hposition := ih (q - 1) (by omega) (by omega) (by omega) previous hprevious
      have hstep := hsuccessors previous k (by omega) (by omega) (by omega)
      omega

end BurnsideX.Proof
