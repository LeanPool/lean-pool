/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluing

/-! A supplied relabelling to a verified canonical pattern can be checked
directly. The same canonical pattern can serve many flag products. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

local notation "pairIndex" => LabelledPattern.pairIndex

/-- Images and inverse images for a permutation of the active positions. -/
structure ReplayPermutation where
  /-- The vertex images in the source position order. -/
  images : Array ℕ
  /-- The inverse vertex images in the destination position order. -/
  inverseImages : Array ℕ

/-- On a finite set the left inverse law already implies both inverse laws.
Check just one list of images. The result decides the original conjunction. -/
def inverseDecision {k : ℕ} (f g : Fin k → Fin k) :
    Decidable ((∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i)) :=
  if h : (List.finRange k).all (fun i => g (f i) == i) = true then
    isTrue (by
      have left : Function.LeftInverse g f := fun i =>
        beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
      have surj := Finite.surjective_of_injective left.injective
      refine ⟨left, ?_⟩
      intro i
      obtain ⟨j, rfl⟩ := surj i
      exact congrArg f (left j))
  else
    isFalse (fun laws => h (List.all_eq_true.mpr fun i _ => beq_iff_eq.mpr (laws.1 i)))

/-- Check both inverse laws using the finite domain. -/
def ReplayPermutation.decode (p : ReplayPermutation) (n : Fin 6) :
    Option (Equiv.Perm (Fin (n.val + 2))) :=
  let f (i : Fin (n.val + 2)) : Fin (n.val + 2) := Fin.ofNat _ p.images[i.val]!
  let g (i : Fin (n.val + 2)) : Fin (n.val + 2) := Fin.ofNat _ p.inverseImages[i.val]!
  letI := inverseDecision f g
  if h : (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) then some ⟨f, g, h.1, h.2⟩ else none

/-- Relabel one graph using bit remapping for the adjacency mask. -/
def replayRelabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (p : Equiv.Perm (Fin (n.val + 2))) : LabelledPattern (n.val + 2) :=
  { relabel T p with mask := permuteMaskFast T.mask p }

theorem replayRelabel_eq {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (p : Equiv.Perm (Fin (n.val + 2))) : replayRelabel T p = relabel T p := by
  have hmask : (replayRelabel T p).mask = (relabel T p).mask := by
    apply mask_eq_of_adj_eq
    funext i j
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    rw [relabel_adj]
    change maskAdj (permuteMaskFast T.mask p) (p i) (p j) = maskAdj T.mask i j
    simp [permuteMaskFast_eq, permuteMask_adj]
  change permuteMaskFast T.mask p = (relabel T p).mask at hmask
  unfold replayRelabel
  rw [hmask]

/-- If the relabelling achieves the key of the verified canonical target,
the raw data and the target have the same canonical key. -/
theorem replayKey_of_witness {n : Fin 6} (T U : LabelledPattern (n.val + 2))
    (hU : U.valid) (p : Equiv.Perm (Fin (n.val + 2)))
    (hp : ReplayLabel.ofLabel (replayRelabel T p) = ReplayLabel.ofLabel U) :
    replayKey T = U.key (Equiv.refl _) := by
  have hu := congrArg (ReplayLabel.toLabel n) hp
  simp only [ReplayLabel.toLabel_ofLabel, replayRelabel_eq] at hu
  have hp' : T.key p = U.key (Equiv.refl _) := by rw [← hu, relabel_key, Equiv.trans_refl]
  have hs (q : Equiv.Perm (Fin (n.val + 2))) : T.key q = U.key (p.symm.trans q) := by
    rw [← hu, relabel_key]
    congr 1
    ext i
    simp
  rw [replayKey_eq]
  exact le_antisymm ((canonicalPerm_min T p).trans_eq hp')
    (by rw [hs]; exact hU.2.2.2.2.2.2.2 _)

/-- Verify canonical data using the same fast connectivity and key tests as
the gluing replay. -/
def replayValid {n : Fin 6} (T : LabelledPattern (n.val + 2)) : Bool :=
  decide (n.val + 2 + (List.ofFn fun i => (T.leaves i).val).sum ≤ 7 ∧
    (graphFromMask (n.val + 2) T.mask.val).Connected ∧
    T.firstMark.1 < T.firstMark.2 ∧ T.adjacent T.firstMark.1 T.firstMark.2 = true ∧
    T.secondMark.1 < T.secondMark.2 ∧ T.adjacent T.secondMark.1 T.secondMark.2 = true ∧
    pairIndex T.firstMark.1 T.firstMark.2 ≤ pairIndex T.secondMark.1 T.secondMark.2) &&
    (preparedPermutations n).all (fun p => decide (keyWithMask T T.mask (Equiv.refl _) ≤
      keyWithMask T (preparedMask T.mask p) p.permutation))

theorem replayValid_iff {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    replayValid T = true ↔ T.valid := by
  unfold replayValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.sum_ofFn, maskGraph_connected,
    List.all_eq_true, keyWithMask_eq T T.mask _ (permuteMask_refl T.mask),
    keyWithMask_eq T _ _ (preparedMask_eq _ _).symm]
  unfold LabelledPattern.valid
  constructor
  · rintro ⟨⟨hs, hc, hp, ha, hq, hb, hmarks⟩, hmin⟩
    refine ⟨hs, hc, hp, ha, hq, hb, hmarks, fun p => ?_⟩
    exact hmin ⟨p, _, rfl⟩ (List.mem_map.mpr ⟨p, mem_permList n p, rfl⟩)
  · rintro ⟨hs, hc, hp, ha, hq, hb, hmarks, hmin⟩
    exact ⟨⟨hs, hc, hp, ha, hq, hb, hmarks⟩, fun p _ => hmin p.permutation⟩

/-- Check a single supplied isomorphism. Canonicality of the target is
proved separately and can be reused. -/
def replayWitnessOK (n : Fin 6) (raw target : ReplayLabel) (p : ReplayPermutation) : Bool :=
  (p.decode n).any fun σ =>
    decide (ReplayLabel.ofLabel (replayRelabel (raw.toLabel n) σ) =
      ReplayLabel.ofLabel (target.toLabel n))

theorem replayWitnessOK_key (n : Fin 6) (raw target : ReplayLabel) (p : ReplayPermutation)
    (htarget : (target.toLabel n).valid) (h : replayWitnessOK n raw target p = true) :
    replayKey (raw.toLabel n) = (target.toLabel n).key (Equiv.refl _) := by
  unfold replayWitnessOK at h
  cases hp : p.decode n with
  | none => simp [hp] at h
  | some σ =>
    simp only [hp, Option.any_some, decide_eq_true_eq] at h
    exact replayKey_of_witness _ _ htarget σ h

/-- A canonical target at an already verified graph size. -/
structure WitnessTarget (n : Fin 6) where
  /-- The labelled pattern certified as a witness target. -/
  data : LabelledPattern (n.val + 2)
  valid : data.valid

/-- Read the key of a verified target directly from its labelled data. -/
def WitnessTarget.serialize {n : Fin 6} (t : WitnessTarget n) : PatternKey :=
  EN.Certificate.serialize ⟨⟨n, t.data⟩, t.valid⟩

theorem replaySerializeData_of_witness {n : Fin 6} (raw : ReplayLabel)
    (target : WitnessTarget n) (perm : ReplayPermutation)
    (h : replayWitnessOK n raw (ReplayLabel.ofLabel target.data) perm = true) :
    replaySerializeData (raw.toLabel n) = some target.serialize := by
  have hv : ((ReplayLabel.ofLabel target.data).toLabel n).valid := by
    simpa only [ReplayLabel.toLabel_ofLabel] using target.valid
  have hk := replayWitnessOK_key n raw _ perm hv h
  rw [ReplayLabel.toLabel_ofLabel] at hk
  unfold replaySerializeData
  rw [hk, key_refl target.data target.valid.2.2.2.2.2.2.1]
  simp only [WitnessTarget.serialize, serialize, Pattern.data, List.cons_append,
    List.nil_append, List.toArray_ofFn]

end EN.Certificate
