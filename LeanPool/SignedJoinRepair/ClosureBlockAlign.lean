/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureBlockSpec
public import LeanPool.SignedJoinRepair.ClosureBridge

/-!
# Aligning the independent block specification

The block structures are distinct. The conversion below changes only
the record type and preserves each of the three masks. For the forward
map we identify the image of all subsets of D under first-mask packing.
For the inverse we expand the coordinate sweep as an integer sum.
-/

@[expose] public section
namespace ClosureBlockAlign
open ClosureBlockSpec

variable {n : Nat}

/-! ## Matching the three summation domains -/

theorem prepend_eq (a : Word) (x : Bag n) :
    prepend a x = ClosureArrays.prepend a x := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i <;> rfl

theorem bags_eq (m : Nat) : bags m = ClosureArrays.bags m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have head : @ClosureBlockSpec.prepend m = @ClosureArrays.prepend m :=
      funext fun a => funext fun x => prepend_eq a x
    simp only [bags, ClosureArrays.bags, head, ih]

theorem down_eq (dirs : List (Fin n)) (X : Mask n) :
    down dirs X = ClosureMobius.down dirs X := by
  induction dirs generalizing X with
  | nil => rfl
  | cons i dirs ih => simp only [down, ClosureMobius.down, ih] <;> rfl

theorem subsets_eq (X : Mask n) : subsets X = ClosureMobius.subsets X :=
  down_eq (List.finRange n) X

/-- Read an implementation block as a specification block with the same three masks. -/
def toSpec (p : ClosureSigns.Block n) : Block n := ⟨p.e, p.b, p.c⟩
/-- Read a specification block as an implementation block with the same three masks. -/
def toImpl (p : Block n) : ClosureSigns.Block n := ⟨p.e, p.b, p.c⟩

theorem toSpec_toImpl (p : Block n) : toSpec (toImpl p) = p := rfl
theorem toImpl_toSpec (p : ClosureSigns.Block n) : toImpl (toSpec p) = p := rfl

theorem blocks_eq (m : Nat) : blocks m = (ClosureBlocks.blocks m).map toSpec := by
  rw [blocks, bags_eq, ClosureBlocks.blocks, List.map_map] <;> rfl

theorem nodup_map {α β : Type} (xs : List α) (f : α → β) (hn : xs.Nodup)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
    exact hx (inj y x eq ▸ hy)

theorem domains : Domains := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · rw [bags_eq]
    exact ⟨ClosureArrays.bags_nodup m, fun x => ClosureArrays.bags_full x⟩
  · rw [blocks_eq]
    constructor
    · apply nodup_map (ClosureBlocks.blocks m) toSpec (ClosureBlocks.blocks_nodup m)
      intro p q h
      exact congrArg toImpl h
    · intro p
      exact List.mem_map.mpr ⟨toImpl p, ClosureBlocks.blocks_full (toImpl p), rfl⟩
  · intro X
    rw [subsets_eq]
    exact ⟨ClosureMobius.subsets_nodup X, fun Y => ClosureMobius.mem_subsets X Y⟩

/-! ## The two ambient source convolutions -/

theorem clean_iff (f : Table n) : Clean f ↔ ClosureArrays.Clean f := Iff.rfl

theorem sign_eq (x y : Bag n) : sourceSign x y = ClosureExample.sign x y :=
  (ClosureSigns.sign_rows x y).symm

theorem star_eq (f g : Table n) : star f g = ClosureArrays.star f g := by
  funext u
  simp only [star, bags_eq, sign_eq] <;> rfl

theorem want_eq (f g : Table n) : want f g = ClosureArrays.want f g := by
  funext u
  simp only [want, bags_eq, sign_eq] <;> rfl

theorem cut_eq (d : Nat) (f : Table n) : cut d f = ClosureArrays.cut d f := rfl

theorem oneTable_eq (m : Nat) :
    oneTable m = ClosureArrays.point 1 (ClosureSigns.emptyBag m) := rfl

/-! ## Reindexing the target, including entries outside the valid blocks -/

/-- Reindex a specification family by implementation blocks at every domain mask. -/
def asFamily (F : Family n) : ClosureBlocks.Family n := fun D p => F D (toSpec p)

theorem asFamily_inj {F G : Family n} (h : asFamily F = asFamily G) : F = G := by
  funext D p
  exact congrFun (congrFun h D) (toImpl p)

theorem valid_iff (D : Mask n) (p : ClosureSigns.Block n) :
    valid D (toSpec p) = true ↔ ClosureSigns.InBlock D p := by
  -- Validity says that all rows avoid their respective forbidden regions.
  let excluded : ClosureSigns.Block n := ⟨D, fun i => !(D i), fun i => !(D i)⟩
  change ClosureSigns.can excluded p = true ↔ ClosureSigns.InBlock D p
  rw [ClosureSigns.can_iff]
  constructor
  · intro h i
    exact ⟨h.1 i, h.2.1 i, h.2.2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩

theorem admissible_iff (F : Family n) :
    Admissible F ↔ ClosureBlocks.Admissible (asFamily F) := by
  constructor
  · intro h D p hp
    exact (valid_iff D p).mp (h D (toSpec p) hp)
  · intro h D p hp
    exact (valid_iff D (toImpl p)).mpr (h D (toImpl p) hp)

theorem isum_map {α β : Type} (xs : List α) (r : α → β) (f : β → Int) :
    isum (xs.map r) f = ClosureArrays.isum xs (fun a => f (r a)) := by
  simp only [isum, ClosureArrays.isum, List.map_map, Function.comp_def]

theorem blockMul_eq (F G : Family n) :
    asFamily (blockMul F G) = ClosureBlocks.familyMul (asFamily F) (asFamily G) := by
  funext D u
  change blockMul F G D (toSpec u) =
    ClosureBlocks.blockMul (asFamily F D) (asFamily G D) u
  simp only [blockMul, blocks_eq, isum_map] <;> rfl

theorem oneFamily_eq (m : Nat) :
    asFamily (oneFamily m) = fun _ => ClosureBlocks.blockOne m := rfl

/-! ## The direct sum over all first masks inside D -/

/-- Pack U as the first mask together with the two full rows of the given block. -/
def label (p : ClosureSigns.Block n) (U : Mask n) : Bag n :=
  ClosureInverse.pack (ClosureInverse.fullP p) (ClosureInverse.fullQ p) U

theorem label_A (p : ClosureSigns.Block n) (U : Mask n) :
    ClosureInverse.rowsA (label p U) = U :=
  ClosureInverse.pack_A (ClosureInverse.fullP p) (ClosureInverse.fullQ p) U

theorem labels_nodup (D : Mask n) (p : ClosureSigns.Block n) :
    ((ClosureMobius.subsets D).map (label p)).Nodup := by
  apply nodup_map (ClosureMobius.subsets D) (label p) (ClosureMobius.subsets_nodup D)
  intro U V eq
  exact (label_A p U).symm.trans ((congrArg ClosureInverse.rowsA eq).trans (label_A p V))

theorem mem_labels {D : Mask n} {p : ClosureSigns.Block n} (hp : ClosureSigns.InBlock D p)
    (x : Bag n) :
    x ∈ (ClosureMobius.subsets D).map (label p) ↔ ClosureBlocks.fiber D p x = true := by
  rw [List.mem_map, ClosureBlocks.fiber_rows hp]
  constructor
  · rintro ⟨U, hu, rfl⟩
    have sub := (ClosureMobius.mem_subsets D U).mp hu
    refine ⟨?_, ClosureInverse.pack_B (ClosureInverse.fullP p) (ClosureInverse.fullQ p) U,
      ClosureInverse.pack_C (ClosureInverse.fullP p) (ClosureInverse.fullQ p) U⟩
    intro i hi
    change ClosureInverse.rowsA (label p U) i = false
    rw [label_A]
    cases hu' : U i with
    | false => rfl
    | true => exact Bool.noConfusion ((sub i hu').symm.trans hi)
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ClosureInverse.rowsA x,
      (ClosureMobius.mem_subsets D (ClosureInverse.rowsA x)).mpr ?_, ?_⟩
    · intro i hi
      cases hd : D i with
      | true => rfl
      | false => exact Bool.noConfusion (hi.symm.trans (ha i hd))
    · unfold label ClosureInverse.fullP ClosureInverse.fullQ
      rw [← hb, ← hc, ClosureInverse.pack_rows]

theorem transform_at {f : Table n} (hf : Clean f) (D : Mask n) (p : ClosureSigns.Block n) :
    transform f D (toSpec p) = ClosureBlocks.tau D f p := by
  by_cases hp : ClosureSigns.InBlock D p
  · rw [transform, ite_eq_left ((valid_iff D p).mpr hp), subsets_eq]
    exact (ClosureBlocks.tau_on_map D p (ClosureMobius.subsets D) (label p)
      (labels_nodup D p) (fun x _ => mem_labels hp x) ((clean_iff f).mp hf)).symm
  · have bad : ¬ valid D (toSpec p) = true := fun h => hp ((valid_iff D p).mp h)
    rw [transform, ite_eq_right bad]
    exact (show ClosureBlocks.tau D f p = 0 from
      Classical.byContradiction (fun ne => hp (ClosureBlocks.tau_valid D f p ne))).symm

theorem transform_eq {f : Table n} (hf : Clean f) :
    asFamily (transform f) = ClosureBlocks.transform f :=
  funext fun D => funext fun p => transform_at hf D p

/-! ## The signed subset sum, after zero extension of the inverse -/

theorem inverse_eq (F : Family n) : inverse F = ClosureBridge.restore (asFamily F) := by
  funext x
  simp only [inverse, ClosureBridge.restore_at, ClosureInverse.inverse,
    ClosureMobius.signedDecode, ClosureMobius.decode, ClosureMobius.mobius_sum, subsets_eq] <;> rfl

theorem inverse_clean (F : Family n) : Clean (inverse F) := by
  rw [inverse_eq]
  exact ClosureBridge.zeroExtend_clean (ClosureInverse.backward
    (ClosureBridge.observe (asFamily F)))

theorem two_sided : TwoSided := by
  intro m
  constructor
  · intro f hf
    constructor
    · apply (admissible_iff (transform f)).mpr
      rw [transform_eq hf]
      exact ClosureBlocks.transform_valid f
    · rw [inverse_eq, transform_eq hf]
      exact ClosureBridge.restore_transform ((clean_iff f).mp hf)
  · intro F hF
    refine ⟨inverse_clean F, asFamily_inj ?_⟩
    rw [transform_eq (inverse_clean F), inverse_eq]
    exact ClosureBridge.transform_restore ((admissible_iff F).mp hF)

end ClosureBlockAlign
end
