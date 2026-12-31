/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureBlockAlign

/-!
# Proof of the independent integral block specification

The direct folded product and the direct disjoint product are identified
separately. In the ranked calculation the inverse is applied before the
output rank is tested. No row parity or homogeneous input is assumed.
-/

@[expose] public section
namespace ClosureBlockProof
open ClosureBlockSpec ClosureBlockAlign

variable {n : Nat}

/-! ## The signed product and its unfiltered reconstruction -/

theorem star_clean {f g : Table n} (hf : Clean f) (hg : Clean g) : Clean (star f g) := by
  rw [star_eq]
  exact ClosureArrays.star_closed ((clean_iff f).mp hf) ((clean_iff g).mp hg)

theorem transform_mul {f g : Table n} (hf : Clean f) (hg : Clean g) :
    transform (star f g) = blockMul (transform f) (transform g) := by
  apply asFamily_inj
  rw [transform_eq (star_clean hf hg), star_eq, blockMul_eq, transform_eq hf, transform_eq hg]
  exact ClosureBlocks.transform_star ((clean_iff f).mp hf) ((clean_iff g).mp hg)

theorem via_blocks {f g : Table n} (hf : Clean f) (hg : Clean g) :
    viaBlocks f g = star f g := by
  rw [viaBlocks, ← transform_mul hf hg]
  exact ((two_sided n).1 _ (star_clean hf hg)).2

theorem product_recovery : ProductRecovery := by
  intro m f g hf hg
  exact ⟨transform_mul hf hg, via_blocks hf hg⟩

/-! ## The integer module structure and the two empty labels -/

theorem linear {f g : Table n} (hf : Clean f) (hg : Clean g) (a : Int) :
    transform (fun x => a * f x + g x) = (fun D p => a * transform f D p + transform g D p) := by
  have cleanSum : Clean (fun x => a * f x + g x) := by
    intro x h
    by_cases e : f x = 0
    · apply hg x
      intro z
      exact h (by simp [e, z])
    · exact hf x e
  apply asFamily_inj
  change asFamily (transform (fun x => a * f x + g x)) =
    (fun D p => a * asFamily (transform f) D p + asFamily (transform g) D p)
  rw [transform_eq cleanSum, transform_eq hf, transform_eq hg]
  change ClosureBlocks.transform (ClosureArrays.plus (ClosureBlocks.scale a f) g) = _
  rw [ClosureBlocks.transform_add, ClosureBlocks.transform_scale] <;> rfl

theorem one_clean (m : Nat) : Clean (oneTable m) := by
  rw [oneTable_eq]
  exact ClosureBridge.empty_clean m

theorem transform_one (m : Nat) : transform (oneTable m) = oneFamily m := by
  apply asFamily_inj
  rw [transform_eq (one_clean m), oneTable_eq, oneFamily_eq]
  exact ClosureBlocks.transform_one

theorem one_valid (m : Nat) : Admissible (oneFamily m) := by
  rw [← transform_one m]
  exact ((two_sided m).1 _ (one_clean m)).1

theorem block_units (F : Family n) :
    blockMul (oneFamily n) F = F ∧ blockMul F (oneFamily n) = F := by
  constructor
  · apply asFamily_inj
    rw [blockMul_eq, oneFamily_eq]
    exact funext fun D => ClosureBlocks.blockMul_unit_left (asFamily F D)
  · apply asFamily_inj
    rw [blockMul_eq, oneFamily_eq]
    exact funext fun D => ClosureBlocks.blockMul_unit_right (asFamily F D)

theorem source_units {f : Table n} (hf : Clean f) :
    star (oneTable n) f = f ∧ star f (oneTable n) = f := by
  constructor
  · rw [← via_blocks (one_clean n) hf, viaBlocks, transform_one, (block_units (transform f)).1]
    exact ((two_sided n).1 f hf).2
  · rw [← via_blocks hf (one_clean n), viaBlocks, transform_one, (block_units (transform f)).2]
    exact ((two_sided n).1 f hf).2

/-! ## Closure and associativity on ambient arrays -/

theorem block_valid {F G : Family n} (hf : Admissible F) (hg : Admissible G) :
    Admissible (blockMul F G) := by
  apply (admissible_iff (blockMul F G)).mpr
  rw [blockMul_eq]
  exact ClosureBlocks.familyMul_valid ((admissible_iff F).mp hf) ((admissible_iff G).mp hg)

theorem block_assoc (F G H : Family n) :
    blockMul (blockMul F G) H = blockMul F (blockMul G H) := by
  apply asFamily_inj
  simp only [blockMul_eq]
  exact ClosureBlocks.familyMul_assoc (asFamily F) (asFamily G) (asFamily H)

theorem source_assoc {f g h : Table n} (hf : Clean f) (hg : Clean g) (hh : Clean h) :
    star (star f g) h = star f (star g h) := by
  simp only [star_eq]
  exact ClosureArrays.star_assoc ((clean_iff f).mp hf) ((clean_iff g).mp hg) ((clean_iff h).mp hh)

theorem algebra_laws : AlgebraLaws := by
  intro m
  refine ⟨?_, one_clean m, one_valid m, transform_one m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a f g hf hg
    exact linear hf hg a
  · intro F _
    exact block_units F
  · intro f hf
    exact source_units hf
  · intro F G hf hg
    exact block_valid hf hg
  · intro f g hf hg
    exact star_clean hf hg
  · intro F G H _ _ _
    exact block_assoc F G H
  · intro f g h hf hg hh
    exact source_assoc hf hg hh

/-! ## Rank extraction and the unrestricted legal disjoint join -/

theorem cut_clean {f : Table n} (hf : Clean f) (d : Nat) : Clean (cut d f) :=
  ClosureArrays.cut_clean ((clean_iff f).mp hf) d

theorem layer_eq {f g : Table n} (hf : Clean f) (hg : Clean g) (i j : Nat) :
    layer i j f g = ClosureArrays.cut (i+j)
      (ClosureArrays.star (ClosureArrays.cut i f) (ClosureArrays.cut j g)) := by
  rw [layer, via_blocks (cut_clean hf i) (cut_clean hg j), star_eq] <;> rfl

theorem rank_recovery : RankRecovery := by
  intro m f g hf hg
  have cf := (clean_iff f).mp hf
  have cg := (clean_iff g).mp hg
  constructor
  · intro i j
    rw [layer_eq hf hg, want_eq]
    exact ClosureArrays.cut_layer cf cg i j
  · rw [want_eq]
    funext u
    simp only [rankedViaBlocks, layer_eq hf hg]
    exact congrFun (ClosureArrays.mixed_layer cf cg) u

/-- All five clauses of the independent Std-only statement. -/
theorem block_transform_spec : ClosureBlockSpec.BlockTransformSpec :=
  ⟨ClosureBlockAlign.domains, ClosureBlockAlign.two_sided, algebra_laws,
    product_recovery, rank_recovery⟩

end ClosureBlockProof
end
