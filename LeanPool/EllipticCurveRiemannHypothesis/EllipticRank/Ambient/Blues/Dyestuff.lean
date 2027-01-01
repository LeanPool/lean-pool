/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Blues.Chair
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Wire
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Dyes, belts and washing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape FQ.Input.many
namespace Run
variable (z : Run)

namespace Bench
open Filter
variable {z} (b : z.Bench)

local instance : HFinite z.high.L := z.toPlayhouse.fin

open Lean in
/-- `ℙᵇ(t)` quotes `t` internally, binding `P`, `S`, `F` and `x` to the data carried by `z` and `b`.
-/
scoped macro:max "ℙᵇ(" t:term ")" : term => do
  let z := mkIdent `z
  let b := mkIdent `b
  `(★[$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val, $(mkIdent `F) := ($z).panel,
      $(mkIdent `x) := ($b).x]($t))

/-- The `bstd` tactic: `std_named` with `P`, `S`, `F`, `x` bound to the data of `z` and `b`, plus
optional `with` hypotheses. -/
scoped syntax &"bstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| bstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  let b := Lean.mkIdent `b
  `(tactic| std_named [$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val,
      $(mkIdent `F) := ($z).panel, $(mkIdent `x) := ($b).x] $[with $hs*]?)

/-- Hyper color arrays. -/
@[internal] def Swab : Wire :=
  ℙᵇ(StdWire.mk (F.Swab x))

/-- The element of `b.Swab` obtained by dyeing along the arrow `f`. -/
@[internal] def dye (f : z.Via b.R z.String) : b.Swab :=
  ℙᵇ(F.dye x f)

/-- The action of the column `A` on `c : b.Swab`. -/
@[internal] def belt (A : z.Col) (c : b.Swab) : b.Swab :=
  ℙᵇ(F.belt A c)

lemma belt_linear (A c p) : b.belt A (c+p) = b.belt A c + b.belt A p := by
  bstd; funext j a; exact (P.play A).map_add (c j a) (p j a)

lemma belt_empty (A) : b.belt A 0 = 0 := by
  bstd; funext j a; exact (P.play A).map_zero

/-- The additive endomorphism of `b.Swab` given by the action `b.belt A` of the column `A`. -/
def playOn (A : z.Col) : b.Swab →+ b.Swab where
  toFun := b.belt A
  map_zero' := b.belt_empty A
  map_add' := b.belt_linear A

lemma belt_one (c : b.Swab) : b.belt 1 c = c := by
  bstd
  classical
  funext j a; exact P.play_one _

lemma belt_add (A B) (c) :
    b.belt (A+B) c = b.belt A c + b.belt B c := by
  bstd
  funext j a; exact P.play_add ..

lemma belt_mul (A B) (c) :
    b.belt (A*B) c = b.belt A (b.belt B c) := by
  bstd
  funext j a; exact P.play_mul ..

section
/-- The object of additive subgroups of the wire `W`. -/
@[internal] def Solvent (W : Wire) : NSA.Obj := ★(AddSubgroup W)
variable {W : Wire} (S : Solvent W)
/-- The statement that `c` lies in the subgroup `S`. -/
@[internal] def rinse (c : W) := ★(c ∈ S)
lemma rinse_empty : rinse S 0 := by standardize; exact AddSubgroup.zero_mem _
lemma rinse_add (c p) : rinse S c → rinse S p → rinse S (c+p) := by
  standardize; exact AddSubgroup.add_mem _
lemma rinse_neg (c) : rinse S c → rinse S (-c) := by
  standardize; exact AddSubgroup.neg_mem _
end

/-- The subgroup of `b.Swab` given by `F.wash d s`. -/
@[internal] def rinseSet (d : b.Desks) (s : Slot) :
    Solvent b.Swab :=
  ℙᵇ(F.wash d s)

/-- The statement that `c` lies in the subgroup `b.rinseSet d s`. -/
@[internal] def wash (d : b.Desks) (s : Slot) (c : b.Swab) :=
  rinse (b.rinseSet d s) c

lemma wash_empty (d s) : b.wash d s 0 := rinse_empty _
lemma wash_add (d s c p) : b.wash d s c → b.wash d s p → b.wash d s (c+p) := rinse_add _ _ _
lemma wash_neg (d s c) : b.wash d s c → b.wash d s (-c) := rinse_neg _ _

/-- Subgroup: silent on the focused desk filter (silent eventually). -/
def soaked (s : Slot) : AddSubgroup b.Swab where
  carrier := {c | ∀ᶠ d in b.rows, b.wash d s c}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]; exact Eventually.of_forall fun d => b.wash_empty d s
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact fun h k =>
        Eventually.mp (Eventually.and h k) (Eventually.of_forall fun _ h =>
            b.wash_add _ _ _ _ h.1 h.2)
  neg_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact fun h => Eventually.mp h (Eventually.of_forall fun _ => b.wash_neg _ _ _)

lemma soaked_iff {c s} : c ∈ b.soaked s ↔ ∀ᶠ d in b.rows, b.wash d s c := .rfl

lemma soaked_mono {s t : Slot} (le : t ≤ s) : b.soaked s ≤ b.soaked t := by
  intro c; rw [soaked_iff, soaked_iff]
  exact fun h => Eventually.mp h (Eventually.of_forall (by
    bstd with le; exact fun _ h => F.wash_mono _ le h))

/-- External quotient of color arrays on the bench by eventual silence at the slot.
Each slot gives a test for pin values (see `Echo`). -/
abbrev Dye (s : Slot) := b.Swab ⧸ b.soaked s

/-- The quotient map of additive groups modulo the subgroup `b.soaked s`. -/
abbrev paint (s : Slot) := QuotientAddGroup.mk' (b.soaked s)

lemma paint_eq {s c p} : b.paint s c = b.paint s p ↔ c-p ∈ b.soaked s := by
  rw [←sub_eq_zero, ←map_sub]
  exact QuotientAddGroup.eq_zero_iff _

/-- Action of branch matrices modulo eventual silence. -/
def tint (s : Slot) (A : z.Col) : b.Dye s →+ b.Dye s :=
  QuotientAddGroup.map _ _ (b.playOn A) (by
    rintro c (h : ∀ᶠ d in b.rows, b.wash d s c)
    change ∀ᶠ d in b.rows, b.wash d s (b.belt A c)
    filter_upwards [h] with d f
    bstd with f; exact F.belt_clean f _)

lemma tint_paint (s : Slot) (A c) :
    b.tint s A (b.paint s c) = b.paint s (b.belt A c) := rfl

lemma dye_soaked (s) {f} (h : b.ZeroCue f) :
    b.dye f ∈ b.soaked s := by
  rw [soaked_iff]
  filter_upwards [b.off h] with d p
  bstd with p; exact F.dye_clean p _

lemma paint_zero {s c} : b.paint s c = 0 ↔ c ∈ b.soaked s :=
  QuotientAddGroup.eq_zero_iff _

lemma tint_one (s) (x) : b.tint s 1 x = x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (b.soaked s) x
  change b.tint s 1 (b.paint s c) = _
  rw [tint_paint,belt_one]

lemma tint_add (s) (A B) (x) : b.tint s (A+B) x = b.tint s A x + b.tint s B x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (b.soaked s) x
  change b.tint s (A+B) (b.paint s c) = _
  rw [tint_paint,belt_add,map_add]
  rfl

lemma tint_mul (s) (A B) (x) : b.tint s (A*B) x = b.tint s A (b.tint s B x) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (b.soaked s) x
  change b.tint s (A*B) (b.paint s c) = _
  rw [tint_paint,belt_mul]
  rfl

end Bench
end Run
end OAI.NumberTheory.EllipticRank.Casting
