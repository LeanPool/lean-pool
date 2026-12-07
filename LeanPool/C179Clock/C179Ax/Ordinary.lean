/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.SelectedProductDescent
public import LeanPool.C179Clock.C179Ax.IntrinsicRows

/-! # Ordinary

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.Ordinary
open Cardinal Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C F ι : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F]
    [Fintype ι] [Nonempty ι]

/-- The one-derivation Ax rank inequality from the actual logarithms/exponentials
and FULL derivative-constant field. No Ax/rank alternative, preselected relation,
coordinate basis, or auxiliary derivation is assumed. -/
theorem rank (d : Derivation C F F) (constants : ∀ s:F,d s=0→∃ c:C,s=algebraMap C F c)
    (x y : ι→F) (hn : ∀ i,y i≠0) (ode : ∀ i,d (y i)=y i*d (x i))
    (ind : ∀ z : ι→ℚ,d (∑ i,(z i:F)*x i)=0 → ∀ i,z i=0) :
    ((Fintype.card ι+1:ℕ):Cardinal)≤Algebra.trdeg C (adjoin C (range x∪range y)) := by
  classical
  let E := adjoin C (range x ∪ range y)
  let j := algebraMap E F
  let X (i:ι) : E := ⟨x i,subset_adjoin _ _ (Or.inl ⟨i,rfl⟩)⟩
  let Y (i:ι) : E := ⟨y i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  have yn (i) : Y i≠0 := fun h => hn i (congrArg Subtype.val h)
  have : Finite ↥(range x∪range y : Set F) := Set.finite_coe_iff.mpr ((finite_range x).union
    (finite_range y))
  have : Algebra.EssFiniteType C E := inferInstanceAs (Algebra.EssFiniteType C (adjoin C (range
    x∪range y)))
  change ((Fintype.card ι+1:ℕ):Cardinal)≤Algebra.trdeg C E
  by_contra! low
  have moving : ∃ e:E,d (j e)≠0 := by
    by_contra! halt
    let i : ι := Classical.choice ‹Nonempty ι›
    let z (a:ι) : ℚ := if a=i then 1 else 0
    have hi := halt (X i)
    change d (x i) = 0 at hi
    have hz : d (∑ a,(z a:F)*x a)=0 := by simpa [z,apply_ite] using hi
    simpa [z] using ind z hz i
  obtain ⟨c,cn,r⟩ := IntrinsicRows.low_rank d constants X Y yn ode moving low
  exact SelectedProductDescent.contradiction d X Y yn ode ind c cn r

end C179Ax.Ordinary
