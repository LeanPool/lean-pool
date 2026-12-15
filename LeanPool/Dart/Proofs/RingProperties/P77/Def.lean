/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Order.SupIndep
public import LeanPool.Dart.Proofs.Framework.ULiftReindex

/-! # Database of Ring Theory property 000077 -/

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000077`, "serial": DART states it as *"`R` is a direct sum of right ideals whose
submodules are linearly ordered"*, i.e. `R_R` decomposes as an internal direct sum of uniserial
right ideals.

Per this project's left-handed convention this is formalized on the **left**, with
Mathlib's `Ideal R` (`= Submodule R R`, the lattice of *left* ideals). DART records
`symmetric = false` (left serial and right serial genuinely differ), so this is a plain
`RingProperty`.

Two phrasing choices, both purely for convenience and both provably equivalent to the literal
reading:

* **"Direct sum"** is spelled as `iSupIndep f ∧ ⨆ i, f i = ⊤` rather than
  `DirectSum.IsInternal`. These are equivalent by
  `DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`, and the lattice form needs no
  `DecidableEq ι` and transports along an order isomorphism of ideal lattices for free.

* **"whose submodules are linearly ordered"** — the summand `f i` being a *uniserial module* —
  is spelled inside the ideal lattice of `R` as "any two ideals `J, K ≤ f i` are comparable".
  Submodules of `↥(f i)` correspond order-isomorphically to ideals of `R` contained in `f i`
  (`Submodule.MapSubtype.orderIsoMapComap`), so this says exactly that the submodule lattice of
  `↥(f i)` is a chain. (Compare `P76`, uniserial *ring*, which is this condition for the single
  summand `f i = ⊤`.)

The index type is quantified in `R`'s own universe. This loses nothing: since `R` is generated
by `1` as a module over itself, `1` already lies in the sum of finitely many summands, so any
such decomposition has only finitely many nonzero summands and can be re-indexed by a `Fin n`
lifted into `Type u`. -/
@[dart_property]
def P77 : RingProperty.{u} where
  toPred R := ∃ (ι : Type u) (f : ι → Ideal R),
    iSupIndep f ∧ (⨆ i, f i) = ⊤ ∧
      ∀ (i : ι) (J K : Ideal R), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J
  well_defined {R S} _ _ φ h := by
    obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
    -- `e : Ideal S ≃o Ideal R` is the ideal-lattice order isomorphism induced by `φ`;
    -- push the decomposition of `R` forward along `e.symm`.
    set e := φ.idealComapOrderIso with he
    refine ⟨ι, fun i => e.symm (f i), hindep.map_orderIso e.symm, ?_, ?_⟩
    · rw [← OrderIso.map_iSup, hsup, OrderIso.map_top]
    · intro i J K hJ hK
      have hJ' : e J ≤ f i := by
        have := e.le_iff_le.mpr hJ
        rwa [e.apply_symm_apply] at this
      have hK' : e K ≤ f i := by
        have := e.le_iff_le.mpr hK
        rwa [e.apply_symm_apply] at this
      rcases hchain i (e J) (e K) hJ' hK' with hle | hle
      · exact Or.inl (e.le_iff_le.mp hle)
      · exact Or.inr (e.le_iff_le.mp hle)

section

universe v w

/-- **Easy direction** (small → big): a serial decomposition of `R` transfers to a serial
decomposition of `ULift R` by reindexing the (possibly small-universe) index type `ι` up to
`ULift.{w} ι` along `Equiv.ulift`, and pushing the ideal-valued family forward along the ideal
lattice order isomorphism induced by `ULift.ringEquiv`. Every clause (`iSupIndep`, `sup = ⊤`, the
chain condition on ideals `≤ f i`) is stable under both operations. -/
theorem P77.ulift_to_big {R : Type v} [Ring R]
    (h : ∃ (ι : Type v) (f : ι → Ideal R),
      iSupIndep f ∧ (⨆ i, f i) = ⊤ ∧
        ∀ (i : ι) (J K : Ideal R), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J) :
    ∃ (ι' : Type (max v w)) (f' : ι' → Ideal (ULift.{w} R)),
      iSupIndep f' ∧ (⨆ i, f' i) = ⊤ ∧
        ∀ (i : ι') (J K : Ideal (ULift.{w} R)), J ≤ f' i → K ≤ f' i → J ≤ K ∨ K ≤ J := by
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  set e : Ideal R ≃o Ideal (ULift.{w} R) :=
    (ULift.ringEquiv : ULift.{w} R ≃+* R).idealComapOrderIso with he
  refine ⟨ULift.{w} ι, fun i' => e (f (Equiv.ulift i')), ?_, ?_, ?_⟩
  · have h1 : iSupIndep (⇑e ∘ f) := hindep.map_orderIso e
    exact h1.comp (Equiv.ulift (α := ι)).injective
  · rw [show (⨆ i' : ULift.{w} ι, e (f (Equiv.ulift i'))) = ⨆ i : ι, e (f i) from
      (Equiv.ulift (α := ι)).iSup_comp (g := fun i => e (f i))]
    rw [← OrderIso.map_iSup e f, hsup, OrderIso.map_top]
  · intro i' J K hJ hK
    have hJ' : e.symm J ≤ f (Equiv.ulift i') := by
      have := e.symm.le_iff_le.mpr hJ
      rwa [e.symm_apply_apply] at this
    have hK' : e.symm K ≤ f (Equiv.ulift i') := by
      have := e.symm.le_iff_le.mpr hK
      rwa [e.symm_apply_apply] at this
    rcases hchain (Equiv.ulift i') (e.symm J) (e.symm K) hJ' hK' with hle | hle
    · exact Or.inl (e.symm.le_iff_le.mp hle)
    · exact Or.inr (e.symm.le_iff_le.mp hle)

/-- **Big → small**: a serial decomposition of `ULift R`, indexed by a possibly large type, is
pulled back to `R` along the ideal-lattice order isomorphism and then reindexed by the (small,
`Type v`) range of the pulled-back family (`iSupIndep.range_val`, `iSup_range_val`); every member
of the range is one of the original summands, so the chain condition is inherited. -/
theorem P77.ulift_to_small {R : Type v} [Ring R]
    (h : ∃ (ι : Type (max v w)) (f : ι → Ideal (ULift.{w} R)),
      iSupIndep f ∧ (⨆ i, f i) = ⊤ ∧
        ∀ (i : ι) (J K : Ideal (ULift.{w} R)), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J) :
    ∃ (ι' : Type v) (f' : ι' → Ideal R),
      iSupIndep f' ∧ (⨆ i, f' i) = ⊤ ∧
        ∀ (i : ι') (J K : Ideal R), J ≤ f' i → K ≤ f' i → J ≤ K ∨ K ≤ J := by
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  set e : Ideal (ULift.{w} R) ≃o Ideal R :=
    (ULift.ringEquiv : ULift.{w} R ≃+* R).symm.idealComapOrderIso with he
  set g : ι → Ideal R := fun i => e (f i) with hg
  refine ⟨Set.range g, fun p => p.val, ?_, ?_, ?_⟩
  · exact iSupIndep.range_val (hindep.map_orderIso e)
  · rw [iSup_range_val, hg, ← OrderIso.map_iSup e f, hsup, OrderIso.map_top]
  · rintro ⟨_, i, rfl⟩ J K hJ hK
    have hJ' : e.symm J ≤ f i := by
      have := e.symm.le_iff_le.mpr hJ
      rwa [e.symm_apply_apply] at this
    have hK' : e.symm K ≤ f i := by
      have := e.symm.le_iff_le.mpr hK
      rwa [e.symm_apply_apply] at this
    rcases hchain i (e.symm J) (e.symm K) hJ' hK' with hle | hle
    · exact Or.inl (e.symm.le_iff_le.mp hle)
    · exact Or.inr (e.symm.le_iff_le.mp hle)

/-- `P77` (serial ring) is invariant under `ULift`. -/
theorem P77.ulift_iff : RingPropertyULifts.{v, w} P77 P77 := fun {R : Type v} [Ring R] =>
  ⟨P77.ulift_to_small, P77.ulift_to_big⟩

end

end DartLean
