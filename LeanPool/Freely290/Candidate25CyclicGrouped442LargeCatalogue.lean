/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped442LargeCatalogue
public import LeanPool.Freely290.CyclicNormShiftCover

/-! # Candidate 25 cyclic grouped 442 large catalogue

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The candidate 25 cyclic grouped 442 large shifts data used in the quadratic-form certificates.
-/
def candidate25CyclicGrouped442LargeShifts
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) : List ℕ :=
  (#[[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 13, 26, 39, 52],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 13, 26, 39, 52],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 51]] :
        Array (List ℕ)).getD
    v.pattern []

/-- The condition checked during replay of the candidate 25 cyclic grouped 442 large certificate.
-/
def candidate25CyclicGrouped442LargeValid
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) : Prop :=
  candidate25FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (candidate25CyclicGrouped442LargeShifts v).all
          (fun s ↦
            decide
              ((fun t : ℕ ↦ TwentyNinePositiveQuadraticNonresidue (29 - t % 29))
                  (v.discr * s ^ 2) ∧
                (v.discr * s ^ 2 + 28) / 29 ≤ v.bound)) =
        true ∧
      cyclicNormShiftCover 221 0x40a90c500602421920cc82e40161a009d04cc126109018028c25409
            (fun s : ℕ ↦ 29 * (v.discr * s ^ 2))
            (candidate25CyclicGrouped442LargeShifts v) =
          2 ^ 221 - 1 ∧
        v.Geometry candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
          candidate25IndexedGrouped442LargeBasis

instance candidate25CyclicGrouped442LargeDecidable
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) :
    Decidable (candidate25CyclicGrouped442LargeValid v) := by
  unfold candidate25CyclicGrouped442LargeValid; infer_instance

/-- The condition checked during replay of the candidate 25 cyclic grouped 442 large certificate.
-/
def candidate25CyclicGrouped442LargeCheck (r : Fin 19) : Bool :=
  decide
    (candidate25CyclicGrouped442LargeValid (candidate25IndexedGrouped442LargeEntry r))

theorem candidate25CyclicGrouped442LargeSound
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)
    (hv : candidate25CyclicGrouped442LargeValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hs, hcov, hgeo⟩ := hv
  have chooseShift (r : Fin 221) :=
    exists_prime_norm_shift (q := 221) (p := 29) (d := v.discr) (bound := v.bound)
      (base := 0x40a90c500602421920cc82e40161a009d04cc126109018028c25409) (xs :=
      [0, 3, 10, 12, 14, 17, 22, 23, 27, 29, 39, 40, 48, 51, 56, 61, 62, 65, 68, 74, 75,
        78, 79, 82, 88, 90, 91, 92, 95, 105, 107, 108, 113, 114, 116, 126, 129, 130, 131,
        133, 139, 142, 143, 146, 147, 153, 156, 159, 160, 165, 170, 173, 181, 182, 192,
        194, 198, 199, 204, 207, 209, 211, 218])
      (by decide) (candidate25CyclicGrouped442LargeShifts v)
      (fun t ↦ TwentyNinePositiveQuadraticNonresidue (29 - t % 29)) (by decide +kernel)
      hcov (fun s hs' ↦ of_decide_eq_true (List.all_eq_true.mp hs s hs')) r.val
  let shift (r : Fin 221) : ℕ := Classical.choose (chooseShift r)
  have good (r : Fin 221) :
    Candidate25BundledGrouped442CosetGood r.val (v.discr * (shift r) ^ 2) :=
    ⟨(Classical.choose_spec (chooseShift r)).1,
      (Classical.choose_spec (chooseShift r)).2.1⟩
  let T := candidate25BundledGrouped442CosetTail v.code v.discr hd shift good
  exact
    v.universal candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
      candidate25IndexedGrouped442LargeBasis hgeo T
      (fun r ↦ (Classical.choose_spec (chooseShift r)).2.2) hc f hf

end Freely290
