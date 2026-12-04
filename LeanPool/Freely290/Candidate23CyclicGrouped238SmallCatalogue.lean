/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped238SmallCatalogue
public import LeanPool.Freely290.CyclicNormShiftCover

/-! # Candidate 23 cyclic grouped 238 small catalogue

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The candidate 23 cyclic grouped 238 small shifts data used in the quadratic-form certificates.
-/
def candidate23CyclicGrouped238SmallShifts
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) : List ℕ :=
  (#[[1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14], [1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14],
          [1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14], [1, 2, 3, 4, 5, 6, 7, 14, 21, 28],
          [1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14], [1, 2, 3, 4, 5, 6, 7, 14, 21, 28],
          [1, 2, 3, 4, 5, 6, 7, 14, 21, 28], [1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14],
          [1, 2, 3, 4, 5, 6, 7, 14, 21, 28], [1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14]] :
        Array (List ℕ)).getD
    v.pattern []

/-- The condition checked during replay of the candidate 23 cyclic grouped 238 small certificate.
-/
def candidate23CyclicGrouped238SmallValid
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) : Prop :=
  candidate23FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (candidate23CyclicGrouped238SmallShifts v).all
          (fun s ↦
            decide
              ((fun t : ℕ ↦ ThirtyOnePositiveQuadraticResidue (31 - t % 31))
                  (v.discr * s ^ 2) ∧
                (v.discr * s ^ 2 + 30) / 31 ≤ v.bound)) =
        true ∧
      cyclicNormShiftCover 119 0x172a489920c482870850a030c04881
            (fun s : ℕ ↦ 31 * (v.discr * s ^ 2))
            (candidate23CyclicGrouped238SmallShifts v) =
          2 ^ 119 - 1 ∧
        v.Geometry candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
          candidate23IndexedGrouped238SmallBasis

instance candidate23CyclicGrouped238SmallDecidable
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) :
    Decidable (candidate23CyclicGrouped238SmallValid v) := by
  unfold candidate23CyclicGrouped238SmallValid; infer_instance

/-- The condition checked during replay of the candidate 23 cyclic grouped 238 small certificate.
-/
def candidate23CyclicGrouped238SmallCheck (r : Fin 11) : Bool :=
  decide
    (candidate23CyclicGrouped238SmallValid (candidate23IndexedGrouped238SmallEntry r))

theorem candidate23CyclicGrouped238SmallSound
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963)
    (hv : candidate23CyclicGrouped238SmallValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hs, hcov, hgeo⟩ := hv
  have chooseShift (r : Fin 119) :=
    exists_prime_norm_shift (q := 119) (p := 31) (d := v.discr) (bound := v.bound)
      (base := 0x172a489920c482870850a030c04881) (xs :=
      [0, 7, 11, 14, 22, 23, 28, 29, 37, 39, 44, 46, 51, 56, 57, 58, 63, 65, 71, 74, 78,
        79, 85, 88, 91, 92, 95, 99, 102, 105, 107, 109, 112, 113, 114, 116])
      (by decide) (candidate23CyclicGrouped238SmallShifts v)
      (fun t ↦ ThirtyOnePositiveQuadraticResidue (31 - t % 31)) (by decide +kernel) hcov
      (fun s hs' ↦ of_decide_eq_true (List.all_eq_true.mp hs s hs')) r.val
  let shift (r : Fin 119) : ℕ := Classical.choose (chooseShift r)
  have good (r : Fin 119) :
    Candidate23BundledGrouped238CosetGood r.val (v.discr * (shift r) ^ 2) :=
    ⟨(Classical.choose_spec (chooseShift r)).1,
      (Classical.choose_spec (chooseShift r)).2.1⟩
  let T := candidate23BundledGrouped238CosetTail v.code v.discr hd shift good
  exact
    v.universal candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
      candidate23IndexedGrouped238SmallBasis hgeo T
      (fun r ↦ (Classical.choose_spec (chooseShift r)).2.2) hc f hf

end Freely290
