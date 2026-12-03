/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.IndexedPeriodicCosetWindow
public import LeanPool.Freely290.Candidate25FullUpgradeTargets
public import LeanPool.Freely290.Candidate25BundledGrouped170CosetTail
public import LeanPool.Freely290.SharedBinaryWindowBasisR512
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 25 indexed grouped 170 large catalogue

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The candidate 25 indexed grouped 170 large basis data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped170LargeBasis : Fin 8 → BinaryWindowBasis :=
  ![sharedBinaryWindowBasisR512, sharedBinaryWindowBasisR512, sharedBinaryWindowBasisR512,
    sharedBinaryWindowBasisR512, sharedBinaryWindowBasisR512, sharedBinaryWindowBasisR512,
    sharedBinaryWindowBasisR512, sharedBinaryWindowBasisR1024]

/-- The candidate 25 indexed grouped 170 large entry data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped170LargeEntry (r : Fin 11) :
    IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848 :=
  (#[⟨84, (0, 12, 31), 333, 0, ⟨-1, -10, -3, -3, 5, 7, 29⟩, 6, 82964, 15,
            [(0, 0), (0, 1), (1, 0), (-1, 1), (1, 1), (0, 2), (2, 0), (1, 2), (-1, 2),
              (2, 1), (-2, 1), (2, 2), (0, 3), (-2, 2), (1, 3), (-1, 3), (3, 0), (-3, 1),
              (2, 3), (-2, 3), (3, 2), (0, 4), (-3, 2), (1, 4)],
            []⟩,
          ⟨109, (0, 15, 27), 432, 1, ⟨-1, -10, -3, 0, 5, 3, 29⟩, 6, 107629, 15,
            [(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (2, 0), (0, 2), (1, 2), (-2, 1),
              (-1, 2), (3, 1), (3, 0), (1, 3), (0, 3), (3, 2), (-2, 2), (-3, 1), (-1, 3),
              (3, 3), (4, 1), (4, 0)],
            []⟩,
          ⟨149, (3, 6, 39), 588, 0, ⟨-1, -7, -3, -9, 5, 15, 29⟩, 6, 146495, 16,
            [(0, 0), (1, 0), (-1, 1), (0, 1), (-2, 1), (1, 1), (2, 0), (-1, 2), (-2, 2),
              (-3, 1), (0, 2), (-3, 2), (3, 0), (1, 2), (-4, 1), (-4, 2), (-1, 3),
              (-3, 3), (3, 1), (4, 0), (2, 2), (0, 3), (-4, 3), (-5, 2), (-5, 3), (-3, 4),
              (4, 1), (-5, 4)],
            []⟩,
          ⟨167, (4, 10, 18), 657, 2, ⟨-1, -6, -3, -5, 5, -6, 29⟩, 6, 163685, 16,
            [(0, 0), (1, 0), (2, 1), (1, 1), (3, 1), (2, 0), (0, 1), (4, 1), (4, 2),
              (3, 2), (2, 2), (5, 2), (3, 0), (-1, 1), (5, 1), (6, 2), (1, 2), (5, 3),
              (6, 3), (-2, 1), (4, 0), (7, 2), (0, 2), (6, 1), (2, 3), (8, 4)],
            []⟩,
          ⟨179, (2, 15, 18), 708, 3, ⟨-1, -8, -3, 0, 5, -6, 29⟩, 6, 176391, 16,
            [(0, 0), (1, 0), (1, 1), (2, 1), (0, 1), (2, 0), (3, 1), (3, 2), (2, 2),
              (-1, 1), (4, 2), (4, 1), (3, 0), (1, 2), (5, 2), (-2, 1), (0, 2), (5, 1),
              (4, 3), (4, 0), (5, 3), (3, 3), (2, 3), (7, 3), (5, 4)],
            []⟩,
          ⟨194, (3, 6, 34), 768, 4, ⟨-1, -7, -3, -9, 5, 10, 29⟩, 6, 191339, 16,
            [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2),
              (1, 2), (-1, 2), (3, 0), (3, 1), (-3, 1), (-2, 2), (4, 0), (3, 2), (0, 3),
              (-3, 2), (-1, 3), (4, 1), (-2, 3)],
            []⟩,
          ⟨337, (3, 12, 22), 1332, 5, ⟨-1, -7, -3, -3, 5, -2, 29⟩, 7, 331853, 17,
            [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (0, 1), (3, 1), (-1, 1), (3, 0),
              (4, 1), (2, 2), (-2, 1), (3, 2), (1, 2), (4, 0), (4, 2), (0, 2), (5, 1),
              (-3, 1), (5, 2), (-1, 2), (5, 0), (6, 2), (6, 1), (-4, 1), (4, 3), (-2, 2),
              (6, 3)],
            []⟩,
          ⟨456, (3, 12, 28), 1788, 4, ⟨-1, -7, -3, -3, 5, 4, 29⟩, 7, 445460, 17,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (-3, 1), (4, 0), (0, 2), (1, 2), (4, 1), (2, 2), (-1, 2), (-4, 1),
              (-2, 2), (3, 2), (5, 0), (5, 1), (-3, 2), (-5, 1), (5, 2), (2, 3), (-6, 1)],
            []⟩,
          ⟨515, (5, 12, 21), 2028, 6, ⟨-1, -5, -3, -3, 5, -3, 29⟩, 7, 505253, 17,
            [(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (0, 1), (3, 1), (-1, 1), (3, 0),
              (4, 1), (-2, 1), (4, 0), (2, 2), (3, 2), (5, 1), (1, 2), (-3, 1), (4, 2),
              (0, 2), (5, 0), (5, 2), (6, 1), (-4, 1), (6, 2), (-2, 2), (7, 1), (-5, 1),
              (4, 3), (2, 3)],
            []⟩,
          ⟨669, (7, 10, 33), 2628, 0, ⟨-1, -3, -3, -5, 5, 9, 29⟩, 7, 654736, 18,
            [(0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (1, 1), (-2, 1), (3, 0), (-3, 1),
              (2, 1), (4, 0), (-4, 1), (3, 1), (-1, 2), (-2, 2), (0, 2), (-5, 1), (4, 1),
              (-3, 2), (1, 2), (-4, 2), (2, 2), (6, 0), (-6, 1), (5, 1), (-5, 2), (3, 2),
              (-7, 1), (6, 1), (-2, 3)],
            []⟩,
          ⟨819, (9, 15, 21), 3237, 1, ⟨-1, -1, -3, 0, 5, -3, 29⟩, 7, 806461, 18,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (3, 0), (-1, 1), (2, 1), (3, 1),
              (-2, 1), (4, 0), (-3, 1), (4, 1), (5, 0), (-4, 1), (5, 1), (1, 2), (0, 2),
              (2, 2), (-1, 2), (3, 2), (-5, 1), (4, 2), (-3, 2), (5, 2), (7, 0), (7, 1),
              (-4, 2), (-7, 1), (7, 2), (9, 1)],
            []⟩] :
        Array (IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)).getD
    r.val
    ⟨84, (0, 12, 31), 333, 0, ⟨-1, -10, -3, -3, 5, 7, 29⟩, 6, 82964, 15,
      [(0, 0), (0, 1), (1, 0), (-1, 1), (1, 1), (0, 2), (2, 0), (1, 2), (-1, 2), (2, 1),
        (-2, 1), (2, 2), (0, 3), (-2, 2), (1, 3), (-1, 3), (3, 0), (-3, 1), (2, 3),
        (-2, 3), (3, 2), (0, 4), (-3, 2), (1, 4)],
      []⟩

/-- The candidate 25 indexed grouped 170 large shift 0 data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped170LargeShift0
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) (r : Fin 85) : ℕ :=
  (((#[freelyPackedNat%[
      0x2020808504040810a080,
      0x81023c1010404502020808a04041010a08081022810104042820204085040408,
      0x10a0808102141010204282020408f04041010a0808102281010404a0202080d5
    ],
              freelyPackedNat%[
                  0x10404114020808214040,
                  0x8104140820208781020410502040820a04081041408102082810204105020808,
                  0x2140408104140820208501040410a02080821e04081041408102082810404155
                ],
              freelyPackedNat%[
                  0x1020410a02080820a040,
                  0x8104140820208a01040410f02080821404081041408102085010404105020808,
                  0x20a0410104140810208281040410502040821404081041408102087810204155
                ],
              freelyPackedNat%[
                  0x2020408a04041010a080,
                  0x8202141010404a02020408f04041011408081021410102045020204085040408,
                  0x10a08081021410104042820204085040410114080820214101040478202040d5
                ],
              freelyPackedNat%[
                  0x2020808504041010a080,
                  0x8202141010204282020808504040811e0808102141010204502020408f040408,
                  0x1140808202141010204282020808a040410114080820250101020428202040d5
                ],
              freelyPackedNat%[
                  0x1020410f02080820a041,
                  0x0104280820208281020410502080820a0408104140810208281020410a020408,
                  0x20a0408104280820208781020411402080820a04101041408202085010204155
                ],
              freelyPackedNat%[
                  0x20208085040408114080,
                  0x8102141010204282020408504040810a0808202141010204a020208085040410,
                  0x11e0808202281010204502020408504041010a08082023c101040450202040d5
                ]] :
            Array ℕ).getD
        v.pattern 0) >>>
      (7 * r.val)) %
    128

/-- The condition checked during replay of the candidate 25 indexed grouped 170 large certificate.
-/
def candidate25IndexedGrouped170LargeValid
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) : Prop :=
  candidate25FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (∀ r : Fin 85,
        Candidate25BundledGrouped170CosetGood r.val
          (v.discr * (candidate25IndexedGrouped170LargeShift0 v r) ^ 2)) ∧
      (∀ r : Fin 85,
          (v.discr * (candidate25IndexedGrouped170LargeShift0 v r) ^ 2 + 28) / 29 ≤
            v.bound) ∧
        v.Geometry candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
          candidate25IndexedGrouped170LargeBasis

instance candidate25IndexedGrouped170LargeDecidable
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) :
    Decidable (candidate25IndexedGrouped170LargeValid v) := by
  unfold candidate25IndexedGrouped170LargeValid; infer_instance

/-- The condition checked during replay of the candidate 25 indexed grouped 170 large certificate.
-/
def candidate25IndexedGrouped170LargeCheck (r : Fin 11) : Bool :=
  decide
    (candidate25IndexedGrouped170LargeValid (candidate25IndexedGrouped170LargeEntry r))

theorem candidate25IndexedGrouped170LargeSound
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)
    (hv : candidate25IndexedGrouped170LargeValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hrows, hcost, hgeo⟩ := hv
  let T :=
    candidate25BundledGrouped170CosetTail v.code v.discr hd
      (candidate25IndexedGrouped170LargeShift0 v) hrows
  exact
    v.universal candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
      candidate25IndexedGrouped170LargeBasis hgeo T hcost hc f hf

end Freely290
