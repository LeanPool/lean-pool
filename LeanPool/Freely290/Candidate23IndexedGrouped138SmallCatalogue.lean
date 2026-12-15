/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.IndexedPeriodicCosetWindow
public import LeanPool.Freely290.Candidate23FullUpgradeTargets
public import LeanPool.Freely290.Candidate23BundledGrouped138CosetTail
public import LeanPool.Freely290.SharedBinaryWindowBasisR32
public import LeanPool.Freely290.SharedBinaryWindowBasisR64
public import LeanPool.Freely290.SharedBinaryWindowBasisR128Via512
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 23 indexed grouped 138 small catalogue

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The candidate 23 indexed grouped 138 small basis data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped138SmallBasis : Fin 8 → BinaryWindowBasis :=
  ![sharedBinaryWindowBasisR32, sharedBinaryWindowBasisR32, sharedBinaryWindowBasisR32,
    sharedBinaryWindowBasisR64, sharedBinaryWindowBasisR128Via512,
    sharedBinaryWindowBasisR256Via512, sharedBinaryWindowBasisR32,
    sharedBinaryWindowBasisR32]

/-- The candidate 23 indexed grouped 138 small entry data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped138SmallEntry (r : Fin 20) :
    IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963 :=
  (#[⟨17, (0, 14, 35), 77, 0, ⟨-2, -11, -1, -1, 5, 11, 31⟩, 2, 560, 8,
            [(0, 0), (0, 1), (0, 2), (1, 0), (-1, 1), (1, 1), (1, 2), (0, 3), (-1, 4),
              (2, 2)],
            []⟩,
          ⟨75, (1, 14, 27), 308, 1, ⟨-2, -10, -1, -1, 5, 3, 31⟩, 3, 2237, 10,
            [(0, 0), (1, 1), (1, 0), (0, 1), (2, 1), (2, 2), (1, 2), (3, 2), (-1, 1),
              (2, 3)],
            []⟩,
          ⟨313, (3, 14, 41), 1232, 2, ⟨-2, -8, -1, -1, 5, 17, 31⟩, 4, 8943, 12,
            [(0, 0), (1, 0), (-1, 1), (-2, 1), (0, 1), (2, 0), (-3, 1), (1, 1), (3, 0),
              (-2, 2), (-4, 1), (-1, 2), (2, 1), (-4, 2), (4, 0)],
            []⟩,
          ⟨359, (4, 8, 37), 1421, 3, ⟨-2, -7, -1, -7, 5, 13, 31⟩, 4, 10315, 12,
            [(0, 0), (1, 0), (0, 1), (-1, 1), (2, 0), (-2, 1), (1, 1), (3, 0), (-3, 1),
              (2, 1), (-1, 2), (-2, 2), (-4, 1), (-3, 2), (4, 0), (1, 2), (4, 1)],
            []⟩,
          ⟨378, (3, 11, 29), 1484, 4, ⟨-2, -8, -1, -4, 5, 5, 31⟩, 4, 10772, 12,
            [(0, 0), (1, 0), (1, 1), (0, 1), (2, 0), (-1, 1), (2, 1), (3, 0), (3, 1),
              (-2, 1), (1, 2), (0, 2), (4, 1), (-3, 1), (4, 0), (3, 2)],
            []⟩,
          ⟨447, (4, 10, 37), 1757, 1, ⟨-2, -7, -1, -5, 5, 13, 31⟩, 4, 12754, 12,
            [(0, 0), (1, 0), (-1, 1), (2, 0), (0, 1), (-2, 1), (1, 1), (3, 0), (-3, 1),
              (2, 1), (-1, 2), (-2, 2), (-4, 1), (4, 0), (-3, 2), (1, 2), (2, 2), (4, 1),
              (6, 1)],
            []⟩,
          ⟨490, (4, 10, 31), 1925, 5, ⟨-2, -7, -1, -5, 5, 7, 31⟩, 4, 13973, 12,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (-2, 1), (3, 0),
              (3, 1), (-3, 1), (4, 0), (1, 2), (-1, 2), (2, 2), (4, 1), (-2, 2), (-4, 1),
              (3, 2), (5, 0)],
            []⟩,
          ⟨607, (10, 14, 12), 2393, 6, ⟨-2, -1, -1, -1, 5, -12, 31⟩, 5, 17370, 13,
            [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (3, 1), (0, 1), (3, 0), (4, 1),
              (-1, 1), (4, 0), (5, 1), (-2, 1), (3, 2), (4, 2), (2, 2), (5, 2), (6, 1)],
            []⟩,
          ⟨610, (5, 11, 28), 2408, 5, ⟨-2, -6, -1, -4, 5, 4, 31⟩, 5, 17479, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (1, 2), (2, 2), (5, 0)],
            []⟩,
          ⟨631, (5, 14, 25), 2492, 0, ⟨-2, -6, -1, -1, 5, 1, 31⟩, 5, 18089, 13,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1),
              (-2, 1), (4, 0), (4, 1), (-3, 1), (1, 2), (3, 2), (5, 1), (6, 1), (5, 2)],
            []⟩,
          ⟨678, (5, 14, 28), 2672, 7, ⟨-2, -6, -1, -1, 5, 4, 31⟩, 5, 19395, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (1, 2), (0, 2), (-4, 1), (-1, 2), (3, 2)],
            []⟩,
          ⟨680, (6, 10, 30), 2681, 2, ⟨-2, -5, -1, -5, 5, 6, 31⟩, 5, 19460, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (3, 0), (2, 1), (-2, 1),
              (3, 1), (-3, 1), (4, 0), (4, 1), (-4, 1), (0, 2), (1, 2), (-1, 2), (3, 2)],
            []⟩,
          ⟨779, (8, 10, 32), 3065, 8, ⟨-2, -3, -1, -5, 5, 8, 31⟩, 5, 22247, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (-2, 1), (1, 1), (3, 0), (2, 1),
              (-3, 1), (4, 0), (3, 1), (-4, 1), (5, 0), (-1, 2), (-2, 2), (0, 2), (4, 1),
              (1, 2)],
            []⟩,
          ⟨790, (8, 12, 34), 3113, 0, ⟨-2, -3, -1, -3, 5, 10, 31⟩, 5, 22596, 13,
            [(0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (-2, 1), (3, 0), (1, 1), (-3, 1),
              (2, 1), (4, 0), (-4, 1), (-5, 1), (5, 0), (-2, 2), (-1, 2), (-3, 2), (0, 2),
              (4, 1)],
            []⟩,
          ⟨863, (9, 13, 21), 3416, 4, ⟨-2, -2, -1, -2, 5, -3, 31⟩, 5, 24795, 13,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (3, 0), (-1, 1), (3, 1),
              (-2, 1), (4, 0), (4, 1), (-3, 1), (5, 0), (5, 1), (1, 2), (2, 2), (0, 2)],
            []⟩,
          ⟨870, (9, 11, 25), 3440, 2, ⟨-2, -2, -1, -4, 5, 1, 31⟩, 5, 24969, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (3, 0), (2, 1), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (5, 0), (-4, 1), (1, 2), (5, 1), (-3, 2),
              (7, 1)],
            []⟩,
          ⟨929, (9, 14, 25), 3692, 4, ⟨-2, -2, -1, -1, 5, 1, 31⟩, 5, 26798, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (3, 0), (2, 1), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (-4, 1), (1, 2), (5, 1), (-1, 2), (-6, 1)],
            []⟩,
          ⟨947, (10, 14, 27), 3773, 6, ⟨-2, -1, -1, -1, 5, 3, 31⟩, 5, 27386, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (3, 0), (1, 1), (-2, 1), (2, 1),
              (-3, 1), (4, 0), (3, 1), (-4, 1), (5, 0), (4, 1), (-1, 2), (1, 2), (2, 2),
              (-3, 2), (-6, 1)],
            []⟩,
          ⟨953, (10, 14, 25), 3797, 9, ⟨-2, -1, -1, -1, 5, 1, 31⟩, 5, 27560, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (3, 0), (-1, 1), (1, 1), (2, 1), (-2, 1),
              (4, 0), (3, 1), (-3, 1), (4, 1), (-4, 1), (5, 0), (1, 2), (-1, 2), (2, 2),
              (-2, 2), (3, 2)],
            []⟩,
          ⟨961, (11, 15, 23), 3836, 3, ⟨-2, 0, -1, 0, 5, -1, 31⟩, 5, 27843, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (3, 0), (-1, 1), (2, 1), (-2, 1),
              (4, 0), (3, 1), (-3, 1), (4, 1), (5, 0), (-4, 1), (5, 1), (0, 2), (1, 2),
              (-1, 2)],
            []⟩] :
        Array (IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963)).getD
    r.val
    ⟨17, (0, 14, 35), 77, 0, ⟨-2, -11, -1, -1, 5, 11, 31⟩, 2, 560, 8,
      [(0, 0), (0, 1), (0, 2), (1, 0), (-1, 1), (1, 1), (1, 2), (0, 3), (-1, 4), (2, 2)],
      []⟩

/-- The candidate 23 indexed grouped 138 small shift 0 data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped138SmallShift0
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) (r : Fin 69) : ℕ :=
  ((#[#[3, 1, 2, 3, 2, 3, 3, 4, 1, 3, 4, 1, 6, 4, 2, 15, 1, 5, 6, 2, 1, 12, 1, 1, 3, 2, 2,
                6, 8, 1, 3, 1, 2, 6, 1, 1, 6, 2, 1, 3, 5, 1, 3, 1, 1, 9, 1, 1, 12, 2, 2,
                3, 1, 3, 3, 2, 4, 6, 1, 4, 3, 1, 1, 9, 1, 2, 3, 1, 1],
              #[3, 1, 1, 6, 1, 3, 6, 2, 2, 3, 2, 1, 3, 2, 1, 12, 2, 4, 3, 1, 3, 6, 5, 1,
                3, 1, 1, 3, 4, 4, 3, 2, 1, 3, 1, 2, 3, 1, 1, 6, 4, 1, 9, 8, 1, 9, 1, 1, 6,
                1, 1, 3, 4, 2, 12, 1, 2, 3, 2, 2, 15, 1, 2, 6, 1, 1, 3, 1, 5],
              #[3, 4, 2, 3, 1, 2, 3, 1, 1, 12, 1, 3, 6, 1, 1, 6, 1, 2, 6, 5, 3, 3, 4, 1,
                6, 2, 1, 3, 2, 2, 9, 1, 2, 15, 8, 1, 3, 1, 1, 3, 2, 2, 9, 4, 1, 6, 1, 4,
                3, 1, 1, 3, 2, 1, 6, 2, 1, 3, 1, 1, 12, 1, 1, 3, 2, 5, 3, 1, 4],
              #[3, 2, 1, 3, 1, 1, 6, 1, 1, 6, 4, 4, 6, 1, 2, 9, 2, 3, 3, 1, 2, 9, 1, 1, 3,
                1, 2, 6, 1, 1, 12, 1, 2, 3, 4, 4, 3, 2, 1, 12, 8, 1, 6, 2, 5, 3, 1, 2, 3,
                2, 1, 15, 1, 1, 3, 2, 3, 6, 4, 1, 3, 1, 2, 3, 1, 1, 3, 5, 1],
              #[3, 1, 2, 12, 1, 1, 6, 1, 4, 3, 1, 1, 3, 1, 5, 6, 2, 2, 6, 8, 1, 3, 4, 1,
                3, 2, 2, 6, 1, 2, 3, 4, 1, 9, 1, 1, 3, 5, 4, 3, 2, 1, 3, 1, 2, 3, 1, 1, 3,
                2, 1, 6, 2, 1, 6, 1, 1, 15, 1, 1, 9, 4, 2, 3, 1, 3, 12, 2, 3],
              #[3, 1, 1, 6, 2, 2, 3, 1, 2, 3, 8, 5, 3, 1, 3, 3, 1, 1, 3, 1, 4, 9, 1, 1, 6,
                1, 4, 12, 2, 2, 15, 2, 1, 3, 5, 1, 6, 4, 2, 3, 1, 2, 12, 4, 1, 6, 1, 1, 3,
                4, 2, 3, 2, 1, 6, 1, 3, 9, 1, 1, 3, 2, 1, 3, 2, 1, 6, 1, 1],
              #[3, 1, 1, 3, 2, 5, 12, 4, 1, 3, 1, 2, 6, 1, 1, 3, 4, 1, 3, 2, 1, 3, 1, 1,
                3, 1, 1, 3, 5, 2, 6, 1, 2, 6, 2, 2, 6, 1, 3, 6, 1, 1, 3, 1, 3, 15, 1, 1,
                3, 1, 2, 9, 2, 4, 6, 2, 1, 3, 2, 1, 3, 8, 4, 12, 1, 2, 9, 4, 1],
              #[3, 2, 2, 3, 1, 4, 6, 2, 1, 6, 1, 1, 3, 2, 3, 3, 2, 1, 6, 1, 5, 3, 1, 1,
                12, 2, 1, 3, 4, 1, 3, 1, 1, 3, 1, 1, 3, 8, 3, 3, 1, 4, 15, 5, 2, 12, 1, 2,
                6, 1, 1, 6, 1, 2, 3, 1, 1, 9, 1, 2, 3, 4, 2, 6, 4, 1, 9, 2, 1],
              #[3, 2, 1, 6, 4, 1, 3, 5, 2, 6, 1, 3, 3, 2, 1, 3, 1, 1, 3, 4, 2, 3, 2, 1, 3,
                1, 2, 6, 1, 1, 9, 2, 1, 12, 4, 1, 12, 1, 1, 3, 1, 1, 6, 2, 3, 3, 1, 2, 6,
                2, 4, 9, 1, 5, 3, 1, 1, 3, 1, 2, 6, 1, 1, 15, 1, 4, 3, 8, 2],
              #[3, 2, 1, 6, 1, 1, 3, 8, 2, 6, 5, 1, 12, 1, 4, 3, 1, 1, 3, 4, 1, 15, 2, 1,
                6, 1, 1, 3, 1, 1, 3, 2, 4, 9, 1, 2, 3, 4, 2, 6, 1, 2, 3, 1, 1, 3, 1, 2, 3,
                1, 1, 3, 1, 3, 3, 4, 5, 12, 2, 1, 6, 2, 1, 9, 2, 3, 6, 1, 2]] :
            Array (Array ℕ)).getD
        v.pattern #[]).getD
    r.val 0

/-- The condition checked during replay of the candidate 23 indexed grouped 138 small certificate.
-/
def candidate23IndexedGrouped138SmallValid
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) : Prop :=
  candidate23FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (∀ r : Fin 69,
        Candidate23BundledGrouped138CosetGood r.val
          (v.discr * (candidate23IndexedGrouped138SmallShift0 v r) ^ 2)) ∧
      (∀ r : Fin 69,
          (v.discr * (candidate23IndexedGrouped138SmallShift0 v r) ^ 2 + 30) / 31 ≤
            v.bound) ∧
        v.Geometry candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
          candidate23IndexedGrouped138SmallBasis

instance candidate23IndexedGrouped138SmallDecidable
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) :
    Decidable (candidate23IndexedGrouped138SmallValid v) := by
  unfold candidate23IndexedGrouped138SmallValid; infer_instance

/-- The condition checked during replay of the candidate 23 indexed grouped 138 small certificate.
-/
def candidate23IndexedGrouped138SmallCheck (r : Fin 20) : Bool :=
  decide
    (candidate23IndexedGrouped138SmallValid (candidate23IndexedGrouped138SmallEntry r))

theorem candidate23IndexedGrouped138SmallSound
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963)
    (hv : candidate23IndexedGrouped138SmallValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hrows, hcost, hgeo⟩ := hv
  let T :=
    candidate23BundledGrouped138CosetTail v.code v.discr hd
      (candidate23IndexedGrouped138SmallShift0 v) hrows
  exact
    v.universal candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
      candidate23IndexedGrouped138SmallBasis hgeo T hcost hc f hf

end Freely290
