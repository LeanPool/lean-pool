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
public import LeanPool.Freely290.Candidate25BundledGrouped310CosetTail
public import LeanPool.Freely290.SharedBinaryWindowBasisR128Via512
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 25 indexed grouped 310 small catalogue

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The candidate 25 indexed grouped 310 small basis data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped310SmallBasis : Fin 8 → BinaryWindowBasis :=
  ![sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR256Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512]

/-- The candidate 25 indexed grouped 310 small entry data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped310SmallEntry (r : Fin 16) :
    IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848 :=
  (#[⟨102, (2, 9, 24), 408, 0, ⟨-1, -8, -3, -6, 5, 0, 29⟩, 4, 5629, 11,
            [(0, 0), (1, 1), (2, 1), (0, 1), (2, 0), (3, 2), (-1, 1), (4, 2), (4, 1),
              (3, 0), (0, 2), (-2, 1), (5, 3), (6, 3), (5, 1)],
            []⟩,
          ⟨115, (2, 12, 41), 453, 1, ⟨-1, -8, -3, -3, 5, 17, 29⟩, 4, 6250, 11,
            [(0, 0), (1, 0), (-2, 1), (-1, 1), (0, 1), (-3, 1), (2, 0), (-3, 2), (-2, 2),
              (-4, 2), (-4, 1), (1, 1), (-1, 2), (-5, 2), (3, 0), (-4, 3)],
            []⟩,
          ⟨136, (2, 12, 20), 537, 2, ⟨-1, -8, -3, -3, 5, -4, 29⟩, 4, 7408, 11,
            [(0, 0), (1, 0), (2, 1), (1, 1), (0, 1), (3, 1), (2, 0), (3, 2), (2, 2),
              (4, 2), (-1, 1), (4, 1), (1, 2)],
            []⟩,
          ⟨181, (5, 15, 11), 717, 3, ⟨-1, -5, -3, 0, 5, -13, 29⟩, 4, 9891, 12,
            [(0, 0), (1, 0), (2, 1), (3, 1), (1, 1), (2, 0), (4, 1), (0, 1), (4, 2),
              (5, 2), (3, 2), (3, 0), (5, 1), (7, 2), (4, 0)],
            []⟩,
          ⟨220, (8, 6, 44), 873, 0, ⟨-1, -2, -3, -9, 5, 20, 29⟩, 4, 12043, 12,
            [(0, 0), (1, 0), (-2, 1), (-1, 1), (-3, 1), (2, 0), (0, 1), (-4, 1), (-3, 2),
              (-4, 2), (3, 0), (1, 1), (-2, 2), (-5, 2), (-5, 1), (-1, 2), (2, 1)],
            []⟩,
          ⟨259, (10, 10, 12), 1017, 4, ⟨-1, 0, -3, -5, 5, -12, 29⟩, 4, 14029, 12,
            [(0, 0), (1, 0), (2, 1), (3, 1), (1, 1), (2, 0), (4, 1), (0, 1), (3, 0),
              (4, 2), (5, 2), (5, 1), (3, 2), (6, 2), (2, 2), (4, 0), (7, 2), (6, 1)],
            []⟩,
          ⟨262, (8, 3, 30), 1032, 5, ⟨-1, -2, -3, -12, 5, 6, 29⟩, 4, 14236, 12,
            [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (-1, 1), (3, 1), (-2, 1),
              (3, 0), (1, 2), (2, 2), (3, 2), (4, 1), (-1, 2), (-3, 1)],
            []⟩,
          ⟨302, (2, 12, 35), 1197, 6, ⟨-1, -8, -3, -3, 5, 11, 29⟩, 5, 16512, 13,
            [(0, 0), (1, 0), (-1, 1), (0, 1), (2, 0), (-2, 1), (1, 1), (-3, 1), (3, 0),
              (2, 1), (-1, 2), (-2, 2), (-4, 1), (-3, 2), (4, 0), (1, 2), (2, 2), (4, 1)],
            []⟩,
          ⟨345, (2, 12, 32), 1353, 7, ⟨-1, -8, -3, -3, 5, 8, 29⟩, 5, 18664, 13,
            [(0, 0), (1, 0), (0, 1), (-1, 1), (2, 0), (1, 1), (-2, 1), (2, 1), (3, 0),
              (-3, 1), (0, 2), (-1, 2), (3, 1), (-2, 2), (1, 2), (4, 0), (-4, 1), (2, 2),
              (-3, 2)],
            []⟩,
          ⟨416, (3, 12, 25), 1632, 8, ⟨-1, -7, -3, -3, 5, 1, 29⟩, 5, 22512, 13,
            [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1), (-2, 1),
              (4, 1), (1, 2), (2, 2), (3, 2), (-1, 2), (4, 2)],
            []⟩,
          ⟨481, (3, 15, 25), 1893, 9, ⟨-1, -7, -3, 0, 5, 1, 29⟩, 5, 26112, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (-3, 1), (4, 0), (4, 1), (1, 2), (0, 2), (2, 2), (-1, 2), (3, 2),
              (5, 1)],
            []⟩,
          ⟨493, (6, 15, 15), 1932, 2, ⟨-1, -4, -3, 0, 5, -9, 29⟩, 5, 26650, 13,
            [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1), (3, 1), (3, 0), (4, 1),
              (-1, 1), (4, 0), (5, 1), (-2, 1), (3, 2), (4, 2), (2, 2), (5, 2), (1, 2),
              (-3, 1), (-1, 2), (3, 3)],
            []⟩,
          ⟨612, (5, 15, 21), 2397, 2, ⟨-1, -5, -3, 0, 5, -3, 29⟩, 5, 33064, 14,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1),
              (-2, 1), (4, 0), (4, 1), (-3, 1), (2, 2), (1, 2), (5, 1), (0, 2), (-1, 2),
              (5, 2)],
            []⟩,
          ⟨664, (9, 9, 24), 2613, 10, ⟨-1, -1, -3, -6, 5, 0, 29⟩, 5, 36043, 14,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1),
              (-2, 1), (4, 0), (4, 1), (-3, 1), (5, 1), (1, 2), (0, 2), (3, 2), (-1, 2),
              (5, 2)],
            []⟩,
          ⟨776, (8, 12, 30), 3057, 6, ⟨-1, -2, -3, -3, 5, 6, 29⟩, 5, 42167, 14,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (3, 0), (1, 1), (-2, 1), (2, 1),
              (-3, 1), (4, 0), (3, 1), (-4, 1), (5, 0), (4, 1), (-1, 2), (0, 2), (-2, 2),
              (1, 2), (-3, 2), (-6, 1), (-4, 2)],
            []⟩,
          ⟨830, (10, 13, 24), 3288, 9, ⟨-1, 0, -3, -2, 5, 0, 29⟩, 5, 45353, 14,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (3, 0), (-1, 1), (2, 1), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (5, 0), (-4, 1), (5, 1), (0, 2), (1, 2),
              (-1, 2)],
            []⟩] :
        Array (IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)).getD
    r.val
    ⟨102, (2, 9, 24), 408, 0, ⟨-1, -8, -3, -6, 5, 0, 29⟩, 4, 5629, 11,
      [(0, 0), (1, 1), (2, 1), (0, 1), (2, 0), (3, 2), (-1, 1), (4, 2), (4, 1), (3, 0),
        (0, 2), (-2, 1), (5, 3), (6, 3), (5, 1)],
      []⟩

/-- The candidate 25 indexed grouped 310 small shift 0 data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped310SmallShift0
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) (r : Fin 155) : ℕ :=
  (((#[freelyPackedNat%[
      0x8,
      0x220a841085e20842510421788220a841106820842f104412882209441084a208,
      0x82a10441288220d041104a20842a10421788210a841104a20842510441288210,
      0x9441105420882510441288210a841084a20842510421288220d0410854208425
    ],
              freelyPackedNat%[
                  0x8,
                  0x2209441105420882a10421288210bc41086820882510421788220bc410854208,
                  0x834104412882209441084a20842a10421288210a841104a20842a10421788220,
                  0xa841084a208425104212882209441105420842510441288220d041084a208825
                ],
              freelyPackedNat%[
                  0x4,
                  0x4113c22089411044a084227842111421088a1084450882278421114210894110,
                  0x44508422a042112821089e110445088222842111422088a11044a08422284411,
                  0x1422089411044508822284211142108a81084540882228421128220894108445
                ],
              freelyPackedNat%[
                  0x4,
                  0x2111422088a110445084225044111422088a10844a088222844111422088a110,
                  0x454084225042111421089e11044a084222844115021089e11044f08822504411,
                  0x1421088a10844508422504211142208941084450842278441150210894108445
                ],
              freelyPackedNat%[
                  0x4,
                  0x4112822088a108454088227844112821088a110445088222844111422089e108,
                  0x445084222842112822088a108445088222842112822089e11044508822784211,
                  0x5021088a10844a084225044112821089410844508822284211142108a8108445
                ],
              freelyPackedNat%[
                  0x4,
                  0x2113c22088a108445088227844111422088a108445084225042112821088a110,
                  0x4540842250421114220894108454084227842115022088a11044508422284411,
                  0x2822088a10844a088222844113c22089411044a084222842111421088a110445
                ],
              freelyPackedNat%[
                  0x4,
                  0x4111421089411044a084222844113c2208a8110445084227842113c210894108,
                  0x454088222842111421088a11044a084222842112821088a11044a08822784211,
                  0x2822088a1104450842228441114220894110445088222842115021088a108445
                ],
              freelyPackedNat%[
                  0x8,
                  0x2109441085e208425104415082109441105420842a104417882209441104a208,
                  0x42510421288210a841084a208825104217882109441104a20842510421508210,
                  0xd041104a20883410421a082209441105420842a10441788220a841104a208825
                ],
              freelyPackedNat%[
                  0x4,
                  0x2111422089e110445088225042111421089410844a084227844111421088a108,
                  0x445088222842112821088a108445088227844111421088a11044508822504211,
                  0x5022088a11045408822a044111421089410844a084227844112821088a110445
                ],
              freelyPackedNat%[
                  0x8,
                  0x22094411054208425104212882109441085420882f10421288210bc411054208,
                  0x42510421508210a841105e20882a104212882209441104a20842a10441288220,
                  0xd041104a20882a10421a08210bc41084a2088251042128822094410868208825
                ],
              freelyPackedNat%[
                  0x8,
                  0x220bc41104a208425104217882109441104a20842510441508210a841104a208,
                  0x834104415082109441085420843410421788220d041084a20842510441288210,
                  0xa841084a20842a10441288220bc41085420882a104412882109441104a208825
                ]] :
            Array ℕ).getD
        v.pattern 0) >>>
      (5 * r.val)) %
    32

/-- The condition checked during replay of the candidate 25 indexed grouped 310 small certificate.
-/
def candidate25IndexedGrouped310SmallValid
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) : Prop :=
  candidate25FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (∀ r : Fin 155,
        Candidate25BundledGrouped310CosetGood r.val
          (v.discr * (candidate25IndexedGrouped310SmallShift0 v r) ^ 2)) ∧
      (∀ r : Fin 155,
          (v.discr * (candidate25IndexedGrouped310SmallShift0 v r) ^ 2 + 28) / 29 ≤
            v.bound) ∧
        v.Geometry candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
          candidate25IndexedGrouped310SmallBasis

instance candidate25IndexedGrouped310SmallDecidable
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) :
    Decidable (candidate25IndexedGrouped310SmallValid v) := by
  unfold candidate25IndexedGrouped310SmallValid; infer_instance

/-- The condition checked during replay of the candidate 25 indexed grouped 310 small certificate.
-/
def candidate25IndexedGrouped310SmallCheck (r : Fin 16) : Bool :=
  decide
    (candidate25IndexedGrouped310SmallValid (candidate25IndexedGrouped310SmallEntry r))

theorem candidate25IndexedGrouped310SmallSound
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)
    (hv : candidate25IndexedGrouped310SmallValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hrows, hcost, hgeo⟩ := hv
  let T :=
    candidate25BundledGrouped310CosetTail v.code v.discr hd
      (candidate25IndexedGrouped310SmallShift0 v) hrows
  exact
    v.universal candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
      candidate25IndexedGrouped310SmallBasis hgeo T hcost hc f hf

end Freely290
