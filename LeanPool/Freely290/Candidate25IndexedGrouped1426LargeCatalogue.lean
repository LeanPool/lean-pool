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
public import LeanPool.Freely290.Candidate25BundledGrouped1426CosetTail
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 25 indexed grouped 1426 large catalogue

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The candidate 25 indexed grouped 1426 large basis data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped1426LargeBasis : Fin 8 → BinaryWindowBasis :=
  ![sharedBinaryWindowBasisR1024, sharedBinaryWindowBasisR1024,
    sharedBinaryWindowBasisR1024, sharedBinaryWindowBasisR1024,
    sharedBinaryWindowBasisR1024, sharedBinaryWindowBasisR1024,
    sharedBinaryWindowBasisR1024, sharedBinaryWindowBasisR1024]

/-- The candidate 25 indexed grouped 1426 large entry data used in the quadratic-form certificates.
-/
def candidate25IndexedGrouped1426LargeEntry (r : Fin 2) :
    IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848 :=
  (#[⟨193, (1, 11, 30), 765, 0, ⟨-1, -9, -3, -4, 5, 6, 29⟩, 7, 633764, 18,
            [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2),
              (1, 2), (3, 0), (-1, 2), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0),
              (4, 1), (1, 3), (0, 3), (2, 3), (-1, 3), (-3, 2), (4, 2), (3, 3), (-2, 3),
              (5, 1), (5, 0), (-4, 2), (5, 2), (-5, 1), (1, 4), (-1, 4)],
            []⟩,
          ⟨532, (4, 14, 33), 2085, 1, ⟨-1, -6, -3, -1, 5, 9, 29⟩, 7, 608534, 18,
            [(0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (-2, 1), (1, 1), (3, 0), (-3, 1),
              (2, 1), (-4, 1), (4, 0), (3, 1), (-2, 2), (-1, 2), (0, 2), (-3, 2), (-5, 1),
              (5, 0), (1, 2), (-4, 2), (4, 1), (2, 2), (-5, 2), (-6, 1), (3, 2), (-6, 2),
              (-2, 3), (0, 3), (6, 1), (-8, 1)],
            []⟩] :
        Array (IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)).getD
    r.val
    ⟨193, (1, 11, 30), 765, 0, ⟨-1, -9, -3, -4, 5, 6, 29⟩, 7, 633764, 18,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (-1, 2), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (1, 3),
        (0, 3), (2, 3), (-1, 3), (-3, 2), (4, 2), (3, 3), (-2, 3), (5, 1), (5, 0),
        (-4, 2), (5, 2), (-5, 1), (1, 4), (-1, 4)],
      []⟩

/-- The candidate 25 indexed grouped 1426 large shift 0 data used in the quadratic-form
certificates.
-/
def candidate25IndexedGrouped1426LargeShift0
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) (r : Fin 713) : ℕ :=
  (((#[freelyPackedNat%[
      0x10203020607010102,
      0x0504010402030301060403050102010101090205031f02050402040201030303,
      0x02030802030101010907050102020401060403039b0106020205010101020102,
      0x0108050d0306010107050103010a02070201033e010602020501010304010204,
      0x0307030103060405010105010102060501041f06050204050103010302020503,
      0x020701010a0105010102040101060201031f0302020205010101030202050302,
      0x030401010403010503080402070201055d010202090401020404010403030503,
      0x0302070803010102010501070301033e01020402040401030202020103050b01,
      0x02010803010205010104060303031f0202020204010101020105010402070101,
      0x060603050103020402060201043e0202070404020a0102090201030803040207,
      0x0103010103020105080203041f01060204040103040202020109020303010701,
      0x08080505010402070301037c0202020205010103020504010305090106060103,
      0x010a02020501060501037c010503020404010104020403030809030201010501,
      0x0102010501080205045d06020304080602030201020104070301080101030501,
      0x02040501060303043e0202020904010201070102030405090402010403060202,
      0x020101070201031f070502020401010402010401030203050101010501020207,
      0x0101070401061f020703090602020a0201050103020705010104050101060201,
      0x04080306031f010207020602010b030102040402070301060103060202010101,
      0x0b0303061f010202040401080303030803040207010101010305010501010206,
      0x0401041f01050306040202010201020103020701010704050109020104010602,
      0x03053e0105020605010801020204010907030103010609090202010101060201,
      0x051f010204040604020103010804030203010101010301050301040406020603,
      0x3e030803020402010107010b03080503010206010906020304010a060205031f
    ],
              freelyPackedNat%[
                  0x30105010302050209,
                  0x01060a0502010201030203010217040106010302050204010101030201020201,
                  0x020605025c030105010307030404010101010201020701050303021703020506,
                  0x0604040201010501030802070c01040301021703030201030405020407010302,
                  0x0402020101050503012e040e0801030203050104010101030202020905030204,
                  0x1704010b0506060702040401010102020b010302030104170502020103020402,
                  0x0101010301030102070404030101170501060103060302010409010202040201,
                  0x010403010517030605010302030201010601010303020103020502022e040102,
                  0x01030203070b04050101020102010104050101450501020706020a0404010101,
                  0x030203070204040701012e030102060607030408010a07010202070201020303,
                  0x0117080206050704030204010103010301030201020701022e04020201030604,
                  0x0501070604010301020201020301011703020207070603020404010101030103,
                  0x0103040501012e03020501030203060406010302060202070402030105170301,
                  0x02060a0403020104010103020103070502030201170906020103040302080105,
                  0x0405040102010305030301170303020103020502090409010103030208010206,
                  0x05015c030102010304040501040501020201020204020601012e040308050604,
                  0x0404010105010103010301030205020245030205080602030501060103070401,
                  0x030101020501044503010505080207050806050401020103010308030a041703,
                  0x0102050802030201010507010202070206040901015c03010501030404040101,
                  0x0103010203020101040501024505020205080203040a01050102040407010102,
                  0x03010117040106050602030201060604020201030b01050702042e0401020103,
                  0x0e030401010103020202020103020502012e0303020507020404010101010208,
                  0x0103010108030201170901020606020402010601030102040a01010203020117
                ]] :
            Array ℕ).getD
        v.pattern 0) >>>
      (8 * r.val)) %
    256

/-- The condition checked during replay of the candidate 25 indexed grouped 1426 large certificate.
-/
def candidate25IndexedGrouped1426LargeValid
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) : Prop :=
  candidate25FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (∀ r : Fin 713,
        Candidate25BundledGrouped1426CosetGood r.val
          (v.discr * (candidate25IndexedGrouped1426LargeShift0 v r) ^ 2)) ∧
      (∀ r : Fin 713,
          (v.discr * (candidate25IndexedGrouped1426LargeShift0 v r) ^ 2 + 28) / 29 ≤
            v.bound) ∧
        v.Geometry candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
          candidate25IndexedGrouped1426LargeBasis

instance candidate25IndexedGrouped1426LargeDecidable
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848) :
    Decidable (candidate25IndexedGrouped1426LargeValid v) := by
  unfold candidate25IndexedGrouped1426LargeValid; infer_instance

/-- The condition checked during replay of the candidate 25 indexed grouped 1426 large certificate.
-/
def candidate25IndexedGrouped1426LargeCheck (r : Fin 2) : Bool :=
  decide
    (candidate25IndexedGrouped1426LargeValid (candidate25IndexedGrouped1426LargeEntry r))

theorem candidate25IndexedGrouped1426LargeSound
    (v : IndexedPeriodicCosetWindow Candidate25FullUpgradeCode 848)
    (hv : candidate25IndexedGrouped1426LargeValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hrows, hcost, hgeo⟩ := hv
  let T :=
    candidate25BundledGrouped1426CosetTail v.code v.discr hd
      (candidate25IndexedGrouped1426LargeShift0 v) hrows
  exact
    v.universal candidate25FullUpgradeMatrix candidate25FullUpgradeQuadTarget
      candidate25IndexedGrouped1426LargeBasis hgeo T hcost hc f hf

end Freely290
