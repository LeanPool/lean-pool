/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.IndexedPeriodicCosetWindow
public import LeanPool.Freely290.Candidate23FullUpgradeTargets
public import LeanPool.Freely290.Candidate23BundledGrouped494CosetTail
public import LeanPool.Freely290.SharedBinaryWindowBasisR128Via512
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 23 indexed grouped 494 small catalogue

Finite checks and representation data for escalation candidate 23.
-/

@[expose] public section
namespace Freely290

/-- The candidate 23 indexed grouped 494 small basis data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped494SmallBasis : Fin 8 → BinaryWindowBasis :=
  ![sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR256Via512,
    sharedBinaryWindowBasisR128Via512, sharedBinaryWindowBasisR128Via512]

/-- The candidate 23 indexed grouped 494 small entry data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped494SmallEntry (r : Fin 12) :
    IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963 :=
  (#[⟨174, (2, 11, 27), 693, 0, ⟨-2, -9, -1, -4, 5, 3, 31⟩, 4, 7244, 11,
            [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (3, 1),
              (1, 2), (3, 2), (0, 2), (3, 0), (-2, 1), (4, 2), (-1, 2), (4, 0)],
            []⟩,
          ⟨211, (2, 10, 38), 833, 1, ⟨-2, -9, -1, -5, 5, 14, 31⟩, 4, 8708, 12,
            [(0, 0), (1, 0), (0, 1), (-1, 1), (2, 0), (-2, 1), (1, 1), (-1, 2), (-2, 2),
              (0, 2), (2, 1), (3, 0), (1, 2), (-3, 2), (-4, 1), (2, 2), (-2, 3)],
            []⟩,
          ⟨349, (8, 4, 36), 1377, 2, ⟨-2, -3, -1, -11, 5, 12, 31⟩, 4, 14393, 12,
            [(0, 0), (1, 0), (-1, 1), (0, 1), (2, 0), (-2, 1), (1, 1), (-3, 1), (3, 0),
              (2, 1), (-2, 2), (-1, 2), (-4, 1), (-3, 2), (0, 2), (4, 0)],
            []⟩,
          ⟨504, (8, 10, 16), 1977, 3, ⟨-2, -3, -1, -5, 5, -8, 31⟩, 5, 20664, 13,
            [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (3, 1), (0, 1), (3, 0), (4, 1),
              (-1, 1), (4, 0), (5, 1), (3, 2), (-2, 1), (4, 2), (2, 2), (5, 2), (1, 2),
              (6, 1), (-1, 2)],
            []⟩,
          ⟨505, (7, 6, 34), 1980, 4, ⟨-2, -4, -1, -9, 5, 10, 31⟩, 5, 20696, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (-2, 1), (1, 1), (3, 0), (2, 1),
              (-3, 1), (4, 0), (3, 1), (-4, 1), (-2, 2), (1, 2), (-3, 2), (4, 1),
              (-4, 2)],
            []⟩,
          ⟨516, (4, 15, 25), 2037, 5, ⟨-2, -7, -1, 0, 5, 1, 31⟩, 5, 21291, 13,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1),
              (-2, 1), (4, 1), (4, 0), (1, 2), (2, 2), (-3, 1), (3, 2), (5, 1), (4, 2)],
            []⟩,
          ⟨621, (5, 11, 29), 2448, 6, ⟨-2, -6, -1, -4, 5, 5, 31⟩, 5, 25587, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (-3, 1), (4, 0), (4, 1), (1, 2), (0, 2), (-1, 2), (-4, 1), (5, 0),
              (3, 2)],
            []⟩,
          ⟨624, (9, 6, 29), 2460, 7, ⟨-2, -2, -1, -9, 5, 5, 31⟩, 5, 25712, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (-2, 1), (3, 0), (2, 1),
              (-3, 1), (3, 1), (4, 0), (-4, 1), (0, 2), (-1, 2), (4, 1), (-2, 2), (5, 0),
              (-5, 1)],
            []⟩,
          ⟨640, (5, 14, 35), 2532, 8, ⟨-2, -6, -1, -1, 5, 11, 31⟩, 5, 26465, 13,
            [(0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (-2, 1), (1, 1), (3, 0), (-3, 1),
              (2, 1), (4, 0), (-4, 1), (3, 1), (-1, 2), (-2, 2), (-3, 2), (-5, 1), (5, 0),
              (1, 2), (4, 1)],
            []⟩,
          ⟨702, (7, 9, 28), 2772, 9, ⟨-2, -4, -1, -6, 5, 4, 31⟩, 5, 28973, 13,
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (0, 2), (1, 2), (5, 0), (2, 2), (5, 1),
              (-2, 2), (3, 2), (-3, 2)],
            []⟩,
          ⟨843, (7, 14, 28), 3332, 10, ⟨-2, -4, -1, -1, 5, 4, 31⟩, 5, 34826, 14,
            [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (3, 0), (2, 1), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (-4, 1), (5, 0), (0, 2), (1, 2), (-1, 2),
              (2, 2), (-5, 1), (3, 2), (-3, 2)],
            []⟩,
          ⟨859, (8, 13, 24), 3405, 11, ⟨-2, -3, -1, -2, 5, 0, 31⟩, 5, 35589, 14,
            [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (3, 0), (-1, 1), (2, 1), (-2, 1),
              (3, 1), (4, 0), (-3, 1), (4, 1), (5, 0), (-4, 1), (5, 1), (1, 2), (0, 2),
              (-1, 2), (3, 2), (-5, 1), (5, 2)],
            []⟩] :
        Array (IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963)).getD
    r.val
    ⟨174, (2, 11, 27), 693, 0, ⟨-2, -9, -1, -4, 5, 3, 31⟩, 4, 7244, 11,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (3, 1), (1, 2),
        (3, 2), (0, 2), (3, 0), (-2, 1), (4, 2), (-1, 2), (4, 0)],
      []⟩

/-- The candidate 23 indexed grouped 494 small shift 0 data used in the quadratic-form certificates.
-/
def candidate23IndexedGrouped494SmallShift0
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) (r : Fin 247) : ℕ :=
  (((#[freelyPackedNat%[
      0x10842b0622884808c24194233a0263042520c411984121423204c,
      0x20b4e21090509024104664284608c84188691482229481498611884211422084,
      0xe219165110a5111231848728445304ac18864108263142108c6c21841114e240,
      0x46a50d62090c12a0261a86210cc5084211a02913427398414984120843220a20,
      0x846218c45088e108484429a610c46404a120c31115642982161043199a239421
    ],
              freelyPackedNat%[
                  0xca6318a1488ac5844238d6508c4150c2a114c629062084211882,
                  0x6394233a18110841208e9188a3084453104509081084621146b3246220441134,
                  0x233948d3102110c46389041902118845290c8634815044340466305240844312,
                  0x02411c2410462094a1308ac208811050208c4548c8118c48114623046728c251,
                  0x9423398911054108a45188a42190311042090c808cc40a8656a0623048220421
                ],
              freelyPackedNat%[
                  0xd8133425390c210c2a092212988510c23510434984308843584a,
                  0x2184a21a0430882110c86598cd10c434086129c8110c815208d61c4309542084,
                  0x221910630443108613248759c254054c08864308656882108484094430944210,
                  0x4a6204a219508288213908810c221842121089318c5108411844309443320a20,
                  0x84a21a50631645084642258610ce21046121c8129c812882119043094c409441
                ],
              freelyPackedNat%[
                  0x845208e12082a1844840c45244e108422104c64048220c221142,
                  0x63988d314610a045188e1190210884d28d6820c8408823284662b12628424114,
                  0xc31158410422128a5208c91882a08ca208c460a4c10ac4310482285a70a84129,
                  0x423320831102308a41208c91902c10c4239ce508c84604a3404822906208c211,
                  0xb4a63152411063108411aca11890150d0230ce60904508423118c62846440c41
                ],
              freelyPackedNat%[
                  0x42410522104c52882420823135623944108c6322c41120210908,
                  0x350c4d190a509026105a6408e54042918d44114422842420ca3898a3394220b0,
                  0x620a4c209901094831046b104450908130823314624182808c4120a4a1142323,
                  0x08819042088c6105231046728886088213298439442314652104168841318e12,
                  0xa4e318ce2088a608426428661048528c811958310824384a808c631890221821
                ],
              freelyPackedNat%[
                  0x4c4148c308c64288262084268504094413186511065304210984,
                  0x128a2118d84098a208849608694042520c4b184430842639d4210c6319022098,
                  0x411188a19921094a71204460861090e73084618c64090264082d310251842329,
                  0x44112da111824104a20b4c31888408825105021a847094652904510c22310812,
                  0xa04129c6a40c28084a6588e91886920ca81044218544204a8290653902223021
                ],
              freelyPackedNat%[
                  0x5231286b688e63048120c23394422942148c4c8884222021290c,
                  0x5190c2188c11048340466104c50850c32024108242846409861488a2214a1204,
                  0x8208c42510a11158412862684472882919423389622844108c63188a32190341,
                  0x0e2090c809ca60948450c62404483842118c6d31426414440904a1ac41318252,
                  0x04c21b4c2108e10842310527284453102418824148622946108c6c2084111821
                ],
              freelyPackedNat%[
                  0x10c8299a161c4318cc2184a21902a68c2710908284810c46322ca,
                  0x83086430863088e5094ac0944330c42104ad5042118c84308252a88808cc23ac,
                  0x412a029305a3108422984108423204c2184a21a42349024108864298108c8210,
                  0x8612c82108c84288c229c430942418442191056042320c423288728425590c22,
                  0x08643082908864088e80944109443184c6104a2090c1498223888810c25090e1
                ],
              freelyPackedNat%[
                  0x108341022410473046309481294a21084418421088a12984120c4,
                  0x70b10508cc210c6a304222a0421047108423298a8110431882c094a1508431a5,
                  0x610a8a82084419c610906d2904b10c640982311c2211c2620424188e112c811a,
                  0x426604a609446111a2090323044721483095231150838826188a1520a1118423,
                  0x3425085a820cc620c822a54230462384631852c114831082620c21088c519881
                ],
              freelyPackedNat%[
                  0x842218412042420cc2290c2610a318c241082828c25124621086,
                  0x14498108483188c2094432142319042284a50a4e11984238d074042108c61309,
                  0x413094408864089682944a2042d18886104c20842319ca23090610c28090c122,
                  0xc652954108864190432144109471308c2110a50a42b68c2438c2510426110611,
                  0x1d014142c2852408842215a309823204e6114ed0b0c218c473082540d21510c1
                ],
              freelyPackedNat%[
                  0x158318da228486304213094331427298450906348901114252846,
                  0x3610c5590c108423105271048638c2418831588422946108c4a1ad01118210a4,
                  0x8250c52188e50902350482108452842430864334462842820ca319ca21142409,
                  0x0c20b442098a10918418486104480888130c23388462982409d011884a3a0234,
                  0x106560c4d090a8105231046210c86088212086411462394444910119841120a1
                ],
              freelyPackedNat%[
                  0x42410d2810ca5188230886129887914410948322044308410b08,
                  0x74a4a6194a20882810c26310251042321c8132cc11082b504c3098c3289020b0,
                  0x22684c21944208c651108510c225104128a2129c65408220844921ce64086318,
                  0xc84184c2185a81054810d253902228821098843986168c6350444620460a0415,
                  0x0c24190a2218a2084212102511c2518c41211a1288c610ca2084c36156308841
                ]] :
            Array ℕ).getD
        v.pattern 0) >>>
      (5 * r.val)) %
    32

/-- The condition checked during replay of the candidate 23 indexed grouped 494 small certificate.
-/
def candidate23IndexedGrouped494SmallValid
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) : Prop :=
  candidate23FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    (∀ r : Fin 247,
        Candidate23BundledGrouped494CosetGood r.val
          (v.discr * (candidate23IndexedGrouped494SmallShift0 v r) ^ 2)) ∧
      (∀ r : Fin 247,
          (v.discr * (candidate23IndexedGrouped494SmallShift0 v r) ^ 2 + 30) / 31 ≤
            v.bound) ∧
        v.Geometry candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
          candidate23IndexedGrouped494SmallBasis

instance candidate23IndexedGrouped494SmallDecidable
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963) :
    Decidable (candidate23IndexedGrouped494SmallValid v) := by
  unfold candidate23IndexedGrouped494SmallValid; infer_instance

/-- The condition checked during replay of the candidate 23 indexed grouped 494 small certificate.
-/
def candidate23IndexedGrouped494SmallCheck (r : Fin 12) : Bool :=
  decide
    (candidate23IndexedGrouped494SmallValid (candidate23IndexedGrouped494SmallEntry r))

theorem candidate23IndexedGrouped494SmallSound
    (v : IndexedPeriodicCosetWindow Candidate23FullUpgradeCode 963)
    (hv : candidate23IndexedGrouped494SmallValid v) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q := by
  obtain ⟨hd, hrows, hcost, hgeo⟩ := hv
  let T :=
    candidate23BundledGrouped494CosetTail v.code v.discr hd
      (candidate23IndexedGrouped494SmallShift0 v) hrows
  exact
    v.universal candidate23FullUpgradeMatrix candidate23FullUpgradeQuadTarget
      candidate23IndexedGrouped494SmallBasis hgeo T hcost hc f hf

end Freely290
