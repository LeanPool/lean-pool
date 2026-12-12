/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

import LeanPool.ForbiddenDifferences.Table2HalfCertDefs

/-!
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 1)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c0 : NatCert :=
  (.branch 37
    (.leaf [
      0x47013d3b021918023e0c2f1b0431400d0a04])
    (.branch 58
      (.branch 42
        (.leaf [0x46012e01])
        (.leaf [
          0x2e01180147463e030c2d1b03221f0d1004]))
      (.branch 16
        (.branch 32
          (.leaf [0x3b011c010401])
          (.branch 38
            (.leaf [0x3e011c010401])
            (.branch 73
              (.leaf [0x3d011c010c01])
              (.leaf [
                0x47013b012804022f0c3e031c2b3d03]))))
        (.branch 61
          (.leaf [
            0x49010c0131220247391b2a04182d130404])
          (.branch 43
            (.branch 60
              (.leaf [0x460143012f01])
              (.branch 70
                (.leaf [0x1b0118010c01])
                (.branch 27
                (.leaf [0x43013b0137011f01])
                (.branch 47
                (.leaf [0x47013b011f011301])
                (.branch 62
                (.leaf [0x37011f0118011301])
                (.branch 19
                (.leaf [0x47013b011f010c01])
                (.leaf [
                  0x470137010c01431f02183b02])
                )
                )
                )
                )))
            (.branch 60
              (.leaf [
                0x262002484616030d1c40032f11494304])
              (.branch 19
                (.leaf [
                  0x47010701403b3e032f0c20260439421f2e04])
                (.branch 31
                (.leaf [
                  0x47011801370704033b3e4903262f0c1b04])
                (.branch 46
                (.branch 27
                (.leaf [0x490146013b012201])
                (.leaf [
                  0x470122010c040218162a033b3e464904])
                )
                (.branch 73
                (.leaf [
                  0x1801420c2d03311c3903072a1b0d04])
                (.branch 22
                (.branch 38
                (.leaf [0x3e0122010a01])
                (.leaf [
                  0x47013b010a0143223140040c2f203e04])
                )
                (.branch 27
                (.branch 70
                (.leaf [0xa01])
                (.leaf [
                  0x48013b010a4002113443032837223104])
                )
                (.branch 67
                (.leaf [
                  0x470137011839020c2d2a030a19280704])
                (.branch 57
                (.leaf [
                  0x40012f46022d28190a040c26201104])
                (.branch 40
                (.branch 13
                (.leaf [0x3b014847022f3e02])
                (.leaf [
                  0x470134013b1802401c48032f0c3e03])
                )
                (.branch 64
                (.leaf [
                  0x47013401072a022d18040320112f0c04])
                (.branch 12
                (.branch 70
                (.leaf [0x1c0119011801])
                (.leaf [
                  0x47013b011c48021918023734312204])
                )
                (.branch 52
                (.leaf [
                  0x47013b3e021c190a0704182d2a03])
                (.branch 24
                (.leaf [
                  0x42013e011c07021147023122374604])
                (.branch 34
                (.leaf [
                  0x3b014842022f3e020a070226114703])
                (.branch 7
                (.leaf [
                  0x31013e3b0247422d032f20112604])
                (.branch 47
                (.leaf [
                  0x3b011c190248474203040d0a03])
                (.leaf [
                  0x482a023742023e3b460304192d03311c0d0a042620114704])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c0 :
    checkPm1HalfCert 76
      0x3cd7e92ed659b4b3490 6
      t_Table2Half_c0 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_76_chunk_0`. -/
theorem Table2Half_76_chunk_0 :
    ∃ c : NatCert, checkNatCert 76 pm1HalfDiffs250 pm1HalfMask250
      0x3cd7e92ed659b4b3490 6 c = true :=
  ⟨t_Table2Half_c0, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c0⟩

private def t_Table2Half_c1 : NatCert :=
  (.branch 58
    (.branch 27
      (.leaf [0x6401226746032e521f5504])
      (.branch 85
        (.leaf [0x5c012d0c65030d182a03])
        (.branch 42
          (.leaf [0x650146012e015250676404])
          (.branch 80
            (.leaf [0x5c0146012e01220d1f1004])
            (.branch 82
              (.leaf [0x5c014601181002650c2d03])
              (.branch 45
                (.leaf [0xd016446025c4d3e6704])
                (.leaf [
                  0x2e0118016746020c653e03221f100d044d5c476404])))))))
    (.branch 82
      (.branch 16
        (.leaf [0x65015c0128010c01])
        (.branch 66
          (.leaf [0x5e0146012a011801])
          (.branch 60
            (.leaf [0x5e015c01480146011601])
            (.leaf [
              0x5e010c0a02463702655c4839042d191b18042a28251604]))))
      (.branch 37
        (.branch 62
          (.leaf [0x5e1902180d02544f310a04])
          (.branch 79
            (.leaf [0x675c02180d02652f0c1b04])
            (.branch 103
              (.leaf [0x470118010c1b02543d0a03])
              (.branch 27
                (.leaf [0x6101540a31033b5e3d4004])
                (.branch 61
                (.leaf [
                  0x3101180165475c030c504d03])
                (.leaf [
                  0x54011901652f0c03615e475c040d310a4004503b4d1804])
                )))))
        (.branch 61
          (.branch 27
            (.leaf [0x5501495d023167225804])
            (.branch 93
              (.leaf [0x670110220247504d03])
              (.branch 34
                (.leaf [0x180165475c030c504d03])
                (.leaf [
                  0x10015c47024904130365500c2d0431585567044d2a183904]))))
          (.branch 16
            (.branch 73
              (.leaf [0x1c0165645c030c504d03])
              (.branch 103
                (.leaf [0x47015d570c032b4c2003])
                (.leaf [
                  0x28011c4c2b0365645c47040c04575d04583b4d2604503e2f2004])))
            (.branch 73
              (.branch 57
                (.leaf [0x6401610155012d010c01])
                (.leaf [
                  0x654202611c0703556450032a185c4d040d311f2e042d3c0c1b04]))
              (.branch 46
                (.branch 62
                (.leaf [0x5d012254021618041304])
                (.branch 27
                (.leaf [
                  0x5b013b01545d022267584604])
                (.branch 93
                (.leaf [0x470122011601504d3b6704])
                (.branch 77
                (.leaf [0x65011604025446221304])
                (.branch 70
                (.leaf [0x4015c2a180365500c03])
                (.leaf [
                  0x65015422020c04025b475c031816132a0467583b5004])
                )
                )
                )
                )
                )
                (.branch 93
                (.branch 32
                (.leaf [0x42013b4d02160d6703])
                (.branch 103
                (.leaf [0x4c01470142011f011b01])
                (.leaf [
                  0x643b02372202261102613e4c2f04420d1f1604501b474d04])
                )
                )
                (.branch 103
                (.branch 43
                (.leaf [0x47011f010c0118131b3c04])
                (.branch 31
                (.leaf [0xc015b4c470318131b03])
                (.leaf [
                  0x5b01200c02544f4c0318132d0a0448394257042a3c1b4704])
                )
                )
                (.branch 19
                (.branch 62
                (.leaf [0x701421f024f262b03])
                (.branch 77
                (.leaf [0x65014001072b021f2002])
                (.branch 38
                (.leaf [0x50014c0755031f423903])
                (.branch 80
                (.leaf [0x5c01401f024c072b03])
                (.branch 71
                (.leaf [
                  0x3b012f012b010c07021f4002])
                (.leaf [
                  0x5b0142013b395c032f200c6504554f401f04074c2b03])
                )
                )
                )
                )
                )
                (.branch 43
                (.branch 62
                (.leaf [0x6601640137011f011801])
                (.branch 80
                (.leaf [0x66015c013701461f4303])
                (.branch 100
                (.leaf [0x18015837020c1b3c03])
                (.leaf [
                  0x47016658023c37021f435546045c184d3b042f0c651b04])
                )
                )
                )
                (.branch 85
                (.branch 27
                (.leaf [0x610148012801])
                (.branch 24
                (.leaf [0x2801611c02650c4203])
                (.branch 66
                (.leaf [0x61012f012a0126011c01])
                (.leaf [
                  0x6101486602265c023c1928032f2d0c65040d1c392a04])
                )
                )
                )
                (.branch 31
                (.branch 77
                (.leaf [0x66016501370107010401])
                (.leaf [
                  0x664c02505802043707035c263b180461473e5b042f650c1b04])
                )
                (.branch 88
                (.branch 27
                (.leaf [0x544c02641102484002])
                (.branch 22
                (.leaf [0x5c47024054020c3c6503])
                (.branch 71
                (.leaf [0x180154401c030c0402])
                (.branch 57
                (.leaf [0x4c016440020c11022d5402])
                (.branch 45
                (.leaf [0x4c01645c110348401c03])
                (.leaf [
                  0x4c01110104640240541c0365423c0c042a185c4804])
                )
                )
                )
                )
                )
                (.branch 27
                (.branch 70
                (.leaf [0x61015e0157010a01])
                (.branch 64
                (.leaf [0x5b014c01340128011101])
                (.branch 49
                (.leaf [0x57013b0111015e5b4c03])
                (.branch 40
                (.leaf [0x61013b64025748344304])
                (.branch 67
                (.leaf [0x5e5b3703544f0a03])
                (.branch 79
                (.leaf [0x48015b110222373403])
                (.branch 91
                (.leaf [0x5701540148013b012201])
                (.branch 52
                (.leaf [0x3b01540a02615e4c03])
                (.branch 76
                (.leaf [0x48013b01220111010a6402])
                (.leaf [
                  0x610111010a01574802375422033b5e6403])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 100
                (.branch 42
                (.leaf [0x2601574c0242375403])
                (.branch 57
                (.leaf [0x4c01260c022d542803])
                (.branch 40
                (.leaf [0x3e011c011848020c570d03])
                (.leaf [
                  0x3e01260154372203481857031c0d074c04422d3c0c04])
                )
                )
                )
                (.branch 57
                (.leaf [
                  0x54010c2d0a03615e5b6604464340032026112f04194f4c2804])
                (.branch 40
                (.branch 72
                (.leaf [0x61013b010d010c2f3e03])
                (.branch 62
                (.leaf [0x34011c011857660d04])
                (.leaf [
                  0x47013b5c02660c6503401c61032f18504d0434570d4304])
                )
                )
                (.branch 66
                (.branch 47
                (.leaf [0x3b012201071c025e4f0403])
                (.branch 97
                (.leaf [0x2a0104014611023b261803])
                (.branch 70
                (.leaf [0x2a1c025e040226201803])
                (.branch 28
                (.leaf [0x5e04023e3b0220261803])
                (.branch 38
                (.leaf [0x4c3e02222a02040702])
                (.leaf [
                  0x3122023b18025b1102072a025e4f0403203e4c03])
                )
                )
                )
                )
                )
                (.branch 76
                (.branch 60
                (.leaf [0x5c014801400126011101])
                (.branch 24
                (.leaf [0x65014001110c0234312203])
                (.leaf [
                  0x655002403b022a220234314803115c26030a042d0c04])
                )
                )
                (.branch 4
                (.branch 62
                (.leaf [0x5401310126011c011101])
                (.branch 38
                (.leaf [0x610150015446022a1c02])
                (.branch 47
                (.leaf [0x47013b5c02541c4003])
                (.leaf [
                  0x61013b016550200354311c40042a4d5c0346115b4704])
                )
                )
                )
                (.branch 47
                (.branch 28
                (.leaf [0x5701473c023b5e5c03])
                (.branch 64
                (.leaf [0x66015c013c4702160702])
                (.branch 79
                (.leaf [0x5c48023c22020d160703])
                (.leaf [
                  0x540116015e3b0248475c030d226657043c190a0704])
                )
                )
                )
                (.branch 64
                (.leaf [
                  0x66014720023c07025b161134045c4d2a18042d65500c04])
                (.branch 71
                (.branch 13
                (.leaf [0x54013b0137011901])
                (.leaf [
                  0x54013b18020c0a024334570337071916041c31226604])
                )
                (.branch 102
                (.leaf [
                  0x4637025c2a022620020a2d3c0319161103504d3e3b04])
                (.branch 22
                (.branch 38
                (.leaf [0x22010a5402503e3c03])
                (.leaf [
                  0x5e013c01432022034d5c3b03544f0a3104650c503e04])
                )
                (.branch 34
                (.leaf [
                  0x48015e4f023e65020a070c03115b5c2604183b4d5004])
                (.branch 12
                (.leaf [
                  0x48015437023b18024f1c1903615b5e5c044334463104])
                (.branch 24
                (.branch 70
                (.leaf [0x650161015e011c01])
                (.branch 28
                (.leaf [0x65015e013e0137013401])
                (.branch 97
                (.leaf [0x65015401370134011101])
                (.branch 55
                (.leaf [0x65014f0143013e011101])
                (.leaf [
                  0x5e010701653e02544f02115b0243343103])
                )
                )
                )
                )
                (.branch 91
                (.leaf [
                  0x3b016520022a070257544f0331434803192d3c03])
                (.branch 49
                (.leaf [
                  0x5e012d2a0220110207190265575c034d3e3b5004])
                (.branch 67
                (.leaf [
                  0x650154015e504f030737024d2a5c03190a2d3c04])
                (.branch 79
                (.leaf [
                  0x48012d01115c023c373403203e65030d072a03])
                (.branch 92
                (.leaf [
                  0x46010d01503c2d03203734031c190a0704])
                (.branch 60
                (.leaf [
                  0x5e015754024d6102464802201126030d1c02])
                (.branch 7
                (.leaf [
                  0x5e01655702542d0234112026044d3e3b5004])
                (.branch 80
                (.branch 28
                (.leaf [0x57014601370134012601])
                (.leaf [
                  0x61012a012601190a0254463703570d3403])
                )
                (.branch 28
                (.leaf [
                  0x57014d015e37022d6502463e3b0334202603])
                (.branch 52
                (.leaf [
                  0x6501610154013b5e022a4d3e03190a2d03])
                (.branch 62
                (.leaf [
                  0x5e0148015437021126020d57022d0a1903])
                (.branch 38
                (.leaf [
                  0x61014601570d021937022a48022d0a5403])
                (.branch 45
                (.leaf [
                  0x57013701614d020d5e02464802112002])
                (.branch 55
                (.leaf [
                  0x61013b0111016557020a0d024d2a4803])
                (.leaf [
                  0x655702463b026120020a54021911020d5e024d2a4803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c1 :
    checkPm1HalfCert 104
      0xf279b5b3cd7e92ed659b4b3490 7
      t_Table2Half_c1 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_104_chunk_1`. -/
theorem Table2Half_104_chunk_1 :
    ∃ c : NatCert, checkNatCert 104 pm1HalfDiffs250 pm1HalfMask250
      0xf279b5b3cd7e92ed659b4b3490 7 c = true :=
  ⟨t_Table2Half_c1, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c1⟩

private def t_Table2Half_c2 : NatCert :=
  (.branch 82
    (.branch 66
      (.leaf [0x6d016a0168015e0146012a011801])
      (.leaf [
        0xa19020c6e6b650446251628041048392a043a376d6a04181b2d3c04,
        0x68015e5c02]))
    (.branch 58
      (.branch 42
        (.leaf [0x2e01766802506573034667556404])
        (.branch 115
          (.leaf [0x674d021f46022d18020c1b0d03])
          (.branch 27
            (.leaf [
              0x2e01766b6803221f026764465504])
            (.branch 103
              (.leaf [
                0x470118010c6e6b032e1f102d04])
              (.leaf [
                0x2e2d026876020d0c02185c6b036455504d044622101f043e6e654704,
                0x7501])))))
      (.branch 37
        (.branch 103
          (.leaf [0x4701181b02544f3d0a040c6b6e03])
          (.branch 110
            (.leaf [
              0x19017561020d0a31034f5e3d4004])
            (.branch 79
              (.leaf [
                0x75010d01686502185c6b033e2f0c1b04])
              (.branch 27
                (.leaf [
                  0x61016d6b6803310a54033b5e403d04])
                (.leaf [
                  0x68654703753154030d0a6c6d04503e2f0c04184d5c6b04615e403d04,
                  0x3b011901])))))
        (.branch 61
          (.branch 57
            (.leaf [
              0x49010c017668022d13026a55675804])
            (.branch 93
              (.leaf [
                0x766e026a10022267021b47504d04])
              (.branch 27
                (.leaf [
                  0x76014922026a6b68033155586704])
                (.branch 103
                (.leaf [
                  0x470113010c6e6b0310182d2a04])
                (.branch 110
                (.leaf [
                  0x5504026a5849031031132204])
                (.leaf [
                  0x6c4902040c0276315855042a185c6b04102d221304504d476a04,
                  0x686502])
                )
                ))))
          (.branch 103
            (.branch 16
              (.leaf [0x5d0c024c2b57036e6b472004])
              (.branch 45
                (.leaf [
                  0x5b0148390273206b03574f4c03])
                (.leaf [
                  0x541f021b0c3c2a042e4f4c2b046b6e47200418135d0a044248395704,
                  0x73015b01])))
            (.branch 19
              (.branch 112
                (.leaf [
                  0x55015001420139012e0120010c01])
                (.leaf [
                  0x3b6e6b5c041f404f550439072b2e040c65202604503e4d4704,
                  0x42016a68022f5b4c03]))
              (.branch 43
                (.branch 110
                (.leaf [
                  0x640158011037021f43554604])
                (.branch 62
                (.leaf [
                  0x37016b6802641f6d0310186603])
                (.leaf [
                  0x660c02555837460447686b650418103c034373643b041b2f4d5004,
                  0x5c016d1f02])
                )
                )
                (.branch 85
                (.branch 27
                (.leaf [
                  0x610148012849026b68706d04])
                (.leaf [
                  0xc0d0228192d3c047561661c042f264970044839182a04426b6e6504,
                  0x5c016d6802])
                )
                (.branch 73
                (.leaf [
                  0x736b686504645c617604311f102e04506e0c4204182a1b3904,
                  0x4d013c2d021c0d0703])
                (.branch 16
                (.leaf [
                  0x265c3b4d045d6c570c042804766d043e2f20580447656b6e04,
                  0x6801645002754c1c03])
                (.branch 115
                (.branch 57
                (.leaf [
                  0x4601660c022d5402265b5803])
                (.leaf [
                  0x31541f03184d26033c2d420c0407584637042a1b160d041c48665d04,
                  0x5b016c5702])
                )
                (.branch 31
                (.branch 77
                (.leaf [0x6865026c37020704665d04])
                (.leaf [
                  0x6c5861033b186e0304370776045b47265c041b502f3e046b0c5d6604,
                  0x4c01686502])
                )
                (.branch 88
                (.branch 71
                (.leaf [
                  0x54010c01181604032e401c03])
                (.leaf [
                  0x6e6854030464160348402e1c04655c6b70040c3c2d42042a181b3904,
                  0x4c011101])
                )
                (.branch 93
                (.branch 112
                (.leaf [
                  0x64015001420137012e0120011b01])
                (.branch 32
                (.leaf [
                  0x75016d014d0142013b0116010d01])
                (.leaf [
                  0x220d026a1126032f616403421b7516042e4c376d0450473e4d04,
                  0x76013b6e02])
                )
                )
                (.branch 46
                (.branch 110
                (.leaf [
                  0x75016a015b014601220116010401])
                (.branch 62
                (.leaf [
                  0x6c0118160268546b0304227503])
                (.branch 107
                (.leaf [0x5b50022246021b04751604])
                (.branch 27
                (.leaf [
                  0x76015b013b016a68700354224603])
                (.branch 112
                (.leaf [
                  0x6c0150015446022a1802040c02])
                (.leaf [
                  0x6c013b01686a022a1802544622030c65500376160475045b475c4d04])
                )
                )
                )
                )
                )
                (.branch 71
                (.branch 4
                (.leaf [
                  0x6c01540140013b0131012f011c01])
                (.branch 13
                (.leaf [
                  0x750154013b0137012f0128011901])
                (.leaf [
                  0x342f020c6657031916180331401c0a04077628370443756c2204,
                  0x54016d3b02])
                )
                )
                (.branch 102
                (.leaf [
                  0xa40022f262003503b3c2d046a6d4637041119162804705c4d3e04,
                  0x7601392a02])
                (.branch 22
                (.branch 38
                (.leaf [
                  0x6801226d020a5402503e6e3c04])
                (.leaf [
                  0x4f5e023c22026b6a686d040a54403104504d3e3b04200c656e04,
                  0x5c01432f02])
                )
                (.branch 106
                (.leaf [
                  0x574842032228022f1b6e0354314f40040c2a3c2d0418390d0404,
                  0x76015e3b02])
                (.branch 57
                (.leaf [
                  0x76686d03547540030c2d0a0311265b70042043616404464c4f2804,
                  0x2f015e1902])
                (.branch 64
                (.leaf [
                  0x3420026d686503115b50032a185c6b04073c0428042f0c1b6e04,
                  0x2d014d4c02])
                (.branch 40
                (.leaf [
                  0x706b68031c756103504818030d573443040c653e2f046e3b5c4d04,
                  0x64011b01])
                (.branch 47
                (.leaf [
                  0x6801486b025e4f3b03071c76033c22196c045c425754040a6d0d0404,
                  0x7501])
                (.branch 109
                (.leaf [
                  0x7013154023e206103192d420318484d5c0411263443043c2a0c1b04,
                  0x5701])
                (.branch 12
                (.leaf [
                  0x4801543722033b180276687003615b5e5c04191c4c4f044334463104,
                  0x6401])
                (.branch 67
                (.leaf [
                  0x4f01375e02652d50036b6854030a07193c045b4d5c70042a1b186e04])
                (.branch 92
                (.leaf [
                  0x68012001756c02502d0246314f030d1c4c030704190a043c37342204])
                (.branch 60
                (.leaf [
                  0x5e014801762002570d0254751c03264d6b036446115b0470614f4c04])
                (.branch 112
                (.leaf [
                  0x57012a016446021b6c02541c0a0350424803203734032d19180404])
                (.branch 27
                (.leaf [
                  0x680111016176020a5b0257486b03374c54033b5e644f042234314604])
                (.branch 79
                (.branch 42
                (.leaf [
                  0x68015b110242650220373403])
                (.branch 32
                (.leaf [
                  0x68012d01755b024807020d4202])
                (.leaf [
                  0x75013e014818023707022d2202115b026b686e65040d344203])
                )
                )
                (.branch 100
                (.leaf [
                  0x68013e0126012d6e0237074c030d5742031c75225404486b182a04])
                (.branch 13
                (.branch 107
                (.leaf [
                  0x500137017561022d1902463e02])
                (.leaf [
                  0x680148017561021911022d65024d3b260354374603203e6e5004])
                )
                (.branch 107
                (.leaf [
                  0x5e013e011c0a022d50024634312204073719040475614c5b04])
                (.branch 34
                (.leaf [
                  0x5e0118017668024c3e02484265030a070211265b033b6e504d04])
                (.branch 110
                (.leaf [
                  0x7501261102480402190a071c043746343104615e4c5b04])
                (.branch 55
                (.leaf [
                  0x680111010a017557023e61022d506503482a1c03263b4d1804])
                (.branch 72
                (.leaf [
                  0x75013b016854023e7602190a2d03261120035e5b614c04])
                (.branch 117
                (.leaf [
                  0x680111010746024d3b26036520503e04190a2d1804])
                (.branch 76
                (.leaf [
                  0x6c0168013b012a0131760265425003113426030a04182d04])
                (.branch 10
                (.leaf [
                  0x68012a01615e025765024676023411262004503b4d3e04])
                (.branch 80
                (.leaf [
                  0x68012a016c57021904024654022631340376611c0704])
                (.branch 38
                (.leaf [
                  0x6c01680146012a3e025742540304192d0376611c0704])
                (.branch 97
                (.leaf [
                  0x3b012a0168650254574203461134031904182d04])
                (.branch 25
                (.leaf [
                  0x5b013b01766802575402206502343146032a4d3e03])
                (.branch 52
                (.leaf [
                  0x65015e015468024d3e3b031c0776032d182a03])
                (.branch 118
                (.leaf [
                  0x6c0165015b11023b5e02544257032a182d03])
                (.branch 45
                (.leaf [
                  0x68015e0157014d013101074602203e021c115b03])
                (.leaf [
                  0x686502311c023b5e02201802070402544257035b1146032a4d3e03,
                  0x6c01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c2 :
    checkPm1HalfCert 121
      0x697df279b5b3cd7e92ed659b4b3490 9
      t_Table2Half_c2 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_121_chunk_2`. -/
theorem Table2Half_121_chunk_2 :
    ∃ c : NatCert, checkNatCert 121 pm1HalfDiffs250 pm1HalfMask250
      0x697df279b5b3cd7e92ed659b4b3490 9 c = true :=
  ⟨t_Table2Half_c2, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c2⟩

private def t_Table2Half_c3 : NatCert :=
  (.branch 115
    (.leaf [
      0x674d021f46022d0c028f897a8e040d2a1b1804])
    (.branch 145
      (.leaf [
        0x810175016b012d2a0c0364556776041b18100d04])
      (.branch 62
        (.leaf [
          0x8e017501680164012d01817c2203186b7a030d102e1f04])
        (.branch 71
          (.leaf [
            0x8201760118018e2e022267028f890c75041f100d8104])
          (.branch 103
            (.leaf [
              0x8901827a022e1f10036e0c8f6b042a2d1b1804])
            (.branch 110
              (.leaf [
                0x8e018101466402757a8903520d2e035510221f04])
              (.branch 31
                (.leaf [
                  0x76018f89027c6568034d501b0c047a185c6b04])
                (.branch 24
                (.leaf [
                  0x8e0176010c7502826865032e6452032246557c04])
                (.leaf [
                  0x7646557c042d1b0c8f046452504d040d81102204686b7a6504,
                  0x82015c012e8e0289752a03])
                ))))))))

private theorem ok_Table2Half_c3 :
    checkPm1HalfCert 149
      0x2c206146849b0102520c04000640489013000 9
      t_Table2Half_c3 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_3`. -/
theorem Table2Half_149_chunk_3 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x2c206146849b0102520c04000640489013000 9 c = true :=
  ⟨t_Table2Half_c3, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c3⟩

private def t_Table2Half_c4 : NatCert :=
  (.branch 66
    (.leaf [
      0x46018f68022a1889037f5e8e94048b6a7c6d04])
    (.branch 16
      (.leaf [
        0x5c012801890c028b7c6e03948f7a8e046d68656b04])
      (.branch 24
        (.leaf [
          0x5e010c018b680246372803258e7f9404656a7c6d04])
        (.branch 101
          (.leaf [
            0x8f012a015e81028b4694030a1990032516372804])
          (.branch 109
            (.leaf [
              0x89013c19025c7a8f0325164839040c2d2a1b04])
            (.branch 143
              (.leaf [
                0x8b012a017f5e024846020a196a7c043725162804])
              (.leaf [
                0x487a6b890416253728045c8e7f94046e1b392a04198b6a7c04,
                0x68014601815e90033c0c2d0a04])))))))

private theorem ok_Table2Half_c4 :
    checkPm1HalfCert 149
      0x11ca0294006d2050000144128025200b411400 9
      t_Table2Half_c4 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_4`. -/
theorem Table2Half_149_chunk_4 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x11ca0294006d2050000144128025200b411400 9 c = true :=
  ⟨t_Table2Half_c4, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c4⟩

private def t_Table2Half_c5 : NatCert :=
  (.branch 32
    (.leaf [
      0x5b01544f02484257033c2a395d04132d0a1004])
    (.branch 87
      (.leaf [
        0x7f013c01739491032d2a1b47045b820a1004])
      (.branch 10
        (.leaf [
          0x7f4c25038f6e1b0348897a036b472a3904])
        (.branch 16
          (.leaf [
            0x947a026e0c023d2b024c4791035d898f6b04])
          (.branch 93
            (.leaf [
              0x947f023d1f82036e471b42042e4c739104])
            (.branch 66
              (.leaf [
                0x734f022a18130394918f89045b7f4c8204])
              (.branch 42
                (.leaf [
                  0x5b0154012e01948f027a827f9104734f3d4c04])
                (.leaf [
                  0x5b7f9182042b4f3d4c0418897a6b04391f2e25043c1b6e4704,
                  0x48019473020c8f02542d1303]))))))))

private theorem ok_Table2Half_c5 :
    checkPm1HalfCert 149
      0x128204840848002890918432006c2189091400 9
      t_Table2Half_c5 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_5`. -/
theorem Table2Half_149_chunk_5 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x128204840848002890918432006c2189091400 9 c = true :=
  ⟨t_Table2Half_c5, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c5⟩

private def t_Table2Half_c6 : NatCert :=
  (.branch 93
    (.leaf [0x8b0137017f8e021b264d03421f0d1604])
    (.branch 22
      (.leaf [
        0x8b017a0154014d013c8f02265831030c89846604])
      (.branch 57
        (.leaf [
          0x8e016601468b022d5402260c89037f5b584904])
        (.branch 102
          (.leaf [
            0x930126014637022b8b024d7f8e033c2d2a1f04])
          (.branch 147
            (.leaf [
              0x7a0146013c37022b2d024d26580357898f1804])
            (.branch 43
              (.leaf [
                0x897a024d0c021f7f02463758033c8f1b1804])
              (.branch 13
                (.leaf [
                  0x8b0148013c2d02264d0254374946048f8e7a8904])
                (.branch 27
                (.leaf [
                  0x37018e8b02575489037f5b584904481f314604])
                (.leaf [
                  0x26184d03842a07031c1f5431046c0c2d3c047f495b5804897a574804,
                  0x8f8e02468b02423702])
                ))))))))

private theorem ok_Table2Half_c6 :
    checkPm1HalfCert 149
      0x8ca10840010402990234412822c4099403080 9
      t_Table2Half_c6 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_6`. -/
theorem Table2Half_149_chunk_6 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x8ca10840010402990234412822c4099403080 9 c = true :=
  ⟨t_Table2Half_c6, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c6⟩

private def t_Table2Half_c7 : NatCert :=
  (.branch 145
    (.leaf [0x6b0164015855023c1b0c7b041810136604])
    (.branch 136
      (.leaf [
        0x68014d3b0213466d030c8f66037b3c1b1804])
      (.branch 62
        (.leaf [
          0x93017b37026b687a66041f646d031810139004])
        (.branch 24
          (.leaf [
            0x6401583702930c02477f021f435546046865826d04])
          (.branch 100
            (.leaf [
              0x9301890158013c3710037a6b687f041b6e0c8f04])
            (.branch 27
              (.leaf [
                0x8901821f02583790033b43554604686b7f6d04])
              (.branch 130
                (.leaf [
                  0x930189015c013c47025855463b04668f0c7b04])
                (.branch 59
                (.leaf [
                  0x2f01931f026847650337139010048f7b0c6604])
                (.branch 101
                (.leaf [
                  0x4d018f7b02931f9003554358033713104604])
                (.branch 88
                (.leaf [
                  0x89015c4702931f10030c6e3c037a688f6b04])
                (.branch 143
                (.leaf [
                  0x930155016d3713034d477f0346431f1004])
                (.branch 16
                (.leaf [
                  0x68015c017b0c02506d022f897a034d476e6b04])
                (.leaf [
                  0x3c130255431f0368897a66042f506e0c043790466d046b5c4d4704,
                  0x7b01937f02])
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c7 :
    checkPm1HalfCert 149
      0xb83048c006970112120c85880800089091000 9
      t_Table2Half_c7 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_7`. -/
theorem Table2Half_149_chunk_7 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0xb83048c006970112120c85880800089091000 9 c = true :=
  ⟨t_Table2Half_c7, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c7⟩

private def t_Table2Half_c8 : NatCert :=
  (.branch 57
    (.leaf [
      0x5501896802903d022d0c02619182037685648b04])
    (.branch 110
      (.leaf [
        0x900184017a890255641f0361071c3d040d10312e04])
      (.branch 27
        (.leaf [
          0x5501918902766b023d612e038582688b041f90316404])
        (.branch 130
          (.leaf [
            0x8901765502425c021c2e023c2d8f18040d070c2a04])
          (.branch 46
            (.leaf [
              0x8f018b8576030c504d0365897a68042a185c6b04])
            (.leaf [
              0x2a186b5c04901f100d047a89689104500c2d3c044d64857604,
              0x8f84026542028b5531033d1c610704]))))))

private theorem ok_Table2Half_c8 :
    checkPm1HalfCert 149
      0x38a3404404932102120043202640099013080 9
      t_Table2Half_c8 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_8`. -/
theorem Table2Half_149_chunk_8 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x38a3404404932102120043202640099013080 9 c = true :=
  ⟨t_Table2Half_c8, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c8⟩

end ForbiddenDifferences
