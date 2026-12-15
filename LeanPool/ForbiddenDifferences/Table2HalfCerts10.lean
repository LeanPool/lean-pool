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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 10)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c48 : NatCert :=
  (.branch 87
    (.branch 232
      (.leaf [0xec018401cdbb028164023c2d2a1b04])
      (.branch 238
        (.leaf [0x3c01d3a702848179032d2a1b1004])
        (.branch 169
          (.leaf [
            0xe50181012d019dd30284c5bc031b3cec2a04])
          (.leaf [
            0xec3cbc03e5268503cda4c5950464817976042d2a1b1004a7d9cad304,
            0x8401bb9d021ced02]))))
    (.branch 123
      (.branch 238
        (.leaf [0xa101e1cf022bd3023910420d04])
        (.branch 205
          (.leaf [0xd901423902e5e3260385e80d2b04])
          (.branch 13
            (.leaf [
              0xe301b6a1029d260255e102aab9cb6b04])
            (.branch 211
              (.leaf [
                0xcf01a90155016be30213bb023942341004])
              (.branch 52
                (.leaf [
                  0xb901a9a1aa03e8e3e503cbcab66b04])
                (.leaf [
                  0xa9aa02e3cfe103b6b96b39049d13161004a1bbd9ca04852b26e804,
                  0x55014201e5cb02]))))))
      (.branch 102
        (.branch 232
          (.leaf [
            0xcdbb02815502a12d7e033c2a39e104])
          (.branch 217
            (.leaf [
              0xcd9d02e585023c3902817e55032d2a1603])
            (.branch 238
              (.leaf [
                0xd3ce022da102e1393c2a0481797e2b04])
              (.branch 211
                (.leaf [
                  0xbb01390195a9a4032d2a3c037655817e04])
                (.leaf [
                  0xcecbe526043c2a39e104d4b68195047976162b04a4a1bbcd04,
                  0x9d0155012d7e02caa98503])))))
        (.branch 108
          (.branch 211
            (.leaf [
              0xee014201da845403c0bba976042a181003])
            (.branch 238
              (.leaf [
                0xe101a701790118c002425402842a251004])
              (.branch 169
                (.leaf [
                  0x1801e5b9029d2502d45442032abc84da04])
                (.branch 232
                (.leaf [
                  0xe101bb0142540218c002cdb9aa03842a2503])
                (.leaf [
                  0xd44254039d7926031ced7603bcb9aada04a7bbcad9042a84251004,
                  0xe1cd02e5850218c002])
                ))))
          (.branch 203
            (.branch 37
              (.leaf [
                0xe301a10179014fe1cf03de0dbba904])
              (.branch 207
                (.leaf [
                  0x3c012b01a9a1025564023a131603])
                (.branch 22
                (.leaf [
                  0xe301a9017ea1023ce102584f845d04])
                (.branch 52
                (.leaf [
                  0xe301a12a02dea91c03764fed8404])
                (.branch 132
                (.leaf [
                  0x9d011c01423c026455e103bb49a903])
                (.branch 169
                (.leaf [
                  0xe3019d017e5502422b023c132a5d04])
                (.branch 43
                (.leaf [
                  0xe301a10158bb02e16455033c101303])
                (.leaf [
                  0x1c5d02e1103c2a04bb9dde037964557e0449584f3a0485760d1304,
                  0xed01e301a14202])
                )
                )
                )
                )
                )))
            (.branch 207
              (.branch 238
                (.leaf [
                  0x5401d3a1a70339253a2b043c0c1b2d04])
                (.branch 167
                (.leaf [
                  0xe5016b016455023c39023a2b26032d13162504])
                (.branch 211
                (.leaf [
                  0x55011301a9a4026b3902989554030c2d3c1b04])
                (.branch 57
                (.leaf [
                  0xe5010c0164550295e82603542d1303d9a9a1a404])
                (.leaf [
                  0x6425161304aaa9a4a1043a2b26e8040c3c1b2d04d9bcb69504,
                  0xe501550198b902c56b5403])
                )
                )
                ))
              (.branch 93
                (.branch 238
                (.leaf [
                  0xe1d302b17902f275de03100d1b4204])
                (.branch 169
                (.leaf [
                  0xf201e501c501b9ec029d16d3039842751b04])
                (.branch 211
                (.leaf [
                  0xec01b101a4019801100176bb02751bf24204])
                (.branch 22
                (.leaf [
                  0xf201e501e1ca02c5ec02aab9a403d9269803])
                (.branch 237
                (.leaf [
                  0xa4019d0164e102852602c542b103b9aa98cd04])
                (.branch 152
                (.leaf [
                  0xe501b1016401c5a402107902ecdee10385760de804])
                (.branch 232
                (.leaf [
                  0xbb01b101aa01f2ecde03cd64e103421b75b904])
                (.branch 222
                (.leaf [
                  0xc5b102e52602101b0276647903cdaaa4b904])
                (.leaf [
                  0xf2ec7503b142c5039d7926031b10e103bb85760d04aacda4b904,
                  0xe5016401d9ca02])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 238
                (.branch 132
                (.leaf [
                  0xf201e1d302422d3c0318c048b104])
                (.branch 66
                (.leaf [
                  0xd3017e0118012aa702587902c04fe103])
                (.branch 126
                (.leaf [
                  0xd3015801c0ce02544f023c2a181004])
                (.branch 42
                (.leaf [
                  0xded302cec00281795803544f3a03])
                (.branch 192
                (.leaf [
                  0xa101580154a702792bd3033c0c2d03])
                (.leaf [
                  0x7958810348a7a103544fe1030d3918100475ce0c1b0425b13a2b04,
                  0xf2013c2d02d3de02])
                )
                )
                )
                )
                )
                (.branch 126
                (.branch 232
                (.leaf [
                  0x5801ecc002544202cdbbb9033c2a181304])
                (.branch 197
                (.leaf [
                  0xe501bb85023cb90258a94f2604109d161304])
                (.branch 19
                (.leaf [
                  0xec01d3014201e3daa403a94f26036bcebcb904])
                (.branch 107
                (.leaf [
                  0xe55802ec3c0216d302d9a4bb03c0104fa904])
                (.leaf [
                  0xd3cd9d0385cabb03e5e3daa40458a94f26043cbcb9ce042a18161004,
                  0xd901ecc002544202])
                )
                )
                )
                )
                (.branch 22
                (.branch 167
                (.leaf [
                  0x3c01e55802d46be326044fe1c08104])
                (.branch 188
                (.leaf [
                  0xc001a10154e102a481d4035826a94f04])
                (.branch 129
                (.leaf [
                  0xec01e5015401d9caa9a1046b0cce2604])
                (.leaf [
                  0xe1c0a94f04aaa495b904d9ca98a104d4c5b6da0426e30cce04,
                  0xe501ec3c02845802f26b5403])
                )
                )
                )
                (.branch 132
                (.branch 169
                (.leaf [
                  0xe501f2ec029dd302553402182d3c03d46b484204])
                (.leaf [
                  0xc0bb490326f2ec03ca1ce8d304aa48186b04d9d495a404b19de13404,
                  0xe501cd645503423c2d03])
                )
                (.branch 177
                (.branch 161
                (.leaf [
                  0x953c0276645503492602100de803de1ced5404])
                (.branch 237
                (.leaf [
                  0xa4016b013c2d024926026455cd03a7aa989504])
                (.branch 167
                (.leaf [
                  0xde016b016455cd03e54926033c2d10031c0d7603])
                (.branch 202
                (.leaf [
                  0xa40176645503aa755403e5264903ec3c1b2d04])
                (.branch 84
                (.leaf [
                  0xa40164cd02ec3c1b03e8e5d32604bbd9760d04])
                (.leaf [
                  0x105502e52649033c2dec1b046be876039895aacd04d91c0dd304,
                  0x6401de7502a4bb02])
                )
                )
                )
                )
                )
                (.branch 211
                (.branch 192
                (.leaf [
                  0xa4015855026b2a02989554033c2d0c4204])
                (.leaf [
                  0xe38195a404554f765804f298755404482ada18041b3c104204,
                  0xa9016b3902bb133403ec2d0c03])
                )
                (.branch 66
                (.branch 169
                (.leaf [
                  0xec019d0155012a181303e5e3bcda04])
                (.branch 19
                (.leaf [
                  0xed01aa01e3e102795502a7dabcec044f26e803])
                (.leaf [
                  0x1c8502ece3e1c004a72abcda0479495826046455764f04edcad9e804,
                  0xe501aa1802bb9dcd03])
                )
                )
                (.branch 192
                (.branch 202
                (.leaf [
                  0xa40164013cb9025455022b26e5032a0caa2d04])
                (.branch 232
                (.leaf [
                  0x64015801b93c02545502a198cd032a0c2daa04])
                (.leaf [
                  0x85645503795826032d3c0cb904541ced2b04a12ab66b049598a7aa04,
                  0xe501d9bc02cda402])
                )
                )
                (.branch 217
                (.branch 37
                (.leaf [
                  0x5401e5b902f2e3810318aa6b0375ec1b0c04])
                (.branch 42
                (.leaf [
                  0xe301b90185019dcd0258e50254493a0381645503])
                (.branch 185
                (.leaf [
                  0xf2e3029d58021810028564550354493a03])
                (.leaf [
                  0x85e5028164550375ec0cf2043a4958034839aa6b041b3c181004,
                  0xe301cd9d02542d02])
                )
                )
                )
                (.branch 232
                (.branch 19
                (.leaf [
                  0xf2a102558102ecde39e1040cb9aa9804])
                (.branch 42
                (.leaf [
                  0xde5402cdb9980381645503584934bb04])
                (.leaf [
                  0x2deca1033c188103e154de034839b9aa046455253404981b0c7504,
                  0xf201cd015849bb03])
                )
                )
                (.branch 42
                (.leaf [
                  0x64347903543aed039dbbcd9804554f768504d4a4958104264958a904,
                  0xe301cade02b9e5ce03])
                (.branch 129
                (.leaf [
                  0xec0cce2604751ba7a104541cedde043948bc6b043a34251304,
                  0xe5012d01cd9d0285caa9bb04])
                (.branch 19
                (.branch 236
                (.leaf [
                  0x9801d46b02554f022b7902aaa9a49504])
                (.branch 107
                (.leaf [
                  0xa4015501edde2b0398a79503e14fa903])
                (.leaf [
                  0xa9a1024f2bed0339e1de03ce980c260495a4c5d404bcb9aaa704,
                  0xf2e302795502b6da02])
                )
                )
                (.branch 38
                (.leaf [
                  0xbc48c503ed0d7603a1b6cabb043c39e11004a7daaab904de1c755404,
                  0xa42d026455cd03])
                (.branch 57
                (.branch 169
                (.leaf [
                  0x9d015501e5e302542dda0375f2ce0c04])
                (.branch 118
                (.leaf [
                  0x49012d5402cdcaa103e3daa49504ce0cf2a704])
                (.leaf [
                  0x495879032d5402daa4e3e5048564554f04cda1cabb040c75f2a704,
                  0xed01ce019d9502])
                )
                )
                (.branch 84
                (.leaf [
                  0x9d79765804183c1b03cda4a10385643425040cbcceb9040dcaa9bb04,
                  0xec01e50148e302])
                (.branch 169
                (.branch 206
                (.leaf [
                  0xb60155012dda18039d342b2504])
                (.branch 218
                (.leaf [
                  0x5501f298750c049d2b253404])
                (.leaf [
                  0x2d01f2d475033cbc0218b698039d2b342504e3c56b4804b9ec1b0c04,
                  0xe5015501])
                )
                )
                (.branch 72
                (.leaf [
                  0x79645503de75f20398b695cd04850dbbca042dec1b0c044f9d765804,
                  0x3c01e5a402])
                (.branch 27
                (.leaf [
                  0x7964024f492b03cdaa95a404bcc56bca0455257685043a349d5804,
                  0xe501d401debb02])
                (.branch 202
                (.leaf [
                  0xec3c02d4f2e30364554f760449343a2b042d18a4da04b9ce0c7504,
                  0xe501aa019d01])
                (.branch 117
                (.leaf [
                  0x2d3c024f9d3a03e3c5bc6b04bb0d8503a49518da0455cd251004,
                  0xe501e101796402])
                (.branch 107
                (.leaf [
                  0xec3c2d03debb580395a7a403554f10e1041c2b0ded04493a342504,
                  0xe50198016401])
                (.branch 187
                (.leaf [
                  0x7901e14f645504d4c595da04251c3a2b04f20ccee30418102d3c04,
                  0xec01e501aa01])
                (.branch 37
                (.leaf [
                  0xe14f02180dde03aace0c03a1b6c5ec0495a4d4e30498b9bca704,
                  0xf2017901e5da02])
                (.branch 236
                (.leaf [
                  0x9d10cd03e54958031c850d0318aa9895046455764f042b3a793404,
                  0xd4a402])
                (.branch 149
                (.branch 43
                (.leaf [
                  0xa10164015801ce0cf20310e15503])
                (.leaf [
                  0xa1012d1002ce0cf20358e502493a793404851cde0d047664554f04,
                  0xed01e101])
                )
                (.branch 43
                (.leaf [
                  0xf2e3d403aa18da033cb9ce0310e155cd04a1c5b6a4040cbca79804,
                  0x64015801])
                (.branch 164
                (.leaf [
                  0x64014901e1109d03ed1c0dde043ccebc0c045585764f043a58793404,
                  0x9801])
                (.branch 12
                (.leaf [
                  0xa101ed1c0285e502da18c5b6045849793a04cd109d34046455764f04,
                  0xe101])
                (.branch 52
                (.leaf [
                  0xf2de02e5cee303764f1ced04b6a1c5d404aa2d18da04b998a7bc04])
                (.leaf [
                  0xc5b6a1cd043c2d18da04851c0dde04b9bca798046455764f04,
                  0xaa01ede502e19d1003f2d4e3ce0449583a7904])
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

private theorem ok_Table2Half_c48 :
    checkPm1HalfCert 244
      0x4712a4618ec211a420692212000324a60185021b0830416102c6019493000 10
      t_Table2Half_c48 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_48`. -/
theorem Table2Half_244_chunk_48 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4712a4618ec211a420692212000324a60185021b0830416102c6019493000 10 c = true :=
  ⟨t_Table2Half_c48, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c48⟩

private def t_Table2Half_c49 : NatCert :=
  (.branch 214
    (.leaf [
      0xbb014037029f2d3c031194ee03392ab63e04])
    (.branch 238
      (.leaf [
        0xce01b5a6026db2029f2da103e1392a3c04])
      (.branch 164
        (.leaf [
          0xdf6d02ce1102b53e94033c392ae10440853703])
        (.branch 148
          (.leaf [
            0xd4ce024037022da102d0cdb6cb04e13c2a3904])
          (.leaf [
            0xe5376ddf04e1392a3c04a3b5a6850440b23e3b04cdd0cbb604,
            0xbb01d4950211ce022d9fa103])))))

private theorem ok_Table2Half_c49 :
    checkPm1HalfCert 244
      0x4022805168000864005a8030002000002000000000015a80240000020000 9
      t_Table2Half_c49 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_49`. -/
theorem Table2Half_244_chunk_49 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4022805168000864005a8030002000002000000000015a80240000020000 9 c = true :=
  ⟨t_Table2Half_c49, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c49⟩

private def t_Table2Half_c50 : NatCert :=
  (.branch 148
    (.leaf [0x4c01e3e102424002a12a5d033713043c04])
    (.branch 13
      (.leaf [
        0xa3a102372502e1614f03e3893b033c8f5d03])
      (.branch 187
        (.leaf [
          0xe301a3014f0142013ce102375e40032a251c5d04])
        (.branch 28
          (.leaf [
            0xe3018f015ee10242a102b2893b03d537043c04])
          (.branch 94
            (.leaf [
              0xe3013101b5b20242a102a68f89032a25223c04])
            (.branch 34
              (.leaf [
                0xe3014201a15d02b24f3b034cb5de03a6a38f8904])
              (.branch 93
                (.leaf [
                  0xe101423702b5a385033bb26d034ca661de04])
                (.branch 178
                (.leaf [
                  0x85014201e3e1024ca6022aa1023c31133704])
                (.leaf [
                  0x8f89026d4f3b03e12a3c0385b5a6a304403161de042504133704,
                  0x4c01e3d502a14202])
                ))))))))

private theorem ok_Table2Half_c50 :
    checkPm1HalfCert 244
      0xa402000000824004a0010822000002002600090051882042410082010 9
      t_Table2Half_c50 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_50`. -/
theorem Table2Half_244_chunk_50 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0xa402000000824004a0010822000002002600090051882042410082010 9 c = true :=
  ⟨t_Table2Half_c50, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c50⟩

private def t_Table2Half_c51 : NatCert :=
  (.branch 182
    (.leaf [
      0xe501aa893b033137022d0c043c041c85d603])
    (.branch 185
      (.leaf [
        0x8f6c02853b022aa13e0354311c0304df3703])
      (.branch 238
        (.leaf [
          0x896c02d60402425402a72aa103b43c2d0c04])
        (.branch 152
          (.leaf [
            0xa43b023731022a1c022d04b43c04e5df85d604])
          (.branch 60
            (.leaf [
              0xe5011c1102cda4a10385dfd0d60454a789aa04])
            (.branch 170
              (.leaf [
                0x6c014201311c02e56885033ed08f0304b43703])
              (.branch 137
                (.leaf [
                  0x9501d085022d4202311c0204b43703a1e5a4d604])
                (.branch 208
                (.leaf [
                  0x6c01680142a1023b9502311c54032ab40c2d04])
                (.branch 214
                (.leaf [
                  0x6c011101a768023e8f02423754032ab42d0c04])
                (.branch 12
                (.leaf [
                  0xa1016801311c5403953ba4cd04e58537df04])
                (.branch 45
                (.leaf [
                  0x68013e01cd3102111c02bc95a7033785e5df04])
                (.leaf [
                  0x4018f6c021c1102e5df688504a72a3ea1043154b43704cd3ba49504,
                  0xbc014201])
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c51 :
    checkPm1HalfCert 244
      0x402080412000125004920120822000001100001000045882240010021010 9
      t_Table2Half_c51 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_51`. -/
theorem Table2Half_244_chunk_51 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x402080412000125004920120822000001100001000045882240010021010 9 c = true :=
  ⟨t_Table2Half_c51, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c51⟩

private def t_Table2Half_c52 : NatCert :=
  (.branch 187
    (.leaf [
      0xe501e101d401a3d602b442540325111c03daaa182a04])
    (.branch 214
      (.leaf [
        0xc9011801ee68025442b403251194033e2aa7da04])
      (.branch 238
        (.leaf [
          0xe101a7014c01182a02425402b2042503a6b5c9b404])
        (.branch 148
          (.leaf [
            0xcd014c01d442022ae102bcd0b9030418b403aaa7da5404])
          (.branch 223
            (.leaf [
              0xb9014c012a1802544202b23b3e03a3111c03a6b5c9b404])
            (.branch 178
              (.leaf [
                0xa601d442022a1802118502e131cd03dabcb903544c1c03])
              (.branch 181
                (.branch 185
                (.leaf [
                  0xd43b022a2502315402041802])
                (.leaf [
                  0xbc0168013b0111d00231cd02d4425403042502182ada03])
                )
                (.branch 84
                (.leaf [
                  0xcd01c9012a013e3b02a3a602041802e5bcb9d00425118503])
                (.branch 185
                (.leaf [
                  0x3101d4c90204e1023e3b02254c02182a02a3a6851c04])
                (.branch 42
                (.leaf [
                  0x68013b0111014ce50231cd02d442c90304d002a3a68503])
                (.branch 133
                (.leaf [
                  0xd442024c3e02e1cd31031804b403bcaaa7da04])
                (.branch 166
                (.leaf [
                  0xbc016801d44202e131023e3b0211250204d00218aada03])
                (.branch 218
                (.leaf [
                  0xa3014c013b01d00402c942b403e1cd310325111c03])
                (.branch 208
                (.leaf [
                  0xe101d4016801a33102aa183b03c942b403254c1c03])
                (.leaf [
                  0xe5bc02a76802d4c94203a331023e4c02cdaa3b031804b40325111c03,
                  0xe101])
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c52 :
    checkPm1HalfCert 244
      0x4022845122001a3404c80010002000000100001010044802042011020010 9
      t_Table2Half_c52 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_52`. -/
theorem Table2Half_244_chunk_52 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4022845122001a3404c80010002000000100001010044802042011020010 9 c = true :=
  ⟨t_Table2Half_c52, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c52⟩

private def t_Table2Half_c53 : NatCert :=
  (.branch 34
    (.leaf [
      0xe501de01c595021bc9024fd65e4c04a4a1b64204])
    (.branch 19
      (.leaf [
        0xc901a101950140b402e139de034f4cd603a4c5b64204])
      (.branch 55
        (.leaf [
          0xd695022d1b02614fe103c5b6a4a1049f0dde1c04])
        (.branch 222
          (.leaf [
            0xee01b4014f012501a1e50295c5b6a4041b3c042d04])
          (.branch 4
            (.leaf [
              0xa10195013101c985024ce502c5b6a44204611c40ee04])
            (.branch 28
              (.leaf [
                0xe101c59502e5d05e03d5b42d3c04b6a1a44204])
              (.branch 66
                (.leaf [
                  0xe501d501e131029f4c02ee85d061046d4fd65e04])
                (.branch 94
                (.leaf [
                  0xee01a101250139310295a4c5b604c92d1b3c04])
                (.branch 159
                (.leaf [
                  0xc9012501e5d6d003391b0295eec503614fe13104])
                (.leaf [
                  0xe1613103d5253903e585400d04b6a4d0ee04b42d3c1b044c6d4fd604,
                  0xc901a10195c502])
                )
                ))))))))

private theorem ok_Table2Half_c53 :
    checkPm1HalfCert 244
      0x402240610220005000128020002000002002400090051282202418082010 9
      t_Table2Half_c53 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_53`. -/
theorem Table2Half_244_chunk_53 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x402240610220005000128020002000002002400090051282202418082010 9 c = true :=
  ⟨t_Table2Half_c53, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c53⟩

private def t_Table2Half_c54 : NatCert :=
  (.branch 213
    (.leaf [
      0xe5013101e16d02aa0cce0385403b03c9a64c1c04])
    (.branch 28
      (.leaf [
        0xf201e101375e02e5cee303b2aa3b032d0c3c0404])
      (.branch 94
        (.leaf [
          0xf201a601b2aa023148023c2d222504e3ce0cc904])
        (.branch 133
          (.leaf [
            0xb201f2e30231e1024c6d02aace48032d0c3c0404])
          (.branch 109
            (.leaf [
              0xf201aa01a661023c252d0348403103e3cec90c04])
            (.branch 49
              (.leaf [
                0xf201e5a64c03aa2d3b032504b203e3ce0cc904])
              (.branch 178
                (.leaf [
                  0xe14802a64c3703f20ccee3042d13223c04])
                (.branch 4
                (.leaf [
                  0xe501aace02a39402614002f2e33b034ca6c9de04])
                (.branch 222
                (.leaf [
                  0xa3014f01e5370248ce023b2daa033c22251304])
                (.branch 34
                (.leaf [
                  0xf201a301aa48024f3b02e5a64cd604c90ce3ce04])
                (.branch 201
                (.leaf [
                  0xaa01e16102a3d602254802e50d13033b4f4003])
                (.leaf [
                  0x946102aa4802a3d602f2e30cce042d25133c04404f3b034ca60de504,
                  0xe1013701])
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c54 :
    checkPm1HalfCert 244
      0x4002a40604200000404480010002000002002400091011882202410083010 9
      t_Table2Half_c54 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_54`. -/
theorem Table2Half_244_chunk_54 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4002a40604200000404480010002000002002400091011882202410083010 9 c = true :=
  ⟨t_Table2Half_c54, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c54⟩

private def t_Table2Half_c55 : NatCert :=
  (.branch 152
    (.leaf [
      0x2a01e58502c94c02c5a43b03e1df6d0331401c03])
    (.branch 238
      (.leaf [
        0xce016d01544c022ae102b5a6a1a704c90c425704])
      (.branch 167
        (.leaf [
          0xc9018f013b01e13102e54c6d034042570311851c03])
        (.branch 170
          (.leaf [
            0x4201e13102686d02c53e8f03e5854003c9a64c1c04])
          (.branch 229
            (.leaf [
              0x3b01e13102c95702111c023e2a0c03c595425404])
            (.branch 197
              (.leaf [
                0xe101c901680111014031024c6d02b90c5703b5a6851c04])
              (.branch 28
                (.leaf [
                  0xe101bc01a1013b3e0268df02b942a49504ce570c8f04])
                (.branch 87
                (.leaf [
                  0xbc016d0131011101b5a6023e2a02a4953b03df688503])
                (.branch 12
                (.leaf [
                  0xe101a1018501a4953b034cb5a60368df6d0340315403])
                (.branch 66
                (.leaf [
                  0xbc0131011101a68f026d3b022ae102b54c3e03df688503])
                (.branch 133
                (.leaf [
                  0xce016d4c022abc02a495b903e13154033ea18f03])
                (.leaf [
                  0x8f014054310311b9ce03df6d6803c9b5a64c043ba495032aa13e03,
                  0xe101bc01])
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c55 :
    checkPm1HalfCert 244
      0x402280004220122004d20120802000002100009010054802040010021000 9
      t_Table2Half_c55 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_55`. -/
theorem Table2Half_244_chunk_55 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x402280004220122004d20120802000002100009010054802040010021000 9 c = true :=
  ⟨t_Table2Half_c55, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c55⟩

private def t_Table2Half_c56 : NatCert :=
  (.branch 4
    (.leaf [0x5401a12aa703de4cb5a604cec942f204])
    (.branch 222
      (.leaf [
        0x4f012501ceb402a1a7485d041b3c2d2a04])
      (.branch 87
        (.leaf [
          0x2a01d6b2029f5e6d03a6b5a7031b3c2db404])
        (.branch 27
          (.leaf [
            0xb2015401a6b5029f6d025d4825035e4fd64c04])
          (.leaf [
            0xc9b4b5b204f29fa1a7046d5e0d4c0475ce0c42043c2d5d2a04,
            0x2501d6a60218483903544fe103])))))

private theorem ok_Table2Half_c56 :
    checkPm1HalfCert 244
      0x4000240404200003400c28000000000202000609091041200242009003010 9
      t_Table2Half_c56 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_56`. -/
theorem Table2Half_244_chunk_56 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4000240404200003400c28000000000202000609091041200242009003010 9 c = true :=
  ⟨t_Table2Half_c56, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c56⟩

private def t_Table2Half_c57 : NatCert :=
  (.branch 60
    (.leaf [
      0xe501d401cd014f01aa4802a3119803a7c5a4a104])
    (.branch 218
      (.leaf [
        0xa101ceb4024f3b0225cd02a31198031337220404])
      (.branch 161
        (.leaf [
          0x950168012511024f3b02ceb4bcb9041337220404])
        (.branch 185
          (.leaf [
            0xd401372202a38f024f3b022a3ec5032513045d04])
          (.branch 93
            (.leaf [
              0xe501c5011b3e02b4223703aacda43b04a3119803])
            (.branch 206
              (.leaf [
                0xa30168014f013e2a02370402a4953b032522132d04])
              (.branch 42
                (.leaf [
                  0xd4014f011101e56802370402cda43b0398a3958f04])
                (.branch 143
                (.leaf [
                  0xcd011101b437024f3b02bca748aa042225130404])
                (.branch 19
                (.leaf [
                  0xd401b401a30168014f013e01bcaaa79804c53ba49504])
                (.branch 149
                (.leaf [
                  0x4f0148011101e56802b437023e1b022d25220404])
                (.branch 152
                (.leaf [
                  0xe5014f014801b43702d4c5a43b042d25220404])
                (.branch 164
                (.leaf [
                  0xb40168014f01110148bc023e1b022537220404])
                (.branch 4
                (.leaf [
                  0xd401cd01e56802a31102bca7aa033e3bc503])
                (.branch 59
                (.leaf [
                  0xe56802b41b02a31102bc48a70337222503])
                (.branch 167
                (.leaf [
                  0xe501d401cd014f01a31102b437022d222503])
                (.branch 37
                (.leaf [
                  0xb401a3014f01d4c502e568023e1b02aabc02])
                (.branch 170
                (.leaf [
                  0xa3014f01d4c502e568021b3e02b4223703])
                (.leaf [
                  0xd401cd0168014f013e1b02a3110237e502bc48c5032d22b403])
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

private theorem ok_Table2Half_c57 :
    checkPm1HalfCert 244
      0x20041060201210049a01208000000001002000810058802424080a0010 9
      t_Table2Half_c57 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_57`. -/
theorem Table2Half_244_chunk_57 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x20041060201210049a01208000000001002000810058802424080a0010 9 c = true :=
  ⟨t_Table2Half_c57, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c57⟩

private def t_Table2Half_c58 : NatCert :=
  (.branch 152
    (.leaf [
      0xe10194014cd602dac5d4a404ecb4c903404f3b03])
    (.branch 164
      (.leaf [
        0xe101c901689402bc3902404f024cb53e03ceb40cec04])
      (.branch 167
        (.leaf [
          0xe3e102a394024cd602d4398f03b442c903404f3b03])
        (.branch 143
          (.leaf [
            0xb54c02ece3e103403b4f0342b4c903bcb9aad604])
          (.branch 214
            (.leaf [
              0xf201da01946802b440420339c53e03c90ce3ec04])
            (.branch 236
              (.leaf [
                0xaa016801a340024ca6b503d44295034f3b94b204])
              (.branch 59
                (.leaf [
                  0xe101bc01a3a10268dab903c94ca6b50442ce0cb404])
                (.branch 66
                (.leaf [
                  0x6801e3e102b24f024c3e02aabcda03a6a394b504])
                (.branch 62
                (.leaf [
                  0xd401e14f0268f202a39502b4a6c903aab9bcce04])
                (.branch 188
                (.leaf [
                  0xe1016801d4a1024cc902b2404f03a394a6b504])
                (.branch 201
                (.leaf [
                  0xe1016801a3a1024f4002c53902b9aada9504])
                (.branch 149
                (.leaf [
                  0xa101e1390268f202404f024ca6b503ce0cb403])
                (.leaf [
                  0x4c01e1390268f202b2404f03e3dac5d404aab90cce0494a3a6b504,
                  0xb401a101])
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c58 :
    checkPm1HalfCert 244
      0x4100a04504220123404da0130800000000100000090054a00000000001000 9
      t_Table2Half_c58 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_58`. -/
theorem Table2Half_244_chunk_58 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4100a04504220123404da0130800000000100000090054a00000000001000 9 c = true :=
  ⟨t_Table2Half_c58, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c58⟩

private def t_Table2Half_c59 : NatCert :=
  (.branch 34
    (.leaf [
      0xe501ecc9025d48da034fd65e4c04c53ba4d404])
    (.branch 94
      (.leaf [
        0xdf01a401ecc902311c02252a3c2d0448d4c5da04])
      (.branch 28
        (.leaf [
          0xe101daec0237e5df033ba4d4c50404b42d3c04])
        (.branch 4
          (.leaf [
            0xe501d4a402c94c0261319403ec2ac5da0440853b03])
          (.branch 49
            (.leaf [
              0xe501c9012585029f6d4c03d4c5a43b04ecda2a2d04])
            (.branch 133
              (.leaf [
                0xe101c5a4024c6d02b4ec025dd44803da2d3c2a04])
              (.branch 60
                (.leaf [
                  0xdf014001a4d602614c4f0348c5d403946d0de504])
                (.leaf [
                  0x9f9402614fe10337b44003c53ba4d404255d2a2d040de54c6d04,
                  0xdfd602ecc90248da02]))))))))

private theorem ok_Table2Half_c59 :
    checkPm1HalfCert 244
      0x102284500220001000108010002000002002600091011882242410002010 9
      t_Table2Half_c59 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_59`. -/
theorem Table2Half_244_chunk_59 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x102284500220001000108010002000002002600091011882242410002010 9 c = true :=
  ⟨t_Table2Half_c59, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c59⟩

private def t_Table2Half_c60 : NatCert :=
  (.branch 214
    (.leaf [
      0x61011101f2a702c548e3030dbb94037554405704])
    (.branch 28
      (.leaf [
        0xc501b2015ee502f257d4e304bbdfcdd004aaa7a1a404])
      (.branch 161
        (.leaf [
          0xe301df014c01405402d01102b2946d0d0485615e4f04])
        (.branch 133
          (.leaf [
            0xf201cd014c6d02e348c503b2aaa7a404d457755404])
          (.branch 178
            (.leaf [
              0xdf011101a6cd02755e4c03e348c50354f257d404])
            (.branch 76
              (.leaf [
                0xf2014001dfaacd03e3d44803a3941103a7d0c5a404])
              (.leaf [
                0xe348d4c504755457aa044f615e4004a6bba4a7046de50d9404,
                0xf201b50111a302dfcdd003])))))))

private theorem ok_Table2Half_c60 :
    checkPm1HalfCert 244
      0x4002880512020082404da0010002000202002409091010000000010022000 9
      t_Table2Half_c60 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_60`. -/
theorem Table2Half_244_chunk_60 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4002880512020082404da0010002000202002409091010000000010022000 9 c = true :=
  ⟨t_Table2Half_c60, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c60⟩

private def t_Table2Half_c61 : NatCert :=
  (.branch 94
    (.leaf [
      0x3101e3d402188f021c11022d42c9032225573904])
    (.branch 28
      (.leaf [
        0x8f01e1cd0237e5023be3022d18b4040442d45703])
      (.branch 34
        (.leaf [
          0xe301cd014ce502a3110242d4c903188f024f3bd603])
        (.branch 87
          (.leaf [
            0xe50161012d01d6cd6d3b0437b43103a311948504])
          (.leaf [
            0x2db442c904180d0439043bcdd66d044f614031042511948504,
            0xe101d4e302a38f024c37e503])))))

private theorem ok_Table2Half_c61 :
    checkPm1HalfCert 244
      0x2a00502200001000080010802000002002408090050a82202411022010 9
      t_Table2Half_c61 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_61`. -/
theorem Table2Half_244_chunk_61 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2a00502200001000080010802000002002408090050a82202411022010 9 c = true :=
  ⟨t_Table2Half_c61, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c61⟩

end ForbiddenDifferences
