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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 34)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c163 : NatCert :=
  (.branch 190
    (.branch 143
      (.leaf [
        0xece302d6cb027c9f02423a280a042a48a203])
      (.leaf [
        0x7c9f8190044839f81804e3ce0c1b04c5a2d4cb04280a3c4204,
        0x9401f29802e8d63a036ea602ecda2d2a04]))
    (.branch 205
      (.branch 218
        (.leaf [
          0x3937029f948b03f20c65030a193a4204])
        (.leaf [
          0xa42193a04948f68e504183948a204f2d48190040c1b2d3c04,
          0x8b013701e86502ec2abca704f8e3c09f04]))
      (.branch 101
        (.branch 144
          (.leaf [
            0xf801a101d0cb022a25281604f694f4d304])
          (.branch 162
            (.leaf [
              0xf6018f01d046023aea0a2804f4d3371904])
            (.branch 211
              (.leaf [
                0xe3018b012ada020a10025e9f2803f818c08104])
              (.branch 159
                (.leaf [
                  0xe1018f01da2a023a0a02f437d0032516f61004])
                (.branch 129
                (.leaf [
                  0xa101944602d0bca703f625162a043a198bf404])
                (.branch 208
                (.leaf [
                  0xa101943a02f8e3e103da182a032510f6c004])
                (.leaf [
                  0xa1802f48b469404f8e3e1c0043a2819ea04b9a7bcda042516f61004,
                  0xcb018f015e37022aa102])
                )
                )))))
        (.branch 143
          (.branch 162
            (.leaf [
              0xf601ea01af0a027cf4463704d63a281904])
            (.branch 40
              (.leaf [
                0xf601e3017c01cbb9ec037f10e1c004aaa7bc4804])
              (.branch 225
                (.leaf [
                  0x7c014201cbbcf403b9aaa79f0425163a3704])
                (.branch 16
                (.leaf [
                  0xe301af7c02cbb9ec03ea3a6d8b04aaa7bc9f04])
                (.branch 58
                (.leaf [
                  0xe301f62a02af7c4603cbb9ec03aaa7bc9f04])
                (.leaf [
                  0x2aa7ec03f446af0342ea193704cbbcaad604f6162548048b7c6d9f04,
                  0xe301b9010a017f5ec003])
                )
                ))))
          (.branch 162
            (.branch 175
              (.leaf [
                0xf601c701f2f1022d0c028968e8033cea3a1904])
              (.branch 244
                (.leaf [
                  0x98015c7a02c7b8e8030c896b033c2dea0a04])
                (.branch 234
                (.leaf [
                  0x95015c01f6f1027c46029889687a040c6e6b03])
                (.branch 208
                (.leaf [
                  0xf601f201a6017c013a0195b8022d0c3c03896b68e804])
                (.branch 166
                (.leaf [
                  0xf60195017c010c01f26b68033ad3e2e8042d283c03])
                (.branch 232
                (.leaf [
                  0x7a016e012801f2980c0346377c03190a2d3c04])
                (.leaf [
                  0x3c3702a9b895036bf2890c0446f6e2d304c77c686e043a28190a04,
                  0x5c012d01e5d602f1987a03])
                )
                )
                )
                )))
            (.branch 185
              (.branch 192
                (.leaf [
                  0xf4011601e89a02a15c2a03ea0a190346af372804])
                (.branch 175
                (.leaf [
                  0xf601f22a0219181003946d3aea04e3d4c5e804])
                (.branch 16
                (.leaf [
                  0x2801f2e302a694027c8e02ea3a8b6d04d4c5a15c04])
                (.branch 58
                (.leaf [
                  0xe301a6018e7c02f2d4a103f6e14603182ac55c04])
                (.leaf [
                  0xa9a6a1f4048e7fe103d4c55ce8045e28371904468b6d9404,
                  0xf2e3029a7c02ea180a03f625162a04])
                )
                )
                ))
              (.branch 203
                (.branch 55
                (.leaf [
                  0x7f01f8e302a12a6e03948e8b8904c7b80ae104])
                (.branch 225
                (.leaf [
                  0xf1019a7c02a689940342a16e032816253a04])
                (.branch 58
                (.leaf [
                  0x8e7c02f62a02f8e38903b8461003afa6a16e04])
                (.leaf [
                  0xeac7a9a6049a8b7c6e04162846af04b85e6d9404420a191004,
                  0xa1019001f889e303f17f8e033c2af62504])
                )
                )
                )
                (.branch 175
                (.branch 192
                (.leaf [
                  0xf101eac702b668020c2a0289e8bc0319422d3c04])
                (.branch 60
                (.leaf [
                  0xf1019001b6e802c7946d03f8f2890348c5e3d404])
                (.leaf [
                  0xf881f289042d191042040cec2a1b04189f90ea04d4e3dac504,
                  0xb66802f6483903c7946d3a04f1cebce804])
                )
                )
                (.branch 226
                (.branch 144
                (.leaf [
                  0xf8013c0c027a4802d6c7b8a6049aa968032aec391b04])
                (.branch 192
                (.leaf [
                  0x9a37027a6802bc2a0ca704d6c7a495042d19423c04])
                (.branch 60
                (.leaf [
                  0xd601f8f2029ab8028e8b02487a02a7a9a6a404c75e6d7c04])
                (.branch 159
                (.leaf [
                  0xd6018e016801480137a602ec0c2a0395b8c7a904421b397a04])
                (.branch 167
                (.leaf [
                  0x9a018101d6c7b8038e8b027a394203182d1903376d5e7c04])
                (.leaf [
                  0xa99a688b044818397a04c7b8a49504375e6d7c042d0c1b4204,
                  0x8e01f88102d6a61903ecbc2af204])
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 148
                (.leaf [
                  0xe801d0f102f8aa1803ece1e3037cd6022adaa7bc04])
                (.branch 232
                (.leaf [
                  0xf801a601ece102aa182a03d08b46f4047c6d9fc004])
                (.branch 244
                (.leaf [
                  0xe3018e012a01c7b802a79f0218f889037f5ee1c004])
                (.leaf [
                  0x8e7ff1039f7c8b4604bcd6e5d0042adaa789046d5ee1c004,
                  0xece302f6d3029a6802aa18f803a6c7b8a904])
                )
                )
                )
                (.branch 188
                (.branch 192
                (.leaf [
                  0xea019a01a4a1027a6802461637030a2d192804])
                (.branch 16
                (.leaf [
                  0x8e01f8d40228ea02a6a4a103687c7a033a948b6d04])
                (.branch 148
                (.leaf [
                  0x7c01d4a4a103f8e11b0328378103182d161904])
                (.leaf [
                  0x3a9a8b032d1b18034637251604a1a6b8a9047c5e6d7f0428190aea04,
                  0x8e01687a02f8f6e103a4d48103])
                )
                )
                )
                (.branch 192
                (.branch 208
                (.leaf [
                  0xa10195018968e8032d3c026baa0c2a04])
                (.branch 211
                (.leaf [
                  0x6b01c7a495032d280a039a9868032a0c3c6e04])
                (.branch 110
                (.leaf [
                  0xd60146371603b6a7e8037aaa9889040aea192804])
                (.leaf [
                  0xe59af43704b6a7a495040aea281904896b68e8045c2aa1aa04,
                  0xd6c702461602987af1033c2d0c03])
                )
                )
                )
                (.branch 232
                (.branch 24
                (.leaf [
                  0xe101d001a1017c0194a6020cf2ec03252837038b6d46f404])
                (.leaf [
                  0xaaf84839040a7c9081041ba1987a048b6d46f4040c2a2d3c04,
                  0xf29f02a66e02e1ec02259402d037281904])
                )
                (.branch 208
                (.branch 42
                (.leaf [
                  0xa6018e013a01f8e302687c0295b89403d49f819004])
                (.branch 60
                (.leaf [
                  0xaa0194017c8e02a6a1b803f2e3d4900448f8896b04])
                (.branch 137
                (.leaf [
                  0xf601a1017c0195b8023a25022d9f9003391be11004])
                (.branch 144
                (.leaf [
                  0xf801b8a6a1030cec1b0394686b0325f6483904])
                (.leaf [
                  0xf29fa103da18aa6b043a259403f6103948040c2dec1b0481d4e3f804,
                  0xa601e18e02687c0295b802])
                )
                )
                )
                )
                (.branch 24
                (.branch 244
                (.leaf [
                  0xa7012501c7b802e3d4ce0c048e7f5ee104])
                (.branch 148
                (.leaf [
                  0xe1017c01f1a7ec03283702d4a1d603e30cf2ce04])
                (.branch 109
                (.leaf [
                  0xec019a01d40c02f625d303a9a6a7a104e3f2cef104])
                (.leaf [
                  0x3a289a8b04e3ce0cf20446a6b8a9047c5ee5d6043725f1d304,
                  0xf601d401c76802eca7a1038e7fe103])
                )
                )
                )
                (.branch 144
                (.branch 110
                (.leaf [
                  0xd601a9017f01ecb60228160248897a03f62594d304])
                (.branch 148
                (.leaf [
                  0xf801f101d601b60148a1022816023c0cce0339ec2a1b04])
                (.branch 42
                (.leaf [
                  0xf801f1019af4027f7a6803e5d6ced304a9b8c7a604])
                (.branch 161
                (.leaf [
                  0xf101c701f839029a2802896802ce0c3c037ff6162504])
                (.leaf [
                  0xc7b8a6039aa96803f62516f104ce48896b0428d6e5f4047a5c1b3904,
                  0xf8017f01d3b6023c0cec03])
                )
                )
                )
                )
                (.branch 148
                (.branch 27
                (.leaf [
                  0xf101d67c0248aa02283702d4c5a48104])
                (.branch 42
                (.leaf [
                  0xf801d601f1ce98037c371903a4d4e38104])
                (.leaf [
                  0x98a7b6a1042d3c101904e3f20cce04aaf8483904c5a4da8104,
                  0xd401ece1027c6e0228d6023716f103])
                )
                )
                (.branch 161
                (.branch 55
                (.leaf [
                  0xc70a02f8da95038b68027f8ee103ce0ce38904])
                (.branch 225
                (.leaf [
                  0xf10195da02ce0c89039a7c68032825163a04])
                (.branch 58
                (.leaf [
                  0x8e01f89502ce0c02687c02f6104603da81e38904])
                (.leaf [
                  0xea5ec70339f610038b687c6d04e3daf8810425168e7f0428190a3c04,
                  0xf10146019a9502890cce03])
                )
                )
                )
                (.branch 225
                (.branch 167
                (.leaf [
                  0xf4012d2502d47a6b03e59a7c6e04163a372804])
                (.leaf [
                  0x372516280498890cce04b6da95a4047ce59af4047ad46bf104,
                  0xc5013a01f26802aa2d9f03a66e5c03])
                )
                (.branch 170
                (.leaf [
                  0x9a6e8b03a60aea03f6103c1b04687c6de50425167ff1043a28193704,
                  0x46018e5e02f2ece303d4b6c503])
                (.branch 241
                (.leaf [
                  0xb681a495045c391b2a04e58b6d7c043cea289f045ea9b81004,
                  0x4601d6c7022d0c029a6802f8488903])
                (.branch 16
                (.leaf [
                  0x3a8b28ea04ce0cf2e3046d68e56e04dac5b6a704d46b7a8904,
                  0xec01a6a4027c9f02f8989503d38e5c03])
                (.branch 110
                (.leaf [
                  0xecc5b6a70448da897a0419ea5e3a04e3d49f8104372516d304,
                  0xf601f298028e7f02a94602d60a2803])
                (.branch 234
                (.leaf [
                  0xf49a7c6804d4a495da04ce0ca79804c55c7a6b0416392a4804,
                  0xe38902f64602b61b028e7f2503])
                (.branch 167
                (.leaf [
                  0xe59af48b0439f6162504b8d6c70a047f5e7c6d04193a372804,
                  0x8e01810146012d3c02e3d47a6b04])
                (.branch 129
                (.branch 211
                (.leaf [
                  0xec01c7b8a6036b4839039a8b68a9042d1b0c2a04])
                (.leaf [
                  0x9ae568032d0cec1b0446a9b8a6041648392a04193a8bf404,
                  0xce01f62502c7d6028e7a6b5c04])
                )
                (.branch 244
                (.branch 92
                (.leaf [
                  0x9f01988902251602c7b8a4030c0a3c2d04])
                (.branch 107
                (.leaf [
                  0x98012501a49f021b1602c7b85e030a3c2d03])
                (.leaf [
                  0x7a98028e7f5e03b6a4c5030c0a3c2d048948e3d404162a391b04,
                  0xce012501c7b802f89f02])
                )
                )
                (.branch 107
                (.leaf [
                  0x9f7c8b9a04ec1b2d3c04d325164604a4b8c7d604373a281904,
                  0xf601a95e02989502e50aa603])
                (.branch 25
                (.branch 212
                (.leaf [
                  0xa901ec2a026db846038e7f2503989a6803])
                (.leaf [
                  0xecce0c03687f6d039a95b8a9047a5c3948042ab6dac50498f289e304,
                  0xf801a4018e01462502])
                )
                (.branch 122
                (.branch 40
                (.leaf [
                  0xc701b601f8f602ce0c02a9b8a49504])
                (.branch 58
                (.leaf [
                  0xf8f602e5ce029f46022d2a0c03b895b6a404])
                (.leaf [
                  0xb62a02a9a495039a8b9f0325164637040a0c2d3c046dd6c7b804,
                  0xce01f8f6025ee502])
                )
                )
                (.branch 42
                (.leaf [
                  0x687f029f8b4603cee39803b895a4d604373a9aa904e55e7c6d04,
                  0xf8d4028ed302c7a60a03])
                (.branch 58
                (.leaf [
                  0x8e5c029f7c4603f298896804b895b6a404ce0cec1b04c5f8d4e304,
                  0xf601e5a6022dda02])
                (.branch 212
                (.leaf [
                  0x8e5e7f038b9a6803ec2d1b3c04a646b8a904c7e57c6d041625283704,
                  0xf60198010a01])
                (.branch 229
                (.leaf [
                  0xf848c5039f3c2d03b8a99503980cf2890446f61625045cb6391b04,
                  0xec018e7f02])
                (.branch 27
                (.leaf [
                  0xd6a60a03d38e8903a99a688b04b895a4c70428253746047f5e7c6d04,
                  0x9f01c54802])
                (.branch 55
                (.leaf [
                  0x8e8b02ecda2d037f6802b8a495b604ce0cf28904c548f8e304,
                  0x9f0198015c01d6c70a03])
                (.branch 137
                (.leaf [
                  0xc5b65c033c2d0a037f7c5e0316f6253904c7b8a49504466d9f2804,
                  0xd601a99a02])
                (.branch 159
                (.leaf [
                  0xa901ec0cce039895027f68028e2516d3040ac7b8a604395c48c504,
                  0xf601da01d601])
                (.branch 149
                (.leaf [
                  0x4839028b7c6d6804f2ec0cce042d280a038e5e7f5c0446f6251604,
                  0xd301a601])
                (.branch 70
                (.leaf [
                  0xd6c7029a68028e7f5e033c2d0a03b6395c03ce0cf29804a4dae3c504,
                  0xf801ec01])
                (.branch 92
                (.leaf [
                  0xd601daec029a980225162803a9c7b8a4040c0a3c2d048b6d7c6804,
                  0xf601f201])
                (.leaf [
                  0x3c2d0a2804f2e30cce0416f6483904c7a6b8a4047f6d7c6804,
                  0xf89802d65e02d3258e03a99a8b03ecdac5b604])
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

private theorem ok_Table2Half_c163 :
    checkPm1HalfCert 250
      0x156152e045968a1534086d68531ca029400692050000144168025200b411400 11
      t_Table2Half_c163 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_163`. -/
theorem Table2Half_250_chunk_163 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x156152e045968a1534086d68531ca029400692050000144168025200b411400 11 c = true :=
  ⟨t_Table2Half_c163, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c163⟩

private def t_Table2Half_c164 : NatCert :=
  (.branch 123
    (.branch 193
      (.leaf [
        0xe3015501cb3902a1eb02a997dc03422b3d03])
      (.branch 235
        (.leaf [
          0xd301cf015501a9970242392b032fcb1103])
        (.branch 184
          (.leaf [
            0xe3018b0150423903d3cbf4e504ac3d2f1104])
          (.branch 229
            (.leaf [
              0x5501cfbb02b6394203aaa9ac032f115003])
            (.branch 80
              (.leaf [
                0xf401e30197012b01b6cb0213bb02cfac3d8b04])
              (.branch 172
                (.leaf [
                  0xe301b6015501f4d6cb032bc7026e4239b904])
                (.leaf [
                  0x55dc022b11022f6ea103cfc7973d0413bb9a8b04d3cbaab904,
                  0xe301d601a9f402b6423903])))))))
    (.branch 108
      (.branch 193
        (.leaf [
          0xeb014201a997022a1802dad4dc0354463d03])
        (.branch 220
          (.leaf [
            0xf4bc02ed9a02425402182a0211463d03])
          (.leaf [
            0xaced048b047350112f04bca7daaa049ab897a9043de5d6eb04,
            0xeac702bbb9022a1802d4544203f446d303])))
      (.branch 185
        (.branch 34
          (.leaf [
            0xed01e3f20218c50297643d0a045dd4a18f04])
          (.branch 4
            (.leaf [
              0xf401e3012ac5029a97cf0354463d03a18fd4f204])
            (.branch 40
              (.leaf [
                0x1801f2e302a9ed0255640243accf03c5d4a18f04])
              (.leaf [
                0x4367554604a18fd4f204aca9979a04180a135d04ea198b3d04,
                0xe3cf02736402f43702c52a02ed2b5403]))))
        (.branch 143
          (.branch 61
            (.leaf [
              0xe301dc011301cbec022abcaaa7046755042204])
            (.leaf [
              0xdc73ebd6045564431104aaa72a4804468b229f042819ea0404,
              0xed6702e3cf02133702f4cbbcec04422b0a5404]))
          (.branch 4
            (.branch 149
              (.leaf [
                0xcf01a101e5d3ce033d2f46110489f22aec04])
              (.branch 188
                (.leaf [
                  0x5401f85002cfb89a0346113d9704a4a1d44204])
                (.branch 161
                (.leaf [
                  0xf8019a014601dacb5403c73d97cf04cee3891104])
                (.branch 203
                (.leaf [
                  0xc7012a01463d02f8e3890342506e039ab897cf04])
                (.leaf [
                  0x2f113d4604ceece3cf0442b6d4c5049a97e56e0498aaa78904,
                  0x5401f4d302c7b8a4032af202f850da03])
                )
                )))
            (.branch 170
              (.branch 234
                (.leaf [
                  0x9a6e02e3d4c50346550243bbcf031bb62f03])
                (.branch 40
                (.leaf [
                  0xc5016e01edbb0264554303e3d4f2cf04ec1bb62f04])
                (.leaf [
                  0x3c133703e3f2ec1b044664432f04bb228b9a042b0a193d04,
                  0xcf0167ed025d5502c5b642d404736ee59704])
                ))
              (.branch 234
                (.branch 152
                (.leaf [
                  0xf401cf01a4d402506e0255464303c52ada4804])
                (.leaf [
                  0x509a95037554668904ced45748042f1b0c6e04dacbb6a704,
                  0xf401e3cf02392ac5bc04bbaca4a1045546114304])
                )
                (.branch 167
                (.branch 61
                (.leaf [
                  0xe301b8130239d40267559a22042d186e5004])
                (.branch 25
                (.leaf [
                  0xed01503902464355036e97b89a04e3d457cf04])
                (.branch 34
                (.leaf [
                  0xe501d44202b8ed0211e30218506e03640ad69704])
                (.branch 40
                (.leaf [
                  0xed01c7b8024364550339186e5004e3d4cf5704])
                (.branch 154
                (.leaf [
                  0xe301d6c702464311033c2d180a04d457394204])
                (.branch 10
                (.leaf [
                  0xed8b024311026e395003e3d4cf570437f4466704])
                (.leaf [
                  0x43111303c7b8cf035739422b047397d6e504183c506e046455466704,
                  0x2d01e3d402f43702ed8b02])
                )
                )
                )
                )
                )
                )
                (.branch 19
                (.branch 212
                (.leaf [
                  0xec01a90198012b016ef4bc033ded9703675550c704])
                (.branch 188
                (.leaf [
                  0xf8012b01dca90242a1a403cf973ded0467555003])
                (.leaf [
                  0xd6d3f4a104cf3d97ed04e3ce899804da95a4c5040c426e5004,
                  0xf8f202dca9022b39026755c703eccbb62f04])
                )
                )
                (.branch 61
                (.branch 182
                (.leaf [
                  0xf801dca902f2e3ce89049a675522042d0c6e5004])
                (.branch 80
                (.leaf [
                  0xf201bbb8025de302222a02cbc5d4a404ce9889bc04])
                (.leaf [
                  0x67c1b89a043918f898042d2a1ba104dac595a404ce0c89bc04,
                  0x6e015d5502f2ece303bba9dc2204d3cbd403])
                )
                )
                (.branch 66
                (.branch 137
                (.leaf [
                  0xed01c70146b802f4cbe5d60464739aa9049f22556704])
                (.branch 103
                (.leaf [
                  0xf801eb01cbec02a9bb022a1802d3e573dc045de3bcda04])
                (.branch 220
                (.leaf [
                  0xe301edc19a032a5d02461102f4cbecbc0418f89f03])
                (.leaf [
                  0x97d6c7b8049f225546042f11647304e5f4cbbc04aced8b9a04,
                  0xf801d3c102ecebe303a9bb022a185dda04])
                )
                )
                )
                (.branch 93
                (.branch 154
                (.leaf [
                  0xf201d6d3022f1102c5c7a4dc04751beccb04])
                (.leaf [
                  0x982fbbac0473e56eeb04751beccb048bd667c104b897a9dc04,
                  0xed01c7c502f29fa403f4372203645011d304])
                )
                (.branch 110
                (.branch 17
                (.leaf [
                  0xbb01d60a02dac54803f275ed0337a922dc049f90d4cf04])
                (.branch 220
                (.leaf [
                  0xe301cbb602462802ed2b4803cff2ec75041967909f04])
                (.branch 159
                (.leaf [
                  0xec01d301437502a9370248dac5030ad66403bbac988904])
                (.branch 34
                (.leaf [
                  0xed01900a02cbb6ec0364d6d30389e398f20448dac5d404])
                (.leaf [
                  0xdacbc54804286737460489f2ec7504d66419d304cfd4e39004,
                  0xb698025543022b0a02eda9acbb04])
                )
                )
                )
                )
                (.branch 152
                (.branch 34
                (.leaf [
                  0xedec02a4e5020ab80248d4c5da046450d3d604])
                (.branch 25
                (.leaf [
                  0x4301edec02555002d4a4c50346b8a9032adacf4804])
                (.branch 214
                (.leaf [
                  0xc501a9013c012b9f02cf434803375546032decda2a04])
                (.leaf [
                  0xc7a4b8a904ed2bd3e5042dec2ada046755645004468b9f2804,
                  0x7301d4c502f437023c0a0243cf4803])
                )
                )
                )
                (.branch 34
                (.branch 203
                (.leaf [
                  0xa1019001edc102f8e38903970ab8036450eb03])
                (.branch 212
                (.leaf [
                  0xbc011801b89702ec1bed03641150030ae5c103])
                (.leaf [
                  0xf21beca104c1e5d6ed0418b6a495040c112f500489cee3bc04,
                  0xeb01d30197b802f8da48c504900a6403])
                )
                )
                (.branch 80
                (.branch 159
                (.leaf [
                  0xce01b80a022ac502ac43bb03f437e5036657758904])
                (.branch 207
                (.leaf [
                  0xa40189014601e519f43704c5b6cbbc042b0a285404])
                (.branch 84
                (.leaf [
                  0xf401a4012a0197b802908b190343acbb03e3cebce504])
                (.branch 229
                (.leaf [
                  0xb84602f2d49003bbac43032ac5b6038966577504])
                (.branch 242
                (.leaf [
                  0xc5018b01b8b6023797460343acbb030a2b192804])
                (.leaf [
                  0x2abcb603973746038bedacbb040a2b192804a4e3c59004ce75578904,
                  0xf401b801664302d4cb02])
                )
                )
                )
                )
                )
                (.branch 137
                (.branch 159
                (.leaf [
                  0xe501c5014301b895021b3902a9f43703640ad6c704])
                (.branch 184
                (.leaf [
                  0xf401c590024364023c39022d1bcb03e537281904])
                (.branch 25
                (.leaf [
                  0xcf01a101cb390255464303a9ed9a03c5b6a49504])
                (.branch 154
                (.leaf [
                  0x9001d6c702434602391bcb033c2d0a03a1b6c5a404])
                (.branch 214
                (.leaf [
                  0xa9012b01c5b602cf43022d90023c1b390355463703])
                (.leaf [
                  0x67554303e52bc7033c2d1b03b6c595a40446f4283704730a649004,
                  0xedcf02cb3902a1a902])
                )
                )
                )
                )
                )
                (.branch 159
                (.branch 220
                (.leaf [
                  0x1101665702f495c1032a394803751b0cec04])
                (.leaf [
                  0xac95eb03392a48c50464112f4304750c1bec040ac7d6c104,
                  0xce01bbb8a903da665703f437d3e504])
                )
                (.branch 203
                (.branch 103
                (.leaf [
                  0xeb013c01f8cfe3032b2a02dc730a03a9a1bb03])
                (.branch 139
                (.leaf [
                  0xc701a101430137013c2a02f8e3660373b8970a04])
                (.branch 184
                (.leaf [
                  0xf801ac012a0190e302644366033c28371904])
                (.branch 100
                (.leaf [
                  0xc101a101f8e3023c37022b2a2803bbacedcf04])
                (.branch 151
                (.leaf [
                  0xc1019001eba1025543023c2a02f866e3032b1902])
                (.branch 154
                (.leaf [
                  0x9001dcc702a12a02f866e3034643023c190a03])
                (.branch 207
                (.leaf [
                  0x3c01eba102a9dc7303554637032b28190a04])
                (.leaf [
                  0xc7c102f866e3032b2a02a9bbed03554637037328190a04acdc43eb04,
                  0xa10190013c01])
                )
                )
                )
                )
                )
                )
                )
                (.branch 193
                (.branch 87
                (.leaf [
                  0xf8013c01ebdc0290c5022d1b2aec04a997466404])
                (.branch 27
                (.leaf [
                  0xeb019001542b02a997dc0348c5d4035543644604])
                (.leaf [
                  0x392b023c182a2d04dcceebd404554346640475f20cec04f848dac504,
                  0xa101e3900297a902546602])
                )
                )
                (.branch 207
                (.branch 25
                (.leaf [
                  0xdc013901465502a1a4a903bc0c2f035495c5b604])
                (.leaf [
                  0xc3c1b03675537035495c5b6042b2d280a044664112f04f4d6e5d304,
                  0xbc3902ebdc7303a1a4a903])
                )
                (.branch 220
                (.branch 27
                (.leaf [
                  0x5401f49a0248572b0390bc95031167462804])
                (.leaf [
                  0xe390bc950457183948045475f266041119282b043c2a0cec04,
                  0xf801b601f446022da102ed9a6703])
                )
                (.branch 161
                (.branch 103
                (.leaf [
                  0xe30173013901542b0a03da95f81804ce0cbc3c04])
                (.branch 10
                (.leaf [
                  0xce01f89502373902ed8b9a034643110366dabce304])
                (.branch 17
                (.leaf [
                  0x9a01c7bc02908b026654ed033937023c18da9504])
                (.leaf [
                  0x54ed028b192b03660ce3bc0437979a28043c18da95044643556404,
                  0xce01c701907302f83902])
                )
                )
                )
                (.branch 188
                (.branch 103
                (.leaf [
                  0xeb01a4012b01f81b02a973025754d4030a2d1803])
                (.leaf [
                  0xa997b846042d191b18042b0a285404ac8b9aed044311647304,
                  0xf801eb01a4015537025775d403])
                )
                (.branch 103
                (.leaf [
                  0xbbb6eb0357483903542d0a2b04f20ce3ce04a495c5d4041b2a18da04,
                  0xf801a901ec3c02e5d37303])
                (.branch 235
                (.branch 24
                (.leaf [
                  0xd301a99702f2750c03555437032b281103])
                (.leaf [
                  0x550a02d32b1103f848dac5043c28370375665754042d0c1b2a04,
                  0x39012f01a99702f290a403])
                )
                (.branch 218
                (.leaf [
                  0xf2750cce042f4637038bd6ed03280a192b04bb9aa997044311736404,
                  0x3901d3ac02c7b85503])
                (.branch 237
                (.leaf [
                  0xe3ce0c5704f428463704a495d4c50464432f1104190a2d1804,
                  0xc701b60190017355023c392a03])
                (.branch 17
                (.leaf [
                  0xe5d68b033c2d0a03f275575404a9f49a3704c7b8a495042a48c51804,
                  0xbb016601d49002391b02])
                (.branch 149
                (.leaf [
                  0x2dec0237d3e503f27557ce0446645543042a1b0c2f040a28192b04,
                  0x73016601bb8b02394802])
                (.branch 10
                (.leaf [
                  0xf4d3463704665775f204ac9a8ba904b62aec1b04e348c5d404,
                  0xce01a401f83902432fbb03])
                (.branch 212
                (.leaf [
                  0x3cec027397b8032d2a181b04465543640437e5281904aca98b9a04,
                  0xf401bb016601c72b02])
                (.branch 25
                (.leaf [
                  0x545502ec0ccee304bba9979a042f434603b62a39c504f275665704,
                  0xb801f84802aca402])
                (.branch 27
                (.leaf [
                  0xc590a40348574303b8c72b0397d6647304aca98b9a045428374604,
                  0xbb015501f4e5d303])
                (.branch 70
                (.leaf [
                  0x2d2b02bbac9a03f8c566e304e5d6c7a404b62a39180475f20cec04,
                  0x730157013cce02])
                (.branch 197
                (.leaf [
                  0x3c2d022bb802f275570c049737e528042f43647304aca98b9a04,
                  0xbb015501f4d602])
                (.branch 43
                (.leaf [
                  0x553702f8661803bbaca99704ce3c0cec04f2e390a4047364432f04,
                  0xb601f4d602])
                (.branch 115
                (.branch 236
                (.leaf [
                  0xf801c7018b01543702bbaca40357481803])
                (.leaf [
                  0xb6018b0137f402f86648032d5402acbba403570ce3f2043c2a391804,
                  0xce01c701])
                )
                (.branch 55
                (.leaf [
                  0xf8e302ac4302ecce75038bd664032a184803bbb6b8a404f20c576604,
                  0xc7012d01])
                (.branch 87
                (.leaf [
                  0x3c01f4d302906402bbb8a4032fec2a2d049728e5d604aca99a8b04,
                  0xf801c701])
                (.branch 164
                (.leaf [
                  0x9701f83902ced3025475023c2802436648039a8b5564042f2a0cec04,
                  0xf401])
                (.branch 236
                (.leaf [
                  0xc7019001540143ac02f848180328e5d603bbb8a99704559a8b6404,
                  0xd301])
                (.branch 100
                (.leaf [
                  0xac01f4e502f848e303b8b6bb03542d2803ce0c75f2043c39182a04])
                (.branch 42
                (.leaf [
                  0x97019001540143bb02f8e36603c7b85503ced3e5d604aca99a8b04,
                  0xf401])
                (.leaf [
                  0xc7b855032fbbb60397e5d6280475f2ce0c04f848391804aca99a8b04,
                  0x5401f4d302e390024366023c2d02])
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

private theorem ok_Table2Half_c164 :
    checkPm1HalfCert 250
      0x1143c281458c8a21b40169285a18a00082850d020b1014c3280ad040b0a1410 11
      t_Table2Half_c164 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_164`. -/
theorem Table2Half_250_chunk_164 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1143c281458c8a21b40169285a18a00082850d020b1014c3280ad040b0a1410 11 c = true :=
  ⟨t_Table2Half_c164, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c164⟩

end ForbiddenDifferences
