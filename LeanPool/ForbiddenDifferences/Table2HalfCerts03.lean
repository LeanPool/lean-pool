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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 3)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c21 : NatCert :=
  (.branch 162
    (.branch 175
      (.leaf [
        0xc701f2f1022d0c02e88968033c3a19ea04])
      (.branch 234
        (.leaf [
          0xf10195015c017c46029889687a040c6e6b03])
        (.branch 208
          (.leaf [
            0xf201a6017c013a0195b8022d0c3c03e8896b6804])
          (.leaf [
            0xb8a995e80498897a6804283a1937045ce26b6e04d60ac7a604,
            0xf2f102e57c0246d3023c2d0c03]))))
    (.branch 185
      (.branch 106
        (.leaf [
          0xf2019401a6a102285e02e8e3c5d40418162a03])
        (.branch 192
          (.leaf [
            0xe801af9a02ea190a032aa15c034616372804])
          (.branch 175
            (.leaf [
              0xf22a0219181003e8e3d4c504946d3aea04])
            (.branch 58
              (.leaf [
                0xe301a6018e7c02f2d4a103e1104603182ac55c04])
              (.branch 16
                (.leaf [
                  0x2801f2e302a694ea037c8e8b6d04d4c5a15c04])
                (.branch 234
                (.leaf [
                  0x9a01e3d402467c028e7f2516042aa1c55c04])
                (.leaf [
                  0x7c7f0218190a03e18b46a9045e8e6d94042516372804e3d4c55c04,
                  0xa601e89a02f22aa103])
                ))))))
      (.branch 175
        (.branch 218
          (.leaf [
            0xc701391002f2ce0c039f946d03ea3a194204])
          (.branch 188
            (.leaf [
              0xd40168011b01ea811803943a6dc004102d194204])
            (.branch 192
              (.leaf [
                0xf101b601eac7020c2a028968e80319422d3c04])
              (.branch 66
                (.leaf [
                  0xec019fcb02e8f1e303946dc76804182a8903])
                (.branch 24
                (.leaf [
                  0xe83a02f2ec0c03946dc76804f1d4e3ce04])
                (.branch 203
                (.leaf [
                  0xf101900189e302c7946d032a10023c19ea3a04])
                (.branch 60
                (.leaf [
                  0xf101b6019001480189f202c7946d03e8c5e3d404])
                (.leaf [
                  0x4839c5032d191003946dc73a040cec1b2a04819f90ea0489cee3d404,
                  0xf2f102e8b66803])
                )
                )
                )))))
        (.branch 203
          (.branch 58
            (.leaf [
              0xe301a6017c018e89022aa16e03e11046b804])
            (.branch 16
              (.leaf [
                0xe301a101ea28028ef1028994a6036e7c6d8b04])
              (.branch 55
                (.leaf [
                  0xe3017f01a16e2a03948e8b8904c7b80ae104])
                (.branch 225
                (.leaf [
                  0xf1019a7c02a68994032816250342a16e03])
                (.branch 109
                (.leaf [
                  0xa101e389029aa9023c4202f119a6032a251603])
                (.branch 25
                (.leaf [
                  0x9a01e38902a16e2a0346a9b8038e7f259404])
                (.branch 148
                (.leaf [
                  0xf101a10190e3027c6a023c2a6e0316284203])
                (.branch 106
                (.leaf [
                  0xe301c701a101905e0289a6023c426e0316282a03])
                (.leaf [
                  0x9a6e025e7f8e03ea0a3c420446908b7c04c7a9b8a6042a16252804,
                  0xf101a10189e302])
                )
                )
                )
                )
                ))))
          (.branch 66
            (.branch 148
              (.leaf [
                0xec01d001aa18026ae102e8e3f1037cd6022adaa7bc04])
              (.branch 232
                (.leaf [
                  0xd001a601ece102aa182a039f7c46038b6d6ac004])
                (.branch 225
                (.leaf [
                  0xda01d0019f1802a6f1029a7c68e50489aabca704])
                (.branch 106
                (.leaf [
                  0xd001ece302aa1802a6a7025ee5d6c7042a89dabc04])
                (.branch 208
                (.leaf [
                  0x6801ece302b8a602aa9f028e7cc003182ada8904])
                (.leaf [
                  0xaa189f037fe2f103b8a6a94604c7bcd6e504c05e7c6d04a72ada8904,
                  0xece302d38e029a688b03])
                )
                )
                )))
            (.branch 226
              (.branch 144
                (.leaf [
                  0xd6010c019a680248397a03a9c7b8a6043c2aec1b04])
                (.branch 192
                (.leaf [
                  0x9a01bca7021937027a6802d6c7a495042d2a0c3c04])
                (.branch 60
                (.leaf [
                  0xf201d6019ab8028e8b02487a02a7a9a6a404c75e6d7c04])
                (.branch 124
                (.leaf [
                  0xf201a6014839bc032d1b1803b8a995a404ec0c2aa704])
                (.branch 167
                (.leaf [
                  0xd6019a0181017a018e8b023937022d191803c7b86d5e04])
                (.branch 24
                (.leaf [
                  0xd6018e0137a602f2ec0cbc04a99a688b04c7b85e6d04])
                (.branch 199
                (.leaf [
                  0x2d019a37028e8b027a483903f2819f030c2aec1b04])
                (.leaf [
                  0xa637190348397a0395d6b8a4048b689aa9040c2aec1b046d5e819f04,
                  0x8e012d01f2bc02])
                )
                )
                )
                )
                )
                ))
              (.branch 144
                (.branch 92
                (.leaf [
                  0xf101e5018901b8d6c7033c0cec03a99a680316252803])
                (.leaf [
                  0x4839251604a9c7a69404d6cee8d3043c2a1b6e047a7f686b04,
                  0xf16a02b6a1b803890cec03e5d0289a04])
                )
                (.branch 232
                (.branch 60
                (.leaf [
                  0xf201d001aa0194017c0148c0026a8b6d4604a6a1987a04])
                (.branch 192
                (.leaf [
                  0x463702aaa1987a040a1928d0046e0c2a2d04])
                (.branch 42
                (.leaf [
                  0xd0019401813702a6987a037c6a190a049f8b466d04])
                (.branch 159
                (.leaf [
                  0xec01d00148e102a66e022537020c0a02987a1b3904])
                (.branch 10
                (.leaf [
                  0xf2ec028b6e0237254603aa48a103981b7a3904])
                (.branch 122
                (.leaf [
                  0x8b19026e0c2d03816de16a042546372804])
                (.leaf [
                  0x259402f2988103aa18483904d0281937040c6e2d1b046a8b6d4604,
                  0x7c01ece102a6a102])
                )
                )
                )
                )
                )
                )
                (.branch 192
                (.branch 208
                (.leaf [
                  0xa10195018968022d3c026baa0c2a04])
                (.branch 188
                (.leaf [
                  0xea019a01a4a1027a6802461637030a2d192804])
                (.branch 170
                (.leaf [
                  0xf101b6014616023c0a02e59a6e6804ea19372804])
                (.branch 110
                (.leaf [
                  0x4601b6a7027a899803ead60a2804163719d304])
                (.branch 211
                (.leaf [
                  0x6b01c7a49503282a029a9868030c0a2d3c04])
                (.branch 40
                (.leaf [
                  0xf101890c02c7a49503a15c7a6b0468b698a704])
                (.leaf [
                  0x3c0c2d039a989503461637036b897a6804c7ea0a19042aa7b6a104,
                  0xf1015c01e5d6a403])
                )
                )
                )
                )
                )
                )
                (.branch 208
                (.branch 42
                (.leaf [
                  0xa6018e0168013a01e3d40295b894039f817c6a04])
                (.branch 60
                (.leaf [
                  0xaa019401f2e3027c6a8e03a6a1b803d448896b04])
                (.branch 107
                (.leaf [
                  0xec01a6013a0195b8029f7c8103252d021be11003])
                (.branch 137
                (.leaf [
                  0x7c01b89502a12d9f033a256a03391be11004])
                (.branch 129
                (.leaf [
                  0x8e0168010c01b8a69403ec2d1ba10448393a2504])
                (.leaf [
                  0xdad49503aa2d9fa1043a259403687c6a0318103948040ce3ec1b04,
                  0xf201e18e02a6b802])
                )
                )
                )
                )
                )
                (.branch 107
                (.branch 25
                (.leaf [
                  0xec01b89a02819802254602a7a9a49504])
                (.branch 234
                (.leaf [
                  0xa4017c011ba7029a9895034625161004])
                (.branch 16
                (.leaf [
                  0xec01d3019f01a698027ce5023a288b0395a4a703])
                (.branch 40
                (.leaf [
                  0xd30198017c01c7b8a603ec1be103a9a495a704])
                (.branch 55
                (.leaf [
                  0x9f010a0198a702e1d68b032dec1b03c7b895a404])
                (.leaf [
                  0x3a2516d3049a95b8a9042dec1b3c04468b7c9f04a60ac7d604,
                  0xe5019801a7a402e15e8103])
                )
                )
                )
                )
                )
                (.branch 129
                (.branch 110
                (.leaf [
                  0xec01a94602d6190248a702948e7a033a2516d304])
                (.branch 211
                (.leaf [
                  0x2d01483902c7b8a6039a8b68a9040cec1b2a04])
                (.branch 148
                (.leaf [
                  0xf1013901d6a1022d191603cebca748040cec2a1b04])
                (.branch 161
                (.leaf [
                  0x4601f18e02c719020ccebc039a688b033925163a04])
                (.leaf [
                  0x2d0c2a1b04a9689a8b0419d6c7a6043948251604eccebca704,
                  0xe501b84602f13a025c8e7a03])
                )
                )
                )
                )
                (.branch 188
                (.branch 106
                (.leaf [
                  0x9401d4a402285e02a6a17a031b18162d04])
                (.branch 148
                (.leaf [
                  0xe1017c01d4a4022837021ba12d031816101904])
                (.branch 16
                (.leaf [
                  0xea01d4018e01a6a4a103687c7a033a288b6d04])
                (.branch 25
                (.leaf [
                  0x9a014601d47a026d6802258e7f03a4a1b8a904])
                (.branch 109
                (.leaf [
                  0x9a012501d47a021b182d1604a9a6a4a104])
                (.branch 169
                (.leaf [
                  0xd4011b010a18028e7f7c7a042d28251604])
                (.leaf [
                  0x258e0246e18b031b182d03ea0aa6b804687c7f7a0416373a2804,
                  0x9a015e01d4a4a103])
                )
                )
                )
                )
                )
                )
                (.branch 211
                (.branch 110
                (.leaf [
                  0xec01a9019f0148da020a28027f5e100398f2e303])
                (.branch 16
                (.leaf [
                  0xec01a6019f2802da95a403687c8b6d04980cf2e304])
                (.leaf [
                  0x39481803f2e30c9804b8a995a4047f6d7c68041b2a2d3c04,
                  0x5e01ecda02a60ac7039a8b9f2804])
                )
                )
                (.branch 24
                (.branch 109
                (.leaf [
                  0x9a01f12502a9a1a6030ce3d403cef2eca704])
                (.branch 169
                (.leaf [
                  0xec01d4017c0128e5d6038e7f25f1040cf2e3ce04])
                (.branch 229
                (.leaf [
                  0xd4018e013a01b846e103eca7f20c047f6a25f104])
                (.branch 106
                (.leaf [
                  0xec01d401c79402a6a7a103285ed603e3f20cce04])
                (.leaf [
                  0x46372825049a688b7c04e3f2cef104a1a6b8d6047f5e3a9404,
                  0xd401c7018ee102eca70c03])
                )
                )
                )
                )
                (.branch 42
                (.branch 148
                (.leaf [
                  0xd6d4a4036a377c190498e3cef104])
                (.branch 106
                (.leaf [
                  0x9501e55e02d4ce027a98e303a6c7a4d604])
                (.branch 109
                (.leaf [
                  0x9a01d4ce02a61902a9a495037af1e39804])
                (.branch 124
                (.leaf [
                  0xd401a6013aea02e3ce98f104b8a9a49504])
                (.branch 166
                (.leaf [
                  0xce019f0168018e5e0295e3d4033a9a8b03])
                (.branch 214
                (.leaf [
                  0xe39f02a937460398689a038e7ff17a04])
                (.branch 169
                (.leaf [
                  0xce018e7f029fd402e50a190398e37af104])
                (.branch 229
                (.leaf [
                  0xd401b8013a019f46029895028e7f7af104])
                (.leaf [
                  0x8e7f029fd402374602c7b895a404688b9a035eea193a0498e37af104,
                  0xce010a01])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 148
                (.branch 27
                (.leaf [
                  0xf1012801aaa4d6037c6a370348c5d403])
                (.branch 206
                (.leaf [
                  0xda012801e13902a1a4b6037c6a37032d16101904])
                (.branch 57
                (.leaf [
                  0xd6010c016a7c02f1dae3032d281903f2a7a1a404])
                (.branch 161
                (.leaf [
                  0xe1012801f1dae3037c6a020c3c021610371904])
                (.leaf [
                  0x48e102b6a4d403aa98a7036e3c2d0c041637101904dac5e3f104,
                  0xf2ec02d628026a7c02])
                )
                )
                )
                )
                (.branch 25
                (.branch 167
                (.leaf [
                  0xe3019a6e028e7f250339d47a0346b86d03])
                (.branch 122
                (.leaf [
                  0xb6016d01a99a02ce0c022546026ea495b804])
                (.branch 212
                (.leaf [
                  0xec01a90198aa028e7f25036db846036e9a6803])
                (.branch 170
                (.leaf [
                  0x9a014601f2e3028e7f2503b6c5ec036e6d6803])
                (.leaf [
                  0x8e7f6d03484625035c39b6c5049a9868036eb8a4a1040c89cee304,
                  0xf201daec02a99502])
                )
                )
                )
                )
                (.branch 161
                (.branch 58
                (.leaf [
                  0x8e01da95027c6802e1104603ce0ce38904])
                (.branch 106
                (.leaf [
                  0x89013901c75e02281602e3da9503ce0c3c03])
                (.branch 55
                (.leaf [
                  0xda010a01c795028b68027f8ee103ce0ce38904])
                (.leaf [
                  0xc795029a688b7c043925161004ce0ce38904ea280a3c047f5e6de104,
                  0xda0146018ef102])
                )
                )
                )
                (.branch 106
                (.branch 206
                (.leaf [
                  0xa6015ec702397a022d281603dab695a404])
                (.branch 218
                (.leaf [
                  0x391602f20c9803d65e2803c7a66e03])
                (.branch 164
                (.leaf [
                  0x5e018948022816023cec0c03987a391b04])
                (.leaf [
                  0x98e38903162d28036ea6c7e504aa7a483904a7b6c59504f20cec1b04,
                  0xd4013c015ed602])
                )
                )
                )
                (.branch 167
                (.leaf [
                  0x2d6e028e7f7c7a043cea0ae1049a3a288b043716251004c7d65e6d04,
                  0xe5e302b8460239d402])
                (.branch 60
                (.branch 122
                (.leaf [
                  0x9a01b6a402461602e5d66d8b045ec7a9b804])
                (.branch 164
                (.leaf [
                  0xf1015c018998029a7c8b03481646036d5e7f8e04])
                (.leaf [
                  0x9ae58b03f2e3899804c75e6d7c04d4c5485c0446a9b8a604,
                  0xb601d6aa02f18e7f1604])
                )
                )
                (.branch 109
                (.branch 227
                (.leaf [
                  0xb601a601aa39029aa9022d25161004])
                (.branch 122
                (.leaf [
                  0xb6019a01ce0c02a9a495032d25161004])
                (.leaf [
                  0xa9a4022d25161004a698f1035c3948aa04ce0cec1b0495b6c5d404,
                  0xf2019a01da8902])
                )
                )
                (.branch 122
                (.leaf [
                  0xea5e9f039a8b6ee5044610a9030c0a2d03e1d6c7b80416373a2804,
                  0xce012501b6a49503])
                (.branch 199
                (.leaf [
                  0x8e7ff103469f8b03d448da89045c391bb60428372516040cf2cee304,
                  0x9a9802ec2d02])
                (.branch 227
                (.leaf [
                  0xaa39020a2d02ead6283a0446a6a9b8046e687c8b042516371004,
                  0xb6019a018e7f5e03])
                (.branch 214
                (.leaf [
                  0x48c5da03a93746036e689a03980cf289047f2516f1045cb6391b04,
                  0xec018e019f2d02])
                (.branch 57
                (.leaf [
                  0xda2da4038e7ff103467c9f038b6889039a95b8a9040aea28e504,
                  0xa6015e01f2ce0c03])
                (.branch 241
                (.leaf [
                  0x894802b61b5c039a687ce5042d0caa03468b289f04e110b8a904,
                  0xa49502ea5e02])
                (.branch 169
                (.leaf [
                  0x289f028e7f2516040ae57c0348d4c55c04ecda1b2d0489f20cce04,
                  0x6e01b69802])
                (.branch 45
                (.leaf [
                  0xb8b6950346a63703f2ce899804e18e7f5e049a8b7c680448d4c55c04,
                  0xe5013a01])
                (.branch 229
                (.leaf [
                  0x3a01f29f02e1ec1b03258e7f03aa98890c04d4c595b6041646104804,
                  0xb8015c01])
                (.branch 72
                (.leaf [
                  0xa60a028e7f0298f21b0c04b8a495b604375e28ea047c689a6e04,
                  0xec019f8b02])
                (.branch 184
                (.leaf [
                  0x3701981b02d4c5da038e7f5c03688b7c03283a251604ce0cf28904,
                  0xec019f01])
                (.branch 27
                (.leaf [
                  0x469f028e7f2503ea0aa603d4c595a404689a8b7c045e373a2804,
                  0xaa8902])
                (.branch 137
                (.leaf [
                  0x2501ea0a025c6e02c5b6a49504467c9f037f5ee11004163a372804,
                  0x9a01])
                (.branch 159
                (.leaf [
                  0xda9502e18e023a37029868020c0a02cec5ec03a65c6e031025167f04])
                (.branch 55
                (.leaf [
                  0x5c010a01f2ec02daa4028e7fe1038b6e6803aa98ce0c0495d4c5b604])
                (.branch 127
                (.leaf [
                  0xec01aa019a6e020aea02d4c502468b280398f2ce0c04b6daa49504])
                (.leaf [
                  0x980cceaa0425161046043a280aea0495b6c5d4047c689a6e04,
                  0xf201e18b02daec02a6a4025c5e8e03])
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

private theorem ok_Table2Half_c21 :
    checkPm1HalfCert 244
      0x6152e045948a1134086d685314a0294006d0050000144168025200b411400 10
      t_Table2Half_c21 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_21`. -/
theorem Table2Half_244_chunk_21 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6152e045948a1134086d685314a0294006d0050000144168025200b411400 10 c = true :=
  ⟨t_Table2Half_c21, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c21⟩

private def t_Table2Half_c22 : NatCert :=
  (.branch 193
    (.leaf [0x5401eeeb020d22025da17a03ec1b3c2d04])
    (.branch 238
      (.leaf [
        0xd60182010d01895402a11ba7033c2d5d03])
      (.branch 110
        (.leaf [
          0xec01be01d628025d7a02e80d220398aaa78904])
        (.branch 167
          (.leaf [
            0xd6018f0182013b7a023c2d2228040d76e5c704])
          (.leaf [
            0x827aeb033c2d22280489aabedf043ba4d6c7042f1ba18f04,
            0xec01d098025d955403e80de57604])))))

private theorem ok_Table2Half_c22 :
    checkPm1HalfCert 244
      0x592080410082400004920120820404404000201000001800a10408002000 9
      t_Table2Half_c22 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_22`. -/
theorem Table2Half_244_chunk_22 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x592080410082400004920120820404404000201000001800a10408002000 9 c = true :=
  ⟨t_Table2Half_c22, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c22⟩

private def t_Table2Half_c23 : NatCert :=
  (.branch 40
    (.leaf [
      0xbe01ebe3020dcf02cbb9ec0385403b03aaa7bc4804])
    (.branch 72
      (.leaf [
        0xec01be017601540182eb02df0d852204d63b5e4f04])
      (.branch 13
        (.leaf [
          0xbe018201ece30254cb02ebd63b4f04bcb9a7aa04])
        (.branch 79
          (.leaf [
            0xe301df01b9ec021642022a221303cbaaa7bc04])
          (.branch 214
            (.leaf [
              0xa701820116be02e3cfec03544042032a132203])
            (.branch 19
              (.leaf [
                0xcb01be3b02eccfe303422e403d04aabca7b904])
              (.leaf [
                0x2e4240032a1602b9bcaaa7043176cf035e3d3beb040422dfbe04,
                0x858202cb5402ece3d503])))))))

private theorem ok_Table2Half_c23 :
    checkPm1HalfCert 244
      0x180880608800520004800000002400400000401081052802450400482010 9
      t_Table2Half_c23 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_23`. -/
theorem Table2Half_244_chunk_23 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x180880608800520004800000002400400000401081052802450400482010 9 c = true :=
  ⟨t_Table2Half_c23, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c23⟩

private def t_Table2Half_c24 : NatCert :=
  (.branch 232
    (.leaf [0xd50154012a0c6e033d90cf033c28132d04])
    (.branch 40
      (.leaf [
        0xcf01b6a402ce0c6e03400dc70390a795bc04])
      (.branch 13
        (.leaf [
          0xce01a40154b6024fd6023c2d6e03a7c1bc9504])
        (.branch 193
          (.leaf [
            0xce011601902e3d0354224031040c3c2a2d04])
          (.leaf [
            0x54403122042a0cbc6e042ee5d6c70413042d3c043d5e4f9004,
            0xdf01cfce0216d57603a4b695a704])))))

private theorem ok_Table2Half_c24 :
    checkPm1HalfCert 244
      0x1208060c082104000900021000000404000401080013002650400483010 9
      t_Table2Half_c24 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_24`. -/
theorem Table2Half_244_chunk_24 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1208060c082104000900021000000404000401080013002650400483010 9 c = true :=
  ⟨t_Table2Half_c24, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c24⟩

private def t_Table2Half_c25 : NatCert :=
  (.branch 110
    (.leaf [0xcb013d0189aa980331402e03c5b6a7e804])
    (.branch 167
      (.leaf [0x57013b0131ee0297e58503423d2e4004])
      (.branch 152
        (.leaf [
          0x3d012a01df85e503c5a43b03312e40e804])
        (.branch 232
          (.leaf [
            0xaa01a601543d022aa12f03b90c425704])
          (.branch 170
            (.leaf [
              0x312f02c542b603e585400397a63d2e04])
            (.branch 47
              (.leaf [
                0x9701ebcee503c5a43b95045740544204])
              (.branch 229
                (.leaf [
                  0x57013101c53b022a0c890395b6425404])
                (.branch 182
                (.leaf [
                  0x3101ce890c0385403b03a6973d2e04])
                (.branch 66
                (.leaf [
                  0x2a01eb3102853b02cbbcdfee0497a68903])
                (.branch 137
                (.leaf [
                  0xcb01a10185013d01312e4003c5a495ee04])
                (.leaf [
                  0xdfbc022aa102853b0254403103ceb90c570497a62e3d04cbc595ee04,
                  0xeb01a401])
                )
                )
                ))))))))

private theorem ok_Table2Half_c25 :
    checkPm1HalfCert 244
      0x492080004820124004d201a0022000004000009000052802c40000001000 9
      t_Table2Half_c25 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_25`. -/
theorem Table2Half_244_chunk_25 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x492080004820124004d201a0022000004000009000052802c40000001000 9 c = true :=
  ⟨t_Table2Half_c25, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c25⟩

private def t_Table2Half_c26 : NatCert :=
  (.branch 13
    (.leaf [0xf201d0014f8228034889ce03a12d2fec04])
    (.branch 19
      (.leaf [
        0xcf01a10189013901404f02a62f3d2e040ccef2ec04])
      (.branch 87
        (.leaf [
          0xec013101e5a68576042d2a1b2f04d05e822804])
        (.branch 207
          (.leaf [
            0xa10189014001391602822f0228e52e030c041b2d04])
          (.leaf [
            0xe5a67685042d1ba103392231035e403d2e040cec2a2f0416d0042804,
            0xf2ce02824f0248896603])))))

private theorem ok_Table2Half_c26 :
    checkPm1HalfCert 244
      0x410200001c000000000420000022400400040408081012202e50408483010 9
      t_Table2Half_c26 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_26`. -/
theorem Table2Half_244_chunk_26 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x410200001c000000000420000022400400040408081012202e50408483010 9 c = true :=
  ⟨t_Table2Half_c26, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c26⟩

end ForbiddenDifferences
