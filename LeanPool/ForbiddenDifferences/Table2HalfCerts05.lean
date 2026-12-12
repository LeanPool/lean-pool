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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 5)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c30 : NatCert :=
  (.branch 185
    (.leaf [
      0xe3d4f2cf043746973d04280a545d04678b9a22041319ea0404,
      0xed2b027364554304c5182a03a18faca904])
    (.branch 4
      (.branch 143
        (.leaf [
          0xe30142cf02cbaa5403463d11032aa7bcec04])
        (.branch 149
          (.leaf [
            0xcf01a101e5d3ce033d2f46110489f22aec04])
          (.branch 188
            (.leaf [
              0x54015001cfb89a0346113d9704a4a1d44204])
            (.branch 161
              (.leaf [
                0x9a014601dacb5403cfc7973d04e3ce891104])
              (.branch 203
                (.leaf [
                  0xe3014601c750022a8902423dcf039a6eb89704])
                (.branch 137
                (.leaf [
                  0xe5014601c5b602509a02cf3d4203b8a46ec704])
                (.leaf [
                  0x98544203d350aa03463d2f1104cff2e3ce04b897c76e04dac5a7b604,
                  0xe59a02ec2a02d4a402])
                ))))))
      (.branch 143
        (.branch 61
          (.leaf [
            0xe301dc011301cbec0267552203aabca72a04])
          (.branch 159
            (.leaf [
              0xd6013701ec1102482a020a4202ebdc644304])
            (.leaf [
              0x422b540a0467d6ed8b044611436404aaa72a4804222819ea04,
              0xe3cf02dc553703cbbcec031373eb03])))
        (.branch 170
          (.branch 234
            (.leaf [
              0x9a6e02e3d4c50346550243bbcf031bb62f03])
            (.branch 40
              (.leaf [
                0xc5016e01edbb0264554303e3d4f2cf04ec1bb62f04])
              (.branch 61
                (.leaf [
                  0xc5016e01675502d4b65d03bb13229a04f2e3ec1b04])
                (.branch 19
                (.leaf [
                  0xe30155012b01976e022f6702f2eccfed04c5b6d44204])
                (.branch 154
                (.leaf [
                  0xf2010a0146432f03c5e3ec03b6d45d033c191b4204])
                (.leaf [
                  0x3cec1b0367552237045dd4e3038bbbedcf044664432f04422b0a1904,
                  0xf201c5b602e597736e04])
                )
                ))))
          (.branch 19
            (.branch 188
              (.leaf [
                0x2b01dca90267555003cf3ded9704d4a4a14204])
              (.branch 212
                (.leaf [
                  0xec01a9016e012b0198a7023ded9703675550c704])
                (.branch 167
                (.leaf [
                  0xe30155012b01edd667036e42395004cf3d97c704])
                (.branch 80
                (.leaf [
                  0xe3012b01cbb6c5a404cf97ed3d048998cef204])
                (.branch 66
                (.leaf [
                  0xe301d3015501a9ed02cbdaec03c79767d6042f89dc03])
                (.branch 203
                (.leaf [
                  0xe3016e01ed2b02dc8902675502a1a902cf3dc79704])
                (.branch 199
                (.leaf [
                  0xf2013901d3ed02dae302b62fa19804ce0c89ec04])
                (.branch 236
                (.leaf [
                  0x9801675502d32b023dd602a9a4dc036e959703])
                (.branch 152
                (.leaf [
                  0xcf01a9016e01d6d302556702dac5a4032b3ded03])
                (.branch 164
                (.leaf [
                  0xd3ce02675502392b022f0c8903cf973ded04])
                (.branch 151
                (.leaf [
                  0xda0155012f01392b02f2e3ce0c04d3a1b6c504])
                (.branch 206
                (.leaf [
                  0xda013901675502a995023d2bed03a12fb603])
                (.leaf [
                  0xf2e3cf03556702a9a10289d3dc032b3ded03da95b6c5046e0c2f03,
                  0xd6013901])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )))
            (.branch 66
              (.branch 220
                (.leaf [
                  0xe301cb01c1015d18024611022aecbc03ed9a679f04])
                (.branch 137
                (.leaf [
                  0xed01cb01644602c7e5d603739ab8a9049f22556704])
                (.branch 103
                (.leaf [
                  0xcb01bba9025d1802ecebe303d373e5032adabca704])
                (.branch 115
                (.leaf [
                  0xe301c7014601cbec02185d02edbbac8b042adaa7bc04])
                (.branch 188
                (.leaf [
                  0xeb012201180197edb8036411554604aca98b9a04])
                (.leaf [
                  0xd3c1e5039f55220397d6b8c704ecdacba7042f11644604aced9a8b04,
                  0xebe302a9bb022a185d03])
                )
                )
                )
                ))
              (.branch 167
                (.branch 61
                (.leaf [
                  0xe301b80139d4029a675522042d186e5004])
                (.branch 234
                (.leaf [
                  0x9a01464302396e0211555003e3d4cf5704])
                (.branch 34
                (.leaf [
                  0xe501d401b8ed0211e30250186e03640ad69704])
                (.branch 103
                (.leaf [
                  0xe5736e03d4cfe3032b3957030a2d3c1804])
                (.branch 151
                (.leaf [
                  0x8b01e3d402503c024355022d2b190318395703])
                (.branch 25
                (.leaf [
                  0xedb89a0339506e0343465503e3d4cf5704])
                (.leaf [
                  0x393702c70ad6b804e3d457cf043c18506e048b28e52b041173645504,
                  0x2d01ed9a02464302])
                )
                )
                )
                )
                )
                )
                (.branch 234
                (.leaf [
                  0x7557cf43046e1ba12f04e366da480454d4cbb604ce0c899804,
                  0xbbaca40355461103c5392abc04509a9503])
                (.branch 61
                (.branch 182
                (.leaf [
                  0xf2016e2d02dca92203e389ce0c0467559a5004])
                (.branch 188
                (.leaf [
                  0xdcd4029a67552204a1a4a9b804182d1b5004])
                (.branch 80
                (.leaf [
                  0xf201b8015d01bb9802222a02c5cba403d4e3ce8904])
                (.branch 164
                (.leaf [
                  0xd3019801ec2a391b049a675522045dce890c04])
                (.branch 137
                (.leaf [
                  0x950122a902cbc539036755b89a04a12d1b6e04])
                (.leaf [
                  0x5567b89a0422a9bbdc045d2d2aa104c5cb189504f20cec1b04,
                  0xe3da02c16e02399802d3d4ce03])
                )
                )
                )
                )
                )
                (.branch 93
                (.branch 220
                (.leaf [
                  0xf2016e0111c102eccb751b049f9a67ed04])
                (.branch 154
                (.leaf [
                  0xf201d6d3022f1102c5c7a403751beccb04])
                (.branch 193
                (.leaf [
                  0xf201eb01c501229f02a9976403751beccb04])
                (.branch 151
                (.leaf [
                  0xf201eb01d301c5a402228b022f5002751beccb04])
                (.branch 237
                (.leaf [
                  0xcb9802736e02372202c7c5a4036450112f04])
                (.leaf [
                  0xbb98eb0367372f03a9ac228b04f2751bcb046eb8c7a4041164507304,
                  0x9f01ecc502e5d6d303])
                )
                )
                )
                )
                )
                (.branch 152
                (.branch 34
                (.leaf [
                  0xec01e56e02b80a0248ed02d4c5daa4046450d3d604])
                (.branch 25
                (.leaf [
                  0x6e014301edec02d4c5a40355500246a9b8032adacf4804])
                (.branch 80
                (.leaf [
                  0x43012a01e50a02463702d4c5a403edcfb8039f8b2b2804])
                (.branch 40
                (.leaf [
                  0xec01d3c502a9ed0255436403dad4cf48046ea4b8c704])
                (.branch 184
                (.leaf [
                  0x8b013c9f02436402d4c54803e537d3032dec2ada04])
                (.leaf [
                  0x43cf480367374603e573d6d3042dec2ada04550a64c7042b9fed8b04,
                  0xa9016e3c02d4c5a403])
                )
                )
                )
                )
                )
                (.branch 34
                (.branch 188
                (.leaf [
                  0xed01a401641102d4a1eb030a97b803181b5003])
                (.branch 203
                (.leaf [
                  0xe301edc1b80397890290640a03a16e50eb04])
                (.branch 212
                (.leaf [
                  0x1801e5c10a03ec1bed03b8976e0364115003])
                (.branch 80
                (.leaf [
                  0xb601ede502f289ce03b80a9703c590e3a404])
                (.branch 227
                (.leaf [
                  0xed01649702b6a1d3036e182f030ad6c1b804])
                (.branch 161
                (.leaf [
                  0xc10197ed02da18950390640a03ce0c118904])
                (.branch 137
                (.leaf [
                  0xc5011bb602e5d6ed0390640a036eb895a404])
                (.leaf [
                  0x112f0297b8ed03900a6403d3e5d6c1041b0cecce0418a495b604,
                  0xf201eb6e02dac54803])
                )
                )
                )
                )
                )
                )
                )
                (.branch 80
                (.branch 159
                (.leaf [
                  0xce01b80137012ac5020ae502ac43bb036657758904])
                (.branch 207
                (.leaf [
                  0xa40189014601e5193703c5b6cbbc042b0a285404])
                (.branch 84
                (.leaf [
                  0xa4012a0197b8028b199003cebce3e50443acbb03])
                (.branch 137
                (.leaf [
                  0x4301edb82b0390374603cbc5b6a4040a2819e504])
                (.leaf [
                  0xbc2ab603379746038bedacbb04a4e3c59004cb5775f2042b1928e504,
                  0xd4ce02664302b80a02])
                )
                )
                )
                )
                (.branch 188
                (.branch 103
                (.leaf [
                  0xeb01cf01a4011b1802a973dc0357d4a103542b0a2d04])
                (.branch 115
                (.leaf [
                  0xd4018b011bed02374602aca4a1031857cf032d2b5403])
                (.branch 139
                (.leaf [
                  0x43011b01b8a402543702119702182d0a03d45775a104])
                (.branch 151
                (.leaf [
                  0xeb01554302a4d4a1031b19182d042b54755704])
                (.leaf [
                  0xcf7557d4042d0a285404aca9a4a10411645543042bed9ab804,
                  0xebdc024637021b181903])
                )
                )
                )
                )
                (.branch 212
                (.branch 103
                (.leaf [
                  0xec01bb0173a902186e022be50a033c1b2a2d04])
                (.branch 151
                (.leaf [
                  0xc10166015543022b8b02ec3c2a031b182d1904])
                (.branch 25
                (.leaf [
                  0xac016e2a02edec660355464303bba9b89a04])
                (.branch 154
                (.leaf [
                  0xc701ec66023c0a02464311032d2a1b1804])
                (.branch 193
                (.leaf [
                  0xa90166012b013cec0255464364042d2a181b04])
                (.branch 10
                (.leaf [
                  0xbb013701ec6602461143036e2a1b03aca98bed04])
                (.leaf [
                  0xed66ec03c7b82b033c3728036455431104bbaca98b042a1b186e04,
                  0x46012d01e57302])
                )
                )
                )
                )
                )
                )
                (.branch 110
                (.branch 17
                (.leaf [
                  0xbb019f014801d60a02dac5900337a9dc0375f2edcf04])
                (.branch 103
                (.leaf [
                  0xd301cf48020a2b02bba9dc03f2ece38904b6cbc5da04])
                (.leaf [
                  0x2b0a19280489f2ec7504cbc5da4804e3cf909f04d664dcd304,
                  0xb601430137554603edbbaca904])
                )
                )
                (.branch 137
                (.branch 159
                (.leaf [
                  0xe501c50143011b01b8a99503393702640ad6c704])
                (.branch 184
                (.leaf [
                  0xe501900139c5024364022d1bcb033c37281904])
                (.branch 25
                (.leaf [
                  0xcf01a101cb390255464303a9ed9a03c5b6a49504])
                (.branch 154
                (.leaf [
                  0x9001d6c702434602391bcb033c2d0a03a1b6c5a404])
                (.leaf [
                  0xed2be503554373033c2d1b03b6c595a4042867463704640ad6c704,
                  0xa9a102cf9002cb3902])
                )
                )
                )
                )
                (.branch 159
                (.branch 220
                (.leaf [
                  0x950166570211c1022a394803ec1b750c04])
                (.leaf [
                  0x37d3e503ac95eb03392a48c50464112f4304750c1bec040ac7d6c104,
                  0xce01bbb8a903da665703])
                )
                (.branch 193
                (.branch 87
                (.leaf [
                  0x3c01ebdc0290c5022d1b2aec04a997466404])
                (.branch 236
                (.leaf [
                  0x9001542b02dca997034818025543644604])
                (.branch 27
                (.leaf [
                  0xeb019001542b02a997dc0348c5025543644604])
                (.branch 72
                (.leaf [
                  0xeb0190015501f27554033c2d0c03a997dc6404])
                (.branch 197
                (.leaf [
                  0xf201eb01a997022b75023c2d0c035543644604])
                (.leaf [
                  0xebcee303a997dc035466da03cb0c75f2045543466404183c2d2a04,
                  0xa1019001392b02])
                )
                )
                )
                )
                )
                (.branch 203
                (.branch 100
                (.leaf [
                  0xe301b8a1023c37022b2a2803acedbbcf04])
                (.branch 184
                (.leaf [
                  0xe301ac012a01908b026643023c37281904])
                (.leaf [
                  0xbba1eb0366e3cf0367554643042b280a190437dca99704aced9a8b04,
                  0xc7019073023c2a02])
                )
                )
                (.branch 220
                (.branch 27
                (.leaf [
                  0x9a0190cf0254950248572b036746112804])
                (.branch 42
                (.leaf [
                  0x4601ed9a02e39590035766540319116703])
                (.leaf [
                  0x46900275ed6703193c18032d282b540411e30cec0448cf665704,
                  0xf2a1029a950239b602])
                )
                )
                (.branch 207
                (.branch 25
                (.leaf [
                  0x3901554602a4a1a9030c2f025495c5b604])
                (.branch 40
                (.leaf [
                  0xeb01d30155013901a995020c1b022f6402a4c5a1b604])
                (.branch 47
                (.leaf [
                  0xeb01c50155013c3902e5d6d303542b0a03a9a49503])
                (.leaf [
                  0x1b3902e573ebd60454553703c5b6a4a1043c0c2d0a04466411d304,
                  0x67012b01a99502])
                )
                )
                )
                (.branch 103
                (.branch 161
                (.leaf [
                  0x73013901e3ce0c03542b0a03da95183c04])
                (.branch 218
                (.leaf [
                  0xeb01d301a9bb02392b02f20cce030a7302])
                (.leaf [
                  0xa9a49503d3e57303ec3c1b3904542d0a2b04f20ce3ce042a18c5b604,
                  0xebbb02574802])
                )
                )
                (.branch 161
                (.branch 10
                (.leaf [
                  0xce019501393702ed8b9a034311460366dae303])
                (.branch 17
                (.leaf [
                  0xc7019a01908b026654ed033937023c18da9504])
                (.branch 100
                (.leaf [
                  0xed01393702e3ce0c0328542b03da95183c04])
                (.leaf [
                  0x43550266e30c0390197303ed9a8b2b043c18da95045446372804,
                  0xce013901c79702])
                )
                )
                )
                (.branch 235
                (.branch 24
                (.leaf [
                  0xd301a99702f2750c03555437032b281103])
                (.branch 42
                (.leaf [
                  0xa901665702d3110290a4020a970255543703])
                (.branch 84
                (.leaf [
                  0xd301a901480190a4023c39029711022f1b0c03])
                (.leaf [
                  0xf2756603551102dac5a490043c2837034839572b042f2d1b0c04,
                  0xd301a9010a9702])
                )
                )
                )
                (.branch 43
                (.branch 47
                (.leaf [
                  0xd601660155013cda02a99702f2e3ce03c590a49504])
                (.branch 149
                (.leaf [
                  0xce01bb01730166013701f2ec1b0c044655644304])
                (.branch 164
                (.leaf [
                  0xce01730166013797023cec1b0c044655436404])
                (.leaf [
                  0xacbb02f2e366035546430318dac59004a997736404ce0cec1b04,
                  0xd601b6013c3702])
                )
                )
                )
                (.branch 24
                (.leaf [
                  0x46288b0354f275ed0473d3d6e5046455431104b8a99a9704,
                  0xc7013701bbac02ece3ce0c04])
                (.branch 100
                (.leaf [
                  0xe3ce5748042d283c03acbba403f27554ed042a0cec1b0495c5b6da04,
                  0xe501b801393702])
                (.branch 236
                (.leaf [
                  0xbb8bac039095a4035755430328543746040ad6e51904b8a99a9704,
                  0xc7014801d37302])
                (.branch 115
                (.branch 218
                (.leaf [
                  0xc7014601393702f2ce0c03edbbac8b04])
                (.leaf [
                  0x463702edbbac8b042d2a3c03395748035495b6c504e3f20c1b04,
                  0xce016601c7a402])
                )
                (.branch 237
                (.leaf [
                  0xb6392a03283702e3ce0c570446432f1104daa495c504190a2d3c04,
                  0x9001c75502])
                (.branch 149
                (.leaf [
                  0x55370266f275030a2819e504394857032f114643042d2a1b0c04,
                  0xd3ce02bb8b02])
                (.branch 27
                (.leaf [
                  0x48c502bbac8b0355114303e5d6c7a4049aa9b897045428374604,
                  0xd3015701900a02])
                (.branch 40
                (.leaf [
                  0xc75502d3b602f2ce7503ac2f43033948c503bbb8a9a4040ce3665704,
                  0xda9002])
                (.branch 164
                (.leaf [
                  0xce48020a97022f43023c392a0319d311036657750c045554463704,
                  0x9a8b02])
                (.branch 55
                (.leaf [
                  0x2d01bb8b02e348ce03c7b80ad60411ac4303dac52ab6046657f20c04,
                  0x7501])
                (.branch 87
                (.leaf [
                  0xbb012f2a02e5d6c703ac11d30390468b033c2d0a19049aa9b89704,
                  0xc501])
                (.branch 10
                (.leaf [
                  0xd301bb0175f2ce03392ab603a99a8bac0446432f110466dac54804,
                  0xe301])
                (.branch 17
                (.leaf [
                  0xe501900139013c2d02b8d6c703f275665404bba99a8b042a48c5da04])
                (.branch 197
                (.leaf [
                  0xbb013c01f27502554302e5d6190346b897032f2d0c03aca99a8b04])
                (.branch 70
                (.leaf [
                  0xce01b6390266e302ac9abb033c2dda03c719d6e5042a75f20c04])
                (.branch 42
                (.leaf [
                  0x90015401d3ce02bbb8970366e302554302c719e5d604aca99a8b04])
                (.branch 229
                (.leaf [
                  0xb601a901900148390255b8023c0c2d03f266755404bbac2f4304])
                (.branch 187
                (.leaf [
                  0xd30190013901555402e3664803c7d619033c2dda0375f20cce04])
                (.branch 12
                (.leaf [
                  0xd30155013901484302901902d697b8c704da54b603aca99a8b04])
                (.leaf [
                  0x2fb602e3ce4803b897c7d604f254756604aca99a8b043c2dda03,
                  0xd3013901554302901902])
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

private theorem ok_Table2Half_c30 :
    checkPm1HalfCert 244
      0x43c281458c8a21b40169285a18a00002840d020b1014c3280ad040b0a1410 10
      t_Table2Half_c30 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_30`. -/
theorem Table2Half_244_chunk_30 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43c281458c8a21b40169285a18a00002840d020b1014c3280ad040b0a1410 10 c = true :=
  ⟨t_Table2Half_c30, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c30⟩

private def t_Table2Half_c31 : NatCert :=
  (.branch 199
    (.leaf [0xe301cb9602421693033e5cb63904])
    (.branch 62
      (.leaf [
        0xe8019601b9d6b80342931603e52e2b0d04])
      (.branch 196
        (.leaf [
          0xe3019301b8ee029682025c39cb03422e4003])
        (.branch 184
          (.leaf [
            0x5001e5e302a05c029693cb03160d423904])
          (.branch 229
            (.leaf [
              0x969102555002d9b65c031693423904])
            (.leaf [
              0xb9cbd603169396032b0d2e40046e50829104b6d95cee046547423904,
              0xa001e8e302945502]))))))

private theorem ok_Table2Half_c31 :
    checkPm1HalfCert 244
      0x41280240089003400001005a000400004020102100854200480000402000 9
      t_Table2Half_c31 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_31`. -/
theorem Table2Half_244_chunk_31 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x41280240089003400001005a000400004020102100854200480000402000 9 c = true :=
  ⟨t_Table2Half_c31, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c31⟩

private def t_Table2Half_c32 : NatCert :=
  (.branch 196
    (.leaf [
      0xec017001b8ee02422e029f968203cbf21b7504])
    (.branch 199
      (.leaf [
        0xec019f01420173703e0337169603cbf21b7504])
      (.branch 115
        (.leaf [
          0xf201e801a03702b9ec02421b0d1604d9c5cbee04])
        (.branch 238
          (.leaf [
            0xd6017047022e0d02f2751b42049f96829104])
          (.leaf [
            0x37e5a02e0450649482041670e80d04ec75b9cb04913e6e4704,
            0xc5019f9602d6b8d903f21b4203])))))

private theorem ok_Table2Half_c32 :
    checkPm1HalfCert 244
      0x45120024008b0030000018052000400294010000100844080400008402000 9
      t_Table2Half_c32 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_32`. -/
theorem Table2Half_244_chunk_32 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45120024008b0030000018052000400294010000100844080400008402000 9 c = true :=
  ⟨t_Table2Half_c32, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c32⟩

private def t_Table2Half_c33 : NatCert :=
  (.branch 101
    (.leaf [0xd01967502ee46553704ea28190a04])
    (.branch 10
      (.leaf [
        0x5001e8d902463702f27566036e5c473e04])
      (.branch 115
        (.leaf [
          0xf20146012d013c3702e8d9c7ee040d660c03])
        (.branch 199
          (.leaf [
            0x5c3e02f2756603372846033c2d960c04])
          (.leaf [
            0x5546b8ee049675660c0428e5d6ea046e503e47043719829104,
            0xf201645c023c2d02e8d90dc404])))))

private theorem ok_Table2Half_c33 :
    checkPm1HalfCert 244
      0x4452002400090010000000042000400284070102100c05080210002003400 9
      t_Table2Half_c33 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_33`. -/
theorem Table2Half_244_chunk_33 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4452002400090010000000042000400284070102100c05080210002003400 9 c = true :=
  ⟨t_Table2Half_c33, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c33⟩

private def t_Table2Half_c34 : NatCert :=
  (.branch 27
    (.leaf [0x7001bc9f0257480237a04603e8d9c5d404])
    (.branch 57
      (.leaf [
        0xda01ce7502a09f4603e8d9700366f2e303])
      (.branch 182
        (.leaf [
          0x7001f2ce02506e02463716a00466e34803])
        (.leaf [
          0xb9da846604d4cbce5704ec2a93750450653e47045cbcc54804,
          0x6e01f2e39f03e8d97003463716a004]))))

private theorem ok_Table2Half_c34 :
    checkPm1HalfCert 244
      0x4110806104820124000018008001000214060108101c04280040008400000 9
      t_Table2Half_c34 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_34`. -/
theorem Table2Half_244_chunk_34 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4110806104820124000018008001000214060108101c04280040008400000 9 c = true :=
  ⟨t_Table2Half_c34, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c34⟩

private def t_Table2Half_c35 : NatCert :=
  (.branch 27
    (.leaf [0xd401ea5802829402c4d62803bcc59003])
    (.branch 188
      (.leaf [
        0x948202d47e02ea5828034765500316182d03])
      (.branch 101
        (.leaf [
          0xe30194017e01cbb90258ea022a16280318da9003])
        (.branch 236
          (.leaf [
            0xd60158019482026e185c03d47e900316c42803])
          (.branch 24
            (.leaf [
              0x5801948202f27e02b94702d6c428030ce3d4ce04])
            (.branch 185
              (.leaf [
                0x948202f27e0258ea02c55ce3d4042a162803])
              (.branch 212
                (.leaf [
                  0xea01c4016658028294023c6e5003162a2d2804])
                (.branch 42
                (.leaf [
                  0xc4017e01e36602d6cbce03ea58900382945003])
                (.branch 45
                (.leaf [
                  0xce015801c4d602829402f2e36603b6395cc504])
                (.leaf [
                  0xb6475c03ea589003f20ccecb0416c4280366e3dac504393c6e5004,
                  0xd6017e01948202])
                )
                ))))))))

private theorem ok_Table2Half_c35 :
    checkPm1HalfCert 244
      0x4140804504830124000000011000440004060110100801200250009401000 9
      t_Table2Half_c35 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_35`. -/
theorem Table2Half_244_chunk_35 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4140804504830124000000011000440004060110100801200250009401000 9 c = true :=
  ⟨t_Table2Half_c35, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c35⟩

end ForbiddenDifferences
