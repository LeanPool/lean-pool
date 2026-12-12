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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 18)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c84 : NatCert :=
  (.branch 208
    (.branch 137
      (.leaf [0xc30196014795023a5bc403a11b9303])
      (.branch 147
        (.leaf [0xe3da02c4a3023b180268654703])
        (.branch 93
          (.leaf [
            0xa3019601f23b02c447aa03c31bec7504])
          (.branch 27
            (.leaf [
              0xd401a30196016854025bc43a033baa9503])
            (.leaf [
              0xe33bd4037e5b3a032aeca103686547036c750cf20418da95aa04,
              0x9601c4a30254c302])))))
    (.branch 152
      (.branch 169
        (.leaf [
          0xec011601d4c502706e5c3b045dcfda2a04])
        (.branch 213
          (.leaf [
            0xa4015001df70022ac502465b025c856e3b04])
          (.branch 112
            (.leaf [
              0x5001d4a402ea8b0403ec2ac5da0446585d03])
            (.branch 88
              (.leaf [
                0xec018201d4a4021604025c856e03dac5c32a04])
              (.leaf [
                0x164602d4a43b03ea048b2204dac52ac3043a5b495d04765c6e8504,
                0xdf01eccf02825002])))))
      (.branch 110
        (.branch 117
          (.leaf [0xe301a94602d9dac503ea3a5d03])
          (.branch 93
            (.leaf [
              0xf201aa01169602d9a92203c5c3eccb04])
            (.branch 147
              (.leaf [
                0xd901cf0146010401e3897ada04eaa958d504])
              (.branch 213
                (.leaf [
                  0xd901aa897a035b467e03cbc5b6a704])
                (.leaf [
                  0xcf5b58033a1604037ae3f2ec04aaa7897e04464922a904b6c5cbda04,
                  0x9601d9d402eac302])))))
        (.branch 167
          (.branch 213
            (.leaf [
              0x8f7a02706502465be203853b9a5004])
            (.branch 226
              (.leaf [
                0xc30196013b01cf76027a6c021804029a85228b04])
              (.branch 133
                (.leaf [
                  0xe301c30196018f015b0165d40258496c0318ea0403])
                (.branch 73
                (.leaf [
                  0xe301c30176ea028f50180396828b0365d47a03])
                (.branch 139
                (.leaf [
                  0x6c01655002a3701603e3d43b03188f7a03])
                (.branch 22
                (.leaf [
                  0xea01e3018f018201cf9a220365d47a0358503b03])
                (.branch 88
                (.leaf [
                  0xe30196019a8f021804028270c30365d47a03])
                (.branch 154
                (.leaf [
                  0xd40196014601708202ea1804036ce37a03])
                (.branch 112
                (.leaf [
                  0xea01d40146019604026ce37a03508f1803])
                (.leaf [
                  0xeac302d465027646023b3a025b8250036ce3cf0396042203188f7a03,
                  0xa301])
                )
                )
                )
                )
                )
                ))))
          (.branch 117
            (.branch 217
              (.leaf [
                0xe301af46023af1028250850318ea5d03])
              (.branch 80
                (.leaf [
                  0xf1016801a4e302468b02ea3a5d035cc5bcdf04])
                (.leaf [
                  0xc4a3e23a04a4953baf045c3e476504f1e3dac504859aa9df04,
                  0x4601bc4d028b688203ea185d03])))
            (.branch 218
              (.branch 169
                (.leaf [
                  0xce01c4013b5c02931670037ef20c6c04])
                (.branch 58
                (.leaf [
                  0x82017601a1475c03af224603f20cce6504])
                (.branch 112
                (.leaf [
                  0x9a01c4a102ea040246588b03ce0cf26c04])
                (.leaf [
                  0xaf9a3b0304ea7603ce5c476504937e6ca1048285228b04165b464904,
                  0xc401f20c0258a302])
                )
                ))
              (.branch 226
                (.branch 147
                (.leaf [
                  0xa4013e01cf9a027a6802d504a9034d3b1803])
                (.branch 242
                (.leaf [
                  0xc30196013e019a8576035d18950322a98b0404])
                (.branch 93
                (.leaf [
                  0x7601ecc302a43b022296021b4d3e03a98b9a8504])
                (.branch 27
                (.leaf [
                  0xcf01bc019601a968025422023ba49503768b859a04])
                (.leaf [
                  0x54c3027ecf6c03689a8576043b18a495043e2a0cec0404a98b2204,
                  0x7a01d59602bc4d02])
                )
                )
                )
                )
                (.branch 93
                (.branch 77
                (.leaf [
                  0xaa01f1ec02c31602229a8ba904a4cbb99604])
                (.branch 169
                (.leaf [
                  0xc401f2f102703b0296b9021b1602cbecc53e04])
                (.branch 62
                (.leaf [
                  0xf201df01c301a31602b9aa96a4048b229a8504])
                (.branch 217
                (.leaf [
                  0xf2f102aa9602858202c3af1603ec1bb95004])
                (.branch 80
                (.leaf [
                  0xf201c301228b02f1dfc5037616700396a4cb03])
                (.branch 112
                (.leaf [
                  0xc4aa029a8b02f21b02c5f1ec03a496cbb904])
                (.branch 133
                (.leaf [
                  0xf2014701c5f102afc30296aaa403b91beccb04])
                (.branch 175
                (.leaf [
                  0xf201c501760196cb02a382f103471bb9ec04])
                (.branch 203
                (.leaf [
                  0x760147013b01f18202c4a31603228b9a03])
                (.leaf [
                  0xdf7602f23b0247ec1b03c4c5c30316a3f103228b9a03aaa4b99604,
                  0x8201])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 62
                (.branch 147
                (.leaf [
                  0xd501ce01a418027a68b9039acfa303ea04dfa904])
                (.branch 169
                (.leaf [
                  0xbc0154017a6c0218160296ceb9037ecfd4f204])
                (.branch 213
                (.leaf [
                  0x7e017a015401cebc02df9a856804a4b995aa04])
                (.branch 149
                (.leaf [
                  0xcf01c3ce027a68f2033a16850322ea048b04])
                (.branch 58
                (.leaf [
                  0xc301bc016801cf2202a418027ad4f20396b9aace04])
                (.branch 207
                (.leaf [
                  0xea017a01bcdf0254680216c30403a496b9aa04])
                (.branch 170
                (.leaf [
                  0xd4016c01c39a0268f202a3851603ea04228b04])
                (.leaf [
                  0x7ec3027a6c02df9a6803a496b903a38516038b22ea040454d4f203,
                  0x1801cebc02])
                )
                )
                )
                )
                )
                )
                )
                (.branch 169
                (.branch 242
                (.leaf [
                  0xc40196b9027016025c18c5b604])
                (.branch 197
                (.leaf [
                  0x8901961602cf7e70031bb90c03])
                (.leaf [
                  0x96b9ce0370931603183b897a044d2ab6bc0454cb5cd4046cec0c1b04,
                  0xc401f1e3027ecf02])
                )
                )
                (.branch 147
                (.branch 122
                (.leaf [
                  0xce01a401504d02ead504039acf0246df5803])
                (.branch 80
                (.leaf [
                  0xf101cf014601d9a402ea04d5035ccee3038968df03])
                (.branch 217
                (.leaf [
                  0x8201e3cf02af4602b9890258f102ea0418d504])
                (.branch 101
                (.leaf [
                  0xb901e3cf02df46028fa302ea0418d5043b4d5803])
                (.branch 163
                (.leaf [
                  0xe3ce02af4602ea04df0368b94703183b5c03])
                (.leaf [
                  0xa4b9029aaf02ea04d50347cee30389688f035c4d3b18044658df03,
                  0xcfc402f18202])
                )
                )
                )
                )
                )
                (.branch 92
                (.branch 213
                (.leaf [
                  0xf101c401a4019a9502896802467e020c50b903])
                (.branch 108
                (.leaf [
                  0xf101c4019a019601460168b90282a35003ea04c38b04])
                (.branch 139
                (.leaf [
                  0xc401f2a402957e02ec0c50b904f14916a304])
                (.branch 163
                (.leaf [
                  0x7e0168f202224602ea04c303b996ec0c04])
                (.branch 73
                (.leaf [
                  0xea01c40182c302a49596038968f20350ec0cb904])
                (.branch 185
                (.leaf [
                  0x8201f2ea029acf027e3a021604c30346582203])
                (.branch 195
                (.leaf [
                  0x5001f13a02a49695038968f203cf225803])
                (.branch 242
                (.leaf [
                  0x8201584602c43a16039a95500304962203])
                (.branch 34
                (.leaf [
                  0xa4016801f1ec02955002c43a16037e890c03])
                (.branch 58
                (.leaf [
                  0xcf014601a49502896802825002ec0c9603])
                (.branch 80
                (.leaf [
                  0xf101ea01cf01a401896802467e0296041603])
                (.branch 150
                (.leaf [
                  0xf101ea01c4019a018968027ecf02465802])
                (.leaf [
                  0xea01c401a49502f18202cfec02689a02465802041602890c7e03])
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
                (.branch 122
                (.branch 34
                (.leaf [
                  0x7601cebc023a1602a4b695035b504d03c30c7e03])
                (.branch 58
                (.leaf [
                  0xcf01b6015001c3ce0276460296a49503bc4d2a0c04])
                (.branch 118
                (.leaf [
                  0xc301a4015001495b02bc2a0254b6950396ce0c03])
                (.branch 195
                (.leaf [
                  0xa49602cf4902dfbcb695045b50584d04])
                (.branch 73
                (.leaf [
                  0xce015001ea8b02b6df0296a495030c2a4dbc04])
                (.branch 91
                (.leaf [
                  0xce01a40154012a01ead5020c049603dfbcb69504])
                (.branch 223
                (.leaf [
                  0xce01a4018b01540150017ecf022a0c0216d59603])
                (.branch 12
                (.leaf [
                  0xea01a4019a01700146160254b69503cfd5588b04])
                (.branch 139
                (.leaf [
                  0xce01a4017e015001167002bc2a4d035495b603])
                (.branch 149
                (.leaf [
                  0xea01ce01704d022acf02465802d5041603])
                (.leaf [
                  0xea01ce01a4017e70029a500254460296041603bc4d2ab604d558cf03])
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
                (.branch 149
                (.branch 139
                (.leaf [
                  0xa1014dc402f1ceec03704916030cf22a1b04])
                (.branch 22
                (.leaf [
                  0xea01a10189014d01826802cf5822030cceecf204])
                (.leaf [
                  0x465b02ead5043a042a89f203704d857604ec0c1bc304584922cf04,
                  0xf1ce02c4a102688202])
                )
                )
                (.branch 242
                (.branch 139
                (.leaf [
                  0xdf0118c5b603a370491604b9aa50c404])
                (.leaf [
                  0xb9aa960318040249a370039a5b50470446af22df04853a16c404,
                  0xc38202765802d9b6c503])
                )
                (.branch 71
                (.branch 213
                (.leaf [
                  0x85015401f18f02afa43b037e0c8903dfbccbc504])
                (.branch 223
                (.leaf [
                  0xcf018f01c3540296820216a3023ba418037e0c6c03])
                (.branch 108
                (.leaf [
                  0x96017601f1bc02c354023baf0285a3820318ea0403])
                (.branch 22
                (.leaf [
                  0xea01bc018f01820154cb02cf5822033ba4c5037e0c8903])
                (.branch 24
                (.leaf [
                  0xbc01af01960176015401c37e0c03f1a3583a0485822203])
                (.branch 34
                (.leaf [
                  0xc3018f017601bccb023aa3f1037e890c033ba4c503])
                (.branch 58
                (.leaf [
                  0xaf01bc8902cf760282c302a48fc50396cb0c03])
                (.branch 195
                (.leaf [
                  0xf1bc02a49602853b02cf765803898fa303])
                (.leaf [
                  0x7e01f1bc02858202afa43b0396040c0354cbc50358cf7603898fa303,
                  0xea01])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 197
                (.branch 139
                (.leaf [
                  0xaa7e02a316704904b9501b0c04])
                (.branch 22
                (.leaf [
                  0xea019a01897e02826802cf582203b9aa0c5004])
                (.leaf [
                  0x5b4602766870033aea04d504aa890c7e04a3859a500458cf492204,
                  0xaf01b91b02829602])
                )
                )
                (.branch 223
                (.branch 27
                (.leaf [
                  0xc40154013b01a4a302968b82035bcf4903])
                (.branch 207
                (.leaf [
                  0xb9018f01820154013b0116c302a1a49603650c5003])
                (.branch 12
                (.leaf [
                  0x5401c4a1023b18a4038b825b03d54916a304])
                (.branch 80
                (.leaf [
                  0xce017e015401a4e3028b96022ac302d516496c04])
                (.branch 213
                (.leaf [
                  0xb9017e0154013b012a0165ce025bc402a48fa103])
                (.branch 164
                (.leaf [
                  0xc4015401ecce028b82027e495b032a16c303])
                (.branch 22
                (.leaf [
                  0xb9018f0154018b8202e33b027ea10265ecce03])
                (.branch 236
                (.leaf [
                  0x54018b82023b1802c4a38f037e5b4903])
                (.leaf [
                  0x54013b01b996022a1802e36cce035b7e49038b82c303c4a38fa104,
                  0x6501])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 12
                (.branch 58
                (.leaf [
                  0x8201cf1802766802af462203a4a1b6d904])
                (.leaf [
                  0x6854b6039acf5b033b464903a4a1d9a3041676857004d5588b2204,
                  0xc4af02f18202ea1802])
                )
                (.branch 207
                (.branch 170
                (.leaf [
                  0xf10146014d8202ea3a02d9b68f6804c31b041604])
                (.branch 182
                (.leaf [
                  0xf10196018901eac30250820246af3b033a041603])
                (.leaf [
                  0x96cba403ea043a0389bcb90382656803af4616c304a18f501b04,
                  0xf1015401d94d3b03])
                )
                )
                (.branch 22
                (.branch 217
                (.leaf [
                  0xe30182017e01ea5802ecb9500354aa8903])
                (.branch 137
                (.leaf [
                  0xea01cb019a01a1b6a403822202584d5003])
                (.branch 182
                (.leaf [
                  0xe3018201aace029a503b03ea588b2204])
                (.leaf [
                  0xe3ceec039a686503828b2203a18fa4d404bcb9cbaa04584d3b5004,
                  0xea017e015401])
                )
                )
                )
                (.branch 182
                (.leaf [
                  0xc3af46035b509a03aa89ce03a38570820458493a3b0404d5228b04,
                  0x9601f1e302ea7602])
                (.branch 80
                (.leaf [
                  0x96a4cb037e703a035446c303d968768b046ce3ce890404d5492204,
                  0xea01f1d4022abc02])
                (.branch 137
                (.leaf [
                  0xafc40296a4a1039a5b3a038576704d041b04d5c3044658492204,
                  0xea01d9cb02f18202])
                (.branch 213
                (.leaf [
                  0x2a4d02c4a18f037e465b03cbceb9bc04706865d9043bafa4aa04,
                  0xf10154019a8502])
                (.branch 217
                (.leaf [
                  0x8582027e6c02ea180403544602b996aa03ec2a1bc3045b58493a04,
                  0xaf01f1e302])
                (.branch 58
                (.branch 27
                (.leaf [
                  0xd401bc018201766802aaa49603af462203])
                (.leaf [
                  0x7601a18fd403826568032246af032a184d03cbbcecce04b996aaa404,
                  0xe301c301])
                )
                (.branch 195
                (.leaf [
                  0xe3bc0265d40296b9aa0385766803a35849f104183b4d036c8fa1a404,
                  0x5b012201])
                (.branch 34
                (.leaf [
                  0x7e7602686502a1a38f0318cbaa035b4dc403e33bd4a404b9ecce1b04,
                  0xf1bc02])
                (.branch 77
                (.leaf [
                  0xf1e3027eaa02ea8b04039a686503a18f6ca4045446490396b9ecce04,
                  0xcb01])
                (.branch 170
                (.leaf [
                  0xf1d402ea04027082026c1bece3049aa38f035b465849046885768b04])
                (.branch 27
                (.leaf [
                  0xaf9a0254d4025bc40296a4027082a3033b465849046885768b04,
                  0xea01f1bc02])
                (.branch 164
                (.branch 118
                (.leaf [
                  0x2a01825b02544902eccebcf104])
                (.leaf [
                  0x9a017e0154012a01ea048b03f1ceecbc04708285680458465b4904,
                  0xc401])
                )
                (.branch 73
                (.branch 236
                (.leaf [
                  0xd4018201c4af02188f02768b856804])
                (.leaf [
                  0xd401ea7602bce302af65022a18028fa1c40396b9cbce048b85826804])
                )
                (.branch 139
                (.leaf [
                  0xe301cb5402703b027e6c022a1802c4a38fa10465f1d403b9bcecce04])
                (.branch 236
                (.leaf [
                  0x8201c4af02d454021804027e5b029aa38f0358463b037668857004])
                (.branch 104
                (.branch 161
                (.leaf [
                  0x5b01ea180403f1e3cebc043b465803])
                (.branch 88
                (.leaf [
                  0x96012a01c4af02d47e02180402e3cebc03])
                (.leaf [
                  0xd40196016c012a01c4a3025b7e02af3b4603ea041803bcf1e3ce04])
                )
                )
                (.branch 196
                (.leaf [
                  0x9a0154012a019682027e7002ea180403f1e3d4036ccecb0358463b03])
                (.branch 206
                (.leaf [
                  0x54011801af9a027e5b022aa102ea047603a385827004583b4603])
                (.branch 59
                (.leaf [
                  0x5b015401a38f02bc2a02ea76040396b9cb036582f1037e6ca103])
                (.branch 241
                (.leaf [
                  0x96012a01af9a0254cb02705b02ea0418037e6ca10346857603])
                (.branch 112
                (.leaf [
                  0x9a015801e3d4022abc02544602ea0418036ca18f0396b9cb03])
                (.leaf [
                  0x54d402a3858203ea041803af659a0396b9cb03587646036c8fa103,
                  0xe3017e5b022abc02])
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

private theorem ok_Table2Half_c84 :
    checkPm1HalfCert 244
      0x6140c8631c8381240869a05688a2444615120391122c04c00040409401010 10
      t_Table2Half_c84 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_84`. -/
theorem Table2Half_244_chunk_84 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6140c8631c8381240869a05688a2444615120391122c04c00040409401010 10 c = true :=
  ⟨t_Table2Half_c84, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c84⟩

private def t_Table2Half_c85 : NatCert :=
  (.branch 211
    (.branch 60
      (.leaf [
        0xeb019301a9a402df6b022f980255405403])
      (.branch 110
        (.leaf [0xa901989302550a96400428c304b404])
        (.branch 4
          (.leaf [
            0x6b6802a4953b03409354033e2f986504])
          (.branch 101
            (.leaf [
              0xdf013b01c32802960a550393b4544004])
            (.branch 84
              (.leaf [
                0xeb01dfa90296a402393b022f0c1b3e04])
              (.leaf [
                0x2d019339980328c3b403df6b6803a43b95030a554096043e2f1b0c04,
                0xeb01a901]))))))
    (.branch 101
      (.branch 180
        (.leaf [
          0xa01a18f02463b02dfa74d0311253a03])
        (.branch 55
          (.leaf [
            0x61010a01a18f02b911023b4d0293cbbca704])
          (.branch 58
            (.leaf [
              0xc30196014d018fa102cbb9bca7045546a003])
            (.branch 85
              (.leaf [
                0xb901a18f02c3610219ea2803cbbca79304])
              (.leaf [
                0x3b4d020a544003b9cbbca704112546031661969304a019042804,
                0xdf01a18f02c3ea02])))))
      (.branch 175
        (.branch 185
          (.leaf [
            0x827302d98f26039354c503ea19043a04])
          (.leaf [
            0xbc39cb9304ea731904048fc5f1200447d9b668043c2d0c1b04,
            0x5401968202263a02ebdc8903]))
        (.branch 226
          (.branch 180
            (.leaf [
              0x64017a680226d602a7a495033e394d3b04])
            (.branch 60
              (.leaf [
                0x7a01d6a402a9a0024d26029354a70364614003])
              (.branch 64
                (.leaf [
                  0xd6017a6802bc4d3903a495a7032d040c1b04])
                (.branch 4
                (.leaf [
                  0xbc01a4017a6802613e02264d3b03549395a704])
                (.branch 27
                (.leaf [
                  0xbc0168540296646103a9a03703d63ba49504])
                (.leaf [
                  0x5468022d199603bc399303a9a037c3043ea74d0c04d63ba49504,
                  0x7a012601646102])
                )
                ))))
          (.branch 47
            (.branch 4
              (.leaf [
                0xa4019340026847e503aa5c6b540495d9c53b04])
              (.leaf [
                0xd968eb036b395c47040aea283c0493b4405404d6a4953b04,
                0xc5c302e51902aaa9029655251604]))
            (.branch 71
              (.branch 4
                (.leaf [
                  0xbc01a40182f102898f02403b025493cbc504])
                (.branch 55
                (.leaf [
                  0xeb010ad6028f8902c5a43b03cb93bc0c04])
                (.branch 25
                (.leaf [
                  0xdc01bc013ba402c325028f0c89035493cbc504])
                (.leaf [
                  0xdfbccbc504400a96038f890c03ea283ad6049354c3b4041625f1dc04,
                  0xeb8202a43b02])
                )
                ))
              (.branch 235
                (.branch 180
                (.leaf [
                  0xdf01a4010a018f395cc5043a11262004])
                (.branch 203
                (.leaf [
                  0xa9013c01208f0255400a0316283a3704])
                (.leaf [
                  0x26a90211551603c3935440048f39c55c040a2d3c0c042037283a04,
                  0x1b01dfbc02a49602])
                )
                )
                (.branch 220
                (.branch 27
                (.leaf [
                  0xbc01a0019661025446023b9502883a112804])
                (.branch 180
                (.leaf [
                  0xa1014601958f024d3b396e043a11202604])
                (.branch 110
                (.leaf [
                  0xb6016101260146c30296cb9303193a281104])
                (.leaf [
                  0x881996033b4d39032061a0038f2d0c3c0426113a2804b695cb9304,
                  0xbc01a101c3544603])
                )
                )
                )
                (.branch 32
                (.leaf [
                  0xc34640a9043c2d0aea04a495d93b049354b6cb04041996b404,
                  0x6801881602e5a1d6034d395c03])
                (.branch 203
                (.branch 100
                (.leaf [
                  0xa089028fa16e033a37283c04])
                (.branch 160
                (.leaf [
                  0x8f018825023b7350030a3a3c03])
                (.leaf [
                  0xf1552503614d82034640a9033c3b6e5004190a047304163a378804,
                  0xa101ea2802898f02])
                )
                )
                (.branch 136
                (.leaf [
                  0xc346405404e568dfa0043ba495c5041b040c3c04b9b6a79804,
                  0xaa010a014dbc39038fa12d03])
                (.branch 160
                (.leaf [
                  0x7ad93b033a2625110493a7b6c5041b503c39042daab90c04,
                  0xbc015401a48f029673640a04])
                (.branch 223
                (.branch 27
                (.leaf [
                  0x610154011101a43b020a82029640736404])
                (.leaf [
                  0x820a736404a18fa42d042611980c04393c3e50044061b49604,
                  0xb90154013b7a0216c39303])
                )
                (.branch 57
                (.branch 115
                (.leaf [
                  0xf101a1014601542d0289260c03d9a495a704])
                (.branch 10
                (.leaf [
                  0xa101950168014601b4610289261103a4a7d9a904])
                (.leaf [
                  0xcb4960395d62603f11164820454465540042dea281904a4a7d9a904,
                  0x6101e5a102896802])
                )
                )
                (.branch 115
                (.branch 152
                (.leaf [
                  0x3a01c5a4023c2d02c346371604])
                (.leaf [
                  0xa4a18fd904f13a3716047ab989aa042d3c1b0c0495c5b6a704,
                  0xbc9302264d0246c35403])
                )
                (.branch 12
                (.branch 55
                (.leaf [
                  0xd695027a6802616402b6a4a1035c3bc5d904])
                (.branch 100
                (.leaf [
                  0xe5a102543a2803d97a6803a495c5b604])
                (.branch 217
                (.leaf [
                  0xf101ea015401e5820246255503163a192804])
                (.branch 58
                (.leaf [
                  0x554602b6a49503e58268037a5cc5a104])
                (.leaf [
                  0x406102b6685403251646550495a4a9033b7a5cc504d6e5192804,
                  0xea01a101f18202])
                )
                )
                )
                )
                (.branch 59
                (.branch 180
                (.leaf [
                  0xe50a02a7a1022511f103688f9803])
                (.leaf [
                  0xf125111604e5bcb9031ba18f0396820a190493a7b6980404c3283704,
                  0x6101eaa902546802])
                )
                (.branch 84
                (.leaf [
                  0x1b3c0226112503e5d6bcb904504d3e8204a4d9a18f041604196404,
                  0xeaa902f17a02966102])
                (.branch 143
                (.leaf [
                  0x461102a7bcb9aa049361403a04552516960428c337b404190a046404,
                  0xead602824d02])
                (.branch 185
                (.leaf [
                  0xc5a19303462516030a554003d95c4d3e043719283a0404a9c36404,
                  0xea012601826102])
                (.branch 17
                (.leaf [
                  0xea0ad6e5043e1b4d6e049693614004a9a7a4a1042db4043c04,
                  0x6801c33702bc95c503])
                (.branch 150
                (.leaf [
                  0x46c3a903501b6e03d9b6c5bc04897a6b68043a28d62604a75c4d3e04,
                  0xf101eae502])
                (.branch 27
                (.leaf [
                  0x618202c5a495d904aa89bc6b044655256404280ae5d604403a37a904,
                  0xf101ea016801])
                (.branch 169
                (.branch 188
                (.leaf [
                  0x7a016101553e02190a022d28251604])
                (.leaf [
                  0xe5d6023c6e02619302897a6b032d28190a04552516f104b65c4d3e04,
                  0xc5019801])
                )
                (.branch 62
                (.leaf [
                  0x2d0a02bc93b4037a686b033a37251604a4aa95d604ea19042804,
                  0xc36402e52602])
                (.branch 188
                (.branch 40
                (.leaf [
                  0xa40161017a680250a10255406403])
                (.leaf [
                  0x6101263a0250a12d037a6882035546374004ea04190a042516c36404,
                  0xa401])
                )
                (.branch 40
                (.leaf [
                  0x614002a4c502686e02aa9593036455504d04a15c7a6b04d9b698a704,
                  0xf1018901])
                (.branch 100
                (.leaf [
                  0xaa01b437023a93026e2d3c03d9269895046b897a6804b6a7a4a104,
                  0xe501c501])
                (.branch 161
                (.branch 55
                (.leaf [
                  0x95018901680161014d0126010a01])
                (.branch 58
                (.leaf [
                  0x95014d01896802465502c3b48203])
                (.leaf [
                  0xea019501896802614d02402602f1190a820446251655043c04c3b404])
                )
                )
                (.branch 55
                (.leaf [
                  0x936102a46e2d0398897a6804264d5c6b0450d695aa04c5b6a7d904,
                  0xa01])
                (.branch 217
                (.leaf [
                  0x89013a0a02c3b49303aa502d03f16b6e8204554625160419ea3c0404,
                  0xe501])
                (.branch 25
                (.leaf [
                  0xaa500261c3026ea40268897a03554625039893a79504b66b5c4d04,
                  0xc5012601])
                (.branch 58
                (.leaf [
                  0xb45502897a0246c302502d02e56e68820498a795aa04b66b5c4d04,
                  0xc5a402])
                (.branch 77
                (.leaf [
                  0xf101b4930289687a03e50a4003d6a495aa044625c31604ea3c2d0404])
                (.branch 149
                (.leaf [
                  0x89015c014601eae50261b4c3030a5540037a6b6882042d04251604,
                  0xf101])
                (.branch 180
                (.leaf [
                  0xf1014601a4c502506e022625020ae5d603896898a704aa5c7a6b04])
                (.branch 107
                (.leaf [
                  0x5501a79802e5d6a4033c500293614003462516c3042dea0a0404])
                (.branch 195
                (.leaf [
                  0xb6a402f155027a6802265c020ad6e503502d6e039889a7aa04])
                (.branch 10
                (.leaf [
                  0x2601a46e0293610250aa0246251603687a8998045cc5b6a704])
                (.leaf [
                  0x50826e034655160326d6e503aa7a5c0325043c2d04896898a704,
                  0xf101ea01b6a4c50361409303])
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

private theorem ok_Table2Half_c85 :
    checkPm1HalfCert 244
      0x20c2492480828125086930168830404084932103120c15e80a1610a421410 10
      t_Table2Half_c85 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_85`. -/
theorem Table2Half_244_chunk_85 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x20c2492480828125086930168830404084932103120c15e80a1610a421410 10 c = true :=
  ⟨t_Table2Half_c85, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c85⟩

end ForbiddenDifferences
