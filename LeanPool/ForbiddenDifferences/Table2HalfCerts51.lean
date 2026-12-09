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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 51)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c239 : NatCert :=
  (.branch 234
    (.leaf [
      0xa1f40231ca025457028f689a037e0761de044d2a1ba704d4a495c504,
      0xc001bc013b01])
    (.branch 60
      (.leaf [
        0x545702b8a4c7034dc5d4039a8bed7604a7cab5a1045ec0de4c04,
        0xf401a0e5027e6102])
      (.branch 197
        (.leaf [
          0xb80a310376edb5032d1b7e03689a8be5046107de4c042237d50404,
          0xf401a0015e015701])
        (.branch 222
          (.leaf [
            0xc3a0027668e503b83b95031ba72a4d0422813704042da48fa104,
            0xd4010a01f4bc02])
          (.branch 118
            (.leaf [
              0xf42202caa7bc035e4c020ab802d4425754042a2d1ba104183ba49504,
              0x8f01c3a002])
            (.branch 76
              (.branch 45
                (.leaf [
                  0xed01d40131b802c768a003a7bc95ca04])
                (.leaf [
                  0xd44202a03102180a028f68c703a72aa11b0404d522ca04b83ba49504,
                  0xed01bc01]))
              (.branch 149
                (.leaf [
                  0xedb50257a102c33731032a1b0703688be5035ec061032d22d50404,
                  0xab014d010a01])
                (.branch 4
                (.leaf [
                  0x31013bc702c0ab6103f4e5689a045442d403bca72a4d04b88fa4a104,
                  0xb5017e01])
                (.branch 161
                (.leaf [
                  0xc7bc02ed07024d3b0281180a03688b9a035ed5c061045437312204,
                  0xc301ab01])
                (.branch 34
                (.leaf [
                  0xbca7020a4202c3b5b80368a0e5033bd44d03188fa403ed077e1b04,
                  0xab015e01])
                (.branch 160
                (.leaf [
                  0xc001a48f02cabca7037e0a81035e3bb803544257d4042a1b2d1804,
                  0xf401ed01])
                (.branch 184
                (.leaf [
                  0x81018b6802bc4da7037e076103f4e537032d182a1b045754d44204,
                  0xab01])
                (.branch 27
                (.leaf [
                  0x81015701b5f402615e023ba4d4039a8b68ca04543137030ac7e503,
                  0xbc01ab01])
                (.branch 229
                (.leaf [
                  0x81013b013101077e02caa74d032d2a1803d5c0c36104575442d404,
                  0xab01])
                (.branch 202
                (.leaf [
                  0x8f01c0ab022a07023b5e027e5702c35437030a2d180342a4d48104,
                  0xf401])
                (.leaf [
                  0xa7e0703c3318b9a045ed5c061043ba42d1804575442d404,
                  0xf401ab01edb502c78f6803813702bc4d2aa704])
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c239 :
    checkPm1HalfCert 250
      0x102420403004a9112008930420880240400102409030041882240409000490 11
      t_Table2Half_c239 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_239`. -/
theorem Table2Half_250_chunk_239 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x102420403004a9112008930420880240400102409030041882240409000490 11 c = true :=
  ⟨t_Table2Half_c239, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c239⟩

private def t_Table2Half_c240 : NatCert :=
  (.branch 143
    (.leaf [
      0x766402490a022ac302b9a7bcaa043b704d0334223746047319ea0404,
      0xa001f4cb02])
    (.branch 185
      (.leaf [
        0x4901c3a08e030a64022ac5a10370263b4d0434223746047319ea0404,
        0xf401d4017601])
      (.branch 59
        (.leaf [
          0xa0c302b6bc022281020ae2f103a7a11b2a0419ea37040468cbf4e504,
          0xce0176013401])
        (.branch 203
          (.leaf [
            0x7601b849023c2a0273645003a08e704d0446372234040aea190404,
            0xf101a1018901])
          (.branch 226
            (.leaf [
              0x8e7a02b8260276680237a0c30381a49503a72a1b4d04223c190404,
              0xbc0164012d01])
            (.branch 4
              (.leaf [
                0xf17a029550022a4d02e568f403ce89d42604b8a4a1aa04b6c5bca704,
                0x70014601])
              (.branch 60
                (.leaf [
                  0x2601aaa789037673e503b8494603d47af103a08e704d04c5b6a4a104,
                  0xf4016401])
                (.branch 129
                (.leaf [
                  0x34260219f4e503c3b84603cea7bcf1044d8e70a0042da12a1b04,
                  0x50017a6802])
                (.branch 161
                (.leaf [
                  0xf11902c38e02764602cebc8903264d70030a73ea64042237344904,
                  0x95016801])
                (.branch 241
                (.leaf [
                  0x5001c346028926022d22ea037068767304b64d2a1b04aaa495b804,
                  0xe501])
                (.leaf [
                  0xd489ce2604b8a495aa040aea647304a03719e504a72ab64d04,
                  0xf4bc02c38e027ac50276706803502d1b034934462204])
                )
                )
                ))))))))

private theorem ok_Table2Half_c240 :
    checkPm1HalfCert 250
      0x12042400104828134004930020c2020449011000012240189024440a000410 11
      t_Table2Half_c240 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_240`. -/
theorem Table2Half_250_chunk_240 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x12042400104828134004930020c2020449011000012240189024440a000410 11 c = true :=
  ⟨t_Table2Half_c240, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c240⟩

private def t_Table2Half_c241 : NatCert :=
  (.branch 27
    (.leaf [
      0x7061ca03466402ab9d8e88045754d48904b8aa953b043122344304,
      0xf10181c502])
    (.branch 59
      (.leaf [
        0x31ca02ab88c0035442b603a70c2aec047e071c61045734042204,
        0xf1018101d5c302])
      (.branch 195
        (.leaf [
          0x95011c070257223403897a889d044da7ca032d5018aa0481b6d44204,
          0xf101ab01])
        (.branch 24
          (.leaf [
            0xca702203ec0ca703d442ab036488f1037e071c61044631344304,
            0xb80154019d8e02])
          (.branch 34
            (.leaf [
              0x701abec029d9502644d5003aa7e0ca7048e887a8904b642c5d404,
              0xf801f101b801])
            (.branch 126
              (.leaf [
                0x4014d2a02f8d5c00331b8ca0350423c03888e9d4304f17aecc504,
                0xab015401])
              (.branch 66
                (.leaf [
                  0x7001f1ec024607026404d503c09d888e04aa2aa78904611c31ca04,
                  0xf801b801])
                (.branch 67
                (.leaf [
                  0x7a015401f88102700702504d022a2dec3c0495d4b6c5040ca789aa04,
                  0xb801ab01])
                (.branch 137
                (.leaf [
                  0xb801700702abc002509502466434034db6c5031c316103d52d043c04,
                  0xf101])
                (.branch 197
                (.leaf [
                  0xd501aa570270070288640246b8023c502d0c041c6131039d8e340404])
                (.branch 60
                (.leaf [
                  0xc001466402f8aaa7031cb8029d7a8e8804d4b65754047061ca4d04,
                  0xf101])
                (.leaf [
                  0x2d2a0cec04b65457d4041c3161ca04ab349d8e0450f895aa04,
                  0xa701704d02460702d5c0b803f17a880381046403])
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c241 :
    checkPm1HalfCert 250
      0x10210000030042901400c8020204302440100120091204c1812240419001090 11
      t_Table2Half_c241 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_241`. -/
theorem Table2Half_250_chunk_241 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x10210000030042901400c8020204302440100120091204c1812240419001090 11 c = true :=
  ⟨t_Table2Half_c241, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c241⟩

private def t_Table2Half_c242 : NatCert :=
  (.branch 73
    (.branch 199
      (.leaf [
        0xf401d4019d018b0189018501730161013101])
      (.leaf [
        0xcab502736102d4a4c5039da089031f316403f4aabc95047685688b04,
        0xea01]))
    (.branch 100
      (.leaf [
        0x8e01b8ca024cab9d032237f403a0687003d4a4c59504aa57548904,
        0xe201bc01])
      (.branch 34
        (.leaf [
          0xa0168a002ab8876035e4c5b03a495aab804d4c5e2f1043b8e899d04,
          0xbc01b501])
        (.branch 76
          (.leaf [
            0xa001348e02cac5bc0376688503b80a1f310488e28903a43b95c704,
            0xd401aa01])
          (.branch 118
            (.leaf [
              0x5701b85e02cabc8903348e5b03540a1f03d4c5e2f104a43baa9504,
              0xf401a001])
            (.branch 160
              (.leaf [
                0x5e01e28802540a02bcf4aa03a481d4c5045734431f043bb8857304,
                0xca01])
              (.branch 59
                (.branch 55
                (.leaf [
                  0xe201bc01b501610157011f0a028b68ca03])
                (.leaf [
                  0xb501ab0181016801573402bcf1f4038b88ea0361ca5b0354310a1f04,
                  0xe201])
                )
                (.leaf [
                  0x5b4634e204b8a495aa0454310a1f04688b9aca044361738804,
                  0xf4f102ab9d028957d403c7c5bc038570b58e04ea81375e04]))))))))

private theorem ok_Table2Half_c242 :
    checkPm1HalfCert 250
      0x120404001004a011200c1124204b2200490112489012480892000480000400 11
      t_Table2Half_c242 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_242`. -/
theorem Table2Half_250_chunk_242 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x120404001004a011200c1124204b2200490112489012480892000480000400 11 c = true :=
  ⟨t_Table2Half_c242, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c242⟩

private def t_Table2Half_c243 : NatCert :=
  (.branch 160
    (.leaf [
      0x887a02502d02cabc0243345703ed1ce2033b26b88504a72a0cec04,
      0xf401ce015401])
    (.branch 202
      (.leaf [
        0x3401503b02575402ab190226ce0207e246037a8e9d88042d2a0cec04,
        0xf401c301])
      (.branch 133
        (.leaf [
          0xab9d02545702f1bcce032d190231c3430307ede203a72a0cec04,
          0xa1015b01d5c702])
        (.branch 142
          (.leaf [
            0xd5610257540219c702a1502d0346e2f4039a2631b804a72a0cec04,
            0x6801cebc02])
          (.branch 236
            (.leaf [
              0x68c702575402b50770038b8819039d9a3b03e2345b46046143311c04,
              0xb8014d01])
            (.branch 28
              (.branch 59
                (.leaf [
                  0xf101a1016801d5c302ab8802573402bca70cce04])
                (.branch 12
                (.leaf [
                  0xf101ab01a1019a01d5c7027068024634027a889d03])
                (.leaf [
                  0x4d017a5702c3d502706802463402a12d5003f1cebca7049a269d8804,
                  0xc701ab01])
                ))
              (.branch 136
                (.leaf [
                  0xcebc023457023b2d02ed077003c3315403f45bb54604a74d2a0c04,
                  0xd501a1016801])
                (.branch 195
                (.leaf [
                  0x2601a15702ed0702bca74d039d7a6803f4f119032d503b03345be203,
                  0xc701ab01])
                (.branch 91
                (.leaf [
                  0x3101abce02d5c7b803a1577a032d5402071902439d3b032a0cbca704,
                  0xf1016801])
                (.branch 59
                (.leaf [
                  0x6801ceab02a15702315402ed07610319f48b0334f1e2032a0cbca704,
                  0xd501b501])
                (.branch 181
                (.leaf [
                  0xab6102575402502d02f1e2ce039a8b3103bc4d2a0c0426349d03,
                  0xd5017a6802])
                (.branch 226
                (.leaf [
                  0x8b01c7bc027a57025468022d19026143d503b89a263104a74d2a0c04,
                  0xab01])
                (.branch 12
                (.leaf [
                  0x5401a17a02d5c7b803ed706103f4f119039d9a8b68044334463104,
                  0xab01])
                (.leaf [
                  0xd5b8c703f1cea7bc04ed077061042d2aa1039d9a8b68044334263104,
                  0xf4017a5702504d02544602ab1902])
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c243 :
    checkPm1HalfCert 250
      0x12300400204488112008832400492004010102089120480812244012001080 11
      t_Table2Half_c243 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_243`. -/
theorem Table2Half_250_chunk_243 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x12300400204488112008832400492004010102089120480812244012001080 11 c = true :=
  ⟨t_Table2Half_c243, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c243⟩

private def t_Table2Half_c244 : NatCert :=
  (.branch 28
    (.leaf [
      0x688f02bccb0c0334abc003b6a142570404a0ea3704a7b9ceec04,
      0xd5c302f18802])
    (.branch 55
      (.leaf [
        0xe20a02688f028bc0027e1f570361caed030cceb9cb042aa1a7b604,
        0xb501ecbc02])
      (.branch 139
        (.leaf [
          0x61ab02e28ff1037e0a07035742341f04cbb9ce0c042aa7a1b604,
          0xb5015401ecbc02])
        (.branch 182
          (.leaf [
            0xce0c02343122034cc3c0030a1f19f104ed07766104a0d5ea0404,
            0x8801f45b02])
          (.branch 195
            (.leaf [
              0xa18f025bf402ed0776033422570368a7ca0342ab1f19040ae2f103,
              0x8801bcb902])
            (.branch 241
              (.leaf [
                0xc0ab02a12a020ccb02ed5bb50342575403ead50422047e07617604,
                0x68013101])
              (.branch 87
                (.leaf [
                  0x3101f468020ae202a72abcec04b5077603ed5b61ca04aba019ea04,
                  0xd5018801])
                (.branch 234
                (.leaf [
                  0x7018fce02cabc022aa10254680234311f037e5b61030cb9cba704,
                  0xf401c001])
                (.branch 97
                (.leaf [
                  0x2a01685402340402e28fa103421f190a04ecbccbf404a7b9ce0c04,
                  0xb501])
                (.branch 12
                (.leaf [
                  0xed5402a1e20268ca0219a002ab88c0760434311f2204f44c5bb504,
                  0xd501])
                (.branch 25
                (.leaf [
                  0xe2ce8f03d576c003546802343102ec2aa1037e5bed03bcb9cba704,
                  0xca01])
                (.branch 167
                (.leaf [
                  0x8f0188014201d5a0024cc0ab030ae25b03ed7604070431221f3404,
                  0xf401])
                (.branch 226
                (.leaf [
                  0xb501420168a0027e4c02ecbc2a03d504ca03abc0760354311f2204])
                (.branch 118
                (.leaf [
                  0xca01a001ce8f023422022aa102f44c5b03b9eccbbc04540a1f4204])
                (.branch 202
                (.leaf [
                  0xf401b901a0018f01880134012a017e4c070354420a1f04eccec0ab04])
                (.leaf [
                  0x88c0ab032aa102f4b55b4c040a0407033122341f04b9cbbcec04,
                  0xce01d5a002ed7e028f6802425402])
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c244 :
    checkPm1HalfCert 250
      0x12340400204c09126008830000890040400102089010040092040492001490 11
      t_Table2Half_c244 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_244`. -/
theorem Table2Half_250_chunk_244 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x12340400204c09126008830000890040400102089010040092040492001490 11 c = true :=
  ⟨t_Table2Half_c244, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c244⟩

private def t_Table2Half_c245 : NatCert :=
  (.branch 226
    (.leaf [
      0x5e012201a7a4027668027a5718034d2685032d191f4204bc95cac704,
      0xab01])
    (.branch 149
      (.leaf [
        0xa12d02ed07024d5b0289887a03572234490468767385041c0a1f1904,
        0xf101ab015e01])
      (.branch 25
        (.leaf [
          0xb9aaa403857668038fa150035b342603b6a7ca4d04d4577a8904,
          0xed019d01e3bc02])
        (.branch 87
          (.leaf [
            0xa42d02c75e5003070a024da7bc03269d8803edca1c5b046873857604,
            0xab01f4f102])
          (.branch 80
            (.leaf [
              0xa4902b6a4d4039d687a8904ed76071c041f34ab03caa7bcf104,
              0xe32602f42202])
            (.branch 122
              (.leaf [
                0x7010ac702b6a74dbc04ab737603342649032d221f03edca1c5b04,
                0xf401a4015e01])
              (.branch 202
                (.leaf [
                  0xe3d402495e02070a0288767303b9aa2da404188f2603421f34ab04,
                  0xf4019d01])
                (.branch 38
                (.leaf [
                  0xed0702c72202a7f1bc03a142b603737668031c1f0a032daaa4b904,
                  0xf401ab01])
                (.branch 171
                (.leaf [
                  0xc701a1018968025e5b02070a024dbca70385221cf404182da48f04,
                  0xf101ed01])
                (.branch 164
                (.leaf [
                  0x5e01ed07024dbc029d888903224902341ff1030a1c5b036876738504,
                  0xf401])
                (.branch 241
                (.leaf [
                  0xa1019d8902c722025b5e024db6420307ed1c032daa18038573687604])
                (.branch 104
                (.leaf [
                  0xa10188015e01e3bc0218aa02345b4903d4424d032d221f03071c0a03,
                  0xed01])
                (.branch 10
                (.leaf [
                  0xed01e301b9015e014d019d887603a18fd4b60434228503aaa7bc8904,
                  0xf401])
                (.leaf [
                  0x182d8f0334495b038573887604d442b64d041c1f2203b9a7aa8904,
                  0xe301f4a1029d5e02ed0702c7bc02])
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c245 :
    checkPm1HalfCert 250
      0x12200c0010048012400c922020832004480100488122040010204493000480 11
      t_Table2Half_c245 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_245`. -/
theorem Table2Half_250_chunk_245 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x12200c0010048012400c922020832004480100488122040010204493000480 11 c = true :=
  ⟨t_Table2Half_c245, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c245⟩

private def t_Table2Half_c246 : NatCert :=
  (.branch 137
    (.leaf [
      0xed01a1015e01cb9502ab7602074c020ab8024d50645b04a4c5b64204,
      0xf101])
    (.branch 149
      (.leaf [
        0x5e017aa1027668024d4c02ecceab030c0a07036488f103edb55b8e04,
        0xe201])
      (.branch 182
        (.leaf [
          0xf8aa0276ed024c9d02cee326030c0a07038e887af10464505e5b04,
          0xa001])
        (.branch 197
          (.leaf [
            0x4c0168a002b8aab90376edb50326889d030c0a7e070464505e5b04,
            0x8e01])
          (.branch 12
            (.leaf [
              0x5e01f81802ede202a4a1b80368a0026476024c5bb5037a889d8e04,
              0xf101ab01])
            (.branch 170
              (.leaf [
                0x4c01ece3028f680242d402ed0776035e9d26030a64f1035b4da08e04,
                0x8801])
              (.branch 241
                (.leaf [
                  0xcb01b501ab01b8a4029d68025b5e02a14250037eed0776044d182603,
                  0xf801])
                (.branch 38
                (.leaf [
                  0x7a01ede202ab4c02687602a7a4a1030a647e035042b903a08eb50704,
                  0xbc01])
                (.branch 185
                (.leaf [
                  0xa00188014c01d48fa103184d02ed7607b5045e9d8e037e0a645b04,
                  0xe301])
                (.branch 143
                (.leaf [
                  0xe301a0015e014201cbec024cb50703bca74d038876ab037e0a645b04,
                  0xed01])
                (.branch 77
                (.leaf [
                  0xce017e015e01a4e30268cb02ab889d03edb5b803a1ec7a030a07e203,
                  0xf801])
                (.branch 161
                (.leaf [
                  0x68016401f8e302180a02ed8e0703cebccb034c5e5b03ab9d887604])
                (.branch 91
                (.leaf [
                  0x88010701f8e302b8a402689d7603ecbca70342d4ceab0418cb7a03])
                (.branch 171
                (.leaf [
                  0xe201bc01a4017a01645e02edb5b803f81850037e070a0368cba703])
                (.leaf [
                  0x5e4c9d03eccebca7040a647e035088e203a08eb5070418cb7a03,
                  0xb8016801f8e30276ed0242d4a403])
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c246 :
    checkPm1HalfCert 250
      0x102300c0010482013600c932020c30044400110480130040000004001001480 11
      t_Table2Half_c246 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_246`. -/
theorem Table2Half_250_chunk_246 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x102300c0010482013600c932020c30044400110480130040000004001001480 11 c = true :=
  ⟨t_Table2Half_c246, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c246⟩

private def t_Table2Half_c247 : NatCert :=
  (.branch 100
    (.leaf [
      0xf4017001c0b8023c2d021ced0703c5cb9503ab49374c04b6a1a44204])
    (.branch 55
      (.leaf [
        0xed01c701cbc002734302a12d50034d706103b695a4c5041c1f0ab804])
      (.branch 184
        (.leaf [
          0xcb017601502d025bf402abc5024334420307043c19044d70614c04,
          0xf101])
        (.branch 76
          (.leaf [
            0xed01cb01a1b602855002311f3403d5047603c5a495c7040a3c2d4204])
          (.branch 118
            (.leaf [
              0xf401c5015e0150a10234495b031f19f103b6a4cb95040a3c2d4204])
            (.branch 25
              (.leaf [
                0xed01d501a101cbc0029a8550034631433404c5b6a495045b4d706104])
              (.branch 66
                (.leaf [
                  0xc7013101cbc00204d5029a85f403ed071c03465b4903735e706104,
                  0xf101])
                (.branch 97
                (.leaf [
                  0xa1014901eac7029a5002f1341f0346f402b6c5a49504040a3c2d04,
                  0xcb01])
                (.branch 10
                (.leaf [
                  0xab01ed9a02a1c502705e0246f402b6a4cb95044334c0034d508503,
                  0xd501])
                (.branch 52
                (.leaf [
                  0xcb01704d029af402ead5c75e041c07ed03a12d5003b6c5a49504])
                (.branch 94
                (.branch 197
                (.leaf [
                  0xf49a023c2d0246433103ed071c03])
                (.leaf [
                  0xf101cb01ab014d013c2d0246433103ed1c0703a1a4b6039a95f403])
                )
                (.branch 31
                (.leaf [
                  0xea01f4a10207ed02c0cb024d5b0249d5040395a4b6c5048573509a04])
                (.branch 73
                (.leaf [
                  0xcb01c7013101a1f40273ea024d8502ed071c03b695a4c5043c2d5003])
                (.branch 80
                (.leaf [
                  0xf101c0ab0246f402ed700703d5ea0403cba4b6c5041c314303])
                (.branch 197
                (.leaf [
                  0xf49a023c07027073850346433103ed5b1c032dead50404])
                (.branch 244
                (.leaf [
                  0xc701c00173014d01b6a4023143023cab02ed0770032dead50404])
                (.branch 4
                (.leaf [
                  0xf101c701a1019a01c0ab024685021c3102704d5b03cb95a4b604])
                (.leaf [
                  0xc0ab024607029a857303cbb6a495041c3143035b4d7003d52dea3c04,
                  0xf101ed01c701a101])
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

private theorem ok_Table2Half_c247 :
    checkPm1HalfCert 250
      0x122400002008a10140081204200020004900124801324c1092200092000490 11
      t_Table2Half_c247 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_247`. -/
theorem Table2Half_250_chunk_247 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x122400002008a10140081204200020004900124801324c1092200092000490 11 c = true :=
  ⟨t_Table2Half_c247, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c247⟩

private def t_Table2Half_c248 : NatCert :=
  (.branch 149
    (.leaf [
      0xe2017a015e4c5b032d2aeca104348e1f03ce0c5703190a49f104])
    (.branch 241
      (.leaf [
        0xf801b8012aa1025b5e2603cb5457b60450423c0c04a4182daa04])
      (.branch 203
        (.leaf [
          0xb801a0012a01f8e302348e5b03a1508f03194c5e49040a423c1f04])
        (.branch 161
          (.leaf [
            0xf8e302544c028e5e1f03b9cebc0c0418190a3c04345b492604])
          (.branch 12
            (.leaf [
              0xa0017a01f4e202cab802541f025e4c1903a418b6c5048e345b4904,
              0xf801])
            (.branch 197
              (.leaf [
                0xf401b801a08e02574c023c340250b9aa032d190a1f04265e5b4904])
              (.branch 170
                (.leaf [
                  0xca01a001ece302348e024c1902d48fb6030a421f3c04265e495b04])
                (.branch 66
                (.leaf [
                  0xcab802a08e02f44c02e3e202f8188f03a72aecbc045b5e492604])
                (.branch 143
                (.leaf [
                  0xf401e301ca01b901a001540134011f0a19032aa7ecbc045e4c495b04])
                (.branch 185
                (.leaf [
                  0xf401ca01a0012a01e3d402544c028e341f03180a1903265e495b04])
                (.branch 24
                (.leaf [
                  0xf401ca01a001544c02e3e2d403b85e1f03a7ceecbc048e34495b04])
                (.branch 73
                (.leaf [
                  0xf401ce01ca01a001f85002a4b6021f3c2d037ae3d403a72abcec04])
                (.branch 236
                (.leaf [
                  0xf801e201ca01a401a0014c015eb8025754d403348e5b03190a1f03])
                (.branch 31
                (.leaf [
                  0xf801a401a0017a01f44c02cabcb6a70450e25b03ce26e3d404])
                (.branch 91
                (.leaf [
                  0xf801ce015401b8a4023c192d037a57e3d404bc2aa7b604])
                (.branch 182
                (.leaf [
                  0xf401a0017a01f850025e4c02348e02cee326033c2d0a1904])
                (.branch 212
                (.leaf [
                  0xf401a0015001cab802348e022aa7bc034c5e023c2d0a1904])
                (.branch 60
                (.leaf [
                  0xa0017a01f4e202cab802a7a4025e8e0257544c03f826e303])
                (.branch 227
                (.leaf [
                  0xf401a0015001cab8022aa702348e02540a2d035e4c1903])
                (.branch 167
                (.leaf [
                  0xf401b801a08e0250e202577a022d0a022634025e4c1903])
                (.branch 25
                (.leaf [
                  0xf801ce01ca018e7a02a4b802e250022abc02545702342602])
                (.branch 38
                (.leaf [
                  0xf401ca01a401a00150e2027a8e02574c022abc02540a2d03])
                (.branch 45
                (.leaf [
                  0xf801f401b801a001cee2027a8e02cabc024c5e02345702])
                (.branch 87
                (.leaf [
                  0xf801ca01a401f4e202a08e022abc025e50020ab802])
                (.branch 226
                (.leaf [
                  0xf801ca01a00154012abc02a4b8027a8e024c5e02])
                (.branch 94
                (.leaf [
                  0xf801f401ce01ca01a401a0017a013401540a022abc02])
                (.leaf [
                  0xf401ce01ca01a401a0017a01f85002544c020ab802348e022abc02])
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

private theorem ok_Table2Half_c248 :
    checkPm1HalfCert 250
      0x112100c00104c20134004930020c00004000000489112041010244083001400 11
      t_Table2Half_c248 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_248`. -/
theorem Table2Half_250_chunk_248 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112100c00104c20134004930020c00004000000489112041010244083001400 11 c = true :=
  ⟨t_Table2Half_c248, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c248⟩

private def t_Table2Half_c249 : NatCert :=
  (.branch 76
    (.leaf [
      0xed01d5016801cee202a12aec038e88857a046431341f042d0c0a0404])
    (.branch 100
      (.leaf [
        0xe201c0ce02687002a17a570337ab49031ced078e042d2a0cec04])
      (.branch 142
        (.leaf [
          0x6801e2ce02d56102a1570246373103190aea73040c2aec2d04])
        (.branch 73
          (.leaf [
            0xb5014d018bea027aa1021f3102736885030c2a2dec0461ed071c04,
            0xce01])
          (.branch 4
            (.leaf [
              0xb5a102314602f188e203ecceabc00468857a032a1c1f035b4d706104])
            (.branch 31
              (.leaf [
                0xe201c08b027aa102ed07b503736885030cceec0337d5ea035b4d6103])
              (.branch 97
                (.leaf [
                  0xb5012a01f1e2028b68020cecce0337344603577aa1032d0a19ea04])
                (.branch 226
                (.leaf [
                  0xb501ab0157014d018b3102ec2d2a0c045e3719037a68850343d5c003])
                (.branch 25
                (.leaf [
                  0xed01d501856802cec002a17a57035b4d700346314334042a0cec03])
                (.branch 133
                (.leaf [
                  0xd501a1013101f1ce02ed5b02abea0257c04303070a020c2a2dec04])
                (.leaf [
                  0xa1577a032d0c0a03edb51c0704c0abceec044631344304375ed5ea04,
                  0xf1012a018b68027388025b4d7003])
                )
                )
                ))))))))

private theorem ok_Table2Half_c249 :
    checkPm1HalfCert 250
      0x2340400204001002008020000492004090112488032480092240092001490 11
      t_Table2Half_c249 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_249`. -/
theorem Table2Half_250_chunk_249 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x2340400204001002008020000492004090112488032480092240092001490 11 c = true :=
  ⟨t_Table2Half_c249, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c249⟩

private def t_Table2Half_c250 : NatCert :=
  (.branch 213
    (.leaf [
      0x7e01b58e029a31260354574c037a6885034d2a0ca704ab19421f04,
      0xbc01a401])
    (.branch 31
      (.leaf [
        0x7a01370402c0b54c03a0689a8b0426f81803ecbc0ca704ca85614d04,
        0xa401])
      (.branch 4
        (.leaf [
          0x7e01a4c702544202857a6803c0ab614c04319a26b8044dbc2aa704,
          0xf801ec01b501])
        (.branch 76
          (.leaf [
            0xf8a702a08e02cabcc70326b83103182da4037a688503ec2a0c3c04,
            0x64014201])
          (.branch 133
            (.leaf [
              0xc7a402543102ab19a003f8c01803ecbca703435742032a0c3c2d04,
              0x7e01])
            (.branch 25
              (.branch 167
                (.leaf [
                  0x61018e7a02b89a26310457c04303])
                (.leaf [
                  0xca01a4018e7a027e61025468025743c0034dbc2a0c04b89a312604,
                  0xf801ec01]))
              (.branch 49
                (.leaf [
                  0x7e014d01ecab0268c7027a574203a42d18035e8ec003bc2a0ca704,
                  0xf801b501])
                (.branch 77
                (.branch 192
                (.leaf [
                  0x7e017a01c7a4029a3702542d023c6802])
                (.branch 104
                (.leaf [
                  0xf801ec01b501a40137ab025743025eb8027e2d02])
                (.branch 45
                (.leaf [
                  0xf801b501ab018b017a015743029a37025ec7b803])
                (.leaf [
                  0xf801b501a4017e0154019a8b02ec7a024357025ec7b803ab3c3703])
                )
                )
                )
                (.leaf [
                  0xf826180361645e032d5442039a8bca68043c2aec0c04b5438ec004,
                  0xbc017ea7027a5702aba03703b8a4c703])
                ))))))))

private theorem ok_Table2Half_c250 :
    checkPm1HalfCert 250
      0x1001000002004811120089104004820440001124090300c1082244083001010 11
      t_Table2Half_c250 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_250`. -/
theorem Table2Half_250_chunk_250 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1001000002004811120089104004820440001124090300c1082244083001010 11 c = true :=
  ⟨t_Table2Half_c250, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c250⟩

end ForbiddenDifferences
