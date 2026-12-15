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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 30)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c129 : NatCert :=
  (.branch 4
    (.leaf [
      0xf2def00346b502b9aa5011041cb8311f04617e4c5b04269a888504,
      0xe501706802])
    (.branch 91
      (.leaf [
        0xaa57b903ead5f203071b0c0385887603b8311ff00422962d3c04,
        0x19019d6802])
      (.branch 25
        (.leaf [
          0x460168f202aa50b9038e349d033170617604de0c577e04b8269a8504,
          0xed01d501])
        (.branch 133
          (.leaf [
            0xb9aa02311f02f2ed1b039da0d5034c4957030a963c2d0407f00c7e04,
            0xea01])
          (.branch 31
            (.leaf [
              0x4901edeab503b950aa0361d5a003f2260c1b04374c0703689a8b7604,
              0x9d01])
            (.branch 126
              (.leaf [
                0x8e0150b902b8eab50331223c03269d1188049637d55e04689aa08b04,
                0xe501])
              (.branch 139
                (.leaf [
                  0xb8b502f2570250b9aa0370615e030a07f00334112649042d3c1b0c04,
                  0x3701])
                (.branch 150
                (.branch 118
                (.leaf [
                  0xb801a001f2de02501b0211492603])
                (.leaf [
                  0x5001eae50231de027068021c11021bf2ed034607b5a004b849269a04,
                  0x9d01])
                )
                (.branch 154
                (.leaf [
                  0xa0170615e03aa5702463411033cead5031b2db90c04b58e1c0704,
                  0xf201])
                (.branch 234
                (.leaf [
                  0x8e014601aa5702689d023170021b500cb904de611c07044934261104])
                (.branch 7
                (.leaf [
                  0xe501b88802f257023122029d6802645ed503502daab9043411492604])
                (.branch 49
                (.leaf [
                  0x6801edb50257aa02d51bf2039d88118e04e54c5e49042d500cb904])
                (.branch 73
                (.leaf [
                  0xb56402f2f0de03b9aa5003a09d680361ed1c76043c2d1b0c04])
                (.branch 94
                (.leaf [
                  0x88010a01a06802aa57024611023c223403edb5761c041b2db90c04,
                  0xf201])
                (.branch 12
                (.leaf [
                  0xd501e568024c9d02edb81c0346342237048e70b5a0048864617604])
                (.branch 118
                (.leaf [
                  0x4c0122010a01a08e02b9aab80326341103501b3c2d04f2f0de5704])
                (.branch 17
                (.leaf [
                  0xb501680161011b010ab802574c02f2f0edde0437a0e5032d3c22d504])
                (.branch 181
                (.leaf [
                  0xa01b96802886102f2f0570337d5220334269d03501b2d3c04])
                (.branch 213
                (.leaf [
                  0x680146018850021c4c02342602b9aa5703ed8e70030af0e503])
                (.leaf [
                  0x57aab9039d8826034637223404611cde4c04501b2d3c048e70edf004,
                  0xf201b801e5a06803640a02])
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

private theorem ok_Table2Half_c129 :
    checkPm1HalfCert 244
      0x524204020000003200401244049204041011248811240109220449a021490 10
      t_Table2Half_c129 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_129`. -/
theorem Table2Half_244_chunk_129 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x524204020000003200401244049204041011248811240109220449a021490 10 c = true :=
  ⟨t_Table2Half_c129, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c129⟩

private def t_Table2Half_c130 : NatCert :=
  (.branch 55
    (.leaf [
      0x641fc7037a48a10361ed7003c09d8b8e0418a4953b041ccab5b804,
      0xe20168b602])
    (.branch 139
      (.branch 73
        (.leaf [
          0xdf01b50161011fc7027aa102a41895b604])
        (.branch 182
          (.leaf [
            0xc7016101f17a02705e3b0348341f03])
          (.branch 31
            (.leaf [
              0xb5016101e2df027aa102a4953b1804])
            (.branch 59
              (.leaf [
                0x810161015401b5a102f1dfe203ab483403])
              (.leaf [
                0xdf01ab015401c7b5b803f1e234037a48a103615e70038118a49504])))))
      (.branch 184
        (.branch 76
          (.leaf [
            0xe2016401a08e0276680248187a03223402])
          (.leaf [
            0x810161015422027a481803e5766803f1641903ab9d3403705b8ea004,
            0xe201]))
        (.branch 73
          (.leaf [
            0xeddf02c7eaa003b618a495049d7a68dc046131647604851cb5ca04,
            0xa1011f01])
          (.branch 118
            (.leaf [
              0xa08e02487a02221902cab6a1034c5e5b03a4953b18041f34dcf104,
              0xe2015401])
            (.branch 160
              (.leaf [
                0xedca0288e2027adc02c04834035e3b648504b6a4811804541c221f04,
                0x4c01])
              (.branch 31
                (.leaf [
                  0xedea02857a02d5c06103b6a1e2035b4cb503a4953b180468df9aca04,
                  0x9d01])
                (.branch 202
                (.leaf [
                  0x5401a4e502c088026481024846027a3b1803ab8e9d340419ea5e4c04,
                  0xe201])
                (.branch 100
                (.leaf [
                  0x68014ce502a1487a0322541c0370dfe2ed04c0ab9d8e04a41895b604])
                (.branch 34
                (.leaf [
                  0xab0195016801f1e2880348187a034cb55be504a4a1b6035e3b9d8e04,
                  0xed01])
                (.branch 76
                (.leaf [
                  0xa1018801eddf0268c70231480234dce203a41895b6043b8e857a04,
                  0xd501])
                (.branch 142
                (.leaf [
                  0x9a01e2a102d561026854b60348463103ea19c7e504a495811804])
                (.branch 223
                (.leaf [
                  0x88015401a4810248a102d55ec703615b1c037a3b180334ab9dc004,
                  0xb501])
                (.branch 181
                (.leaf [
                  0x6801ab8802a48102315402f1e23403d55e61037a1848039a953b9d04])
                (.branch 226
                (.leaf [
                  0xc7019a0181015401ab19024831027a856803d5c0615e04a4953b1804])
                (.branch 94
                (.leaf [
                  0xf101ab01a101ed541c039a880268dc7a03a41895b6044634314804])
                (.branch 24
                (.leaf [
                  0xab01a1015401705bed039a9d8803e5c7dc6804314634031c618503,
                  0xf101])
                (.branch 133
                (.leaf [
                  0xa101f1dc02ed5b02d59d02315402a481b69504abc0480319c7ea03])
                (.branch 157
                (.leaf [
                  0xf10181017001540148463103eae5c71904b6a1a403615b1ced04])
                (.branch 72
                (.leaf [
                  0xf10154019a3b0270615b03ea198803b681a4950468dce5c704])
                (.branch 199
                (.leaf [
                  0xf1019a014601b68102a17a02c0ab34037061ed5b04541c3103])
                (.branch 97
                (.leaf [
                  0xf101a10154019a3b02344602ea19e5037a68dc03b68195a404])
                (.leaf [
                  0x541c02eaab88190468dc7a0346313403a48195b604ed5b9ae504,
                  0xf101a101d5c002703b02])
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

private theorem ok_Table2Half_c130 :
    checkPm1HalfCert 244
      0x2242490200481016008132420492204410112481013400892000493000000 10
      t_Table2Half_c130 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_130`. -/
theorem Table2Half_244_chunk_130 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2242490200481016008132420492204410112481013400892000493000000 10 c = true :=
  ⟨t_Table2Half_c130, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c130⟩

private def t_Table2Half_c131 : NatCert :=
  (.branch 234
    (.leaf [
      0xde9a028e3b0220f111036854b6035bca3e03846185700495269d8f04,
      0xa4011b01])
    (.branch 133
      (.leaf [
        0x5ba002c3544c03e2dcf103b681a495043c2d190a04203e1b8f04,
        0xc7019d01f2ec02])
      (.branch 143
        (.leaf [
          0xa5402df7637038bca22dc04c3a0b570041188641904615e4c5b04,
          0x3b01ecde02])
        (.branch 91
          (.branch 60
            (.leaf [
              0xf201df01b6540288f1029d762003dcc7a4b804])
            (.branch 199
              (.leaf [
                0xc3019d01f1df0281b6022d5402f2201bec04])
              (.leaf [
                0x54c3029d7668032d3b02f119880381b6a495041bec20f20422dcdf03,
                0xb801])))
          (.branch 154
            (.leaf [
              0xf25402e2f102a4c7dc038481b603118e70033c2d190a04201bec3e04,
              0xb501615e02])
            (.branch 220
              (.branch 27
                (.leaf [
                  0xa00154018811028176023b95025e4c617004])
                (.leaf [
                  0x887602c354025e3b02b6958103192d3c03ec20112604844c617004,
                  0xf201a001]))
              (.branch 25
                (.leaf [
                  0x68ca028e3b02ecdef203c384540326209d0381a495b604763e617004,
                  0xe201b801])
                (.branch 112
                (.leaf [
                  0xe5c702542d023c3702b6b8a495049d8bde8804f2201bec0481640a03,
                  0xf101])
                (.branch 32
                (.leaf [
                  0xde8802c38eb503815e022d3c0a03ca688b03b6845403953bb8c704,
                  0xe5a402])
                (.branch 199
                (.leaf [
                  0x8b01613e028edff1038481b603269d11032d3c1bec043754c34c04,
                  0xf201e201])
                (.branch 157
                (.leaf [
                  0x646102a4e502f2ecf103542d0a031b84c303813c372204b5cab8b604,
                  0xdf01])
                (.branch 182
                (.leaf [
                  0xde0122013c2d0a03c3a08e8b04f2263b036176886404e55e4c3704,
                  0xf101])
                (.branch 195
                (.leaf [
                  0xf2de022d0a02e576680395a48103e211f188045e3b260322cadf03,
                  0x3e01])
                (.branch 241
                (.leaf [
                  0xb501a48102de615e033c1b2d038b68e5760426b8953b0454842203])
                (.branch 229
                (.leaf [
                  0x8e018101641102cab895031bf2ec03228454033e8861032d3c3b03,
                  0xde01])
                (.branch 129
                (.leaf [
                  0xe2df02b53e025468023bb802ec1b2d038b8ea00361deca0326118803])
                (.branch 136
                (.leaf [
                  0xb5010a0168ca025e4c02f2a43b03a0df950322845403ec1b3c2d04])
                (.branch 59
                (.leaf [
                  0xa01cab502ec1b02a06102e21102768b68032237df0354844cde04])
                (.branch 222
                (.branch 60
                (.leaf [
                  0xe201b8a402a08e02766402261102])
                (.branch 160
                (.leaf [
                  0xe20122011b01b8a4027664022611022d0a02])
                (.branch 10
                (.leaf [
                  0x8e0168012201a495023e1b02377602112602])
                (.branch 17
                (.leaf [
                  0x68013e012201b8a495033776021b2d02])
                (.leaf [
                  0xe2018e01680164013e012d2202b895a403261b02377602])
                )
                )
                )
                )
                (.branch 223
                (.leaf [
                  0xb5018b015e01f2a4028454021126020a64023e614c032d3cec1b04])
                (.branch 60
                (.leaf [
                  0xf201e201ca01b8a402845402a08e8b032611027664b5035e4c6103])
                (.branch 84
                (.leaf [
                  0xe201ca01a4011b01648b025eb802a08eb503ec26110376613e03])
                (.branch 97
                (.leaf [
                  0xe201b50137018b68022d0a02118e02a495b803f21bec2604])
                (.branch 139
                (.leaf [
                  0x8401b53e025e3702e211022d0a02a495b803f21bec2604])
                (.branch 181
                (.leaf [
                  0x840168011101a495025e37020ae2022d2202f21bec2604])
                (.branch 38
                (.branch 118
                (.leaf [
                  0xe201a4014c01a08e02ca22020a2d02])
                (.leaf [
                  0xe201a4018e018401ca68024c3e02640a0237a0022d2202])
                )
                (.branch 62
                (.leaf [
                  0xe2018e01f26802842202b895a403641102375e022d0a02])
                (.leaf [
                  0xa08e02e20a02842202641102a4b895037668025e4c3703ec1b2d03,
                  0xf201ca01])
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

private theorem ok_Table2Half_c131 :
    checkPm1HalfCert 244
      0x61424d0000488016000112420c9320041011248101000588020450a020400 10
      t_Table2Half_c131 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_131`. -/
theorem Table2Half_244_chunk_131 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x61424d0000488016000112420c9320041011248101000588020450a020400 10 c = true :=
  ⟨t_Table2Half_c131, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c131⟩

private def t_Table2Half_c132 : NatCert :=
  (.branch 31
    (.leaf [
      0xca856103eab5a003d4a43b0349374c5b04aabc95df0476688b9a04,
      0xe29d02])
    (.branch 133
      (.leaf [
        0x3101f1d402c7aabc039daba0039681a495045754494c04e2dc0af004,
        0xea015b01])
      (.branch 220
        (.leaf [
          0x968102545702114602ab88b1033b9a950376617031045e5b4c4904,
          0xbc01a001])
        (.branch 73
          (.leaf [
            0xa001d4b102a49602768b689d04deca613104aabc95df0464eab5c704,
            0xf001])
          (.branch 154
            (.leaf [
              0xf1bc02ab8e025754d403eac70a0361705e03463411e204a48196aa04,
              0xb501])
            (.branch 199
              (.leaf [
                0xab61028b9d0270dfe20357b1d403544631038196374c045b118e3404,
                0xf101])
              (.branch 223
                (.leaf [
                  0x8b015701a43b021188020af05403615b4c0334b1ab9d04815e966404,
                  0xb501])
                (.branch 91
                (.leaf [
                  0xf1bc02eab802d48102543122039dab8876045796f0033ba4aa9504,
                  0x6801])
                (.branch 240
                (.leaf [
                  0xd401cabc02881102a0b5024c610276688b03aaa43b95043422374604])
                (.branch 76
                (.leaf [
                  0xe2d402cabc02b80a028eb10276680264118803aaa43b950422343103,
                  0xa001])
                (.branch 49
                (.branch 170
                (.leaf [
                  0xf1d402e56802ea88029d8e5e03])
                (.branch 142
                (.leaf [
                  0xbc0168015701eae2e503a49581d404])
                (.leaf [
                  0xb501ab0181016801f1bc025796025eeae5033ba495d404e211889d04])
                )
                )
                (.branch 136
                (.leaf [
                  0xbc015e010a8102cab57003d457540368a0e503463422033ba4aa9504])
                (.branch 150
                (.leaf [
                  0xb101de5402b8ea023bd402f1cabc039d11e203a0b5460376687003,
                  0xe501])
                (.branch 157
                (.leaf [
                  0xf101a401e5bc0257d4027061ca03ea81640a04aab8b5035446372204])
                (.branch 234
                (.leaf [
                  0xde0168014601bcb1027061ca03d4575403f18e113404aaa4953b04])
                (.branch 70
                (.leaf [
                  0xab016801f1bc020ae50257d402de61ca03aaa48195048e705eb104])
                (.branch 112
                (.leaf [
                  0xb801e5bc02deab02d45702648b02540a023734f10381a495aa04])
                (.branch 170
                (.leaf [
                  0xde010a01d4b10222ca02a08e02645e61033734f10376e5688b04])
                (.branch 100
                (.leaf [
                  0xde01e2d402bcb10268ca0237e502a08eab03b8a4950322575403])
                (.branch 229
                (.leaf [
                  0xcab802b18102abde610357542203f1118e34043b95d403])
                (.leaf [
                  0x5457d403768b68035e61de03b8a43b950422378103f111348e04,
                  0xcab502e20a02b1bc02aba002])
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

private theorem ok_Table2Half_c132 :
    checkPm1HalfCert 244
      0x30424d010048011220c112460492200410112489012400892000480020400 10
      t_Table2Half_c132 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_132`. -/
theorem Table2Half_244_chunk_132 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x30424d010048011220c112460492200410112489012400892000480020400 10 c = true :=
  ⟨t_Table2Half_c132, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c132⟩

private def t_Table2Half_c133 : NatCert :=
  (.branch 203
    (.leaf [
      0xe301a09d02b8a18f0349708e032a228403423c37ab044cde1c0704,
      0xed01])
    (.branch 182
      (.leaf [
        0xa03702c0f2029d7a022d3c220349708e03e5e3ce26044cde1c0704,
        0xed01aa01])
      (.branch 143
        (.leaf [
          0xb142b903edca1c03aa2aa7bc042249375404a00770df04e3dec0ab04,
          0xec014c01])
        (.branch 185
          (.leaf [
            0x2618029d8ea00354372203f2e3d4c0044c49703e04071cedde04,
            0xdfca022aa102])
          (.branch 242
            (.leaf [
              0xe5e2022daa02a03e9d0322ca1c033c189503ab4c3749048e0770df04,
              0xb8018401])
            (.branch 223
              (.leaf [
                0x541c02261802ab84e3037aa142033e494c033c2d2aec04ceb1c05704,
                0xa4019d01])
              (.branch 161
                (.leaf [
                  0xe3cebcb1042249700318952603edde1c540407373c034c9dc0ab04,
                  0x8e016801])
                (.branch 171
                (.leaf [
                  0x7a5702a4e5021c07ede2042695b80368a754032a2d18032270ca03,
                  0xbc013e01])
                (.branch 84
                (.leaf [
                  0xe5e202a4b8027a9d02261802a08e077004ec3c2a3e04b1bccee304,
                  0xca01c001])
                (.branch 227
                (.leaf [
                  0x9d014201a7ca0218aa024c493703a07068032d2a3c2204ed8e1c0704,
                  0xb801])
                (.branch 112
                (.leaf [
                  0xb81c02eccebc3c049ddec003a7a495037a57d442042a2d18aa04,
                  0xe53702])
                (.branch 206
                (.leaf [
                  0x493e0237a002edb8ca037a9d8e032d2a220318a495034cde071c04,
                  0x6801])
                (.branch 42
                (.leaf [
                  0x2601a06802dec05703edcab803d442a495044c3749e5047a8e9d03,
                  0xe201])
                (.branch 149
                (.leaf [
                  0x84013e01b18e022dec02687a022257c0031c07edde04e537494c04,
                  0xe201])
                (.branch 192
                (.leaf [
                  0x2601aaa402ca3e027a6802e207ed1c04422d3c0384bca70337a0e503])
                (.branch 222
                (.leaf [
                  0xe2d402bca702a03e028eb1027a680237223c032da4aa0326e54903,
                  0xb801])
                (.branch 60
                (.leaf [
                  0xe201a001844c02aaa4a703d4b157037a8e9d03cab8ed1c0426e54903])
                (.branch 73
                (.leaf [
                  0xec01ca01d4b102a09d6803071ced032da4420384bca703aa187a03])
                (.branch 122
                (.branch 229
                (.leaf [
                  0xb801b1012d01a73e02078402221cca03])
                (.leaf [
                  0xca01b101a401a0370226b8024c3e022d220284bca703ede21c0704])
                )
                (.branch 229
                (.leaf [
                  0xb8019d8e028407022d18aa03ec3ea70322ca1c03d442b15704])
                (.branch 7
                (.leaf [
                  0xb80168012201ecbc029d2602d45742b1043ea7ca032d18aaa404])
                (.branch 157
                (.leaf [
                  0xec01d457420384bca703372202edb81cca042d18aaa404])
                (.branch 167
                (.leaf [
                  0xe201b801a0014c012d01261802223702d442b157048eed1c03])
                (.branch 28
                (.leaf [
                  0x68013e01bc840226ec0237a002d4b1574204a42daa1804])
                (.branch 87
                (.leaf [
                  0xe2018e0168013e01bc8402a42d0226ec0237a002cab8ed03])
                (.leaf [
                  0xec260284bc0268a0024c3e02d442b103223702edb8ca03aa18a42d04,
                  0xe2018e01])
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

private theorem ok_Table2Half_c133 :
    checkPm1HalfCert 244
      0x4302cc0104c0113420c932020c01004010100009012045080244411000080 10
      t_Table2Half_c133 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_133`. -/
theorem Table2Half_244_chunk_133 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4302cc0104c0113420c932020c01004010100009012045080244411000080 10 c = true :=
  ⟨t_Table2Half_c133, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c133⟩

private def t_Table2Half_c134 : NatCert :=
  (.branch 60
    (.leaf [
      0xd4b102764602f18ea003aacb7a03704d2603a7b6a4a1042049e21104,
      0xe501b801])
    (.branch 185
      (.leaf [
        0xaea022aa102348e0265d42603c3a04637043b704d3e042219044904,
        0x8f017601])
      (.branch 203
        (.branch 73
          (.leaf [0xa001650176ea02a18f50032a4d02])
          (.leaf [
            0x7646022a2202a18f50038e703b4d04ea0ab80334f12003041937a004,
            0x6501]))
        (.branch 32
          (.leaf [
            0xd44d0268e502b8463b032aa1028e70b1c3042d190a0404b68195a404,
            0xea019601])
          (.branch 73
            (.leaf [
              0x50aa02eaa0c3038f7a68034da7bc2a0465d495b604962da4a104,
              0x7601ceb102])
            (.branch 101
              (.branch 4
                (.leaf [
                  0x3b01a18f02114602bc4da72a04])
                (.leaf [
                  0x76013b01c3b102a1a0020aea810334114603bc4da72a041996223704,
                  0x8f01]))
              (.branch 143
                (.leaf [
                  0x76012201a0c3020a960211344603aaa7bc2a043b4d700319ea370404,
                  0xb101])
                (.branch 170
                (.leaf [
                  0xb66802224602e50a0226d402b18e043404763e4d7004ea1937a004,
                  0xf101c301])
                (.branch 160
                (.branch 182
                (.leaf [
                  0xce017a0176012201503b023426020a962d03])
                (.branch 206
                (.leaf [
                  0x7a0176013401b8a4022a22020a8102503b2d03])
                (.branch 45
                (.leaf [
                  0xe201b8017a017601bca70226341103b181d403])
                (.branch 129
                (.leaf [
                  0xe201b8017a01bca72a03503b0226341103])
                (.leaf [
                  0xb10176012201e25002960a027ad402a7bc2a03b8a43b0326113403])
                )
                )
                )
                )
                (.branch 182
                (.leaf [
                  0x7a01500146c302eae5760334f18e03962d0a0326703b031922370404,
                  0xce01])
                (.branch 4
                (.leaf [
                  0xb846027a68023e2a02509502f1ce11e204a7a4a103704d263b04,
                  0xd401e5bc02])
                (.branch 59
                (.leaf [
                  0x81011101687602349602c32ab1030ae5e203f1a7bcce042219ea3704,
                  0xa101])
                (.branch 241
                (.leaf [
                  0xb101a1e5024d500246c302a49681032695b803706876032a2d2203,
                  0xea01])
                (.branch 150
                (.leaf [
                  0x5001d47a02bcb102766802c3b84603eae5e20326117003a72a3e4d04])
                (.branch 229
                (.leaf [
                  0x7a015001b17002b846c303d48195032d2202348e1103a74d3e2a04])
                (.branch 112
                (.leaf [
                  0xce017a015001b80a023446022abca703ea193703d48195032da4a103])
                (.branch 161
                (.leaf [
                  0xc301950168014dbc020a8102467602ce112603348eb10319ea223704])
                (.branch 234
                (.leaf [
                  0x8e0150014601687a02cebcb103a495d403263411033ea72a4d04])
                (.branch 17
                (.leaf [
                  0xc3b802766802bcb1022d0a02223702a495d481043ea74d2a04])
                (.leaf [
                  0x7668022d190a03bcb1ce033722463404a495d48104a72a3e4d04,
                  0xc301e2500226b8027a8e02])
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

private theorem ok_Table2Half_c134 :
    checkPm1HalfCert 244
      0x2042400104808134204930060c00204410120000122405890244502020410 10
      t_Table2Half_c134 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_134`. -/
theorem Table2Half_244_chunk_134 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2042400104808134204930060c00204410120000122405890244502020410 10 c = true :=
  ⟨t_Table2Half_c134, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c134⟩

private def t_Table2Half_c135 : NatCert :=
  (.branch 220
    (.leaf [
      0x958f024d3b0246a00254ed840319963c2d0449112026041c07614c04,
      0x7601eca102])
    (.branch 32
      (.leaf [
        0x74602a1968403c7a4953b04edea8be5042d3c190a041ccab5b804,
        0x4d01685402])
      (.branch 229
        (.leaf [
          0xaa95b803846196031c542203f1ec7a11044dca3ea7042d3c503b04,
          0x460702])
        (.branch 25
          (.leaf [
            0x3b2602687a6503a7845403e2508fa104b8a4aa950476614d3e04,
            0xec014601caed02])
          (.branch 62
            (.leaf [
              0x2611022d96027a6802ed845403e2071c0a04df37ea2204b8a495aa04,
              0xc7018b01])
            (.branch 184
              (.leaf [
                0xa001504d0254222d03f17a11ec04768b68039684614c043c073703,
                0xe201a701])
              (.branch 170
                (.branch 7
                (.leaf [
                  0xf1014d01eaec02688f02492602228bca03])
                (.branch 34
                (.leaf [
                  0xa0018f014c01edec02766802264d020af102])
                (.leaf [
                  0xca0184018ff1024d2602a08b68030aea3c03611ced76044649374c04,
                  0xec01])
                )
                )
                (.branch 34
                (.branch 241
                (.leaf [
                  0x6801a4a1024d5002edb507760426953b03])
                (.leaf [
                  0xa01ec1102a7a49503687a65034d3b2603ed76b50704a18fe25004,
                  0xa0014c01])
                )
                (.branch 7
                (.leaf [
                  0x264d02968b028f7aa1034911f10354a7680365502dec043bc7a49504,
                  0xea01ca01])
                (.branch 149
                (.leaf [
                  0x4d018b6802f1117a03ea0ae2032deca103611ced76044649374c04,
                  0xb5018401])
                (.branch 234
                (.leaf [
                  0xa401463b0284619603687a65031c5402264911034dcaa70350a18f03,
                  0xf101])
                (.branch 241
                (.leaf [
                  0xa4018b014d260268c70254460284a196033c2d503b04611ced7604,
                  0xb501])
                (.branch 161
                (.leaf [
                  0x1101ed8b02c70a024d61023c656803493b2603544c1c034637df7604])
                (.branch 70
                (.leaf [
                  0x840126017a68020a96024da702ed1cca610450c78f033c2dec6504,
                  0xa401])
                (.branch 104
                (.leaf [
                  0xa4014d0137010a01edb502ec502d0349263b031ce211039684614c04])
                (.branch 28
                (.leaf [
                  0x7a014901a74d02968402c7a48f03dfa03703ec6526033c2d503b04])
                (.branch 45
                (.leaf [
                  0xe2018b017a01374c02c7b5a00326114903caa7df4d048461ed7604])
                (.branch 77
                (.leaf [
                  0xb5018b013701a48fc703e2114903ec7a65038454ed030a3c9603])
                (.branch 199
                (.leaf [
                  0xa7018b017a013c01ede2df03544937032611ec038461964c04])
                (.leaf [
                  0x7a11020a9602b5caa703268f024c37544904ec65503c04846176ed04,
                  0xe2df02a43b028ba002])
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

private theorem ok_Table2Half_c135 :
    checkPm1HalfCert 244
      0x2342490000480012004930060881004400122001132405880204512020480 10
      t_Table2Half_c135 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_135`. -/
theorem Table2Half_244_chunk_135 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2342490000480012004930060881004400122001132405880204512020480 10 c = true :=
  ⟨t_Table2Half_c135, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c135⟩

private def t_Table2Half_c136 : NatCert :=
  (.branch 34
    (.branch 59
      (.leaf [
        0xc3014201f1a702ab8802077e0211ecb603])
      (.leaf [
        0xc3b802ab9d0218aa02503eec03f2d4424d048e88117a04a77e95b604,
        0xf1010701]))
    (.branch 60
      (.leaf [
        0x1c8e02c088b80384a75403ca4d706104b6d4577e049d207a1104,
        0xaa014601f2f102])
      (.branch 182
        (.leaf [
          0x9688021c0702f17a20f204502daa3b047031c3610404349d8e04,
          0x4601d5c002])
        (.branch 97
          (.leaf [
            0x46b8020481022d54022aeca7039d8e3411045742d4f204503b18aa04,
            0x9501f17a02])
          (.branch 170
            (.leaf [
              0xf188024631021c070242d4f203704dca3e04c3ecc0d5049d34048e04,
              0x84016c01])
            (.branch 242
              (.leaf [
                0x95013e460211889d03078470032d185003ca1cb831049634048e04,
                0xc301ab01])
              (.branch 142
                (.leaf [
                  0x5001842a0246b831032d18d50320eca73e04d4574254046c7e819504,
                  0xca01])
                (.branch 236
                (.leaf [
                  0x4d0146019d3404035754d44204cab81c3104183b95038470077e04,
                  0x88018101])
                (.branch 52
                (.branch 59
                (.leaf [
                  0x88018101d5c302a7ca021c5402072a8403])
                (.leaf [
                  0x8101d52d027007027ad4021ccab80354c3840350189503a73e4d2a04,
                  0x8801])
                )
                (.branch 149
                (.leaf [
                  0x2d01463102ab88c003704d3e031c072a0320f17a1104d504c38404,
                  0x5701])
                (.branch 132
                (.leaf [
                  0x46016c2d02f1883e0342d45703ca1cb80318504d3b049d20117a04,
                  0xc001])
                (.branch 24
                (.leaf [
                  0x960170016c01d442ab03f1a73eca041c077e03119d88035431c34604,
                  0xb801])
                (.branch 62
                (.leaf [
                  0x8101310111017a6c02c3b8c0037e071c03962d04d5045442d45704,
                  0xab01])
                (.branch 212
                (.leaf [
                  0xa70170016c019d880246c3022a0702ca1cb83104962d040350201103])
                (.branch 45
                (.leaf [
                  0x81015701c346024da702077002ab88c003ca1c31b8049d207a1104,
                  0xf101])
                (.branch 195
                (.leaf [
                  0x81013b011c0702576c02f1a7ca03ab889603504d42039d20117a04])
                (.branch 17
                (.leaf [
                  0xd5013b010701abc002544202817e6c0331cab8032aa74d0396045703])
                (.branch 202
                (.leaf [
                  0x96012a01503b026c8102207a0246077e03c0ab9d880454425703])
                (.leaf [
                  0x7af120039604d503504d3b031c077e03c0ab9d880454425703,
                  0x7001816c02a72a02b8463103])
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

private theorem ok_Table2Half_c136 :
    checkPm1HalfCert 244
      0x610000030040901400c802060411244011002009120445812240511020090 10
      t_Table2Half_c136 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_136`. -/
theorem Table2Half_244_chunk_136 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x610000030040901400c802060411244011002009120445812240511020090 10 c = true :=
  ⟨t_Table2Half_c136, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c136⟩

private def t_Table2Half_c137 : NatCert :=
  (.branch 182
    (.branch 142
      (.leaf [0x76014c010a01aa5002f2e326ce04])
      (.leaf [
        0xa001ceaa028850024cc3020a5b0276ed07037ae3f2f1043b265e9d04,
        0xf001]))
    (.branch 242
      (.leaf [
        0x18015eb802aba002e20a07039550b9aa044c5b3eb5048e11889d04,
        0xc3017601])
      (.branch 149
        (.leaf [
          0x5e01766802abceec03f00a07e2044d3e4c03887a11f104edb55b8e04,
          0xc301a101])
        (.branch 226
          (.branch 77
            (.leaf [
              0xa4017e015e01ecab02687a02c3b5b803])
            (.leaf [
              0xc37e026876027a42025eb802ecbca703aba08e034c3eb50326183b03,
              0xa401]))
          (.branch 62
            (.branch 170
              (.leaf [
                0xd401c30168010a42025e2602ed8e07f004])
              (.branch 240
                (.leaf [
                  0xc301bc01a4016801d426ce037a11b903])
                (.branch 185
                (.leaf [
                  0xed01d401c3015e8e021826020a077e03])
                (.leaf [
                  0xbc01a4016801c37e02117a020a18025e26b803ab42d4ce04ed078e03])
                )))
            (.branch 122
              (.leaf [
                0x5001c37e02aba002265e02bca7ce03ed7607b5040af0b8034d4c5b03,
                0xa401])
              (.branch 142
                (.leaf [
                  0xb80150017e4c02687602180a02ece3ce2604d4a442a104cbb9a7aa04,
                  0xbc01])
                (.branch 38
                (.leaf [
                  0x68015001f1bc02ab4c020af04203a1b5a003a4aaa7b90476ed077e04,
                  0xc301])
                (.branch 170
                (.leaf [
                  0x88016801c3ec02f0420a035b4da00376ed07034c5e9d038fd4f103,
                  0xe301])
                (.branch 241
                (.leaf [
                  0xc301ab420268cb025bb5025e9d02a4a1b803504d183b047eed077604])
                (.branch 80
                (.leaf [
                  0x6801e3d4a403c3b5a003f00ab803cebca7cb044c9dab0376ed077e04])
                (.branch 184
                (.leaf [
                  0x1801a068027e070242d40211cb02769dab03a7bcecce044c5b4d03,
                  0xe301])
                (.branch 206
                (.leaf [
                  0xa40188016801b5a1a003f00a18034d4c5b033b5e9d0376ed7e0704])
                (.branch 157
                (.leaf [
                  0xe301c3010a0702d44d4203edb55b03b9bcec0318a4cb037ea1a703])
                (.branch 126
                (.leaf [
                  0xb5015e01e3bc028f680288ab024265024da00211eccbb9043b18a403])
                (.branch 164
                (.leaf [
                  0xc301bc015e010af00268a00211ec0288ab02ed76b507044d4c5b03])
                (.branch 236
                (.leaf [
                  0xa0018801d48f025e5b02766802f0420a034cb50703183b4d03])
                (.branch 77
                (.branch 240
                (.leaf [
                  0xe3018801c3b5028fa102686502cbb91103])
                (.leaf [
                  0xe301c3015e010a01a18f0288ab02686502ed07b503cbb91103])
                )
                (.branch 171
                (.leaf [
                  0xc301bc016501a18f025e3b02115b020a180268a7cb0307edb503])
                (.branch 181
                (.leaf [
                  0xbc0188015e018f6802426502180af003e33bd40311b9cb03])
                (.branch 203
                (.leaf [
                  0xa001886502e33b028fa1025e4c5b03f00a420376ed0703])
                (.branch 7
                (.leaf [
                  0xc30188015e01e3bc02a18f02183b0268b9a7035b11026542d403])
                (.branch 66
                (.leaf [
                  0xed018f018801bca702c3a0023b180211e3027668025e4c5b03])
                (.branch 91
                (.leaf [
                  0xf001c301bc01a10176016588028f1802e33bd403b9a76803])
                (.branch 104
                (.leaf [
                  0xed01c301bc01a1018811025e4c02180af003e3d43b03])
                (.leaf [
                  0xc3a002ed7602bcb9a7035e4c028fa102118802180af003e33bd403,
                  0x6501])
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

private theorem ok_Table2Half_c137 :
    checkPm1HalfCert 244
      0x7300c0010480813600c932020c10044400120480130044800004001020480 10
      t_Table2Half_c137 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_137`. -/
theorem Table2Half_244_chunk_137 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7300c0010480813600c932020c10044400120480130044800004001020480 10 c = true :=
  ⟨t_Table2Half_c137, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c137⟩

end ForbiddenDifferences
