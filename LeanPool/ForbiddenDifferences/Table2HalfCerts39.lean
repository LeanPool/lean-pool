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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 39)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c175 : NatCert :=
  (.branch 102
    (.branch 214
      (.leaf [
        0xbb0111019f3c2d034037ee03392ab63e04])
      (.leaf [
        0x95a4d4f704e1392a3c043ebbb23b04e5f4a68504b6cbd0ee04,
        0x4001ce11022d9f02df6d3703b5a1a303]))
    (.branch 203
      (.branch 13
        (.leaf [
          0xa3a102e33b02e1614f0337253c03f8898f5d04])
        (.branch 187
          (.leaf [
            0xa3014f01423c02f8e3e103375e40032a251c5d04])
          (.branch 28
            (.leaf [
              0xb2014201e15e02a18f02f8e3893b04d537043c04])
            (.branch 93
              (.leaf [
                0xe1014201b23b0285a3b50337226d034ca661de04])
              (.branch 222
                (.leaf [
                  0x4f3b02a12a02370402a38f89032522133c04])
                (.branch 55
                (.leaf [
                  0xb5012aa102f8e33b03614fe1038fa3b28904])
                (.branch 34
                (.leaf [
                  0xb201f8e302a142024cb5025e4f3b03a6a38f8904])
                (.leaf [
                  0x2aa1024c6d02f8e33b890485b5a6a3040425133c0440615e4f04,
                  0xd5014201e131028fb202])
                )
                ))))))
      (.branch 192
        (.branch 238
          (.leaf [
            0x896c02d60402425402a72aa103b43c2d0c04])
          (.branch 182
            (.leaf [
              0xe501aa893b033137022d0c043c041cf485d604])
            (.branch 152
              (.leaf [
                0xe5013ba4023137022a1c022d04b43c04dff485d604])
              (.branch 60
                (.leaf [
                  0xdf011c1102e5a4a1f7045489a7aa04d085f4d604])
                (.branch 170
                (.leaf [
                  0x6c0168014201311c023e8f02f7d0e5850404b43703])
                (.leaf [
                  0x437b403f71c118504544295036ca1a42d042aa7890c04f4d6e5d004,
                  0x3e3b02df3102b9bc028f6802])
                )))))
        (.branch 108
          (.branch 214
            (.leaf [
              0xc9011801251102ee68bb0354b442033e2aa7da04])
            (.branch 238
              (.leaf [
                0xe101a7014c01182a02425402b2042503a6b5c9b404])
              (.branch 187
                (.leaf [
                  0xe501e101d401a3f402b4425403f725111c042a18aada04])
                (.branch 133
                (.leaf [
                  0xd401bc01b2014c01e13102b942023e2a021804b403aaa7da5404])
                (.branch 178
                (.leaf [
                  0xd401a6011101e13102b94202182a02544c1c03f4dfbcda04])
                (.branch 218
                (.leaf [
                  0xe1013b01d01102c9b44203a33102250402b5a64c1c04])
                (.branch 28
                (.leaf [
                  0xe101d001d442023e3b02b418040368e5b903aabca7df04])
                (.branch 223
                (.leaf [
                  0xf701b9013e3b022a1802a31102c94cb5a6045442b403])
                (.branch 180
                (.leaf [
                  0xe101d401aa01a3014c0168a7023e3b02251102f7d0e5f404])
                (.branch 167
                (.leaf [
                  0xe10111013b1802a33102c942d403f4e54c030425f703])
                (.leaf [
                  0x3b3e02f7250403c942d403e1315403b911d0032a18aa034ca6e5f404,
                  0xbc016801b5a302])
                )
                )
                )
                )
                )
                )
                ))))
          (.branch 117
            (.branch 133
              (.leaf [
                0xe1012d01b23e02bc483903a495e3c5043c5d18da04])
              (.branch 238
                (.leaf [
                  0x9f012501d64f02c9a6024839e1030db5b2035d182d3c04])
                (.branch 164
                (.leaf [
                  0xc90168011101e14f023eb502bc485d030ddff40337253c3904])
                (.branch 60
                (.leaf [
                  0xa3014f014801f7e31103dfd0c503bb0db5b204a6e5f4d604])
                (.branch 178
                (.leaf [
                  0x9f011101e1df02c53902a6f437035d2d1803e348dabc04])
                (.branch 244
                (.leaf [
                  0xe101c9019f0111013ebb02252d0218c53b39045d48e303])
                (.branch 227
                (.leaf [
                  0xd00168014f012d180239372503b5a6a3d6040dbbdf03])
                (.branch 223
                (.leaf [
                  0xc9019f014f013e0111f7025d483903a3b5a6033b2d1803])
                (.branch 57
                (.leaf [
                  0xd0019f01950168014f01a311022dda02c9b5bb03a6e5f7d604])
                (.branch 214
                (.leaf [
                  0x6801c53e02c937029f2d021125020dbb025d48da1804])
                (.branch 218
                (.leaf [
                  0xe101d001a3019f013b4f02c937022511020dbbb5a604])
                (.branch 187
                (.leaf [
                  0x9f01a39502e14f02e53702c548022511f7032d5d1803])
                (.leaf [
                  0xf71102e14f02a395023ec5d00325485d03b50da6e5043b2d1803,
                  0x6801bc9f02c93702])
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
            (.branch 238
              (.branch 4
                (.leaf [
                  0xf801a1015401cec94203b5a64cde042a89a7f204])
                (.leaf [
                  0xb26d4fd6042a89a7f2040c3c1bb4043918485d045e4c0dde04,
                  0xcec902a1b5a603f8d59f03e154570325422d03]))
              (.branch 93
                (.branch 133
                (.leaf [
                  0xf201e101aa014c6d02c542a4033eb29803b9b4ec1b04])
                (.branch 178
                (.leaf [
                  0xf201e101a60111019f4c02c54202df22f43704b91bec03])
                (.branch 208
                (.leaf [
                  0xa301ece102aa9f023bf202b442c91b040d4ca6b504])
                (.branch 166
                (.leaf [
                  0x9f01c542023bf20211b9aa03e1df226d043e1bec03])
                (.branch 109
                (.leaf [
                  0xf201c501b5011101aaa402613e02b4c9ec03b998421b04])
                (.branch 181
                (.leaf [
                  0xc5019f01610111f7ec03df372203421bb9033bf2a403])
                (.leaf [
                  0x3e3bc503a3119803dfe5d6f404b4c91bec040dbb4cde049faab9a404,
                  0xf7f202374202e1612203])
                )
                )
                )
                )
                )
                )
                (.branch 152
                (.branch 34
                (.leaf [
                  0xe501ecdec90348da023ba4d4c5044f4c5ed604])
                (.branch 19
                (.leaf [
                  0xe101da0140de02d4c5a43b04b4c9ec03f44c4fd604])
                (.branch 94
                (.leaf [
                  0xa401f4df02c9ec02311c02252a3c2d0448d4c5da04])
                (.branch 28
                (.leaf [
                  0xe501ece1023ba402370402d4c5dadf04b4d52d3c04])
                (.branch 213
                (.leaf [
                  0xa401c94c02e13102c52a0285403b03f4e56ddf04])
                (.leaf [
                  0xdac52a4804f4e5374c049f0d408504ecb42d3c04e16dd6df04,
                  0xdec902250402a43bd40361314f03])
                )
                )
                )
                )
                )
                (.branch 222
                (.branch 218
                (.leaf [
                  0xceb402a3a1024f3b022511021337220404])
                (.branch 60
                (.leaf [
                  0xe501d401a311024ff4f703aaa7488904c5b6a4a104])
                (.branch 161
                (.leaf [
                  0xb4016801250195bc024f3b02133722040411ce89b904])
                (.branch 182
                (.leaf [
                  0xa3014f012d3b02e537f403ce4889aa042225130404])
                (.branch 137
                (.leaf [
                  0x4f01b42d1b03f4e53703c5a495f7042225130404])
                (.leaf [
                  0xd448ce032237f403b42d1b2a04c595a48f04042513f704bcaaa7b904,
                  0x4f01e56802a311023e3b02])
                )
                )
                )
                )
                )
                (.branch 218
                (.branch 133
                (.leaf [
                  0x4c01f2a102e1393103b4ce0c4204b26d0403])
                (.leaf [
                  0x3937250404a64c61bb040c42c9b4044f5e6dd60413220d1c04,
                  0xe1b502d0ce11033bb202a19ff2033140a303])
                )
                (.branch 214
                (.branch 27
                (.leaf [
                  0xc5019f01680125110261bb02574889033754402204])
                (.branch 42
                (.leaf [
                  0x9f016101c957028f68bb0311f8e3033742544004])
                (.branch 87
                (.leaf [
                  0x68013701f8110261bb02ecc5a73e049f2db43c04])
                (.branch 60
                (.leaf [
                  0x614002b611020dbb02f8e3c5480454f2a78904])
                (.leaf [
                  0xbb68a70340612203c539b68f040d13189f04ec0c893e0437b4544204,
                  0x4801f2c9022d250211f8e303])
                )
                )
                )
                )
                (.branch 19
                (.branch 137
                (.leaf [
                  0xc901a1019501e1390240b402f44c4f03a4c5b64204])
                (.branch 167
                (.leaf [
                  0xe101a38f02c9e302f44f4c03b44240033b39d403])
                (.branch 143
                (.leaf [
                  0xe3e102f4aa024f3b02c94cb503b9bcec034042b403])
                (.leaf [
                  0xf2d442c904b9aa39f804a3f4a1b504c53b95a4040ccebcec04,
                  0xe3e102b66802a6b4024f4c02b2403e03])
                )
                )
                )
                (.branch 57
                (.branch 133
                (.leaf [
                  0xa101e3ce026d4c02b4542d03b295a4030c89f2a704])
                (.branch 178
                (.leaf [
                  0xdf01a1015e0111014ca6f403e3ce0cf2042d549f03])
                (.branch 167
                (.leaf [
                  0xa301c9b42d03f7e311034ce5f46d04614f405e04])
                (.leaf [
                  0xa495a303b4542d9f04bbb5a64c04ce0cf289046dd0f7e504,
                  0xc901a10111e302df68f403615e404f04])
                )
                )
                )
                (.branch 137
                (.branch 34
                (.leaf [
                  0xe501c595024f5e4c03c91b4203b6a1a4f704])
                (.branch 247
                (.leaf [
                  0xe101d56102c94237039f0d4c031b2db43c04])
                (.leaf [
                  0x6d4cf4e504e131614f043c1b2d4204409f0d1c0404d05e3704,
                  0xd501a101c9b40285250295c5a4b604])
                )
                )
                (.branch 180
                (.branch 244
                (.leaf [
                  0xe101d401a70111018fbb3e0325574803a43bc5e304])
                (.branch 164
                (.leaf [
                  0x68013e01e148024c4f57030ddf6d038511251c04])
                (.leaf [
                  0x254c0295d43be304d03ec58f04aaa14857041c1185f7040dbb6ddf04,
                  0xe501a301e14f02f2a76803])
                )
                )
                (.branch 167
                (.branch 34
                (.leaf [
                  0x4c01a31102188f02f7e3e50342c9d4033b4f5e03])
                (.branch 79
                (.leaf [
                  0x3701a311020de502d4c9e303188f0225422d3c04])
                (.branch 13
                (.leaf [
                  0xf7018f01e16102c93702a311023bd4e303252d3c03])
                (.branch 55
                (.leaf [
                  0xf701610157e1022d8f1803a3111c033bd4e303])
                (.leaf [
                  0x25d5024031a303e54c6d5e04d4c942570404182d3c0411851cf704,
                  0xf4018f01e33b0261e102])
                )
                )
                )
                )
                (.branch 247
                (.branch 60
                (.leaf [
                  0xdf01a301610154014857aa03bbb50d4c04])
                (.branch 45
                (.leaf [
                  0xbc0168013701b5a302e15748030ddf02613e4cbb04])
                (.branch 187
                (.leaf [
                  0xe101a3019f01423754032a0c1b03aa18485704])
                (.branch 87
                (.leaf [
                  0x61013b01b5a302df68029fbc0237d5022a1b3e03])
                (.leaf [
                  0x8f6802a3b502d5481803614c3e0354223703bcb99faa042a0c1b0d04,
                  0x3b01e1df02c94202])
                )
                )
                )
                )
                (.branch 13
                (.branch 197
                (.leaf [
                  0xa301f2680237c902e1614f03b9aa1103252d3c03])
                (.branch 60
                (.leaf [
                  0xf201a301d0610248e302544f02aaf81103b6d4a1a404])
                (.branch 227
                (.leaf [
                  0xb9012501a3a102614f0237d00268b68f0354aa2d03])
                (.leaf [
                  0x2511023ef83b03f2cec9ec04b6685403bc48aab904d4a1a48f04,
                  0x2d01a39502d03702e14f6103])
                )
                )
                )
                (.branch 60
                (.leaf [
                  0xdfd06de5045748aa03615e4f4c04c5b6a4a104a6a31c8504,
                  0xf4011101544002bbb5b203f8e3d4f204])
                (.branch 182
                (.leaf [
                  0xe131614f04c90ccee304374c5e6d042d2504d5044022851c04,
                  0xf201e50148f802a3a6f403b23baa03])
                (.branch 187
                (.branch 227
                (.leaf [
                  0xf4015ea30242253703aa182a2d04544f401c04])
                (.branch 66
                (.leaf [
                  0xf4e5025e4f02ec2ae103f89f18aa0411a31c03])
                (.branch 84
                (.leaf [
                  0xf801f4e502a35e022548022a1b1803ecce0c1104])
                (.branch 42
                (.leaf [
                  0xf401ce019f01574f02a3110295f8d403e5375e4004])
                (.leaf [
                  0x251102e5375e03c595d4f8044f401c03ce1b0cec0418aa574804,
                  0xf201e101a3f4022d9f02])
                )
                )
                )
                )
                (.branch 87
                (.branch 133
                (.leaf [
                  0xf801bc016d0131012dd51b03b2a495033eec2ac504])
                (.branch 208
                (.leaf [
                  0x9f0168013101953bf803ec2a1b2d04b5a6a31c04])
                (.branch 163
                (.leaf [
                  0x68016101f83b02bc9f021b2d0237e5df03ec2ac53e04])
                (.branch 229
                (.leaf [
                  0x9501613102ec11029f2dd5032a1b1c033ec53bf804])
                (.leaf [
                  0x6d5e9f032ac53e033137df03ec2d1bd504b2a4953b04f4b5a61c04,
                  0xbc0168016101f81102])
                )
                )
                )
                )
                (.branch 159
                (.leaf [
                  0x251102482ac5031b0cce4204614f31e104a637e5f4043ed08fb204,
                  0xecc902df6802a3b5023b9502])
                (.branch 208
                (.branch 27
                (.leaf [
                  0xd401a3016801254802b5a64c03aa3b950340314f5404])
                (.branch 72
                (.leaf [
                  0xf26802953b02b5a6a3034f4c54032dec0cc904])
                (.branch 84
                (.leaf [
                  0x2501e3c90218f83b03a3a1b5a6040cec2a03])
                (.leaf [
                  0xece3e1034f40310318f8953b04aaa12a2d04b5a64c1c04d4f20cc904,
                  0xa3016801422502])
                )
                )
                )
                (.branch 27
                (.leaf [
                  0x31225403a4a6a303615e4c03aabc95df04404f3bb20437e5f48504,
                  0xb5016d6802251102d4c54803])
                (.branch 72
                (.leaf [
                  0xf26854032dec0cc9043e614c0395a3a48f046d4f3bb20437e5f48504,
                  0x5e011101b5a602df2202])
                (.branch 229
                (.leaf [
                  0x614f311c0418c53bf80495d4425404252204d504aa2a0c2d04,
                  0xe1013e01a31102f2c9ec03])
                (.branch 170
                (.leaf [
                  0x4c6d02ece3c53e04a6851ca30442d4f2c904405e4f61042504223704,
                  0xd5018f6802e13102])
                (.branch 242
                (.branch 28
                (.leaf [
                  0xe1df02b23e02b92d0218c595035e370403])
                (.leaf [
                  0x3eb54c03c595180304e1df036db2a30340615e4f042522378504,
                  0xa60131012d0111b902])
                )
                (.branch 28
                (.leaf [
                  0xb28f6803423702f8e33b3e042d1804d504bcb9ce0c04a4d495c504,
                  0xdf01eca1025ee102])
                (.branch 197
                (.leaf [
                  0xb96802c9a64cb504042d0c036db2a30340615e4f042522378504,
                  0xf401d5011101e13102])
                (.branch 45
                (.leaf [
                  0x6d4c02403eb203d495f8e3043137df03615e4fe104a3a6f48504,
                  0xbc01b501680111ce02])
                (.branch 55
                (.leaf [
                  0xe1b502a12a0211ceb903614fb203183bf803ec0ce33e04a3a4958f04,
                  0xd401bc016801])
                (.branch 178
                (.leaf [
                  0x5e4c022a1802b911f803a142d403a6f48503543122e104cebc0cec04,
                  0xe301df01])
                (.branch 133
                (.leaf [
                  0x2a01544c02a18f3e0304d51803ece3e10342a495d404bcb9ce0c04,
                  0xf8016d013101])
                (.branch 149
                (.leaf [
                  0x686d02a13e2a03c9a64cb504d52504220411ce0cec04405e4f6104,
                  0xe13102])
                (.branch 225
                (.leaf [
                  0x6801250118d50211b902a64cf403403e3b03c942ce0c04a3a4a18f04,
                  0xd401bc01])
                (.branch 12
                (.leaf [
                  0x6801315402254c023bf81803a4a6a1a30422df6df40440615e4f04,
                  0xd501b501])
                (.branch 163
                (.leaf [
                  0xc94202613e02182a02544f4c03ceb9bcec04df04252204f83be3d404,
                  0x6801])
                (.branch 212
                (.leaf [
                  0x1801b5a602b91102403e026d68f4032abcec0325042203615e4f4c04,
                  0x3101])
                (.branch 34
                (.leaf [
                  0xbc0168015e4f0242b9023eb54c0318f83b03a6a4a18f0411ceece304,
                  0xc901])
                (.leaf [
                  0x3bf81803f4686ddf04c9b5a64c0411cee30340615e4f04ec2aa13e04,
                  0xbc018f01543102d5250403b9a44203])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c175 :
    checkPm1HalfCert 250
      0x194502ac4714a211a7404da8120822000203142609091055a822424190a3010 11
      t_Table2Half_c175 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_175`. -/
theorem Table2Half_250_chunk_175 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x194502ac4714a211a7404da8120822000203142609091055a822424190a3010 11 c = true :=
  ⟨t_Table2Half_c175, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c175⟩

private def t_Table2Half_c176 : NatCert :=
  (.branch 123
    (.branch 238
      (.leaf [0x9a01e19602e2d3b22b044239931004])
      (.leaf [
        0xb9aa9603b23e3b038e8b2b4004cb68b66b041610933904d0d311e204,
        0xf6014201e3e1029a13df03]))
    (.branch 147
      (.branch 4
        (.leaf [
          0xf8016801e2d3029a3b02ee3ee3da04ce11b96b04])
        (.leaf [
          0x9f2d3cb904b26425d504eee33e3b04e22bd028045766da6b04,
          0x9a01f818026ddf6803d3ce1103]))
      (.branch 93
        (.branch 237
          (.leaf [
            0xc54202e12202116402b23e3b03cbb9aa9604])
          (.branch 203
            (.leaf [
              0xe10142013b0116b264039a2210038e7c8b6d04])
            (.branch 238
              (.leaf [
                0xf24202e2d3b2039a9f0275966d031be11003])
              (.leaf [
                0x421002aae2df03b975ec1b048e7cb23b04d0d3111604228b6d9604,
                0xe101f29f02c53e029a6402]))))
        (.branch 4
          (.branch 107
            (.leaf [
              0xf6d302ec3e02957e029a40311004])
            (.branch 182
              (.leaf [
                0xf601ceaa029a40311004f2e3f83b04])
              (.branch 197
                (.leaf [
                  0xf601f2011101b96802aa7e029a40311004])
                (.branch 203
                (.leaf [
                  0x7e014201f8e33b032af6029a31401004])
                (.leaf [
                  0xec2a3e037e6cf603ceaa11b90454314010043be3d4f204bc95daee04,
                  0xf8014201e2d3029a6802])
                ))))
          (.branch 108
            (.branch 238
              (.leaf [
                0xb2019a0196011801544202e2d3e1032a84251004])
              (.leaf [
                0x42d454033eb23b039a687c8b04d3bcb9aa042a8425100407ede2df04,
                0x3101da1802d01102e1968e03]))
            (.branch 102
              (.leaf [
                0xb2403e3b048b8e6d7c042a39f6e10495d4cbb604d016282b04,
                0xee01813c029adf02e2d3ce1104907e2d9f04])
              (.branch 43
                (.branch 218
                (.leaf [
                  0x3b01f6e11003ce0cf203136d6403])
                (.branch 203
                (.leaf [
                  0xf6013b01e3d5f80313103c036d6490e104])
                (.branch 60
                (.leaf [
                  0xb601aadf02f2e3f8036d649003eec5d46b04])
                (.leaf [
                  0xaa95eedf043eb6ec1b04c53be3f80464139690040ccebc6b04,
                  0xb90118016d6802f6e11003f2d4d503])
                )
                )
                )
                (.branch 150
                (.branch 182
                (.leaf [
                  0x3101f2e30207ed02b2493b03289a4f3a04])
                (.branch 58
                (.leaf [
                  0xd40168f202d03eee03182a1b03e3bcc56b04])
                (.leaf [
                  0x3ee3ee034254f203182a391b04e2df07ed0411d04928043bd4c56b04,
                  0x7e01d3bc0268b2029a314f03])
                )
                )
                (.branch 213
                (.branch 107
                (.leaf [
                  0xe1013e01ed070295817e03319a401004])
                (.branch 182
                (.leaf [
                  0xe101ed0702ceaa0c033b6d8e039a40311004])
                (.branch 170
                (.leaf [
                  0x68014201ed07023ec502e18e6d03319a401004])
                (.leaf [
                  0x3e3b027e57e103814295c50431544010048e07eedf040cceb9cb04,
                  0x9a6802bc2a02e211026ded02])
                )
                )
                )
                (.branch 238
                (.branch 16
                (.leaf [
                  0xf801d3ce027e9f026db23a03570cf27504])
                (.branch 58
                (.leaf [
                  0xe1012d01f2ce02189ff88104750c2a1b04])
                (.leaf [
                  0x3c0cce03544f84032d7e25035e90819f04f2755742042a1b39e104,
                  0x9a016d01f8481803e2d3b203])
                )
                )
                (.branch 57
                (.leaf [
                  0x11d3e2d004959081e304544f40ed048b8e7c6d049f13284904,
                  0xb201da2d025e6402f2ce750c049adf6803])
                (.branch 19
                (.branch 107
                (.leaf [
                  0xec01d3019501814fe1033e40b2037ef607ed04])
                (.branch 203
                (.leaf [
                  0xb2014201f8e3e103ed077ef6043b404f8e04])
                (.leaf [
                  0x8e4f403b04ecdae33e04e2d307ed04cebcaab904c5d4958104,
                  0xb64202b26802f8e1f603f20c7e03])
                )
                )
                (.branch 129
                (.branch 22
                (.leaf [
                  0xec01df015468023b3e028b319a03ce0cbc6b04])
                (.branch 237
                (.leaf [
                  0xbc016801570131013e3bb2032d2a0211ce6b0c04])
                (.branch 58
                (.leaf [
                  0xf6018e01750168012d01d03e02cebc6b031bec2a0c04])
                (.leaf [
                  0xd3bcd00375543103688bb2032d1bec2a04e2f6072504110cce6b04,
                  0x9a015748028edf023e3b02])
                )
                )
                )
                (.branch 203
                (.branch 58
                (.leaf [
                  0x8e016401f8e302227c022a10f6e104])
                (.leaf [
                  0xed847c7e044940b23b049a8b3122048e5e6d4f04f607251004,
                  0xf8e302423c022a1628036490e103])
                )
                (.branch 58
                (.branch 42
                (.leaf [
                  0xd0019f018e016401e3d4ce03687c0295f8b903])
                (.branch 27
                (.leaf [
                  0xd0018e0168016401d495c5039f227c03aabc6b03])
                (.branch 107
                (.leaf [
                  0x95019f7c02ec7502d03e02f664e1032d102203])
                (.leaf [
                  0x687c02ecce75f2042d102203da3ec5b60495d4e3f8040cbcaab904,
                  0xd0018e019f1802f664e103])
                )
                )
                )
                (.branch 237
                (.branch 60
                (.leaf [
                  0xe3c502b2aa02491102645e9003b6d4576b04])
                (.branch 107
                (.leaf [
                  0x95015e01b23e490331e19064042d222803])
                (.leaf [
                  0x2231e103b9b61103aa2d182a04b2493e3b0442ce0c5704bcda959004,
                  0x68016401e3d4c503285e02])
                )
                )
                (.branch 42
                (.branch 73
                (.leaf [
                  0xf801df68028b643103cee3d403b942959004])
                (.branch 144
                (.leaf [
                  0xf801df01b201ce57025468029a3b400311d3e2d004])
                (.leaf [
                  0x319adf03f8e39f03d0ce11b904b28b6d7c04544295d40464404f3b04,
                  0x6801e2d3027e57025e8e02])
                )
                )
                (.branch 73
                (.branch 218
                (.leaf [
                  0x1007028b64e13104f2ce420c04])
                (.leaf [
                  0x8b6431e104aadfbc6b04182d103c04d4c5959004b9ce0c1b04,
                  0xf801680142b602078402ece3f203])
                )
                (.branch 185
                (.branch 59
                (.leaf [
                  0xdf018b0116017ee102102507f6045431222804])
                (.leaf [
                  0xb2403e0354d4c5035e4f64e10425071610048b7c6d8e049a31222804,
                  0xe3011801f6df02f27e02])
                )
                (.branch 107
                (.leaf [
                  0x5e4f90e1043c2d9f2804642516b20407841b7e044031221004,
                  0x9501f6d302ec7502d03e027c8b9a03])
                (.branch 144
                (.branch 37
                (.leaf [
                  0xf801d0ce0268b6023b9a02405475030cec1b3e04])
                (.leaf [
                  0xd3ce11034807f60357542240043eec0c3c0416e2d02804841b75b604,
                  0xf801df01b268029a3b02])
                )
                (.branch 60
                (.branch 117
                (.leaf [
                  0xdf01480111e3029a4f6403d3d0e2c5048e7c8bb204])
                (.leaf [
                  0x8b9ad00348e3f8036416d3110457544f4004e2b6c5d4047c6d8eb204,
                  0xf2015e01dfaa02847e02])
                )
                (.branch 132
                (.branch 22
                (.leaf [
                  0xdfaa02ec3e028b68025ee102f2d49f039a953b03])
                (.leaf [
                  0xd364b2039a8b6803485742d4045e8ee10311e2d0280418aa953b04,
                  0xdf013e01f29f022dec02])
                )
                (.branch 182
                (.leaf [
                  0x5e8e6d7c04318b222804e3f848e104071625100464404f3b04,
                  0x9a01f2ce02f6b2022daa0c03])
                (.branch 225
                (.leaf [
                  0xb27c68033ec5da03409a9f030725162804ce0c754204aa18953b04,
                  0x2d011101f2d402d0bc02])
                (.branch 40
                (.branch 227
                (.leaf [
                  0x8e01750118aa02687c02f664d303104002])
                (.branch 218
                (.leaf [
                  0xd30110f6027c8e02f2750cce0464403b03])
                (.leaf [
                  0xec3ec503f6101b03aabcd30340574803f2750cce041895f83b04,
                  0xd4018e016401687c02])
                )
                )
                (.branch 170
                (.leaf [
                  0x644f5e03c5d442033eece31b048e07251604227c8b6d049a31401004,
                  0xf601d001f26802])
                (.branch 212
                (.branch 16
                (.leaf [
                  0x8e0168016401ecbc02d03e027c8b6db204])
                (.leaf [
                  0x7c6d680311d002182d1b03404f5e8e04319a228b04251664b204,
                  0xbc01f607023eec02])
                )
                (.branch 16
                (.branch 227
                (.leaf [
                  0xd0018e017e750268df0264d3027cb28b6d04])
                (.leaf [
                  0x7e6402f8953b03ec3eda03570c75f204d0cec5bc04b28b7c6d04,
                  0x9f01df6802d38e02])
                )
                (.branch 22
                (.leaf [
                  0x7e95026ddf6803ce0cecbc044f40315404c5f8e33b047c8b229f04,
                  0xf2019a015e01da3e02])
                (.branch 59
                (.leaf [
                  0x8b6802425702d311d00348dabc0354312203e2f60725041b750cce04,
                  0xec01df019f7e02])
                (.branch 64
                (.leaf [
                  0x7c6d680311d3d0032d7e02e3da95c5042507e2df04ceec0c1b04,
                  0xf601f2bc0218f802])
                (.branch 197
                (.leaf [
                  0x9f2d0268b20257f202078e25039a8b7c22045e6d4f6404751b0c7e04,
                  0xf60131011101])
                (.branch 27
                (.leaf [
                  0xe2d0028e5e0248bc02574f540364d311250431229adf04b28b7c6d04,
                  0x9f0195016801])
                (.branch 37
                (.leaf [
                  0xf818024f5402d03e02318b9a03ce0cf27504bce395da045e6d7c9f04,
                  0xec016801])
                (.branch 159
                (.leaf [
                  0xec3e028e110264314f03f607480368dfda034275ce0c04d0e2d3b204,
                  0x95015701])
                (.branch 218
                (.leaf [
                  0xb28e02f67e0703d0ce11d30431228b7c0442f2750c045e6d4f6404,
                  0x9a01])
                (.branch 12
                (.leaf [
                  0x8e016854024818f803645e4f03d0e2d30331229adf047c8b6db204,
                  0xf6019501])
                (.branch 178
                (.leaf [
                  0x5e0154017e0702ec1102182d02df9a312204cebce348044257f27504,
                  0xf801])
                (.branch 223
                (.leaf [
                  0x8b017e013e01542d02f84818035e4f6403ece3ce11044275f25704,
                  0xd301])
                (.branch 117
                (.leaf [
                  0x8e013e012d1802644f02e3bc9503f60748037c688b9a04e2d011d304])
                (.branch 72
                (.leaf [
                  0x8e013e019a95022dec02f2685403645e4f03e2d0d31104227c8b6d04])
                (.branch 208
                (.leaf [
                  0xe3018e012dec02687c02644f3103f895180307f67e03f257425404])
                (.leaf [
                  0xf6e2d30704228b6d7c04f257425404bceccee3049a314f6404,
                  0x68015e013e017e2d02118e029518f803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c176 :
    checkPm1HalfCert 250
      0x144700e84394820124404008469481258203950609083055e022d24094b1090 11
      t_Table2Half_c176 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_176`. -/
theorem Table2Half_250_chunk_176 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x144700e84394820124404008469481258203950609083055e022d24094b1090 11 c = true :=
  ⟨t_Table2Half_c176, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c176⟩

end ForbiddenDifferences
