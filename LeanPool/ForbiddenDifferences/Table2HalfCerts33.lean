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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 33)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c161 : NatCert :=
  (.branch 25
    (.branch 167
      (.leaf [
        0xe3019d018f8102ed705b0365570231463403c361d5c004853b509a04])
      (.branch 195
        (.leaf [
          0xe3bc02ed5b0268b902a15702853b4d03dc9d34038f81a40365205003])
        (.branch 80
          (.leaf [
            0xd59d02bc2a0254680234463103a481e303ed70617e04cbce57c004])
          (.branch 87
            (.leaf [
              0xed01d5012a01a4810246310220bc02dc689d03853b9a035b4d706104])
            (.branch 97
              (.leaf [
                0xdc018f0154013b012aa102344602e3bcce039a65689d04cbb981a404])
              (.branch 104
                (.leaf [
                  0xed01d501a10131013ba4024d2a02ce20bc037e5b46340481c0e303])
                (.branch 52
                (.leaf [
                  0xd5018f01ed54022aa102659a02e3bcce03704d3b03cbb981a404])
                (.leaf [
                  0x7eed5b0354314603bce3ce0320659d03853b4d7004cbb981a404,
                  0xdc01d5c002a12a029a8f02])
                )))))))
    (.branch 97
      (.branch 220
        (.leaf [
          0xbc019a0181e302a12a02544202463b0211cb028f185703])
        (.branch 185
          (.branch 4
            (.leaf [
              0xe301b5018f015401659a022aa102463b02])
            (.branch 70
              (.leaf [
                0xe3016501a12a029d9a8f03ea0a1803])
              (.branch 154
                (.leaf [
                  0xe301b501540134012aa102ea180a03])
                (.branch 24
                (.leaf [
                  0xe301df018b0165015401b5a102349d02])
                (.branch 157
                (.leaf [
                  0xea01e301df01b501a10154012a010a01])
                (.branch 234
                (.leaf [
                  0xe301a1018f01650154013b0134012a01])
                (.leaf [
                  0xdf01b5018f018b0165013401e33b02540a022aa102])
                )
                )
                ))))
          (.branch 143
            (.leaf [
              0xb5018b0165012a01e33b025442020a04ea03dfcbbca70434114603])
            (.leaf [
              0xdff1bc03463411039a503b03180aea04045468cba704ce65574204,
              0xc7b5029d8b022aa102e381a403]))))
      (.branch 206
        (.branch 133
          (.leaf [
            0xa4019d015b015431022aa102ead5c703077eed038118040a04])
          (.branch 91
            (.leaf [
              0xd501a101df3102889d022a0702546802a43bc7038118ea0404])
            (.branch 4
              (.leaf [
                0xa4019a8802b570027e460268c7022aa10254311c034d503b03])
              (.branch 234
                (.leaf [
                  0x5401a4a102707e029d9a68032a1c070334463103504d3b03])
                (.branch 59
                (.branch 28
                (.leaf [
                  0xdf01d501a1018801810168013401])
                (.branch 7
                (.leaf [
                  0xd501a101880181013401685402318b02])
                (.leaf [
                  0xdf01d50188018101b5ed022aa102688b02347e02540a3103])
                )
                )
                (.branch 7
                (.leaf [
                  0xa10154014d01d5c75e03343102a4811803688b9d039a885003])
                (.branch 49
                (.leaf [
                  0xd5018801edb502a4a102689d02817e024d2a18035e50c703])
                (.branch 126
                (.leaf [
                  0xdf01d501b501a401880154014d2a18039d8b9a68045e50c703])
                (.branch 139
                (.leaf [
                  0xdf01a101340181a402b57002540a025e50c7032a4d1803])
                (.branch 199
                (.leaf [
                  0xa10181019d9a024634022a1802ed541c034d70df03])
                (.branch 24
                (.leaf [
                  0xdf018801b5a1025e7002344602689a9d03541ced03])
                (.leaf [
                  0xedb502a48102344602505e022aa1020a541c03689a9d034ddf7003,
                  0xd5018801])
                )
                )
                )
                )
                )
                )
                )))))
        (.branch 52
          (.branch 199
            (.leaf [
              0xa1011c01e38102c39a8b03a7cb5403df7007ed04184d2a03])
            (.leaf [
              0xd58beac30488659a50044d2abca704ed07df70048fa4811804,
              0xe301b5a102cbb968035e3b021c0a5403]))
          (.branch 80
            (.branch 195
              (.leaf [
                0xed01ab01689d025796020a1c0703f1bca7df04a4816ce304])
              (.branch 223
                (.leaf [
                  0xb5012a01ab96027e5702d58b9dc004540a1c03a481e36c04])
                (.branch 10
                (.leaf [
                  0xab01a4014601bc2a02ed70b50357e30268cba703d58b9dc004])
                (.branch 139
                (.leaf [
                  0xf101b501ab01540157e3027e700703cba4816c042abca703])
                (.branch 203
                (.leaf [
                  0xf101ea012a01703102e3ab0246b5029d04d5037e1ced0704])
                (.leaf [
                  0xab9dc0034631540396d504032abca703a4816ce3041ced077e04,
                  0xf1015701eab502687002])
                )
                )
                )))
            (.branch 139
              (.branch 164
                (.leaf [
                  0xb501ab015e01570111014d2a020a5402f120dfbc047e077003])
                (.branch 167
                (.leaf [
                  0xc701ab01070111e3026542028f185703705e3b030a816c03])
                (.branch 87
                (.leaf [
                  0xab0111014d2a02810a02c75e3b03f120dfbc04b5077003])
                (.branch 129
                (.leaf [
                  0xab01a1016501540111013bc7024d2a02f120dfbc04b5077003])
                (.branch 112
                (.leaf [
                  0xcb01c701e3ab022a180254420a03a18f6c03f120bcb904])
                (.branch 188
                (.leaf [
                  0xb501ab0165015e011101183b02a18f6c03544202077e0a03])
                (.branch 10
                (.leaf [
                  0xb5018f0165015e01dfcb02e3ab022aa1024d3b02b9112003])
                (.leaf [
                  0xe3ab02b507025442025e3bc7032a4d18037ea16c03b911f12004,
                  0x8f016501dfcb02])
                )
                )
                )
                )
                )
                ))
              (.branch 223
                (.branch 87
                (.leaf [
                  0xd501b501ab01a481022ac30211889d030a5b1c035e3bc703])
                (.branch 129
                (.leaf [
                  0xd501ab01a101650154013bc7022ac3025b1cb50311889d03])
                (.branch 164
                (.leaf [
                  0xb501ab0154011188022ac302d55e9dc0047e0a5b1c04])
                (.branch 10
                (.leaf [
                  0x8f016501c3b502e33b02b911025ed5022aa102c0ab889d04])
                (.branch 157
                (.leaf [
                  0xe301c7019601c35402182a0242b902b55b1c037e6ca103])
                (.branch 192
                (.leaf [
                  0x8f0165012a01b996025442023bc7025b111c037e6ca103])
                (.branch 199
                (.leaf [
                  0xe3019601c35402182a0242ab027e6ca103115b1c03])
                (.branch 108
                (.leaf [
                  0x3b01c3b502b996026588022a1802544202115b1c03])
                (.branch 28
                (.leaf [
                  0xe301c301b901a18f025e3b0265420218d50288ab9603])
                (.branch 150
                (.leaf [
                  0xe301b5018f017e0165015442023b1802115b022ac302])
                (.branch 66
                (.leaf [
                  0xb5018f018801e3d5025e3b027ec302115b022a1802])
                (.branch 195
                (.leaf [
                  0xe301b90165015e01a18f0288ab02183b025b1102])
                (.branch 17
                (.leaf [
                  0xd501b501ab018f01650154013b5e027ea1022a1802])
                (.branch 24
                (.leaf [
                  0xe301b901b501650154017ea10288ab025e5b02])
                (.branch 161
                (.leaf [
                  0xb90165015b015401e3d50288ab023b5e02])
                (.branch 91
                (.leaf [
                  0xd501b9018f01650154012a013be30288ab02])
                (.leaf [
                  0xb901b5018f017e01650154012a01e3d5025e3b0288ab02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 10
                (.branch 157
                (.leaf [
                  0xed01e301c34602a1a402cbb957038570b5034d2abca704])
                (.branch 112
                (.leaf [
                  0xd501cb01ab0146012a019a8802a4a18f0357e3c00320bcb9a704])
                (.branch 167
                (.leaf [
                  0xed01e301c3018f0188ab026557024611025ed5c0033b859a03])
                (.branch 133
                (.leaf [
                  0xed01d5016501abe3022ac302b920bc03a18fa403cbc05703])
                (.branch 192
                (.leaf [
                  0xed01463b02a18fa403bc4d2a0365689a0311b92003])
                (.leaf [
                  0xd55e02a1578f03c346b503bc4d2a03a43be30368659a0311cbb903,
                  0xed012001ab8802])
                )
                )
                )
                )
                )
                (.branch 164
                (.branch 112
                (.leaf [
                  0x9a01570146012a01f120bc031c5402ead50403c0ab889d04])
                (.leaf [
                  0xf120bc03ead55e04049a6885037eed071c04c0ab889d04543146c304,
                  0xb50157014d2a02115b02])
                )
                (.branch 87
                (.branch 112
                (.leaf [
                  0xdc01ab01810146012a1c02d5c7ea03f120bca7049a9d8803])
                (.branch 181
                (.leaf [
                  0xd501ab0168012a01319a02815e024d3b02f120bc0311889d03])
                (.branch 157
                (.leaf [
                  0xf101c7018501ed5b0281ea02bca74d03c33146032a071c03])
                (.branch 133
                (.leaf [
                  0xdc01ab018101ed5b02c331022a0702f120bca704d5c7ea03])
                (.leaf [
                  0xdc68024d3b0246115b032a071c03f120bca704c3319a03d55ec7ea04,
                  0xed018101ab8802])
                )
                )
                )
                )
                (.branch 112
                (.branch 129
                (.leaf [
                  0xdc01ab01a101544602d5c7022a1c029a889d03f120bca704])
                (.branch 185
                (.leaf [
                  0xe3c0025446022a1c029a9d8803a16c8f03ea1804d504])
                (.branch 157
                (.leaf [
                  0xc70146014201f1e302cb960218ea02a16c021c54022abca703])
                (.branch 24
                (.leaf [
                  0xe3019a0146014201dcc702a16c021c5402bcf1a703ab968803])
                (.branch 167
                (.leaf [
                  0xc701c001460142011c019a8f0204ea026ce3d5039688ab03])
                (.branch 136
                (.branch 108
                (.leaf [
                  0x460142012a01dc040220bc021c5402])
                (.branch 84
                (.leaf [
                  0xe301dc018f012aa102d5040220bc02])
                (.branch 188
                (.leaf [
                  0xdc01d501a1018f01460142011c010401])
                (.leaf [
                  0xe301dc01cb01460142011c018f2002d504022aa102])
                )
                )
                )
                (.leaf [
                  0xcbc002a14202dcc7ea032abc021c54026ce3ab03f1208f039604d503,
                  0x9a014601])
                )
                )
                )
                )
                )
                )
                (.branch 157
                (.branch 181
                (.leaf [
                  0x42017e6c02315402f1bce303182a4d03b996cb8104])
                (.branch 126
                (.leaf [
                  0x8501f1e302cb9602ea42023154024d2a1803c7b9bc03])
                (.branch 203
                (.leaf [
                  0xa1018501f1e302ed5b02c7ea023146024d42022a071c03])
                (.branch 42
                (.leaf [
                  0xf10196018501ed5b02c7ea026ce30254314603b9428103])
                (.branch 84
                (.leaf [
                  0x960185010701f1e302a16c025b4d02c7b9bc03ea188103])
                (.branch 129
                (.leaf [
                  0xf101c701a10185015b01bca74d03c331460307ed1c03])
                (.branch 77
                (.leaf [
                  0xf1e302eac702a16c024631c30396b902ed1c0703])
                (.leaf [
                  0x960185015b01e36c0218ea0242a102c331460307ed1c03f1a7bcb904,
                  0xc701])
                )
                )
                )
                )
                )
                )
                )
                (.branch 129
                (.leaf [
                  0x5b1102dc6865c704c3543146043b859a03f120bca70407ed1cb504,
                  0xd501a101ab88024d2a02])
                (.branch 167
                (.branch 94
                (.leaf [
                  0xed01e3018865028f180246070242ab021c1102c3319a03])
                (.leaf [
                  0x8f6c0242650285463b035b1c1103ea0418d504c3319a0396ab8803,
                  0xc701e3c002ed0702])
                )
                (.branch 181
                (.branch 185
                (.leaf [
                  0x8f017e010401e33b0254310288659a035ed56c032a4d1803])
                (.branch 24
                (.leaf [
                  0xbc0196017e01680142ab025e6c0231540211f1e3039a658803])
                (.branch 108
                (.leaf [
                  0x680142013b01960402f1201103315402bc2a4d039a886503])
                (.branch 241
                (.leaf [
                  0x7e013b01ab4202319a022a4d02cb685403d55e049604])
                (.branch 150
                (.leaf [
                  0x8f017e014201e33b02315402201102bc2a4d0365689a03])
                (.branch 154
                (.leaf [
                  0xcb017e01e3ab025442025e04d5032011024d2abc03])
                (.leaf [
                  0x7e013101886502e33b0242ab02d5045e03cb6854032011024d2abc03,
                  0x8f01])
                )
                )
                )
                )
                )
                )
                (.branch 185
                (.leaf [
                  0x5ec002a18f6c0307ed1c7e043b859a03ea04d51804544631c304,
                  0xe3015b018865022a4d02])
                (.branch 195
                (.leaf [
                  0x5b5e029688ab0307ed1c03a18f6c03183b4d0320f11103dc6865c704,
                  0x85014201e3bc02])
                (.branch 24
                (.branch 28
                (.leaf [
                  0x9a015e014601f1bc02a14202968802e36cab03dcc7686504])
                (.leaf [
                  0x855e0242ab02dc68c703315402a17e6c035b1146039a658803,
                  0x9601ed0702f1e3bc03])
                )
                (.branch 94
                (.branch 241
                (.leaf [
                  0xed01cb01ab01a12a029a68024d4202467e0703311c5403])
                (.branch 28
                (.leaf [
                  0xe301dc01cb014601a18f0288ab024d420220bc029a686503])
                (.branch 84
                (.leaf [
                  0xdc01e3ab02a18f02077e029a886503bc4d2a03112002])
                (.branch 101
                (.leaf [
                  0xed013101e3ab02a18f02cb11024d2abc03467e0703])
                (.branch 17
                (.leaf [
                  0xdc01ab013101a14202ed077e038f689a03bc4d2a03])
                (.branch 154
                (.leaf [
                  0xdc01cb012001e3ab02a1420246077e034d2abc03])
                (.branch 188
                (.leaf [
                  0xed01dc013101ab88028f6802a1420246077e03])
                (.branch 7
                (.leaf [
                  0xe301dc01cb01a1013101200188ab028f68024d4202])
                (.branch 161
                (.leaf [
                  0xed01e301dc014d01200146310288ab02cb6802])
                (.leaf [
                  0xe301dc01cb0188012001ed7e024d2a0231460242ab028f6802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 136
                (.branch 28
                (.leaf [
                  0xe301dc014d4202cb6802d50402463b0220bc02a18f6c03])
                (.branch 70
                (.leaf [
                  0xed01e301dc0142012001cb6802d504024d2abc03a18f6c03])
                (.branch 108
                (.leaf [
                  0x5b0142013b012001dc6802ed070403315402bc2a4d03])
                (.leaf [
                  0xd50131017e5b028f20023be30242a102ed070403cb685403bc2a4d03,
                  0xdc01])
                )
                )
                )
                (.branch 28
                (.branch 199
                (.leaf [
                  0xa1019a014601cbc002f120024d42020496026ce3ab03])
                (.leaf [
                  0xcbc002a18f02463b024d4202f120bc0396d504039a686503ab6ce303,
                  0xeadc02])
                )
                (.branch 70
                (.leaf [
                  0xa12a029a8f024d420296d50403f120bc03abe36c03dcc7686504,
                  0xedea02cbc002])
                (.branch 104
                (.branch 227
                (.leaf [
                  0xea019601310120017e5b024d42022aa1020704ed03])
                (.leaf [
                  0x3b013101a16c02f1201103ea42ab0307ed7e03bc2a4d0396d50403,
                  0xc0015b01])
                )
                (.branch 227
                (.branch 237
                (.leaf [
                  0x85013101cb96028f2002424d022aa102dcc76503])
                (.branch 66
                (.leaf [
                  0x85012a01dcc702cb96027e5b02208f02070402319a02])
                (.leaf [
                  0x8501c78f027e070254cb025b4d026520022aa102eadc0403319a02,
                  0x9601])
                )
                )
                (.branch 154
                (.leaf [
                  0x4d01dcc702a17e6c03072a0211cb02eaab42039604d503f120bc03,
                  0xc0015401])
                (.branch 199
                (.branch 17
                (.leaf [
                  0xc0012a0154310296ab024d4202ed0704037e6ca103])
                (.branch 126
                (.leaf [
                  0xcb0185012a01f12002abc0023154020496024d4202])
                (.leaf [
                  0xcb018501ed5b02f12002abc0022a0702a16c023154020496024d4202])
                )
                )
                (.branch 4
                (.branch 77
                (.leaf [
                  0xcb018f016501abc00231540211f120037ea16c03])
                (.branch 17
                (.leaf [
                  0x8f0165013b013101c0ab02bc2a025442027e6ca103])
                (.leaf [
                  0x8f015b01cbc002853b022abc0242ab0231540265f120037ea16c03])
                )
                )
                (.branch 66
                (.branch 17
                (.leaf [
                  0xdc01c00196018f013b013101bc2a026cd502ed7e0703])
                (.leaf [
                  0xdc018f013101d5c002ed5b02853b02cb96022a0702f120bc037e6c02])
                )
                (.branch 108
                (.leaf [
                  0xea01c00196015b01853b0254310265dc0207ed02f1201103bc2a4d03])
                (.branch 241
                (.leaf [
                  0xcb015b012a01ead502315402abc002a19602853b4d03077eed03])
                (.branch 77
                (.leaf [
                  0xd5018f01dc6502cbc002ed7e0703315402112002abea02a19602])
                (.branch 203
                (.leaf [
                  0xdc01d5018f015b013101853b022aa102652002abea0207ed7e03])
                (.leaf [
                  0xd5c002dc6502853b02543102bc2a02abea02a19602112002077eed03,
                  0x8f015b01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c161 :
    checkPm1HalfCert 244
      0x2240890204889122008922440892240011122489120440812040113020490 11
      t_Table2Half_c161 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_161`. -/
theorem Table2Half_244_chunk_161 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890204889122008922440892240011122489120440812040113020490 11 c = true :=
  ⟨t_Table2Half_c161, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c161⟩

private def t_Table2Half_c162 : NatCert :=
  (.branch 177
    (.branch 110
      (.leaf [
        0xec01be01d628025d7a02e80d220398aaa78904])
      (.branch 193
        (.leaf [
          0xf8015401eeeb020d2202a17a5d033c2dec1b04])
        (.branch 238
          (.leaf [
            0xf80182010d01d6a1023c2d1b035489a75d04])
          (.branch 167
            (.leaf [
              0xd6018f0182013b7a023c2d2228040d76e5c704])
            (.leaf [
              0xe80d76e5043c2d22280489aabedf043ba4d6c7042f7a988f04,
              0xf801eb01d08202eca11b0354955d03])))))
    (.branch 143
      (.branch 79
        (.leaf [
          0xe301df01421602eccbb9032a22130d04aaa7bc4804])
        (.leaf [
          0x403b855e04b9a7aabe042876dfd6042e3d4248041322520d04,
          0xcb54022abc02041602eb823103d5cfe3ec04]))
      (.branch 213
        (.branch 110
          (.leaf [
            0xcb013d0131402e0389aa987a04c5b6a7e804])
          (.branch 152
            (.leaf [
              0x3d012a01df85e503c5a43b03312e40e804])
            (.branch 167
              (.leaf [
                0x57013101e59702ee3b857a04423d2e4004])
              (.branch 232
                (.leaf [
                  0xa601b9aa02543d022a0c2f03a17a425704])
                (.branch 170
                (.leaf [
                  0x312f02c542b603e585400397a63d2e04])
                (.leaf [
                  0xa4ee95c5042e97a6e5043b897aeb04403d574204cbb6bc2f04,
                  0xdf8502a12a02543102ceb90c03])
                )))))
        (.branch 122
          (.branch 232
            (.leaf [
              0xf80190cf023c0c6e0354523d032a28132d04])
            (.branch 13
              (.leaf [
                0xf8012d01d6ce02544f2803c1a4b6a7043cbc6e9504])
              (.branch 40
                (.leaf [
                  0xf801b601c7400252cf02ce0cbc6e0490a7a49504])
                (.branch 193
                (.leaf [
                  0xf801ce011601902e3d0354224031040c3c2a2d04])
                (.branch 19
                (.leaf [
                  0xf8cf02404f02cebc0c6e04a4b695a7043d2ed6c704])
                (.branch 110
                (.leaf [
                  0xd601cf01b601a7900216040240522231045e3d2e4f04])
                (.branch 214
                (.leaf [
                  0xb6011601f8cf0290a70252402254040c3c2d2a04])
                (.branch 144
                (.leaf [
                  0xf801ce011601dfb602c7e5023c0c2a035452402204])
                (.branch 199
                (.leaf [
                  0xf801df01ce011601545231033c0c2d04042ab6a703])
                (.leaf [
                  0x542202167604035e3d2ee504bcb695a7044f403152042d2a0c3c04,
                  0xf801df01a401cecf02])
                )
                )
                )
                )
                )
                ))))
          (.branch 149
            (.branch 13
              (.leaf [
                0xf201d0014f8228034889ce03a12d2fec04])
              (.branch 19
                (.leaf [
                  0xcf01a10189013901404f02a62f3d2e040ccef2ec04])
                (.leaf [
                  0x2d16280404d05e8285040cec1b2a04523166cf042e3d485704,
                  0xf2ce02392202e5a1024f764003892fa603])))
            (.branch 137
              (.branch 13
                (.leaf [
                  0xee01d601c5a1023c2d6e03824f2803b6d0cba404])
                (.branch 208
                (.leaf [
                  0xa10190013901523d023c2d1b4204404f312e04])
                (.branch 40
                (.leaf [
                  0xcb01c70190cf026e391b0340528503a1b6c5a404])
                (.leaf [
                  0x16ee7685042e3c39420440524f31045e3de5c7041b2d041304,
                  0x6e01d6cb02cf9002228202c5b6a1a404])
                )
                ))
              (.branch 110
                (.branch 144
                (.leaf [
                  0xec01d60194014801beac02281602e8b6cb0352402203])
                (.branch 72
                (.leaf [
                  0xe8019401f2ec02beac0298b602520d220328d64f5e04])
                (.branch 232
                (.leaf [
                  0xec019401beaa025d28130398f27b03cf3d52ac04])
                (.branch 93
                (.leaf [
                  0xf2019401d62e02c5ec02beac2203163d0d03aa98cb03])
                (.branch 94
                (.leaf [
                  0xec01d401160152312203aada0298f2e303c5b6a7cb04])
                (.branch 49
                (.leaf [
                  0xec01d4013d1602aada0204ac0298f2e303c5b6cba704])
                (.branch 123
                (.leaf [
                  0xd6019401e3cf02161302b6cb02beacaa03402e3d0d04])
                (.leaf [
                  0xdae3d40398acaa03402e4f031613280404c5b6cba7040d3d52cf04,
                  0xd601be01f2ec02942202])
                )
                )
                )
                )
                )
                )
                )
                (.branch 167
                (.branch 13
                (.leaf [
                  0xd6a3023c2d02824f2803eee3d43b04])
                (.leaf [
                  0xeee3d43b04223152cf045e829485044f402e3d042d04132804,
                  0xe501a301423c029776d6c7041857391604])
                )
                (.branch 207
                (.branch 238
                (.leaf [
                  0x8201d6a1027b54023c392e030c041b2d04])
                (.branch 45
                (.leaf [
                  0xbe014001948202983902ebd6e8e504dfc5b6bc04])
                (.branch 188
                (.leaf [
                  0xeb015401a4a1029482022e2802403b021b16041304])
                (.branch 203
                (.leaf [
                  0x7b014001bea1029482022eeb023c3b021628130404])
                (.branch 229
                (.leaf [
                  0xc50116012fb602987b5403aa3b39030c3c041b04])
                (.branch 4
                (.leaf [
                  0xb901948202c554022e4002aaa43b03a12f98b604])
                (.branch 182
                (.leaf [
                  0x948202402e027b0c3c03d6aa3b0316132803])
                (.branch 170
                (.leaf [
                  0xc50194012f82027b3c1b03e8402e0316132803])
                (.leaf [
                  0x829402405402a1ebd6033c392e0316132803c5a4e83b042f0c981b04,
                  0xdf017b01b9be02])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 238
                (.branch 4
                (.leaf [
                  0xf801ce018201a12a025442f203a6972e3d04])
                (.branch 93
                (.leaf [
                  0xf201d601ac010d421b0382c1b2032ea6973d04])
                (.leaf [
                  0xf8391848045ec14fd6043c2d2a1b045457667b04420d2e3d04,
                  0xb2019001a1ac02ce0cf203a6978203])
                )
                )
                (.branch 4
                (.branch 229
                (.leaf [
                  0xec019801aa2a02d43bf8f20431a32f03c5b6425404])
                (.leaf [
                  0x859482a304972e3dc7045442f29804daa4d4c504b9bcb62f04,
                  0xa601403102eccecb03f83be303a12aaa03])
                )
                (.branch 229
                (.branch 123
                (.leaf [
                  0xb601ac01aa01a30142013b0139012f011601])
                (.branch 57
                (.leaf [
                  0xf290022d0c024f665403aca32f5204])
                (.branch 102
                (.leaf [
                  0xb60190013c013bd402aca32f03162a2d03])
                (.branch 24
                (.leaf [
                  0xec014f01aca302d442f20c042252315404])
                (.branch 42
                (.leaf [
                  0x9001aca302f8d43b035742980331544f5204])
                (.leaf [
                  0xac9802904f5d03aaf83b03a32f523104ec1b0c2d0454d4574204,
                  0xf201c5b6023c2202164802])
                )
                )
                )
                )
                )
                (.branch 87
                (.branch 199
                (.leaf [
                  0xf801ec019001dfac85033c2831032d2a1b2f04])
                (.branch 214
                (.leaf [
                  0xf80194013c01beac0290c5022f8202ec2d2a1b04])
                (.branch 172
                (.leaf [
                  0xf801ec01e801940190bcc503288231031b2d3c2a04])
                (.branch 130
                (.leaf [
                  0xf801be013c1b02e876df032da43b03ec2abcc504])
                (.branch 232
                (.leaf [
                  0xf80194019001d0be022fa6023c2802ec1b2a2d04])
                (.branch 47
                (.leaf [
                  0xf801eb013c0190c50297762803bea4d003945e3b03])
                (.branch 59
                (.leaf [
                  0xd001a30190011b0197a602ec2abc0331df287604])
                (.leaf [
                  0xbe3102c5bc9003a394855e041b3c2aec04b2d0a403c1df762804,
                  0xf801eb012d0197a602])
                )
                )
                )
                )
                )
                )
                )
                (.branch 123
                (.branch 199
                (.leaf [
                  0xe301cb011301a1b60216423903ac85df2f04])
                (.leaf [
                  0x42403d2e04bed0b9b6041613850d04a6a32fac04b23be8d604,
                  0xe301dfc102a1eb029794820339cbaa03])
                )
                (.branch 232
                (.branch 152
                (.leaf [
                  0xbe0194014801ec3c2d0382523d03282a5d1304])
                (.leaf [
                  0xbeaca1aa04d0281382040cb93c42045d184866042f1b2a2d04,
                  0xf801a69402ec390290f20254523d03])
                )
                (.branch 152
                (.branch 49
                (.leaf [
                  0xec018501d4da023d5e022d2a1603c7c5a43b04])
                (.branch 19
                (.leaf [
                  0xec01d601be019401402e02dac5d4a4043d4fc73b04])
                (.branch 59
                (.leaf [
                  0xec01df0182012e015d48da0316760d032a222803])
                (.leaf [
                  0xdfd6760348c5d40394825ec7043c2d2ada0452850d22044f2e3d2804,
                  0xec01a4015d400216be02])
                )
                )
                )
                (.branch 170
                (.leaf [
                  0x5ea3948204b62fec1b044f402e3d0431221328045276850d04,
                  0xf2e302a69702d016023c5d02c5d44203])
                (.branch 13
                (.branch 164
                (.leaf [
                  0xeb01f848022f8202ec3ccebc04544f285d04])
                (.branch 188
                (.leaf [
                  0x8201f8d402542d2803aca3a1034feb3b03])
                (.leaf [
                  0xaca1eb033c282d5d04bec14f3b04cb2fb6b904da48c5d404,
                  0xf8015401d6d002a38202f2ece3ce04])
                )
                )
                (.branch 93
                (.branch 199
                (.leaf [
                  0xf201164202dfac85032feccb1b04])
                (.branch 172
                (.leaf [
                  0xf201c501948202d62e02b9eccb0316421b03])
                (.branch 214
                (.leaf [
                  0xf201c501be012fec029482220316421b03])
                (.leaf [
                  0xc176df03eccbf21b0497a62e3d0494b23b03beb9d0a40485a3822f04,
                  0xeb01c5012201164202])
                )
                )
                )
                (.branch 214
                (.branch 27
                (.leaf [
                  0x9401beac02c548029082025440522204])
                (.branch 42
                (.leaf [
                  0x94014201beac02908202f8e3660340545203])
                (.leaf [
                  0xf2e39003ecb62f03163918033c0c2d4204545213220448dac56604,
                  0xf8014001beac02948202])
                )
                )
                (.branch 47
                (.leaf [
                  0xda90a403d0167603f866f2e3043c222813043948c542045e4fc73b04,
                  0xbe01ebce02544002949702])
                (.branch 19
                (.leaf [
                  0x3d2e97a604ce0cf24204eccbbcb904403b4fc704b6d4c5a404,
                  0x3901bea102e3daf803b294a303])
                (.branch 59
                (.leaf [
                  0xdf76d0032e97a603162a4803cbb6dabc0454312228040cb91b4204,
                  0xce01a3a10290820266ec02])
                (.branch 66
                (.leaf [
                  0x31eb0222dfd0034f5ec1be042aecdabc04857652ac04a394c78204,
                  0xb201f8e302a69702cb1802])
                (.branch 185
                (.leaf [
                  0x18162a0354d4c5039776ac03a6829485045e2e3d2804314f405204,
                  0xb201f2e302df2202a3a102])
                (.branch 197
                (.leaf [
                  0xbe5ec1033c22310397a63dac042d162803a3859482042e40524f04,
                  0xeb01b2017601f21b0c03])
                (.branch 49
                (.branch 164
                (.leaf [
                  0xf8019701cebc025e8502163d022aec0c1b04])
                (.leaf [
                  0xcbcebc03a1b6d4033d97a6ac042d2a18da045ec7c1d004f20cec1b04,
                  0xb201f8e302851602])
                )
                (.branch 188
                (.leaf [
                  0xa4a1d403161b18039482b2a30454222d28047685aca6043d4f405204,
                  0xf8019701eb5e2e03])
                (.branch 61
                (.leaf [
                  0xf839180394b2a3030ce3f2d4048522dfd004dacbb6a4042d2aec1b04,
                  0xce01c17602a1be02])
                (.branch 164
                (.leaf [
                  0x546602977694032a163948043c0cec1b042e5e4f28044085522204,
                  0xf801df01ce0182eb02])
                (.branch 27
                (.branch 79
                (.leaf [
                  0xdf01d401d001ac01a601a301970148012201])
                (.leaf [
                  0x5440220348d40297a62e035ec1d02804857652ac04a394c78204,
                  0xeb01b2019001dfbe02])
                )
                (.branch 34
                (.leaf [
                  0x16b2a303a6977603ecb6eba104902e5e4f04cb48da18040ccee3d404,
                  0xc101f8f202])
                (.branch 79
                (.leaf [
                  0xdfd0b603161802ece30cce04aca6a3a104da3c2d2a043948d4cb04,
                  0x9701f8f202])
                (.branch 94
                (.leaf [
                  0xa6a10297765203eccee3f20416391848040c3c2d2a04dab6d4cb04,
                  0xf801df01b2015401])
                (.branch 212
                (.leaf [
                  0x1866023c2e029482c703162a2d2804c152a3b204a697857604,
                  0xec014001d0beac03])
                (.branch 82
                (.leaf [
                  0x90f2e303a694c703beb6a1034839181604ec0ccecb04da3c2d2a04,
                  0xf801d02802])
                (.branch 208
                (.leaf [
                  0x3c01544002eceba1039794a6030ce366f20439482e032d2a18da04,
                  0xf801a3019001])
                (.branch 218
                (.leaf [
                  0x97014001f20cce03bea102392e0216b228038576a6ac04a39482c704,
                  0xeb01c101])
                (.branch 236
                (.leaf [
                  0xc7a602542802161802dfacbe0348402e0382c1b2a3049794857604,
                  0xf8019001])
                (.branch 40
                (.leaf [
                  0xebce02beb60290850240c702660cf2e304a3a6aca104cb39184804,
                  0xf8019401])
                (.branch 72
                (.leaf [
                  0x9001eba60254f2023c0c2d03dfc1beb604978576ac04a394c78204,
                  0xb201])
                (.branch 199
                (.leaf [
                  0xf8019001b6a102ce3c02dfac8503cb542d03660ce3f204162a391804])
                (.branch 133
                (.leaf [
                  0xeb015401c1b202bea102f8e366033c2e2d03cbce0cf2042a3918b604])
                (.branch 24
                (.leaf [
                  0xeb015401dfbe02402e02f20ce3ce04b282c10397947603a3a1a6ac04])
                (.leaf [
                  0xf866e303dfc1beb604979476033c2d2e03cbce0cf204a3a1a6ac04,
                  0xeb01b201544002908202392a1603])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c162 :
    checkPm1HalfCert 250
      0x10459288471c8a2524614da01b182240c404040609481053a02e50409483010 11
      t_Table2Half_c162 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_162`. -/
theorem Table2Half_250_chunk_162 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x10459288471c8a2524614da01b182240c404040609481053a02e50409483010 11 c = true :=
  ⟨t_Table2Half_c162, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c162⟩

end ForbiddenDifferences
