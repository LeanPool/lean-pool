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

/-!
# Branch-and-Bound Certificates for Table1 (Part 1)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table1_c0_0 : NatCert :=
  (.leaf [0x030202])

private theorem ok_Table1_c0_0 :
    checkNatCert 5 sqDiffs75 sqMask75
      0xc 1 t_Table1_c0_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_5_chunk_0`. -/
theorem Table1_5_chunk_0 :
    ∃ c : NatCert, checkNatCert 5 sqDiffs75 sqMask75
      0xc 1 c = true :=
  ⟨t_Table1_c0_0, ok_Table1_c0_0⟩

private def t_Table1_c1_0 : NatCert :=
  (.branch 19
    (.leaf [0x161f0603150c02111a021b0b02031e050e030d1d0207200221081803])
    (.branch 11
      (.leaf [0x16061f031720020d1d02111a02182108030e12021e1505031c0302])
      (.branch 22
        (.leaf [0x1c030c0307200208211103021b02180f021e05021d14020e0a02])
        (.branch 24
          (.leaf [0x061f021511020720021e0e05030c03021d0d021b0212031a0a02])
          (.leaf [
            0x110821030e1e05030c1c03031d0d021b021203061f0f031a0a02151402,
            0x07201703])))))

private theorem ok_Table1_c1_0 :
    checkNatCert 34 sqDiffs75 sqMask75
      0x3fdfefdec 9 t_Table1_c1_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_34_chunk_1`. -/
theorem Table1_34_chunk_1 :
    ∃ c : NatCert, checkNatCert 34 sqDiffs75 sqMask75
      0x3fdfefdec 9 c = true :=
  ⟨t_Table1_c1_0, ok_Table1_c1_0⟩

private def t_Table1_c2_0 : NatCert :=
  (.branch 18
    (.leaf [0x18082103061f0f030b14020c1c0303072017030a1a23031e1505031d0d02])
    (.branch 19
      (.leaf [0x1a1102150c0206161f031e050e030d1d020720021b0b0203081802212202])
      (.branch 14
        (.leaf [0x021b0b030c1502210818031f0616031c20021a1102030702141d02232202])
        (.branch 20
          (.leaf [0x1121080320071703160d02061f0f031a0a021b02022322021e0502, 0x030c1c03])
          (.leaf [
            0x21110803072017031d0d02180f021a0a021b0b02032322021e150503,
            0x061f16030c031c03])))))

private theorem ok_Table1_c2_0 :
    checkNatCert 37 sqDiffs75 sqMask75
      0xffdfefdec 10 t_Table1_c2_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_37_chunk_2`. -/
theorem Table1_37_chunk_2 :
    ∃ c : NatCert, checkNatCert 37 sqDiffs75 sqMask75
      0xffdfefdec 10 c = true :=
  ⟨t_Table1_c2_0, ok_Table1_c2_0⟩

private def t_Table1_c3_0 : NatCert :=
  (.branch 7
    (.branch 19
      (.leaf [0x111a02260d1d03161f021e270e0305290221220215250c032818021b0202])
      (.branch 20
        (.leaf [0x0e1e2703262202121b02032905021f280f03250c1c031121021a230a03, 0x160d02])
        (.leaf [
          0x1511021e0e270321220228180f031c250c03052902231a0a03121b0203,
          0x1f1602260d1d03])))
    (.branch 17
      (.branch 37
        (.leaf [0x0f182803020b1b032703021f0616031e0e0503232202172002141d02, 0x130a02])
        (.leaf [
          0x0f1828030b021b03172002141d021f0616032622020529021c030c03,
          0x271e0e03130a2303]))
      (.branch 39
        (.branch 5
          (.leaf [0x130f021d14021c0c25031f20021b0b0203211808030a1a02160d02122202])
          (.leaf [
            0x16061f030f13021415021b0b0203211808030a1a021d0d02122202202902,
            0x1c0c2503]))
        (.branch 22
          (.leaf [
            0x130a02212502141d020c08022920020e1e0503232202180f28030b021b03,
            0x1c0302])
          (.branch 19
            (.leaf [
              0x2515020c0b020206021e050e03292002211808032622021f28021b1a02,
              0x0d1d02])
            (.branch 28
              (.leaf [
                0x051e021f0f06030e1702221202151402260d020a231a03282902210802,
                0x0b0202])
              (.branch 31
                (.leaf [
                0x2515020c0b02141d02221202182108030203020e17020529020a1a02,
                0x260d02])
                (.branch 27
                  (.leaf [
                0x25010a06021514021d260d030f2802222302292002182108030c0302,
                0x050e1e03])
                  (.leaf [
                0x0f06022212020b1402261d0d032928020a1a230317200221180803020302,
                0x0e051e03150c2503])))))))))

private theorem ok_Table1_c3_0 :
    checkNatCert 42 sqDiffs75 sqMask75
      0x3effdfefdec 11 t_Table1_c3_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_42_chunk_3`. -/
theorem Table1_42_chunk_3 :
    ∃ c : NatCert, checkNatCert 42 sqDiffs75 sqMask75
      0x3effdfefdec 11 c = true :=
  ⟨t_Table1_c3_0, ok_Table1_c3_0⟩

private def t_Table1_c4_0 : NatCert :=
  (.branch 28
    (.branch 20
      (.leaf [
        0x0a1a23031f280f0312222b0306020226160d0305290207170211210803,
        0x1e0e27032a2e02])
      (.leaf [
        0x292a0222122b030b020216260d031f0f28030e271703112108032e2d02,
        0x0706021e0515030a1a2303]))
    (.branch 39
      (.branch 17
        (.leaf [0x0b1b0203072002250c02061f1603142d1d030f1802132c022905022201, 0x0a2e02])
        (.branch 6
          (.leaf [0x142d0225152e030c0b0221081803132c021222022920021d0d021b1a02])
          (.branch 15
            (.leaf [
              0x15250c032d1d1403160d022905021a0a02121b0203200702082c02212202,
              0x2e2a02])
            (.branch 20
              (.leaf [0x2a1a022501161f022122022e0a021b1202032007020c0d02082c02290502])
              (.branch 44
                (.leaf [
                0x1a2a022e0a02161f020b1b02032905020d1d02200702122202211802,
                0x15250c03])
                (.leaf [
                0x2e2d02161f020b1b02032007021d0d022905020a130212220221081803,
                0x150c25032a1a02]))))))
      (.branch 38
        (.branch 19
          (.leaf [0x18082103292002070602111a020b0c02281f022e2d021e050e031b2b02, 0x1501])
          (.branch 14
            (.branch 3
              (.leaf [0x2c2d02182802112108031a2302202902140b02152e021b2b021f0602])
              (.leaf [
                0x2c2802181402081121030b0c021a23022007021b2b02152e021f0602,
                0x292d02]))
            (.leaf [
              0x08112103151e2e031a0a230307201703290502140b021b2b12030c0302,
              0x2d2c021f060218280f03])))
        (.branch 42
          (.branch 44
            (.leaf [
              0x0f18020d16020b0a02030202141d02122202170720030e1e0503150c2503,
              0x1f1b02])
            (.leaf [
              0x0313021808020f1f2803232202170720030e1e0503150c2503141d2d03,
              0x02121b030b0a02160d02]))
          (.branch 13
            (.branch 44
              (.leaf [
                0x061f0f031e152e032017022125021814022212020529020a1a02070302,
                0x1b0b0203])
              (.leaf [
                0x12222b031f0f28030a231a0329250206050213030218210803142d02,
                0x021b0b031e152e0307172003]))
            (.branch 23
              (.leaf [
                0x0a1a23032c280212222b0315252e0321081103290502142d1d030c0302,
                0x1e010f061f03020b02])
              (.branch 12
                (.leaf [
                0x0a2e021a1102212202061f16031e050e03280f18032920022d141d03,
                0x2b070223132c03121b0203])
                (.leaf [
                0x152e2503122b2203061f16031e050e03280f18032920020703022d141d03,
                0x1a0a020b021b0323132c0308211103]))))))))

private theorem ok_Table1_c4_0 :
    checkNatCert 47 sqDiffs75 sqMask75
      0x7feffdfefdec 12 t_Table1_c4_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_47_chunk_4`. -/
theorem Table1_47_chunk_4 :
    ∃ c : NatCert, checkNatCert 47 sqDiffs75 sqMask75
      0x7feffdfefdec 12 c = true :=
  ⟨t_Table1_c4_0, ok_Table1_c4_0⟩

private def t_Table1_c5_0 : NatCert :=
  (.branch 42
    (.branch 31
      (.leaf [
        0x081802173027031202020e0d020b0a020c1c2503141d2d03322202150502,
        0x132c02030702])
      (.branch 14
        (.leaf [
          0x08012c3002141d2d030720020b1b02030c1525032f1602182802232202,
          0x1c130303])
        (.branch 47
          (.leaf [
            0x1c0c25031b12020318280f031707200313230a031d0d021e150503223202,
            0x0327022c0802142d02])
          (.leaf [
            0x1730200318280f031c0c25030b0a02160d02141d2d03151e0503223202,
            0x13232c03270302070802121b0203]))))
    (.branch 47
      (.branch 41
        (.branch 34
          (.leaf [
            0x151102021b021a0a02030702060f020d0c02081802270e17032c1c1303,
            0x1d1402])
          (.leaf [
            0x0e1e27031d2102131c2c03121b0203030702060f021514020c0d02,
            0x181702081102231a0a03]))
        (.branch 15
          (.leaf [
            0x082c021727021b120203110d021d142d03231a0a031e150503223202,
            0x0703021c0c2503202102])
          (.leaf [
            0x121b0203110d02170720030605020e271e030c1525031d142d03223202,
            0x282c021c03130321180803230a1a03])))
      (.branch 21
        (.branch 45
          (.leaf [
            0x13031c031b020b030f1f2803230a1a031821080317203003333202260d02,
            0x270e0207060222122b03])
          (.leaf [
            0x270302021b0b03070602172030031821080323331a03322902261d0d03,
            0x0a0e02132c1c030f1f28032b221203]))
        (.branch 50
          (.branch 11
            (.branch 40
              (.leaf [
                0x1e01262502131c030311210803172030031a2302060502122b021d2d02,
                0x160d02])
              (.leaf [
                0x201730031d0d0221180803111a021c130303122b022625021e05022c2d02,
                0x1f061603232702]))
            (.branch 19
              (.leaf [
                0x18210803111a02203002072b02281f021b02020c25021e27021d2d02,
                0x05060226160d03])
              (.branch 44
                (.leaf [
                0x1b020212110217200703032702061f0f030c25021e05021814021a0a02,
                0x16260d031d2102])
                (.leaf [
                0x1b122b031727300318280f031c0c25031a230a031e05021d142d03,
                0x201f0206070216260d0303020221110803]))))
          (.branch 10
            (.branch 3
              (.leaf [
                0x122b22032c3002292502260d1603210811031d2d14030f33021e0502,
                0x1720021828021f1b02])
              (.leaf [
                0x2c30021c0c2503260d160317200703210811031d2d1403023302290502,
                0x1e27020f1828031f1b022b122203]))
            (.branch 23
              (.leaf [
                0x1d260d032928022111080322122b032d2e020b14020203021e0502,
                0x2c010c1c2503060f1f0323331a03])
              (.branch 28
                (.leaf [
                0x1f0f280316260d03072b02052902110821030b14022d2e02273002,
                0x1e0e02122202060202231a3303])
                (.branch 12
                  (.branch 26
                    (.leaf [
                0x141802282702122b22030f061f03211d020e05022602022007022d2e02,
                0x29012c1302])
                    (.leaf [
                0x141d02122b1b031f0616030f2818032905020233022007022d2e02211102,
                0x2622021e270e03232c1303]))
                  (.branch 41
                    (.leaf [
                0x0e2702021b0b0321110803231a33030703021418022c30021e2e02,
                0x12222b030f13020d261d03161f0603])
                    (.branch 32
                      (.leaf [
                0x020b1b031d2d14030d11020f182803130302231a33031e0e0503252e02,
                0x262702082c020616022b122203])
                      (.leaf [
                0x021b0b03211108031d142d03070302231a33032e25020f061f03273002,
                0x2c130212222b031e050e0328180226160d03])))))))))))

private theorem ok_Table1_c5_0 :
    checkNatCert 52 sqDiffs75 sqMask75
      0xdffeffdfefdec 13 t_Table1_c5_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_52_chunk_5`. -/
theorem Table1_52_chunk_5 :
    ∃ c : NatCert, checkNatCert 52 sqDiffs75 sqMask75
      0xdffeffdfefdec 13 c = true :=
  ⟨t_Table1_c5_0, ok_Table1_c5_0⟩

private def t_Table1_c6_0 : NatCert :=
  (.branch 14
    (.branch 44
      (.leaf [
        0x1606021f3802343302141802030c021a1102212202261d3603202902,
        0x021b02070b02])
      (.branch 32
        (.leaf [
          0x1a332303113502222b0226361d03143802080c02031302182802160602,
          0x3401021b0b03])
        (.leaf [
          0x231a33031f160603082111031c031303222b023534020c3002282902,
          0x0738021b020b03361d2603141802])))
    (.branch 44
      (.branch 24
        (.leaf [
          0x073802050602111a02333402261d36031222020327020d0c02202902,
          0x1f1602020b1b03])
        (.leaf [
          0x1a1102361d02270302072017030f061f030b0c020d26160312021b03,
          0x290502222102143802343302]))
      (.branch 20
        (.branch 53
          (.leaf [
            0x2b1222031f0f2803231a3303270302172030030c0d02082102290502,
            0x070602021b02162602])
          (.leaf [
            0x33231a031b34020c031c03160d02110821031f280f03263602052902,
            0x200702020602122b220327173003]))
        (.branch 18
          (.leaf [
            0x070602281f3803182108030f0b021d0d260323331a03290502343502,
            0x20010c1c030327173003])
          (.branch 12
            (.leaf [
              0x2b27023302020f28180321220234380226361d03231302113502290502,
              0x1a1b021f06160317072003])
            (.leaf [
              0x1720070321110803261d0d031b020b032b2202343802363502290502,
              0x3027021f160603280f18031c031303231a3303]))))))

private theorem ok_Table1_c6_0 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1791bcfbddef9ec 13 t_Table1_c6_0 = true := by
  decide

private def t_Table1_c6_1 : NatCert :=
  (.branch 51
    (.leaf [
      0x0e0d0212222b032636021f28023814022d29020a0b021121080327173003,
      0x1601051e1503070602])
    (.branch 14
      (.leaf [
        0x0607022b22021a2302112108032d010b02022a2902141502373602343002,
        0x28381f032f162603])
      (.branch 42
        (.leaf [
          0x1e1505031f280f03383402120202230a02223202142d02160d02070802,
          0x0b2f0230271703363702])
        (.branch 7
          (.leaf [
            0x1e150503120202231a0a031f280f03303402222102293202110d02142d02,
            0x270126162f03363702])
          (.leaf [
            0x231a0a03302717031f280f0338340229320216260d0311210803142d02,
            0x2b1222030b2f023637021e150503060202])))))

private theorem ok_Table1_c6_1 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1ddafcec4f6ede4 13 t_Table1_c6_1 = true := by
  decide

private def t_Table1_c6_2 : NatCert :=
  (.branch 10
    (.branch 54
      (.leaf [
        0x333402252902172007031b02022b2c021e22021f2f1603280f1803300c02,
        0x381402032702])
      (.branch 31
        (.leaf [
          0x3034023222022b2c020302022d1d021707020c2502333702141802290502,
          0x272602])
        (.branch 3
          (.leaf [
            0x2d141d032b1b02301720032f26160328180f032232022925021e0502,
            0x38012c01333702])
          (.leaf [
            0x2d141d03021b0217302003262f160328180f032232020c2502290502,
            0x0738023334022b2c02271e3703]))))
    (.branch 39
      (.leaf [
        0x2905020720021f2f16032d361d031b0b02132c02250c02141802322202,
        0x060f02343802330202])
      (.branch 11
        (.leaf [
          0x373802362d1d031f06160317302003222b02340302262502281802,
          0x29012c2313033233021e050e03])
        (.branch 51
          (.leaf [
            0x2d1d36031438021f1606032622021e050e031303022b1b022818020c2502,
            0x1707022029022c3002])
          (.branch 12
            (.leaf [
              0x362d1d0326162f0314180217072003132c23032932021b2b3403060202,
              0x1f0f280338370222011e050e03])
            (.leaf [
              0x1e0e05033637021b2b3403132c2303223202030202280f1803292502,
              0x1f0602380702141d2d03262f160317302003]))))))

private theorem ok_Table1_c6_2 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1ddbbede9d8dcec 13 t_Table1_c6_2 = true := by
  decide

private def t_Table1_c6_3 : NatCert :=
  (.branch 38
    (.branch 7
      (.leaf [
        0x231a0a031e150503142d021b1202133702293202300c02343302182102,
        0x0e01352c020f281f03])
      (.branch 19
        (.leaf [
          0x203002331a02210818031f2838030c0b020506021b2b02343502292d02,
          0x1e1502320e02])
        (.branch 12
          (.leaf [
            0x060502181702231a0a031e0e021b2b12032d14022932022021022c3502,
            0x3733021f0f2803383402])
          (.leaf [
            0x0a0b023837021e0515031b2b120318082103142d020e32022c3502340302,
            0x2928021f0f060333231a0317203003]))))
    (.branch 52
      (.branch 14
        (.leaf [
          0x362d1d0321180214130225150c032a1a021f162f033706022322020b0202,
          0x2829022c0802072002])
        (.branch 5
          (.branch 10
            (.leaf [
              0x2d1d1403082c02172007031f162f030c2502223202212a02273702120202,
              0x0d0118280f03])
            (.leaf [
              0x07172003160d020b2f021d142d030c25021a2a02273702120202223202,
              0x2c132303211808031f280f03]))
          (.branch 19
            (.leaf [
              0x2515021f162f033222021d362d032a1a02210818030c0d020b02021e2702,
              0x2829020601072002])
            (.branch 31
              (.leaf [
                0x292a020c2515031707023222021d0d02082c022737020a1a02120202,
                0x2d3602140b02211802])
              (.branch 2
                (.leaf [
                0x0c0d02292a021e2737031720070336320218280f03231a0a03162f02,
                0x1d2d1403212202152502082c02])
                (.leaf [
                0x1a230a0321220218280f03170720030c152503160d022932020b2f02,
                0x2a06021d2d14031e273703082c02361202]))))))
      (.branch 19
        (.branch 31
          (.leaf [
            0x3222020515022b07021d2d022a331a030b020227300221081803363502,
            0x0c012925020e0d02])
          (.branch 47
            (.leaf [
              0x1d2d02210818030c0d023222022007022a1a022928021b0202363502,
              0x1e270e03251502050602])
            (.branch 29
              (.leaf [
                0x270e022b07021516022a1a3303021b0b030c3002081802253502283802,
                0x223202050602202902])
              (.leaf [
                0x2a1a33033222020b1b0203160d0220300221081803283802292d02363502,
                0x1e050e03272b020c251503070602]))))
        (.branch 39
          (.branch 22
            (.leaf [
              0x292002250c02180f02332a022c3502021b020738023605023222020b0a02,
              0x210802142d1d03])
            (.branch 10
              (.leaf [
                0x292a02210818030720020c2515031f382f03322202352c021d0d02,
                0x330f02142d0205360202121b03])
              (.leaf [
                0x3632020f06021f2f3803150502072002332a1a03122202352c020c0d02,
                0x21180803141d2d030b1b0203292502])))
          (.branch 41
            (.branch 22
              (.leaf [
                0x222b020a2302030c020b0f02333702082118031d1402302c02073802,
                0x3536020e1e021b0202])
              (.branch 30
                (.leaf [
                0x2b1b1203060f023017023814020a2302020302081821033536020c0d02,
                0x0b07022c012f3302])
                (.branch 12
                  (.leaf [
                0x363702122b22030e0a023302021f382f030717021814021d21022c3502,
                0x1b01060f02231a02])
                  (.leaf [
                0x383702230a1a03122b2203182108032c30021d0d02070302363502141502,
                0x0b021b031f0f0603332f02170e02]))))
            (.branch 31
              (.leaf [
                0x363702150502331a2a032c30020e32021d142d030c0d02020302253502,
                0x071702222b1203211808030b0a02])
              (.branch 6
                (.leaf [
                0x1b0b0223331a031e1502211808032c2802301720030e0d022535020c0302,
                0x382f0222122b031d142d03363202])
                (.branch 11
                  (.leaf [
                0x2a2b020e3202361d2d03160d021720300325350221180803282c020301,
                0x221202383702331a23031e051503])
                  (.branch 51
                    (.leaf [
                0x360502172030031e22020d1602122b1b033828022c35020c03020e0a02,
                0x2515020701210818031d142d03])
                    (.branch 21
                      (.leaf [
                0x302f02223202212a0218280f03231a0a032c35020e0d02020302383702,
                0x2b121b03172002070802361d2d03])
                      (.branch 54
                        (.leaf [
                0x2b1b021a230a03221e02160d02212a0218280f033814020c2502030202,
                0x0e01082c0217072003302f02])
                        (.branch 53
                        (.leaf [
                0x1d142d031a230a03212a0218280f030302020e1e0503223202383702,
                0x2b121b030c080207172003302f02160d02])
                        (.leaf [
                0x1a230a030c2502212a0218280f030302020e1e0503223202383702,
                0x2b121b032c080217072003302f02160d021d142d03])))))))))))))

private theorem ok_Table1_c6_3 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1fdbfefedfcfdec 14 t_Table1_c6_3 = true := by
  decide

private def t_Table1_c6_4 : NatCert :=
  .branch 17 t_Table1_c6_2 t_Table1_c6_3

private theorem ok_Table1_c6_4 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1fdbfefedfefdec 14 t_Table1_c6_4 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c6_2 ok_Table1_c6_3

private def t_Table1_c6_5 : NatCert :=
  .branch 28 t_Table1_c6_1 t_Table1_c6_4

private theorem ok_Table1_c6_5 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1fdbfeffdfefdec 14 t_Table1_c6_5 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c6_1 ok_Table1_c6_4

private def t_Table1_c6_6 : NatCert :=
  .branch 46 t_Table1_c6_0 t_Table1_c6_5

private theorem ok_Table1_c6_6 :
    checkNatCert 57 sqDiffs75 sqMask75
      0x1fdffeffdfefdec 14 t_Table1_c6_6 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c6_0 ok_Table1_c6_5

/-- Verified branch-and-bound certificate chunk `Table1_57_chunk_6`. -/
theorem Table1_57_chunk_6 :
    ∃ c : NatCert, checkNatCert 57 sqDiffs75 sqMask75
      0x1fdffeffdfefdec 14 c = true :=
  ⟨t_Table1_c6_6, ok_Table1_c6_6⟩

end ForbiddenDifferences
