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
# Branch-and-Bound Certificates for Table1 (Part 2)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table1_c7_0 : NatCert :=
  (.branch 20
    (.branch 38
      (.branch 60
        (.leaf [
          0x07080230170234350220293903111a021c0c03031b2b1203213a02060502,
          0x281f020e0f02])
        (.leaf [
          0x120e0207030208112103202939031a2333030c3d020605023b3a02,
          0x1b342b033017022c1c3503281f0f03]))
      (.branch 59
        (.branch 39
          (.leaf [
            0x343d02351c2c03330f02203929030607020c0d0208112103053602,
            0x1f01161a021b120203])
          (.leaf [
            0x1b1202030e0f02331a23032829020307020c0d0208112103053602343d02,
            0x16061f032c351c0339203003]))
        (.branch 57
          (.leaf [
            0x281f0f03161a021b120203060502110d02212202232c3c03363f02,
            0x170e27033334022b0702030c1c03])
          (.branch 22
            (.branch 61
              (.leaf [
                0x2c1c35030703022030020e0f023f360233020229050223220221081103,
                0x2728022b1b02])
              (.leaf [
                0x272802300c02333c020e0f023f360203020229050223220208211103,
                0x342b1b032c1c3503200702]))
            (.branch 39
              (.branch 32
                (.leaf [
                0x330202082c023d3c02111a021b3f020501060f020c0d02122202363a02,
                0x343502])
                (.leaf [
                0x3d3c02111a02061f0f03080702122202213a020c0d02363f02052902,
                0x330202352c1c031b3402]))
              (.branch 44
                (.leaf [
                0x20170703060f1f03331a02110d020e3f02363a022122020c3d02052902,
                0x1b120203033402])
                (.branch 7
                  (.leaf [
                0x1c350234300233231a032122020e3f020c0d023d3c02052902363a02,
                0x11011f280f03121b0203])
                  (.branch 41
                    (.leaf [
                0x02030212222b033017021f0f0603112108030e3f020c0d023d3c02363a02,
                0x1b340233231a031c3502])
                    (.leaf [
                0x20301703050602112108030e3f020c0d023d3c021f0f2803363a02,
                0x1b340233231a031c350202030212222b03])))))))))
    (.branch 23
      (.branch 56
        (.leaf [
          0x23331a031c0302020b0212222b030f0602213a0236263f030c3d02052902,
          0x1108022c35021d0d02])
        (.leaf [
          0x0f1f0603020b020c1c03033c3d02393a0233231a0305290226363f03,
          0x2c2802343502211108031d0d0222122b03]))
      (.branch 12
        (.branch 18
          (.leaf [
            0x0f1802060702282702343502213a0223331a033b3f02261d02290502,
            0x381f022039023c2c02])
          (.branch 33
            (.branch 7
              (.leaf [
                0x3f3602282702232c13030e05022602021a16023534022939023c3b02,
                0x330f021f1b02])
              (.leaf [
                0x1f38022728023635021a16020602020e0502232c13032939023c3b02,
                0x0f3302342b1b03263f02]))
            (.branch 35
              (.leaf [
                0x3438022b3b023a160239292003050e021b0202280f180336261d03351102,
                0x3f01060702])
              (.branch 31
                (.leaf [
                0x3534023a390205290233020226361d031a11022b07023c18022c1302,
                0x3f013b2202270e02])
                (.branch 60
                  (.leaf [
                0x353402393a022728021b02020720022b220226361d031a11020f1302,
                0x0616020529020e3f02])
                  (.leaf [
                0x3a1602330202392920032b3b22030f28180326361d031a11022c1302,
                0x3435021b3f020738020e2702060502]))))))
        (.branch 18
          (.branch 5
            (.leaf [
              0x2c1c3503270302213a02343d02070b021d260d0323331a033b3f02,
              0x3c380218080239203003280f1f03])
            (.leaf [
              0x2703022829020f1f0603213a02343d023c0b021d260d0323331a033b3f02,
              0x073802180802392030032c1c3503]))
          (.branch 54
            (.leaf [
              0x2730021b0b02031f061603082111032b223b030d0e02343d0220392903,
              0x2c3c020738020f281803031c130323331a03])
            (.branch 57
              (.leaf [
                0x2c3c23031c031303212202111a021b020b033b3f02260d1d030e0502,
                0x180f022b070233340206161f03282702])
              (.branch 38
                (.leaf [
                0x211808031f28380323331a032c30021135023b3a022029023c3d02,
                0x341b2b030706020f0b02050e021c031303])
                (.branch 60
                  (.leaf [
                0x273002060202031c13030529021b1a02211108032b22020e3f02163a02,
                0x2007021f0f28030d1d02343502])
                  (.branch 44
                    (.branch 6
                      (.leaf [
                0x11010d1d023a011a33022703023b220238011b0b02202902211802343d02,
                0x0e3f02])
                      (.leaf [
                0x0738021a1102163a020e3f020327022118020d1d022905023b2202343d02,
                0x0f33021f20021b0b0203]))
                    (.branch 15
                      (.leaf [
                0x0d1d021a23022108022730021135021b3f02073802030202290502343d02,
                0x1c20023b2b2203163a02])
                      (.branch 41
                        (.leaf [
                0x210818031b020b03031c13031135020e3f020d1d023b3a02273002343d02,
                0x231a33032b22021f160603073802])
                        (.leaf [
                0x1b020b031c0313032730021135020e3f020d1d02060502163a02343d02,
                0x2007022b3b22031f283803231a330321081803]))))))))))))

private theorem ok_Table1_c7_0 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xbf791bcfbddef9ec 14 t_Table1_c7_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table1_65_chunk_7`. -/
theorem Table1_65_chunk_7 :
    ∃ c : NatCert, checkNatCert 65 sqDiffs75 sqMask75
      0xbf791bcfbddef9ec 14 c = true :=
  ⟨t_Table1_c7_0, ok_Table1_c7_0⟩

end ForbiddenDifferences
