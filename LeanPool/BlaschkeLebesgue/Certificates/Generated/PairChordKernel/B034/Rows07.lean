/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B034.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 7 through 13 of parameter rectangle B034. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B034

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 18 masks params
    (directCell_eq 52 18 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b7_0 : sumRange 4 (term 7) = some ⟨206254582716, 213955159725, 206730221205,
    214725066118⟩ := by
  decide +kernel
private theorem part7_4 : sumRange 4 (term 7) = some ⟨206254582716, 213955159725, 206730221205,
    214725066118⟩ := b7_0
private theorem b7_4 : sumRange 4 (fun j ↦ term 7 (4 + j)) = some ⟨201260899488, 208915138054,
    201820769962, 209769595117⟩ := by
  decide +kernel
private theorem part7_8 : sumRange 8 (term 7) = some ⟨407515482204, 422870297779, 408550991167,
    424494661235⟩ := appendBlock (f := term 7) (n := 4) (k := 4) part7_4 b7_4
private theorem b7_8 : sumRange 4 (fun j ↦ term 7 (8 + j)) = some ⟨191637232230, 199198616231,
    192357543906, 200213983257⟩ := by
  decide +kernel
private theorem part7_12 : sumRange 12 (term 7) = some ⟨599152714434, 622068914010, 600908535073,
    624708644492⟩ := appendBlock (f := term 7) (n := 8) (k := 4) part7_8 b7_8
private theorem b7_12 : sumRange 4 (fun j ↦ term 7 (12 + j)) = some ⟨177892334511, 185314177608,
    178834381535, 186551591767⟩ := by
  decide +kernel
private theorem part7_16 : sumRange 16 (term 7) = some ⟨777045048945, 807383091618, 779742916608,
    811260236259⟩ := appendBlock (f := term 7) (n := 12) (k := 4) part7_12 b7_12
private theorem b7_16 : sumRange 2 (fun j ↦ term 7 (16 + j)) = some ⟨82691783949, 86335818672,
    83259789583, 87051469329⟩ := by
  decide +kernel
theorem row7 : row 7 = some ⟨859736832894, 893718910290, 863002706191, 898311705588⟩ := appendBlock
    (f := term 7) (n := 16) (k := 2) part7_16 b7_16
private theorem b8_0 : sumRange 4 (term 8) = some ⟨199261867026, 207821364761, 200347328343,
    209253389062⟩ := by
  decide +kernel
private theorem part8_4 : sumRange 4 (term 8) = some ⟨199261867026, 207821364761, 200347328343,
    209253389062⟩ := b8_0
private theorem b8_4 : sumRange 4 (fun j ↦ term 8 (4 + j)) = some ⟨193453966751, 201923341982,
    194616248673, 203431482948⟩ := by
  decide +kernel
private theorem part8_8 : sumRange 8 (term 8) = some ⟨392715833777, 409744706743, 394963577016,
    412684872010⟩ := appendBlock (f := term 8) (n := 4) (k := 4) part8_4 b8_4
private theorem b8_8 : sumRange 4 (fun j ↦ term 8 (8 + j)) = some ⟨182311613852, 190604733269,
    183619368379, 192256747741⟩ := by
  decide +kernel
private theorem part8_12 : sumRange 12 (term 8) = some ⟨575027447629, 600349440012, 578582945395,
    604941619751⟩ := appendBlock (f := term 8) (n := 8) (k := 4) part8_8 b8_8
private theorem b8_12 : sumRange 4 (fun j ↦ term 8 (12 + j)) = some ⟨166512854799, 174550851631,
    168019430241, 176398865398⟩ := by
  decide +kernel
private theorem part8_16 : sumRange 16 (term 8) = some ⟨741540302428, 774900291643, 746602375636,
    781340485149⟩ := appendBlock (f := term 8) (n := 12) (k := 4) part8_12 b8_12
private theorem b8_16 : sumRange 2 (fun j ↦ term 8 (16 + j)) = some ⟨76120241759, 80021472212,
    76959257327, 81029663421⟩ := by
  decide +kernel
theorem row8 : row 8 = some ⟨817660544187, 854921763855, 823561632963, 862370148570⟩ := appendBlock
    (f := term 8) (n := 16) (k := 2) part8_16 b8_16
private theorem b9_0 : sumRange 4 (term 9) = some ⟨184121487118, 193353962630, 185856714918,
    195488923122⟩ := by
  decide +kernel
private theorem part9_4 : sumRange 4 (term 9) = some ⟨184121487118, 193353962630, 185856714918,
    195488923122⟩ := b9_0
private theorem b9_4 : sumRange 4 (fun j ↦ term 9 (4 + j)) = some ⟨177948757376, 187033361008,
    179735157123, 189216858203⟩ := by
  decide +kernel
private theorem part9_8 : sumRange 8 (term 9) = some ⟨362070244494, 380387323638, 365591872041,
    384705781325⟩ := appendBlock (f := term 9) (n := 4) (k := 4) part9_4 b9_4
private theorem b9_8 : sumRange 4 (fun j ↦ term 9 (8 + j)) = some ⟨166136299873, 174937467380,
    168020632152, 177213536422⟩ := by
  decide +kernel
private theorem part9_12 : sumRange 12 (term 9) = some ⟨528206544367, 555324791018, 533612504193,
    561919317747⟩ := appendBlock (f := term 9) (n := 8) (k := 4) part9_8 b9_8
private theorem b9_12 : sumRange 4 (fun j ↦ term 9 (12 + j)) = some ⟨149428420216, 157832009248,
    151448107171, 160235230025⟩ := by
  decide +kernel
private theorem part9_16 : sumRange 16 (term 9) = some ⟨677634964583, 713156800266, 685060611364,
    722154547772⟩ := appendBlock (f := term 9) (n := 12) (k := 4) part9_12 b9_12
private theorem b9_16 : sumRange 2 (fun j ↦ term 9 (16 + j)) = some ⟨67194241215, 71218289063,
    68262727647, 72474559350⟩ := by
  decide +kernel
theorem row9 : row 9 = some ⟨744829205798, 784375089329, 753323339011, 794629107122⟩ := appendBlock
    (f := term 9) (n := 16) (k := 2) part9_16 b9_16
private theorem b10_0 : sumRange 4 (term 10) = some ⟨162110111326, 171760183373, 164470992489,
    174572908850⟩ := by
  decide +kernel
private theorem part10_4 : sumRange 4 (term 10) = some ⟨162110111326, 171760183373, 164470992489,
    174572908850⟩ := b10_0
private theorem b10_4 : sumRange 4 (fun j ↦ term 10 (4 + j)) = some ⟨156172718055, 165608992557,
    158541077836, 168423474619⟩ := by
  decide +kernel
private theorem part10_8 : sumRange 8 (term 10) = some ⟨318282829381, 337369175930, 323012070325,
    342996383469⟩ := appendBlock (f := term 10) (n := 4) (k := 4) part10_4 b10_4
private theorem b10_8 : sumRange 4 (fun j ↦ term 10 (8 + j)) = some ⟨144778291162, 153812005339,
    147166465477, 156635134002⟩ := by
  decide +kernel
private theorem part10_12 : sumRange 12 (term 10) = some ⟨463061120543, 491181181269, 470178535802,
    499631517471⟩ := appendBlock (f := term 10) (n := 8) (k := 4) part10_8 b10_8
private theorem b10_12 : sumRange 4 (fun j ↦ term 10 (12 + j)) = some ⟨128564510891, 137049058180,
    130989866531, 139893295055⟩ := by
  decide +kernel
private theorem part10_16 : sumRange 16 (term 10) = some ⟨591625631434, 628230239449, 601168402333,
    639524812526⟩ := appendBlock (f := term 10) (n := 12) (k := 4) part10_12 b10_12
private theorem b10_16 : sumRange 2 (fun j ↦ term 10 (16 + j)) = some ⟨56954979192, 60958635102,
    58187127496, 62392866543⟩ := by
  decide +kernel
theorem row10 : row 10 = some ⟨648580610626, 689188874551, 659355529829, 701917679069⟩ :=
    appendBlock (f := term 10) (n := 16) (k := 2) part10_16 b10_16
private theorem b11_0 : sumRange 4 (term 11) = some ⟨134880289218, 144621643332, 137772407489,
    148014313510⟩ := by
  decide +kernel
private theorem part11_4 : sumRange 4 (term 11) = some ⟨134880289218, 144621643332, 137772407489,
    148014313510⟩ := b11_0
private theorem b11_4 : sumRange 4 (fun j ↦ term 11 (4 + j)) = some ⟨129854362446, 139319022374,
    132697130287, 142652201366⟩ := by
  decide +kernel
private theorem part11_8 : sumRange 8 (term 11) = some ⟨264734651664, 283940665706, 270469537776,
    290666514876⟩ := appendBlock (f := term 11) (n := 4) (k := 4) part11_4 b11_4
private theorem b11_8 : sumRange 4 (fun j ↦ term 11 (8 + j)) = some ⟨120066684304, 129018173670,
    122830600743, 132253323541⟩ := by
  decide +kernel
private theorem part11_12 : sumRange 12 (term 11) = some ⟨384801335968, 412958839376, 393300138519,
    422919838417⟩ := appendBlock (f := term 11) (n := 8) (k := 4) part11_8 b11_8
private theorem b11_12 : sumRange 4 (fun j ↦ term 11 (12 + j)) = some ⟨105791475402, 114059270045,
    108474547639, 117187259501⟩ := by
  decide +kernel
private theorem part11_16 : sumRange 16 (term 11) = some ⟨490592811370, 527018109421, 501774686158,
    540107097918⟩ := appendBlock (f := term 11) (n := 12) (k := 4) part11_12 b11_12
private theorem b11_16 : sumRange 2 (fun j ↦ term 11 (16 + j)) = some ⟨46261048274, 50105008987,
    47577522114, 51632448883⟩ := by
  decide +kernel
theorem row11 : row 11 = some ⟨536853859644, 577123118408, 549352208272, 591739546801⟩ :=
    appendBlock (f := term 11) (n := 16) (k := 2) part11_16 b11_16
private theorem b12_0 : sumRange 4 (term 12) = some ⟨104371769360, 113809524177, 107628421123,
    117609358885⟩ := by
  decide +kernel
private theorem part12_4 : sumRange 4 (term 12) = some ⟨104371769360, 113809524177, 107628421123,
    117609358885⟩ := b12_0
private theorem b12_4 : sumRange 4 (fun j ↦ term 12 (4 + j)) = some ⟨100906162584, 110024397283,
    104053807046, 113699278161⟩ := by
  decide +kernel
private theorem part12_8 : sumRange 8 (term 12) = some ⟨205277931944, 223833921460, 211682228169,
    231308637046⟩ := appendBlock (f := term 12) (n := 4) (k := 4) part12_4 b12_4
private theorem b12_8 : sumRange 4 (fun j ↦ term 12 (8 + j)) = some ⟨93814243728, 102345784794,
    96781999953, 105811512304⟩ := by
  decide +kernel
private theorem part12_12 : sumRange 12 (term 12) = some ⟨299092175672, 326179706254, 308464228122,
    337120149350⟩ := appendBlock (f := term 12) (n := 8) (k := 4) part12_8 b12_8
private theorem b12_12 : sumRange 4 (fun j ↦ term 12 (12 + j)) = some ⟨82692402636, 90454761917,
    85463537272, 93685476540⟩ := by
  decide +kernel
private theorem part12_16 : sumRange 16 (term 12) = some ⟨381784578308, 416634468171, 393927765394,
    430805625890⟩ := appendBlock (f := term 12) (n := 12) (k := 4) part12_12 b12_12
private theorem b12_16 : sumRange 2 (fun j ↦ term 12 (16 + j)) = some ⟨35948978979, 39509470256,
    37267962105, 41042201656⟩ := by
  decide +kernel
theorem row12 : row 12 = some ⟨417733557287, 456143938427, 431195727499, 471847827546⟩ :=
    appendBlock (f := term 12) (n := 16) (k := 2) part12_16 b12_16
private theorem b13_0 : sumRange 4 (term 13) = some ⟨72622260617, 81298860290, 76006499940,
    85259946515⟩ := by
  decide +kernel
private theorem part13_4 : sumRange 4 (term 13) = some ⟨72622260617, 81298860290, 76006499940,
    85259946515⟩ := b13_0
private theorem b13_4 : sumRange 4 (fun j ↦ term 13 (4 + j)) = some ⟨71192372627, 79549455360,
    74420978516, 83331882637⟩ := by
  decide +kernel
private theorem part13_8 : sumRange 8 (term 13) = some ⟨143814633244, 160848315650, 150427478456,
    168591829152⟩ := appendBlock (f := term 13) (n := 4) (k := 4) part13_4 b13_4
private theorem b13_8 : sumRange 4 (fun j ↦ term 13 (8 + j)) = some ⟨67651429783, 75420522927,
    70622091370, 78904045435⟩ := by
  decide +kernel
private theorem part13_12 : sumRange 12 (term 13) = some ⟨211466063027, 236268838577, 221049569826,
    247495874587⟩ := appendBlock (f := term 13) (n := 8) (k := 4) part13_8 b13_8
private theorem b13_12 : sumRange 4 (fun j ↦ term 13 (12 + j)) = some ⟨60807751209, 67805362158,
    63494674376, 70953818252⟩ := by
  decide +kernel
private theorem part13_16 : sumRange 16 (term 13) = some ⟨272273814236, 304074200735, 284544244202,
    318449692839⟩ := appendBlock (f := term 13) (n := 12) (k := 4) part13_12 b13_12
private theorem b13_16 : sumRange 2 (fun j ↦ term 13 (16 + j)) = some ⟨13669290217, 15285613638,
    14300031612, 16023197251⟩ := by
  decide +kernel
theorem row13 : row 13 = some ⟨285943104453, 319359814373, 298844275814, 334472890090⟩ :=
    appendBlock (f := term 13) (n := 16) (k := 2) part13_16 b13_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B034
