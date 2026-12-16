/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B039.Parameters
import LeanPool.BlaschkeLebesgue.Certificates.PairChordDirectReplay

/-! Checked quadrature rows 0 through 5 of parameter rectangle B039. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B039

open FixedPoint

-- Use the direct evaluator for the kernel-checked block sums in this file.
@[instance_reducible] private def replayBlockDecision
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  directSumDecision 52 20 masks params
    (directCell_eq 52 20 masks params) count row column result

@[instance_reducible] private def replayPrefixDecision (count row : ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (term row) = some result) :=
  replayBlockDecision count row id result

attribute [local instance] replayPrefixDecision replayBlockDecision

private theorem b0_0 : sumRange 4 (term 0) = some ⟨18585830913, 19201457531, 18529373885,
    19156945410⟩ := by
  decide +kernel
private theorem part0_4 : sumRange 4 (term 0) = some ⟨18585830913, 19201457531, 18529373885,
    19156945410⟩ := b0_0
private theorem b0_4 : sumRange 4 (fun j ↦ term 0 (4 + j)) = some ⟨18570628021, 19186276627,
    18514211540, 19141806247⟩ := by
  decide +kernel
private theorem part0_8 : sumRange 8 (term 0) = some ⟨37156458934, 38387734158, 37043585425,
    38298751657⟩ := appendBlock (f := term 0) (n := 4) (k := 4) part0_4 b0_4
private theorem b0_8 : sumRange 4 (fun j ↦ term 0 (8 + j)) = some ⟨18542526726, 19158219298,
    18486191325, 19113832385⟩ := by
  decide +kernel
private theorem part0_12 : sumRange 12 (term 0) = some ⟨55698985660, 57545953456, 55529776750,
    57412584042⟩ := appendBlock (f := term 0) (n := 8) (k := 4) part0_8 b0_8
private theorem b0_12 : sumRange 4 (fun j ↦ term 0 (12 + j)) = some ⟨18501344327, 19117102820,
    18445130517, 19072841074⟩ := by
  decide +kernel
private theorem part0_16 : sumRange 16 (term 0) = some ⟨74200329987, 76663056276, 73974907267,
    76485425116⟩ := appendBlock (f := term 0) (n := 12) (k := 4) part0_12 b0_12
private theorem b0_16 : sumRange 4 (fun j ↦ term 0 (16 + j)) = some ⟨18446812133, 19062658454,
    18390760375, 19018563534⟩ := by
  decide +kernel
theorem row0 : row 0 = some ⟨92647142120, 95725714730, 92365667642, 95503988650⟩ := appendBlock (f
    := term 0) (n := 16) (k := 4) part0_16 b0_16
private theorem b1_0 : sumRange 4 (term 1) = some ⟨55322281580, 57180922310, 55170875267,
    57066172929⟩ := by
  decide +kernel
private theorem part1_4 : sumRange 4 (term 1) = some ⟨55322281580, 57180922310, 55170875267,
    57066172929⟩ := b1_0
private theorem b1_4 : sumRange 4 (fun j ↦ term 1 (4 + j)) = some ⟨55266303165, 57125505861,
    55115963223, 57011854766⟩ := by
  decide +kernel
private theorem part1_8 : sumRange 8 (term 1) = some ⟨110588584745, 114306428171, 110286838490,
    114078027695⟩ := appendBlock (f := term 1) (n := 4) (k := 4) part1_4 b1_4
private theorem b1_8 : sumRange 4 (fun j ↦ term 1 (8 + j)) = some ⟨55159970680, 57020294314,
    55011760274, 56908836551⟩ := by
  decide +kernel
private theorem part1_12 : sumRange 12 (term 1) = some ⟨165748555425, 171326722485, 165298598764,
    170986864246⟩ := appendBlock (f := term 1) (n := 8) (k := 4) part1_8 b1_8
private theorem b1_12 : sumRange 4 (fun j ↦ term 1 (12 + j)) = some ⟨55002744211, 56864741794,
    54857720099, 56756565934⟩ := by
  decide +kernel
private theorem part1_16 : sumRange 16 (term 1) = some ⟨220751299636, 228191464279, 220156318863,
    227743430180⟩ := appendBlock (f := term 1) (n := 12) (k := 4) part1_12 b1_12
private theorem b1_16 : sumRange 4 (fun j ↦ term 1 (16 + j)) = some ⟨54793805547, 56658021185,
    54653014925, 56554206134⟩ := by
  decide +kernel
theorem row1 : row 1 = some ⟨275545105183, 284849485464, 274809333788, 284297636314⟩ := appendBlock
    (f := term 1) (n := 16) (k := 4) part1_16 b1_16
private theorem b2_0 : sumRange 4 (term 2) = some ⟨90141784156, 93276933975, 89947859875,
    93146830319⟩ := by
  decide +kernel
private theorem part2_4 : sumRange 4 (term 2) = some ⟨90141784156, 93276933975, 89947859875,
    93146830319⟩ := b2_0
private theorem b2_4 : sumRange 4 (fun j ↦ term 2 (4 + j)) = some ⟨89958190963, 93095656947,
    89768947003, 92970378454⟩ := by
  decide +kernel
private theorem part2_8 : sumRange 8 (term 2) = some ⟨180099975119, 186372590922, 179716806878,
    186117208773⟩ := appendBlock (f := term 2) (n := 4) (k := 4) part2_4 b2_4
private theorem b2_8 : sumRange 4 (fun j ↦ term 2 (8 + j)) = some ⟨89600878074, 92742940794,
    89420955855, 92627273242⟩ := by
  decide +kernel
private theorem part2_12 : sumRange 12 (term 2) = some ⟨269700853193, 279115531716, 269137762733,
    278744482015⟩ := appendBlock (f := term 2) (n := 8) (k := 4) part2_8 b2_8
private theorem b2_12 : sumRange 4 (fun j ↦ term 2 (12 + j)) = some ⟨89069898681, 92218768086,
    88903862348, 92117419005⟩ := by
  decide +kernel
private theorem part2_16 : sumRange 16 (term 2) = some ⟨358770751874, 371334299802, 358041625081,
    370861901020⟩ := appendBlock (f := term 2) (n := 12) (k := 4) part2_12 b2_12
private theorem b2_16 : sumRange 4 (fun j ↦ term 2 (16 + j)) = some ⟨88365413184, 91523194692,
    88217712290, 91440755545⟩ := by
  decide +kernel
theorem row2 : row 2 = some ⟨447136165058, 462857494494, 446259337371, 462302656565⟩ := appendBlock
    (f := term 2) (n := 16) (k := 4) part2_16 b2_16
private theorem b3_0 : sumRange 4 (term 3) = some ⟨121861499913, 126323170258, 121707676732,
    126264365265⟩ := by
  decide +kernel
private theorem part3_4 : sumRange 4 (term 3) = some ⟨121861499913, 126323170258, 121707676732,
    126264365265⟩ := b3_0
private theorem b3_4 : sumRange 4 (fun j ↦ term 3 (4 + j)) = some ⟨121421172274, 125888079788,
    121279179089, 125841489220⟩ := by
  decide +kernel
private theorem part3_8 : sumRange 8 (term 3) = some ⟨243282672187, 252211250046, 242986855821,
    252105854485⟩ := appendBlock (f := term 3) (n := 4) (k := 4) part3_4 b3_4
private theorem b3_8 : sumRange 4 (fun j ↦ term 3 (8 + j)) = some ⟨120557297654, 125034509987,
    120438773399, 125012154315⟩ := by
  decide +kernel
private theorem part3_12 : sumRange 12 (term 3) = some ⟨363839969841, 377245760033, 363425629220,
    377118008800⟩ := appendBlock (f := term 3) (n := 8) (k := 4) part3_8 b3_8
private theorem b3_12 : sumRange 4 (fun j ↦ term 3 (12 + j)) = some ⟨119275279090, 123767530129,
    119191485614, 123781046884⟩ := by
  decide +kernel
private theorem part3_16 : sumRange 16 (term 3) = some ⟨483115248931, 501013290162, 482617114834,
    500899055684⟩ := appendBlock (f := term 3) (n := 12) (k := 4) part3_12 b3_12
private theorem b3_16 : sumRange 4 (fun j ↦ term 3 (16 + j)) = some ⟨117582720330, 122094256224,
    117544366201, 122154720788⟩ := by
  decide +kernel
theorem row3 : row 3 = some ⟨600697969261, 623107546386, 600161481035, 623053776472⟩ := appendBlock
    (f := term 3) (n := 16) (k := 4) part3_16 b3_16
private theorem b4_0 : sumRange 4 (term 4) = some ⟨149431590990, 155278083445, 149423900964,
    155402139135⟩ := by
  decide +kernel
private theorem part4_4 : sumRange 4 (term 4) = some ⟨149431590990, 155278083445, 149423900964,
    155402139135⟩ := b4_0
private theorem b4_4 : sumRange 4 (fun j ↦ term 4 (4 + j)) = some ⟨148583853411, 154438523835,
    148598601423, 154585794070⟩ := by
  decide +kernel
private theorem part4_8 : sumRange 8 (term 4) = some ⟨298015444401, 309716607280, 298022502387,
    309987933205⟩ := appendBlock (f := term 4) (n := 4) (k := 4) part4_4 b4_4
private theorem b4_8 : sumRange 4 (fun j ↦ term 4 (8 + j)) = some ⟨146917945637, 152788471365,
    146976977723, 152981567391⟩ := by
  decide +kernel
private theorem part4_12 : sumRange 12 (term 4) = some ⟨444933390038, 462505078645, 444999480110,
    462969500596⟩ := appendBlock (f := term 4) (n := 8) (k := 4) part4_8 b4_8
private theorem b4_12 : sumRange 4 (fun j ↦ term 4 (12 + j)) = some ⟨144454986486, 150348069107,
    144578989838, 150608420662⟩ := by
  decide +kernel
private theorem part4_16 : sumRange 16 (term 4) = some ⟨589388376524, 612853147752, 589578469948,
    613577921258⟩ := appendBlock (f := term 4) (n := 12) (k := 4) part4_12 b4_12
private theorem b4_16 : sumRange 4 (fun j ↦ term 4 (16 + j)) = some ⟨141225848217, 147146787761,
    141433833018, 147494113377⟩ := by
  decide +kernel
theorem row4 : row 4 = some ⟨730614224741, 759999935513, 731012302966, 761072034635⟩ := appendBlock
    (f := term 4) (n := 16) (k := 4) part4_16 b4_16
private theorem b5_0 : sumRange 4 (term 5) = some ⟨171978405059, 179265731675, 172237520873,
    179700212689⟩ := by
  decide +kernel
private theorem part5_4 : sumRange 4 (term 5) = some ⟨171978405059, 179265731675, 172237520873,
    179700212689⟩ := b5_0
private theorem b5_4 : sumRange 4 (fun j ↦ term 5 (4 + j)) = some ⟨170576412267, 177872531906,
    170870781210, 178343581773⟩ := by
  decide +kernel
private theorem part5_8 : sumRange 8 (term 5) = some ⟨342554817326, 357138263581, 343108302083,
    358043794462⟩ := appendBlock (f := term 5) (n := 4) (k := 4) part5_4 b5_4
private theorem b5_8 : sumRange 4 (fun j ↦ term 5 (8 + j)) = some ⟨167824549103, 175137181226,
    168188055961, 175679967096⟩ := by
  decide +kernel
private theorem part5_12 : sumRange 12 (term 5) = some ⟨510379366429, 532275444807, 511296358044,
    533723761558⟩ := appendBlock (f := term 5) (n := 8) (k := 4) part5_8 b5_8
private theorem b5_12 : sumRange 4 (fun j ↦ term 5 (12 + j)) = some ⟨163777032356, 171111830758,
    164240909407, 171758800853⟩ := by
  decide +kernel
private theorem part5_16 : sumRange 16 (term 5) = some ⟨674156398785, 703387275565, 675537267451,
    705482562411⟩ := appendBlock (f := term 5) (n := 12) (k := 4) part5_12 b5_12
private theorem b5_16 : sumRange 4 (fun j ↦ term 5 (16 + j)) = some ⟨158510584296, 165870299672,
    159102287689, 166650027358⟩ := by
  decide +kernel
theorem row5 : row 5 = some ⟨832666983081, 869257575237, 834639555140, 872132589769⟩ := appendBlock
    (f := term 5) (n := 16) (k := 4) part5_16 b5_16

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B039
