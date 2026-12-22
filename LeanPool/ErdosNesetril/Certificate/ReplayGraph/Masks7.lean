/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module


public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part00





public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part06





public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part12





public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part18

/-! Check the listed graph masks and representatives of their relabelling classes. -/

@[expose] public section

namespace EN.Certificate.ReplayGraph.Masks7


theorem checks : List.Forall₂ (fun cs ws => maskCatalogueOK masks cs ws = true)
    (oldParts.map (extensionMasks (n := 4) (by decide))) [witnesses0, witnesses1, witnesses2,
      witnesses3, witnesses4, witnesses5, witnesses6, witnesses7, witnesses8, witnesses9,
      witnesses10, witnesses11, witnesses12, witnesses13, witnesses14, witnesses15, witnesses16,
      witnesses17, witnesses18, witnesses19, witnesses20, witnesses21, witnesses22, witnesses23,
      witnesses24, witnesses25, witnesses26, witnesses27, witnesses28, witnesses29, witnesses30,
      witnesses31, witnesses32, witnesses33, witnesses34, witnesses35, witnesses36, witnesses37,
      witnesses38, witnesses39, witnesses40, witnesses41, witnesses42, witnesses43, witnesses44,
      witnesses45, witnesses46, witnesses47, witnesses48, witnesses49, witnesses50, witnesses51,
      witnesses52, witnesses53, witnesses54, witnesses55, witnesses56, witnesses57, witnesses58,
      witnesses59, witnesses60, witnesses61, witnesses62, witnesses63, witnesses64, witnesses65,
      witnesses66, witnesses67, witnesses68, witnesses69, witnesses70, witnesses71, witnesses72,
      witnesses73, witnesses74, witnesses75, witnesses76, witnesses77, witnesses78, witnesses79,
      witnesses80, witnesses81, witnesses82, witnesses83, witnesses84, witnesses85, witnesses86,
      witnesses87, witnesses88, witnesses89, witnesses90, witnesses91, witnesses92, witnesses93,
      witnesses94, witnesses95, witnesses96, witnesses97, witnesses98, witnesses99,
      witnesses100, witnesses101, witnesses102, witnesses103, witnesses104, witnesses105,
      witnesses106, witnesses107, witnesses108, witnesses109, witnesses110, witnesses111,
      witnesses112, witnesses113, witnesses114, witnesses115, witnesses116, witnesses117,
      witnesses118, witnesses119, witnesses120, witnesses121, witnesses122, witnesses123,
      witnesses124, witnesses125, witnesses126, witnesses127, witnesses128, witnesses129,
      witnesses130, witnesses131, witnesses132, witnesses133, witnesses134, witnesses135,
      witnesses136, witnesses137, witnesses138, witnesses139, witnesses140, witnesses141,
      witnesses142, witnesses143, witnesses144, witnesses145, witnesses146, witnesses147,
      witnesses148, witnesses149, witnesses150, witnesses151, witnesses152, witnesses153,
      witnesses154, witnesses155] := by
  unfold oldParts
  simp only [List.map_cons, List.map_nil]
  refine List.Forall₂.cons check0 ?_
  refine List.Forall₂.cons check1 ?_
  refine List.Forall₂.cons check2 ?_
  refine List.Forall₂.cons check3 ?_
  refine List.Forall₂.cons check4 ?_
  refine List.Forall₂.cons check5 ?_
  refine List.Forall₂.cons check6 ?_
  refine List.Forall₂.cons check7 ?_
  refine List.Forall₂.cons check8 ?_
  refine List.Forall₂.cons check9 ?_
  refine List.Forall₂.cons check10 ?_
  refine List.Forall₂.cons check11 ?_
  refine List.Forall₂.cons check12 ?_
  refine List.Forall₂.cons check13 ?_
  refine List.Forall₂.cons check14 ?_
  refine List.Forall₂.cons check15 ?_
  refine List.Forall₂.cons check16 ?_
  refine List.Forall₂.cons check17 ?_
  refine List.Forall₂.cons check18 ?_
  refine List.Forall₂.cons check19 ?_
  refine List.Forall₂.cons check20 ?_
  refine List.Forall₂.cons check21 ?_
  refine List.Forall₂.cons check22 ?_
  refine List.Forall₂.cons check23 ?_
  refine List.Forall₂.cons check24 ?_
  refine List.Forall₂.cons check25 ?_
  refine List.Forall₂.cons check26 ?_
  refine List.Forall₂.cons check27 ?_
  refine List.Forall₂.cons check28 ?_
  refine List.Forall₂.cons check29 ?_
  refine List.Forall₂.cons check30 ?_
  refine List.Forall₂.cons check31 ?_
  refine List.Forall₂.cons check32 ?_
  refine List.Forall₂.cons check33 ?_
  refine List.Forall₂.cons check34 ?_
  refine List.Forall₂.cons check35 ?_
  refine List.Forall₂.cons check36 ?_
  refine List.Forall₂.cons check37 ?_
  refine List.Forall₂.cons check38 ?_
  refine List.Forall₂.cons check39 ?_
  refine List.Forall₂.cons check40 ?_
  refine List.Forall₂.cons check41 ?_
  refine List.Forall₂.cons check42 ?_
  refine List.Forall₂.cons check43 ?_
  refine List.Forall₂.cons check44 ?_
  refine List.Forall₂.cons check45 ?_
  refine List.Forall₂.cons check46 ?_
  refine List.Forall₂.cons check47 ?_
  refine List.Forall₂.cons check48 ?_
  refine List.Forall₂.cons check49 ?_
  refine List.Forall₂.cons check50 ?_
  refine List.Forall₂.cons check51 ?_
  refine List.Forall₂.cons check52 ?_
  refine List.Forall₂.cons check53 ?_
  refine List.Forall₂.cons check54 ?_
  refine List.Forall₂.cons check55 ?_
  refine List.Forall₂.cons check56 ?_
  refine List.Forall₂.cons check57 ?_
  refine List.Forall₂.cons check58 ?_
  refine List.Forall₂.cons check59 ?_
  refine List.Forall₂.cons check60 ?_
  refine List.Forall₂.cons check61 ?_
  refine List.Forall₂.cons check62 ?_
  refine List.Forall₂.cons check63 ?_
  refine List.Forall₂.cons check64 ?_
  refine List.Forall₂.cons check65 ?_
  refine List.Forall₂.cons check66 ?_
  refine List.Forall₂.cons check67 ?_
  refine List.Forall₂.cons check68 ?_
  refine List.Forall₂.cons check69 ?_
  refine List.Forall₂.cons check70 ?_
  refine List.Forall₂.cons check71 ?_
  refine List.Forall₂.cons check72 ?_
  refine List.Forall₂.cons check73 ?_
  refine List.Forall₂.cons check74 ?_
  refine List.Forall₂.cons check75 ?_
  refine List.Forall₂.cons check76 ?_
  refine List.Forall₂.cons check77 ?_
  refine List.Forall₂.cons check78 ?_
  refine List.Forall₂.cons check79 ?_
  refine List.Forall₂.cons check80 ?_
  refine List.Forall₂.cons check81 ?_
  refine List.Forall₂.cons check82 ?_
  refine List.Forall₂.cons check83 ?_
  refine List.Forall₂.cons check84 ?_
  refine List.Forall₂.cons check85 ?_
  refine List.Forall₂.cons check86 ?_
  refine List.Forall₂.cons check87 ?_
  refine List.Forall₂.cons check88 ?_
  refine List.Forall₂.cons check89 ?_
  refine List.Forall₂.cons check90 ?_
  refine List.Forall₂.cons check91 ?_
  refine List.Forall₂.cons check92 ?_
  refine List.Forall₂.cons check93 ?_
  refine List.Forall₂.cons check94 ?_
  refine List.Forall₂.cons check95 ?_
  refine List.Forall₂.cons check96 ?_
  refine List.Forall₂.cons check97 ?_
  refine List.Forall₂.cons check98 ?_
  refine List.Forall₂.cons check99 ?_
  refine List.Forall₂.cons check100 ?_
  refine List.Forall₂.cons check101 ?_
  refine List.Forall₂.cons check102 ?_
  refine List.Forall₂.cons check103 ?_
  refine List.Forall₂.cons check104 ?_
  refine List.Forall₂.cons check105 ?_
  refine List.Forall₂.cons check106 ?_
  refine List.Forall₂.cons check107 ?_
  refine List.Forall₂.cons check108 ?_
  refine List.Forall₂.cons check109 ?_
  refine List.Forall₂.cons check110 ?_
  refine List.Forall₂.cons check111 ?_
  refine List.Forall₂.cons check112 ?_
  refine List.Forall₂.cons check113 ?_
  refine List.Forall₂.cons check114 ?_
  refine List.Forall₂.cons check115 ?_
  refine List.Forall₂.cons check116 ?_
  refine List.Forall₂.cons check117 ?_
  refine List.Forall₂.cons check118 ?_
  refine List.Forall₂.cons check119 ?_
  refine List.Forall₂.cons check120 ?_
  refine List.Forall₂.cons check121 ?_
  refine List.Forall₂.cons check122 ?_
  refine List.Forall₂.cons check123 ?_
  refine List.Forall₂.cons check124 ?_
  refine List.Forall₂.cons check125 ?_
  refine List.Forall₂.cons check126 ?_
  refine List.Forall₂.cons check127 ?_
  refine List.Forall₂.cons check128 ?_
  refine List.Forall₂.cons check129 ?_
  refine List.Forall₂.cons check130 ?_
  refine List.Forall₂.cons check131 ?_
  refine List.Forall₂.cons check132 ?_
  refine List.Forall₂.cons check133 ?_
  refine List.Forall₂.cons check134 ?_
  refine List.Forall₂.cons check135 ?_
  refine List.Forall₂.cons check136 ?_
  refine List.Forall₂.cons check137 ?_
  refine List.Forall₂.cons check138 ?_
  refine List.Forall₂.cons check139 ?_
  refine List.Forall₂.cons check140 ?_
  refine List.Forall₂.cons check141 ?_
  refine List.Forall₂.cons check142 ?_
  refine List.Forall₂.cons check143 ?_
  refine List.Forall₂.cons check144 ?_
  refine List.Forall₂.cons check145 ?_
  refine List.Forall₂.cons check146 ?_
  refine List.Forall₂.cons check147 ?_
  refine List.Forall₂.cons check148 ?_
  refine List.Forall₂.cons check149 ?_
  refine List.Forall₂.cons check150 ?_
  refine List.Forall₂.cons check151 ?_
  refine List.Forall₂.cons check152 ?_
  refine List.Forall₂.cons check153 ?_
  refine List.Forall₂.cons check154 ?_
  refine List.Forall₂.cons check155 ?_
  exact List.Forall₂.nil

theorem cover : MaskCover masks.toList := by
  apply maskCatalogueChunks_cover masks _ _ _ checks
  rw [← extensionMasks_flatten, oldParts_eq]
  exact extensionMasks_cover (n := 4) (by decide) _ Masks6.cover

end EN.Certificate.ReplayGraph.Masks7
