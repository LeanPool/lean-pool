/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x0 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x0f0` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f0 : Tree := (.split (.split (.leaf [e7_0])
 (.leaf [e7_0])
 (.leaf [e7_0])
 (.leaf [e7_0]))
 (.split (.split (.leaf [e7_0])
 (.leaf [e7_1])
 (.leaf [e7_1])
 (.leaf [e7_0]))
 (.leaf [e7_1])
 (.leaf [e7_1])
 (.leaf [e7_45,e7_117,e7_46,e7_118,e7_17,e7_47,e7_18,e7_12,e7_50,e7_119,e7_120,e7_121]))
 (.split (.leaf [e7_0])
 (.leaf [e7_1])
 (.leaf [e7_1])
 (.leaf [e7_2,e7_5,e7_6,e7_7,e7_8,e7_10,e7_12,e7_13,e7_14,e7_15,e7_122,e7_80,e7_123,e7_124]))
 (.leaf [e7_0]))
theorem okg7x1x0f0 : certify 7 ds7 9 true (0, 1, 3) (1, 0, 0) (0, 1, 1) g7x1x0f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f1` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f1 : Tree := (.split (.split (.leaf [e7_22])
 (.leaf [e7_22])
 (.leaf [e7_22])
 (.leaf [e7_22]))
 (.split (.split (.leaf [e7_22])
 (.leaf [e7_23])
 (.leaf [e7_23])
 (.leaf [e7_22]))
 (.leaf [e7_23])
 (.leaf [e7_23])
 (.leaf [e7_66,e7_125,e7_90,e7_126,e7_39,e7_31,e7_40,e7_99,e7_63,e7_127,e7_128,e7_129]))
 (.split (.leaf [e7_22])
 (.leaf [e7_23])
 (.leaf [e7_23])
 (.leaf [e7_26,e7_27,e7_28,e7_29,e7_30,e7_31,e7_33,e7_35,e7_36,e7_37,e7_95,e7_130,e7_131,e7_132]))
 (.leaf [e7_22]))
theorem okg7x1x0f1 : certify 7 ds7 9 true (0, 1, 3) (-1, 0, 0) (0, 1, 1) g7x1x0f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f2` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f2 : Tree := (.split (.leaf [e7_0])
 (.split (.leaf [e7_0])
 (.leaf [e7_0])
 (.leaf [e7_43,e7_20,e7_42,e7_44])
 (.leaf [e7_43,e7_20,e7_42,e7_44]))
 (.split (.leaf [e7_43,e7_20,e7_42,e7_44])
 (.leaf [e7_43,e7_20,e7_42,e7_44])
 (.leaf [e7_22])
 (.leaf [e7_22]))
 (.leaf [e7_22]))
theorem okg7x1x0f2 : certify 7 ds7 9 true (0, 1, 3) (0, 1, 0) (1, 0, 1) g7x1x0f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f3` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f3 : Tree :=
  (.split (.split (.leaf [e7_45, e7_3, e7_61, e7_46, e7_8, e7_98, e7_62, e7_48, e7_49, e7_51,
    e7_52, e7_65, e7_133, e7_58])
 (.leaf [e7_45, e7_3, e7_46, e7_8, e7_48, e7_49, e7_50, e7_51, e7_52, e7_53, e7_79, e7_54, e7_55,
   e7_94, e7_56, e7_57, e7_58, e7_72, e7_59])
 (.split (.leaf [e7_45, e7_3, e7_46, e7_8, e7_62, e7_48, e7_63, e7_50, e7_51, e7_134, e7_52,
   e7_65, e7_79, e7_135, e7_58, e7_81])
 (.leaf [e7_45, e7_3, e7_66, e7_46, e7_8, e7_47, e7_63, e7_50, e7_51, e7_68, e7_56, e7_69, e7_70,
   e7_71, e7_57, e7_58, e7_72, e7_73])
 (.leaf [e7_45,e7_25,e7_3,e7_66])
 (.leaf [e7_45,e7_25,e7_3,e7_66]))
 (.leaf [e7_45, e7_3, e7_61, e7_8, e7_62, e7_48, e7_49, e7_51, e7_64, e7_52, e7_136, e7_79,
   e7_137, e7_138, e7_139, e7_114, e7_58, e7_59]))
 (.leaf [e7_1])
 (.leaf [e7_23])
 (.split (.leaf [e7_25, e7_66, e7_77, e7_30, e7_86, e7_48, e7_84, e7_51, e7_87, e7_91, e7_88,
   e7_140, e7_141, e7_68, e7_142, e7_116, e7_143, e7_74])
 (.split (.leaf [e7_45,e7_25,e7_3,e7_66])
 (.leaf [e7_45,e7_25,e7_3,e7_66])
 (.leaf [e7_45, e7_25, e7_66, e7_90, e7_30, e7_99, e7_48, e7_63, e7_50, e7_94, e7_68, e7_100,
   e7_101, e7_102, e7_83, e7_103, e7_58, e7_104])
 (.leaf [e7_25, e7_66, e7_90, e7_30, e7_86, e7_48, e7_63, e7_50, e7_51, e7_87, e7_144, e7_88,
   e7_92, e7_94, e7_68, e7_145, e7_74]))
 (.leaf [e7_25, e7_66, e7_90, e7_30, e7_48, e7_63, e7_84, e7_51, e7_87, e7_96, e7_105, e7_88,
   e7_106, e7_94, e7_68, e7_101, e7_103, e7_72, e7_74])
 (.leaf [e7_25,e7_66,e7_90,e7_77,e7_30,e7_78,e7_86,e7_48,e7_84,e7_51,e7_87,e7_92,e7_146,e7_68])))
theorem okg7x1x0f3 : certify 7 ds7 9 true (0, 1, 3) (0, -1, 0) (1, 0, 1) g7x1x0f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f4` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f4 : Tree := (.split (.split (.leaf [e7_0])
 (.leaf [e7_0])
 (.leaf [e7_76, e7_60, e7_5, e7_6, e7_147, e7_107, e7_62, e7_86, e7_108, e7_13, e7_109, e7_148,
   e7_110, e7_111, e7_149])
 (.leaf [e7_76, e7_60, e7_5, e7_6, e7_98, e7_9, e7_62, e7_86, e7_108, e7_109, e7_148, e7_110,
   e7_111, e7_150, e7_151]))
 (.split (.leaf [e7_0])
 (.leaf [e7_0])
 (.leaf [e7_76,e7_60,e7_61,e7_77,e7_98,e7_107,e7_62,e7_86,e7_48,e7_49,e7_84,e7_51])
 (.leaf [e7_2,e7_76,e7_60,e7_61,e7_77,e7_8,e7_78,e7_62,e7_48,e7_49,e7_51,e7_79,e7_113,e7_57]))
 (.split (.leaf [e7_76, e7_60, e7_152, e7_28, e7_29, e7_107, e7_62, e7_86, e7_108, e7_37, e7_153,
   e7_109, e7_110, e7_112, e7_154])
 (.leaf [e7_76, e7_60, e7_28, e7_29, e7_98, e7_107, e7_62, e7_86, e7_34, e7_153, e7_109, e7_110,
   e7_155, e7_112, e7_156])
 (.leaf [e7_22])
 (.leaf [e7_22]))
 (.split (.leaf [e7_76,e7_60,e7_61,e7_77,e7_98,e7_62,e7_86,e7_108,e7_48,e7_49,e7_84,e7_51])
 (.leaf [e7_76,e7_60,e7_26,e7_61,e7_77,e7_30,e7_98,e7_86,e7_48,e7_84,e7_51,e7_115,e7_88,e7_116])
 (.leaf [e7_22])
 (.leaf [e7_22])))
theorem okg7x1x0f4 : certify 7 ds7 9 true (0, 1, 3) (0, 0, 1) (1, 1, 0) g7x1x0f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f5` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f5 : Tree := (.split (.leaf [e7_1])
 (.split (.leaf [e7_1])
 (.leaf [e7_1])
 (.leaf [e7_1])
 (.leaf [e7_1]))
 (.leaf [e7_23])
 (.split (.leaf [e7_23])
 (.leaf [e7_1])
 (.leaf [e7_23])
 (.leaf [e7_23])))
theorem okg7x1x0f5 : certify 7 ds7 9 true (0, 1, 3) (0, 0, -1) (1, 1, 0) g7x1x0f5 = true := by
  decide +kernel
end Sun273568.Panels
