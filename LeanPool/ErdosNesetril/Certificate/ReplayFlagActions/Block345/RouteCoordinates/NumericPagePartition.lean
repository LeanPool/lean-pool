/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.PackedCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Verify the assembly order of the numerical coordinate chunks of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

/-- The numerical coordinates from pages 0000 to 2016, in the same order. -/
def numericFrom0000 : Array (Array (ℕ × ℕ)) :=
  #[points0000, points0032, points0064, points0096, points0128, points0160, points0192, points0224,
    points0256, points0288, points0320, points0352, points0384, points0416, points0448, points0480,
    points0512, points0544, points0576, points0608, points0640, points0672, points0704, points0736,
    points0768, points0800, points0832, points0864, points0896, points0928, points0960, points0992,
    points1024, points1056, points1088, points1120, points1152, points1184, points1216, points1248,
    points1280, points1312, points1344, points1376, points1408, points1440, points1472, points1504,
    points1536, points1568, points1600, points1632, points1664, points1696, points1728, points1760,
    points1792, points1824, points1856, points1888, points1920, points1952, points1984, points2016]

/-- The numerical coordinates from pages 2048 to 4064, in the same order. -/
def numericFrom2048 : Array (Array (ℕ × ℕ)) :=
  #[points2048, points2080, points2112, points2144, points2176, points2208, points2240, points2272,
    points2304, points2336, points2368, points2400, points2432, points2464, points2496, points2528,
    points2560, points2592, points2624, points2656, points2688, points2720, points2752, points2784,
    points2816, points2848, points2880, points2912, points2944, points2976, points3008, points3040,
    points3072, points3104, points3136, points3168, points3200, points3232, points3264, points3296,
    points3328, points3360, points3392, points3424, points3456, points3488, points3520, points3552,
    points3584, points3616, points3648, points3680, points3712, points3744, points3776, points3808,
    points3840, points3872, points3904, points3936, points3968, points4000, points4032, points4064]

/-- The numerical coordinates from pages 4096 to 6112, in the same order. -/
def numericFrom4096 : Array (Array (ℕ × ℕ)) :=
  #[points4096, points4128, points4160, points4192, points4224, points4256, points4288, points4320,
    points4352, points4384, points4416, points4448, points4480, points4512, points4544, points4576,
    points4608, points4640, points4672, points4704, points4736, points4768, points4800, points4832,
    points4864, points4896, points4928, points4960, points4992, points5024, points5056, points5088,
    points5120, points5152, points5184, points5216, points5248, points5280, points5312, points5344,
    points5376, points5408, points5440, points5472, points5504, points5536, points5568, points5600,
    points5632, points5664, points5696, points5728, points5760, points5792, points5824, points5856,
    points5888, points5920, points5952, points5984, points6016, points6048, points6080, points6112]

/-- The numerical coordinates from pages 6144 to 8160, in the same order. -/
def numericFrom6144 : Array (Array (ℕ × ℕ)) :=
  #[points6144, points6176, points6208, points6240, points6272, points6304, points6336, points6368,
    points6400, points6432, points6464, points6496, points6528, points6560, points6592, points6624,
    points6656, points6688, points6720, points6752, points6784, points6816, points6848, points6880,
    points6912, points6944, points6976, points7008, points7040, points7072, points7104, points7136,
    points7168, points7200, points7232, points7264, points7296, points7328, points7360, points7392,
    points7424, points7456, points7488, points7520, points7552, points7584, points7616, points7648,
    points7680, points7712, points7744, points7776, points7808, points7840, points7872, points7904,
    points7936, points7968, points8000, points8032, points8064, points8096, points8128, points8160]

/-- The numerical coordinates from pages 8192 to 10208, in the same order. -/
def numericFrom8192 : Array (Array (ℕ × ℕ)) :=
  #[points8192, points8224, points8256, points8288, points8320, points8352, points8384, points8416,
    points8448, points8480, points8512, points8544, points8576, points8608, points8640, points8672,
    points8704, points8736, points8768, points8800, points8832, points8864, points8896, points8928,
    points8960, points8992, points9024, points9056, points9088, points9120, points9152, points9184,
    points9216, points9248, points9280, points9312, points9344, points9376, points9408, points9440,
    points9472, points9504, points9536, points9568, points9600, points9632, points9664, points9696,
    points9728, points9760, points9792, points9824, points9856, points9888, points9920, points9952,
    points9984, points10016, points10048, points10080, points10112, points10144, points10176,
    points10208]

/-- The numerical coordinates from pages 10240 to 12256, in the same order. -/
def numericFrom10240 : Array (Array (ℕ × ℕ)) :=
  #[points10240, points10272, points10304, points10336, points10368, points10400, points10432,
    points10464, points10496, points10528, points10560, points10592, points10624, points10656,
    points10688, points10720, points10752, points10784, points10816, points10848, points10880,
    points10912, points10944, points10976, points11008, points11040, points11072, points11104,
    points11136, points11168, points11200, points11232, points11264, points11296, points11328,
    points11360, points11392, points11424, points11456, points11488, points11520, points11552,
    points11584, points11616, points11648, points11680, points11712, points11744, points11776,
    points11808, points11840, points11872, points11904, points11936, points11968, points12000,
    points12032, points12064, points12096, points12128, points12160, points12192, points12224,
    points12256]

/-- The numerical coordinates from pages 12288 to 14304, in the same order. -/
def numericFrom12288 : Array (Array (ℕ × ℕ)) :=
  #[points12288, points12320, points12352, points12384, points12416, points12448, points12480,
    points12512, points12544, points12576, points12608, points12640, points12672, points12704,
    points12736, points12768, points12800, points12832, points12864, points12896, points12928,
    points12960, points12992, points13024, points13056, points13088, points13120, points13152,
    points13184, points13216, points13248, points13280, points13312, points13344, points13376,
    points13408, points13440, points13472, points13504, points13536, points13568, points13600,
    points13632, points13664, points13696, points13728, points13760, points13792, points13824,
    points13856, points13888, points13920, points13952, points13984, points14016, points14048,
    points14080, points14112, points14144, points14176, points14208, points14240, points14272,
    points14304]

/-- The numerical coordinates from pages 14336 to 16352, in the same order. -/
def numericFrom14336 : Array (Array (ℕ × ℕ)) :=
  #[points14336, points14368, points14400, points14432, points14464, points14496, points14528,
    points14560, points14592, points14624, points14656, points14688, points14720, points14752,
    points14784, points14816, points14848, points14880, points14912, points14944, points14976,
    points15008, points15040, points15072, points15104, points15136, points15168, points15200,
    points15232, points15264, points15296, points15328, points15360, points15392, points15424,
    points15456, points15488, points15520, points15552, points15584, points15616, points15648,
    points15680, points15712, points15744, points15776, points15808, points15840, points15872,
    points15904, points15936, points15968, points16000, points16032, points16064, points16096,
    points16128, points16160, points16192, points16224, points16256, points16288, points16320,
    points16352]

/-- The numerical coordinates from pages 16384 to 18400, in the same order. -/
def numericFrom16384 : Array (Array (ℕ × ℕ)) :=
  #[points16384, points16416, points16448, points16480, points16512, points16544, points16576,
    points16608, points16640, points16672, points16704, points16736, points16768, points16800,
    points16832, points16864, points16896, points16928, points16960, points16992, points17024,
    points17056, points17088, points17120, points17152, points17184, points17216, points17248,
    points17280, points17312, points17344, points17376, points17408, points17440, points17472,
    points17504, points17536, points17568, points17600, points17632, points17664, points17696,
    points17728, points17760, points17792, points17824, points17856, points17888, points17920,
    points17952, points17984, points18016, points18048, points18080, points18112, points18144,
    points18176, points18208, points18240, points18272, points18304, points18336, points18368,
    points18400]

/-- The numerical coordinates from pages 18432 to 20448, in the same order. -/
def numericFrom18432 : Array (Array (ℕ × ℕ)) :=
  #[points18432, points18464, points18496, points18528, points18560, points18592, points18624,
    points18656, points18688, points18720, points18752, points18784, points18816, points18848,
    points18880, points18912, points18944, points18976, points19008, points19040, points19072,
    points19104, points19136, points19168, points19200, points19232, points19264, points19296,
    points19328, points19360, points19392, points19424, points19456, points19488, points19520,
    points19552, points19584, points19616, points19648, points19680, points19712, points19744,
    points19776, points19808, points19840, points19872, points19904, points19936, points19968,
    points20000, points20032, points20064, points20096, points20128, points20160, points20192,
    points20224, points20256, points20288, points20320, points20352, points20384, points20416,
    points20448]

/-- The numerical coordinates from pages 20480 to 22496, in the same order. -/
def numericFrom20480 : Array (Array (ℕ × ℕ)) :=
  #[points20480, points20512, points20544, points20576, points20608, points20640, points20672,
    points20704, points20736, points20768, points20800, points20832, points20864, points20896,
    points20928, points20960, points20992, points21024, points21056, points21088, points21120,
    points21152, points21184, points21216, points21248, points21280, points21312, points21344,
    points21376, points21408, points21440, points21472, points21504, points21536, points21568,
    points21600, points21632, points21664, points21696, points21728, points21760, points21792,
    points21824, points21856, points21888, points21920, points21952, points21984, points22016,
    points22048, points22080, points22112, points22144, points22176, points22208, points22240,
    points22272, points22304, points22336, points22368, points22400, points22432, points22464,
    points22496]

/-- The numerical coordinates from pages 22528 to 24544, in the same order. -/
def numericFrom22528 : Array (Array (ℕ × ℕ)) :=
  #[points22528, points22560, points22592, points22624, points22656, points22688, points22720,
    points22752, points22784, points22816, points22848, points22880, points22912, points22944,
    points22976, points23008, points23040, points23072, points23104, points23136, points23168,
    points23200, points23232, points23264, points23296, points23328, points23360, points23392,
    points23424, points23456, points23488, points23520, points23552, points23584, points23616,
    points23648, points23680, points23712, points23744, points23776, points23808, points23840,
    points23872, points23904, points23936, points23968, points24000, points24032, points24064,
    points24096, points24128, points24160, points24192, points24224, points24256, points24288,
    points24320, points24352, points24384, points24416, points24448, points24480, points24512,
    points24544]

/-- The numerical coordinates from pages 24576 to 26592, in the same order. -/
def numericFrom24576 : Array (Array (ℕ × ℕ)) :=
  #[points24576, points24608, points24640, points24672, points24704, points24736, points24768,
    points24800, points24832, points24864, points24896, points24928, points24960, points24992,
    points25024, points25056, points25088, points25120, points25152, points25184, points25216,
    points25248, points25280, points25312, points25344, points25376, points25408, points25440,
    points25472, points25504, points25536, points25568, points25600, points25632, points25664,
    points25696, points25728, points25760, points25792, points25824, points25856, points25888,
    points25920, points25952, points25984, points26016, points26048, points26080, points26112,
    points26144, points26176, points26208, points26240, points26272, points26304, points26336,
    points26368, points26400, points26432, points26464, points26496, points26528, points26560,
    points26592]

/-- The numerical coordinates from pages 26624 to 28640, in the same order. -/
def numericFrom26624 : Array (Array (ℕ × ℕ)) :=
  #[points26624, points26656, points26688, points26720, points26752, points26784, points26816,
    points26848, points26880, points26912, points26944, points26976, points27008, points27040,
    points27072, points27104, points27136, points27168, points27200, points27232, points27264,
    points27296, points27328, points27360, points27392, points27424, points27456, points27488,
    points27520, points27552, points27584, points27616, points27648, points27680, points27712,
    points27744, points27776, points27808, points27840, points27872, points27904, points27936,
    points27968, points28000, points28032, points28064, points28096, points28128, points28160,
    points28192, points28224, points28256, points28288, points28320, points28352, points28384,
    points28416, points28448, points28480, points28512, points28544, points28576, points28608,
    points28640]

/-- The numerical coordinates from pages 28672 to 30688, in the same order. -/
def numericFrom28672 : Array (Array (ℕ × ℕ)) :=
  #[points28672, points28704, points28736, points28768, points28800, points28832, points28864,
    points28896, points28928, points28960, points28992, points29024, points29056, points29088,
    points29120, points29152, points29184, points29216, points29248, points29280, points29312,
    points29344, points29376, points29408, points29440, points29472, points29504, points29536,
    points29568, points29600, points29632, points29664, points29696, points29728, points29760,
    points29792, points29824, points29856, points29888, points29920, points29952, points29984,
    points30016, points30048, points30080, points30112, points30144, points30176, points30208,
    points30240, points30272, points30304, points30336, points30368, points30400, points30432,
    points30464, points30496, points30528, points30560, points30592, points30624, points30656,
    points30688]

/-- The numerical coordinates from pages 30720 to 32736, in the same order. -/
def numericFrom30720 : Array (Array (ℕ × ℕ)) :=
  #[points30720, points30752, points30784, points30816, points30848, points30880, points30912,
    points30944, points30976, points31008, points31040, points31072, points31104, points31136,
    points31168, points31200, points31232, points31264, points31296, points31328, points31360,
    points31392, points31424, points31456, points31488, points31520, points31552, points31584,
    points31616, points31648, points31680, points31712, points31744, points31776, points31808,
    points31840, points31872, points31904, points31936, points31968, points32000, points32032,
    points32064, points32096, points32128, points32160, points32192, points32224, points32256,
    points32288, points32320, points32352, points32384, points32416, points32448, points32480,
    points32512, points32544, points32576, points32608, points32640, points32672, points32704,
    points32736]

/-- The numerical coordinates from pages 32768 to 33248, in the same order. -/
def numericFrom32768 : Array (Array (ℕ × ℕ)) :=
  #[points32768, points32800, points32832, points32864, points32896, points32928, points32960,
    points32992, points33024, points33056, points33088, points33120, points33152, points33184,
    points33216, points33248]

theorem numericPage_partition :
    #[numericFrom0000, numericFrom2048, numericFrom4096, numericFrom6144, numericFrom8192,
        numericFrom10240, numericFrom12288, numericFrom14336, numericFrom16384, numericFrom18432,
        numericFrom20480, numericFrom22528, numericFrom24576, numericFrom26624, numericFrom28672,
        numericFrom30720, numericFrom32768].flatten = numericPages := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345
