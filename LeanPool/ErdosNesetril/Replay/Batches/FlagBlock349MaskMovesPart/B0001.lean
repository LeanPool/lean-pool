/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block349.MaskMoves.Part0008


/-- The checked mask and mark relabeling witness at position 1024. -/
def maskMove1024 : CheckedMaskMove where
  level := 5
  source := 1785823
  destination := 522111
  witness := ⟨#[2, 0, 1, 4, 6, 5, 3], #[1, 2, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1025. -/
def maskMove1025 : CheckedMaskMove where
  level := 5
  source := 1785823
  destination := 522111
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1026. -/
def maskMove1026 : CheckedMaskMove where
  level := 5
  source := 1785823
  destination := 522111
  witness := ⟨#[4, 0, 5, 1, 3, 2, 6], #[1, 3, 5, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1027. -/
def maskMove1027 : CheckedMaskMove where
  level := 5
  source := 1785823
  destination := 522111
  witness := ⟨#[4, 0, 5, 2, 3, 1, 6], #[1, 5, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1028. -/
def maskMove1028 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1029. -/
def maskMove1029 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1030. -/
def maskMove1030 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1031. -/
def maskMove1031 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1032. -/
def maskMove1032 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1033. -/
def maskMove1033 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1034. -/
def maskMove1034 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1035. -/
def maskMove1035 : CheckedMaskMove where
  level := 5
  source := 1785855
  destination := 522239
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1036. -/
def maskMove1036 : CheckedMaskMove where
  level := 5
  source := 1792463
  destination := 376059
  witness := ⟨#[4, 5, 2, 0, 3, 6, 1], #[3, 6, 2, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1037. -/
def maskMove1037 : CheckedMaskMove where
  level := 5
  source := 1792479
  destination := 384765
  witness := ⟨#[0, 5, 3, 1, 4, 6, 2], #[0, 3, 6, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1038. -/
def maskMove1038 : CheckedMaskMove where
  level := 5
  source := 1792495
  destination := 376311
  witness := ⟨#[2, 4, 3, 1, 5, 6, 0], #[6, 3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1039. -/
def maskMove1039 : CheckedMaskMove where
  level := 5
  source := 1792495
  destination := 376311
  witness := ⟨#[2, 5, 3, 0, 4, 6, 1], #[3, 6, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1040. -/
def maskMove1040 : CheckedMaskMove where
  level := 5
  source := 1792495
  destination := 376311
  witness := ⟨#[3, 4, 2, 1, 5, 6, 0], #[6, 3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1041. -/
def maskMove1041 : CheckedMaskMove where
  level := 5
  source := 1792495
  destination := 376311
  witness := ⟨#[3, 5, 2, 0, 4, 6, 1], #[3, 6, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1042. -/
def maskMove1042 : CheckedMaskMove where
  level := 5
  source := 1792511
  destination := 384767
  witness := ⟨#[0, 4, 3, 2, 5, 6, 1], #[0, 6, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1043. -/
def maskMove1043 : CheckedMaskMove where
  level := 5
  source := 1792511
  destination := 384767
  witness := ⟨#[0, 5, 3, 1, 4, 6, 2], #[0, 3, 6, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1044. -/
def maskMove1044 : CheckedMaskMove where
  level := 5
  source := 1792991
  destination := 458685
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1045. -/
def maskMove1045 : CheckedMaskMove where
  level := 5
  source := 1792991
  destination := 458685
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1046. -/
def maskMove1046 : CheckedMaskMove where
  level := 5
  source := 1792991
  destination := 458685
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1047. -/
def maskMove1047 : CheckedMaskMove where
  level := 5
  source := 1792991
  destination := 458685
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1048. -/
def maskMove1048 : CheckedMaskMove where
  level := 5
  source := 1793023
  destination := 458687
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1049. -/
def maskMove1049 : CheckedMaskMove where
  level := 5
  source := 1793023
  destination := 458687
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1050. -/
def maskMove1050 : CheckedMaskMove where
  level := 5
  source := 1793023
  destination := 458687
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1051. -/
def maskMove1051 : CheckedMaskMove where
  level := 5
  source := 1793023
  destination := 458687
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1052. -/
def maskMove1052 : CheckedMaskMove where
  level := 5
  source := 1793487
  destination := 376311
  witness := ⟨#[4, 2, 3, 1, 5, 6, 0], #[6, 3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1053. -/
def maskMove1053 : CheckedMaskMove where
  level := 5
  source := 1793487
  destination := 376311
  witness := ⟨#[5, 2, 3, 0, 4, 6, 1], #[3, 6, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1054. -/
def maskMove1054 : CheckedMaskMove where
  level := 5
  source := 1793503
  destination := 385022
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1055. -/
def maskMove1055 : CheckedMaskMove where
  level := 5
  source := 1793503
  destination := 385022
  witness := ⟨#[0, 4, 3, 2, 5, 6, 1], #[0, 6, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1056. -/
def maskMove1056 : CheckedMaskMove where
  level := 5
  source := 1793503
  destination := 385022
  witness := ⟨#[1, 3, 4, 2, 5, 6, 0], #[6, 0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1057. -/
def maskMove1057 : CheckedMaskMove where
  level := 5
  source := 1793503
  destination := 385022
  witness := ⟨#[1, 4, 3, 2, 5, 6, 0], #[6, 0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1058. -/
def maskMove1058 : CheckedMaskMove where
  level := 5
  source := 1793519
  destination := 376319
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1059. -/
def maskMove1059 : CheckedMaskMove where
  level := 5
  source := 1793519
  destination := 376319
  witness := ⟨#[3, 2, 4, 1, 5, 6, 0], #[6, 3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1060. -/
def maskMove1060 : CheckedMaskMove where
  level := 5
  source := 1793519
  destination := 376319
  witness := ⟨#[3, 4, 2, 1, 5, 6, 0], #[6, 3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1061. -/
def maskMove1061 : CheckedMaskMove where
  level := 5
  source := 1793519
  destination := 376319
  witness := ⟨#[4, 3, 2, 1, 5, 6, 0], #[6, 3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1062. -/
def maskMove1062 : CheckedMaskMove where
  level := 5
  source := 1793535
  destination := 385023
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1063. -/
def maskMove1063 : CheckedMaskMove where
  level := 5
  source := 1793535
  destination := 385023
  witness := ⟨#[0, 4, 3, 2, 5, 6, 1], #[0, 6, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1064. -/
def maskMove1064 : CheckedMaskMove where
  level := 5
  source := 1793535
  destination := 385023
  witness := ⟨#[1, 3, 4, 2, 5, 6, 0], #[6, 0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1065. -/
def maskMove1065 : CheckedMaskMove where
  level := 5
  source := 1793535
  destination := 385023
  witness := ⟨#[1, 4, 3, 2, 5, 6, 0], #[6, 0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1066. -/
def maskMove1066 : CheckedMaskMove where
  level := 5
  source := 1794015
  destination := 458687
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1067. -/
def maskMove1067 : CheckedMaskMove where
  level := 5
  source := 1794015
  destination := 458687
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1068. -/
def maskMove1068 : CheckedMaskMove where
  level := 5
  source := 1794015
  destination := 458687
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1069. -/
def maskMove1069 : CheckedMaskMove where
  level := 5
  source := 1794015
  destination := 458687
  witness := ⟨#[2, 0, 4, 3, 5, 6, 1], #[1, 6, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1070. -/
def maskMove1070 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1071. -/
def maskMove1071 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1072. -/
def maskMove1072 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1073. -/
def maskMove1073 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1074. -/
def maskMove1074 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1075. -/
def maskMove1075 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1076. -/
def maskMove1076 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1077. -/
def maskMove1077 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1078. -/
def maskMove1078 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1079. -/
def maskMove1079 : CheckedMaskMove where
  level := 5
  source := 1794047
  destination := 458751
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1080. -/
def maskMove1080 : CheckedMaskMove where
  level := 5
  source := 1801183
  destination := 522111
  witness := ⟨#[1, 2, 0, 4, 6, 5, 3], #[2, 0, 1, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1081. -/
def maskMove1081 : CheckedMaskMove where
  level := 5
  source := 1801183
  destination := 522111
  witness := ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1082. -/
def maskMove1082 : CheckedMaskMove where
  level := 5
  source := 1801215
  destination := 522239
  witness := ⟨#[0, 2, 1, 4, 6, 5, 3], #[0, 2, 1, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1083. -/
def maskMove1083 : CheckedMaskMove where
  level := 5
  source := 1802207
  destination := 522239
  witness := ⟨#[2, 0, 1, 4, 6, 5, 3], #[1, 2, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1084. -/
def maskMove1084 : CheckedMaskMove where
  level := 5
  source := 1802207
  destination := 522239
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1085. -/
def maskMove1085 : CheckedMaskMove where
  level := 5
  source := 1802207
  destination := 522239
  witness := ⟨#[3, 0, 1, 4, 6, 5, 2], #[1, 2, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1086. -/
def maskMove1086 : CheckedMaskMove where
  level := 5
  source := 1802207
  destination := 522239
  witness := ⟨#[3, 0, 1, 5, 6, 4, 2], #[1, 2, 6, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1087. -/
def maskMove1087 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1088. -/
def maskMove1088 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1089. -/
def maskMove1089 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1090. -/
def maskMove1090 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1091. -/
def maskMove1091 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1092. -/
def maskMove1092 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1093. -/
def maskMove1093 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1094. -/
def maskMove1094 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[2, 1, 0, 4, 6, 5, 3], #[2, 1, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1095. -/
def maskMove1095 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[2, 1, 0, 5, 6, 4, 3], #[2, 1, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1096. -/
def maskMove1096 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1097. -/
def maskMove1097 : CheckedMaskMove where
  level := 5
  source := 1802239
  destination := 524287
  witness := ⟨#[2, 1, 3, 5, 6, 4, 0], #[6, 1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1098. -/
def maskMove1098 : CheckedMaskMove where
  level := 5
  source := 2038223
  destination := 378878
  witness := ⟨#[3, 4, 5, 0, 1, 2, 6], #[3, 4, 5, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1099. -/
def maskMove1099 : CheckedMaskMove where
  level := 5
  source := 2038223
  destination := 378878
  witness := ⟨#[3, 4, 5, 0, 1, 6, 2], #[3, 4, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1100. -/
def maskMove1100 : CheckedMaskMove where
  level := 5
  source := 2038223
  destination := 378878
  witness := ⟨#[3, 4, 5, 1, 0, 6, 2], #[4, 3, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1101. -/
def maskMove1101 : CheckedMaskMove where
  level := 5
  source := 2038223
  destination := 378878
  witness := ⟨#[4, 5, 3, 0, 1, 2, 6], #[3, 4, 5, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1102. -/
def maskMove1102 : CheckedMaskMove where
  level := 5
  source := 2038255
  destination := 380926
  witness := ⟨#[3, 4, 5, 0, 1, 6, 2], #[3, 4, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1103. -/
def maskMove1103 : CheckedMaskMove where
  level := 5
  source := 2038255
  destination := 380926
  witness := ⟨#[3, 4, 5, 1, 0, 6, 2], #[4, 3, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1104. -/
def maskMove1104 : CheckedMaskMove where
  level := 5
  source := 2038255
  destination := 380926
  witness := ⟨#[3, 5, 4, 0, 1, 6, 2], #[3, 4, 6, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1105. -/
def maskMove1105 : CheckedMaskMove where
  level := 5
  source := 2038271
  destination := 425919
  witness := ⟨#[0, 3, 6, 1, 2, 4, 5], #[0, 3, 4, 1, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1106. -/
def maskMove1106 : CheckedMaskMove where
  level := 5
  source := 2038271
  destination := 425919
  witness := ⟨#[0, 3, 6, 1, 2, 5, 4], #[0, 3, 4, 1, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1107. -/
def maskMove1107 : CheckedMaskMove where
  level := 5
  source := 2038271
  destination := 425919
  witness := ⟨#[0, 4, 5, 1, 2, 3, 6], #[0, 3, 4, 5, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1108. -/
def maskMove1108 : CheckedMaskMove where
  level := 5
  source := 2038271
  destination := 425919
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1109. -/
def maskMove1109 : CheckedMaskMove where
  level := 5
  source := 2039247
  destination := 380926
  witness := ⟨#[4, 3, 5, 0, 1, 6, 2], #[3, 4, 6, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1110. -/
def maskMove1110 : CheckedMaskMove where
  level := 5
  source := 2039247
  destination := 380926
  witness := ⟨#[4, 3, 5, 1, 0, 6, 2], #[4, 3, 6, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1111. -/
def maskMove1111 : CheckedMaskMove where
  level := 5
  source := 2039263
  destination := 454654
  witness := ⟨#[2, 3, 6, 0, 1, 5, 4], #[3, 4, 0, 1, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1112. -/
def maskMove1112 : CheckedMaskMove where
  level := 5
  source := 2039263
  destination := 454654
  witness := ⟨#[3, 2, 6, 0, 1, 4, 5], #[3, 4, 1, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1113. -/
def maskMove1113 : CheckedMaskMove where
  level := 5
  source := 2039279
  destination := 385022
  witness := ⟨#[3, 4, 5, 0, 1, 6, 2], #[3, 4, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1114. -/
def maskMove1114 : CheckedMaskMove where
  level := 5
  source := 2039279
  destination := 385022
  witness := ⟨#[3, 4, 5, 1, 0, 6, 2], #[4, 3, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1115. -/
def maskMove1115 : CheckedMaskMove where
  level := 5
  source := 2039295
  destination := 458687
  witness := ⟨#[0, 3, 6, 1, 2, 5, 4], #[0, 3, 4, 1, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1116. -/
def maskMove1116 : CheckedMaskMove where
  level := 5
  source := 2039295
  destination := 458687
  witness := ⟨#[0, 3, 6, 2, 1, 5, 4], #[0, 4, 3, 1, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1117. -/
def maskMove1117 : CheckedMaskMove where
  level := 5
  source := 2039295
  destination := 458687
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1118. -/
def maskMove1118 : CheckedMaskMove where
  level := 5
  source := 2039295
  destination := 458687
  witness := ⟨#[0, 4, 5, 2, 1, 6, 3], #[0, 4, 3, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1119. -/
def maskMove1119 : CheckedMaskMove where
  level := 5
  source := 2039807
  destination := 522239
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1120. -/
def maskMove1120 : CheckedMaskMove where
  level := 5
  source := 2039807
  destination := 522239
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1121. -/
def maskMove1121 : CheckedMaskMove where
  level := 5
  source := 2039807
  destination := 522239
  witness := ⟨#[0, 1, 6, 3, 2, 5, 4], #[0, 1, 4, 3, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1122. -/
def maskMove1122 : CheckedMaskMove where
  level := 5
  source := 2039807
  destination := 522239
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1123. -/
def maskMove1123 : CheckedMaskMove where
  level := 5
  source := 2039807
  destination := 522239
  witness := ⟨#[1, 0, 6, 2, 3, 5, 4], #[1, 0, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1124. -/
def maskMove1124 : CheckedMaskMove where
  level := 5
  source := 2054607
  destination := 380926
  witness := ⟨#[4, 5, 3, 0, 1, 6, 2], #[3, 4, 6, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1125. -/
def maskMove1125 : CheckedMaskMove where
  level := 5
  source := 2054623
  destination := 454654
  witness := ⟨#[2, 6, 3, 0, 1, 5, 4], #[3, 4, 0, 2, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1126. -/
def maskMove1126 : CheckedMaskMove where
  level := 5
  source := 2054623
  destination := 454654
  witness := ⟨#[2, 6, 3, 1, 0, 5, 4], #[4, 3, 0, 2, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1127. -/
def maskMove1127 : CheckedMaskMove where
  level := 5
  source := 2054623
  destination := 454654
  witness := ⟨#[3, 6, 2, 0, 1, 4, 5], #[3, 4, 2, 0, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1128. -/
def maskMove1128 : CheckedMaskMove where
  level := 5
  source := 2054639
  destination := 385022
  witness := ⟨#[3, 5, 4, 0, 1, 6, 2], #[3, 4, 6, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1129. -/
def maskMove1129 : CheckedMaskMove where
  level := 5
  source := 2054639
  destination := 385022
  witness := ⟨#[4, 5, 3, 0, 1, 6, 2], #[3, 4, 6, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1130. -/
def maskMove1130 : CheckedMaskMove where
  level := 5
  source := 2054655
  destination := 458687
  witness := ⟨#[0, 5, 4, 1, 2, 6, 3], #[0, 3, 4, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1131. -/
def maskMove1131 : CheckedMaskMove where
  level := 5
  source := 2054655
  destination := 458687
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1132. -/
def maskMove1132 : CheckedMaskMove where
  level := 5
  source := 2054655
  destination := 458687
  witness := ⟨#[0, 6, 3, 1, 2, 5, 4], #[0, 3, 4, 2, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1133. -/
def maskMove1133 : CheckedMaskMove where
  level := 5
  source := 2054655
  destination := 458687
  witness := ⟨#[0, 6, 3, 2, 1, 5, 4], #[0, 4, 3, 2, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1134. -/
def maskMove1134 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1135. -/
def maskMove1135 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1136. -/
def maskMove1136 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1137. -/
def maskMove1137 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1138. -/
def maskMove1138 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 3, 1, 5, 6, 2, 4], #[0, 2, 5, 1, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1139. -/
def maskMove1139 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 3, 5, 1, 2, 6, 4], #[0, 3, 4, 1, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1140. -/
def maskMove1140 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 4, 1, 5, 6, 2, 3], #[0, 2, 5, 6, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1141. -/
def maskMove1141 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 4, 2, 5, 6, 1, 3], #[0, 5, 2, 6, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1142. -/
def maskMove1142 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1143. -/
def maskMove1143 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1144. -/
def maskMove1144 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1145. -/
def maskMove1145 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 5, 3, 1, 2, 4, 6], #[0, 3, 4, 2, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1146. -/
def maskMove1146 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 6, 1, 3, 4, 2, 5], #[0, 2, 5, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1147. -/
def maskMove1147 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 6, 2, 3, 4, 1, 5], #[0, 5, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1148. -/
def maskMove1148 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 6, 3, 1, 2, 4, 5], #[0, 3, 4, 2, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1149. -/
def maskMove1149 : CheckedMaskMove where
  level := 5
  source := 2055167
  destination := 1015743
  witness := ⟨#[0, 6, 4, 1, 2, 3, 5], #[0, 3, 4, 5, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1150. -/
def maskMove1150 : CheckedMaskMove where
  level := 5
  source := 2055631
  destination := 385022
  witness := ⟨#[5, 3, 4, 0, 1, 6, 2], #[3, 4, 6, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1151. -/
def maskMove1151 : CheckedMaskMove where
  level := 5
  source := 2055631
  destination := 385022
  witness := ⟨#[5, 3, 4, 1, 0, 6, 2], #[4, 3, 6, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block349.MaskMoves.Part0008
end

section
namespace EN.Certificate.ReplayFlagActions.Block349.MaskMoves.Part0009


/-- The checked mask and mark relabeling witness at position 1152. -/
def maskMove1152 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1153. -/
def maskMove1153 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[1, 4, 5, 2, 3, 6, 0], #[6, 0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1154. -/
def maskMove1154 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[2, 4, 5, 0, 1, 6, 3], #[3, 4, 0, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1155. -/
def maskMove1155 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[2, 4, 5, 1, 0, 6, 3], #[4, 3, 0, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1156. -/
def maskMove1156 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[2, 5, 4, 0, 1, 6, 3], #[3, 4, 0, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1157. -/
def maskMove1157 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[3, 4, 5, 0, 1, 6, 2], #[3, 4, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1158. -/
def maskMove1158 : CheckedMaskMove where
  level := 5
  source := 2055647
  destination := 522238
  witness := ⟨#[3, 4, 5, 1, 0, 6, 2], #[4, 3, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1159. -/
def maskMove1159 : CheckedMaskMove where
  level := 5
  source := 2055663
  destination := 393151
  witness := ⟨#[3, 4, 5, 1, 2, 6, 0], #[6, 3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1160. -/
def maskMove1160 : CheckedMaskMove where
  level := 5
  source := 2055663
  destination := 393151
  witness := ⟨#[3, 4, 5, 2, 1, 6, 0], #[6, 4, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1161. -/
def maskMove1161 : CheckedMaskMove where
  level := 5
  source := 2055663
  destination := 393151
  witness := ⟨#[4, 3, 5, 1, 2, 6, 0], #[6, 3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1162. -/
def maskMove1162 : CheckedMaskMove where
  level := 5
  source := 2055663
  destination := 393151
  witness := ⟨#[4, 5, 3, 1, 2, 6, 0], #[6, 3, 4, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1163. -/
def maskMove1163 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1164. -/
def maskMove1164 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[0, 4, 5, 3, 2, 6, 1], #[0, 6, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1165. -/
def maskMove1165 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[0, 5, 4, 2, 3, 6, 1], #[0, 6, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1166. -/
def maskMove1166 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[1, 4, 5, 2, 3, 6, 0], #[6, 0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1167. -/
def maskMove1167 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[1, 4, 5, 3, 2, 6, 0], #[6, 0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1168. -/
def maskMove1168 : CheckedMaskMove where
  level := 5
  source := 2055679
  destination := 522239
  witness := ⟨#[1, 5, 4, 2, 3, 6, 0], #[6, 0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1169. -/
def maskMove1169 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1170. -/
def maskMove1170 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1171. -/
def maskMove1171 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1172. -/
def maskMove1172 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1173. -/
def maskMove1173 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[2, 0, 5, 3, 4, 6, 1], #[1, 6, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1174. -/
def maskMove1174 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[2, 0, 6, 3, 4, 5, 1], #[1, 6, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1175. -/
def maskMove1175 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1176. -/
def maskMove1176 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[3, 0, 5, 1, 2, 6, 4], #[1, 3, 4, 0, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1177. -/
def maskMove1177 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[5, 0, 1, 3, 4, 2, 6], #[1, 2, 5, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1178. -/
def maskMove1178 : CheckedMaskMove where
  level := 5
  source := 2056159
  destination := 1015743
  witness := ⟨#[5, 0, 3, 1, 2, 4, 6], #[1, 3, 4, 2, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1179. -/
def maskMove1179 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1180. -/
def maskMove1180 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1181. -/
def maskMove1181 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1182. -/
def maskMove1182 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 5, 4, 3, 6, 2], #[0, 1, 6, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1183. -/
def maskMove1183 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1184. -/
def maskMove1184 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1185. -/
def maskMove1185 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1186. -/
def maskMove1186 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1187. -/
def maskMove1187 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1188. -/
def maskMove1188 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1189. -/
def maskMove1189 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1190. -/
def maskMove1190 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[1, 2, 5, 3, 4, 6, 0], #[6, 0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1191. -/
def maskMove1191 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[1, 2, 5, 4, 3, 6, 0], #[6, 0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1192. -/
def maskMove1192 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[1, 2, 6, 3, 4, 5, 0], #[6, 0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1193. -/
def maskMove1193 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[1, 2, 6, 4, 3, 5, 0], #[6, 0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1194. -/
def maskMove1194 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[2, 1, 3, 5, 6, 4, 0], #[6, 1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1195. -/
def maskMove1195 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1196. -/
def maskMove1196 : CheckedMaskMove where
  level := 5
  source := 2056191
  destination := 1015807
  witness := ⟨#[2, 1, 5, 3, 4, 6, 0], #[6, 1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1197. -/
def maskMove1197 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1198. -/
def maskMove1198 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1199. -/
def maskMove1199 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1200. -/
def maskMove1200 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1201. -/
def maskMove1201 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 2, 4, 5, 6, 1, 3], #[0, 5, 1, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1202. -/
def maskMove1202 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1203. -/
def maskMove1203 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[2, 1, 3, 5, 6, 4, 0], #[6, 1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1204. -/
def maskMove1204 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1205. -/
def maskMove1205 : CheckedMaskMove where
  level := 5
  source := 2064383
  destination := 1048575
  witness := ⟨#[2, 3, 4, 6, 5, 1, 0], #[6, 5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block349.MaskMoves.Part0009
end
