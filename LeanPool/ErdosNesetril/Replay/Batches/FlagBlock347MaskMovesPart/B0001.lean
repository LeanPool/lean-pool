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
namespace EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0008


/-- The checked mask and mark relabeling witness at position 1024. -/
def maskMove1024 : CheckedMaskMove where
  level := 5
  source := 1601007
  destination := 114167
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1025. -/
def maskMove1025 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1026. -/
def maskMove1026 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1027. -/
def maskMove1027 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1028. -/
def maskMove1028 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1029. -/
def maskMove1029 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1030. -/
def maskMove1030 : CheckedMaskMove where
  level := 5
  source := 1601023
  destination := 122623
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1031. -/
def maskMove1031 : CheckedMaskMove where
  level := 5
  source := 1601503
  destination := 122751
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1032. -/
def maskMove1032 : CheckedMaskMove where
  level := 5
  source := 1601535
  destination := 122879
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1033. -/
def maskMove1033 : CheckedMaskMove where
  level := 5
  source := 1601535
  destination := 122879
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1034. -/
def maskMove1034 : CheckedMaskMove where
  level := 5
  source := 1601535
  destination := 122879
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1035. -/
def maskMove1035 : CheckedMaskMove where
  level := 5
  source := 1601535
  destination := 122879
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1036. -/
def maskMove1036 : CheckedMaskMove where
  level := 5
  source := 1649103
  destination := 376056
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1037. -/
def maskMove1037 : CheckedMaskMove where
  level := 5
  source := 1649103
  destination := 376056
  witness := ⟨#[4, 5, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1038. -/
def maskMove1038 : CheckedMaskMove where
  level := 5
  source := 1649103
  destination := 376056
  witness := ⟨#[5, 4, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1039. -/
def maskMove1039 : CheckedMaskMove where
  level := 5
  source := 1649119
  destination := 376058
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1040. -/
def maskMove1040 : CheckedMaskMove where
  level := 5
  source := 1649119
  destination := 376058
  witness := ⟨#[2, 3, 5, 4, 1, 0, 6], #[5, 4, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1041. -/
def maskMove1041 : CheckedMaskMove where
  level := 5
  source := 1649135
  destination := 380731
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1042. -/
def maskMove1042 : CheckedMaskMove where
  level := 5
  source := 1649135
  destination := 380731
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1043. -/
def maskMove1043 : CheckedMaskMove where
  level := 5
  source := 1649151
  destination := 380735
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1044. -/
def maskMove1044 : CheckedMaskMove where
  level := 5
  source := 1649151
  destination := 380735
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1045. -/
def maskMove1045 : CheckedMaskMove where
  level := 5
  source := 1649151
  destination := 380735
  witness := ⟨#[0, 3, 4, 5, 2, 1, 6], #[0, 5, 4, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1046. -/
def maskMove1046 : CheckedMaskMove where
  level := 5
  source := 1649151
  destination := 380735
  witness := ⟨#[0, 3, 5, 4, 2, 1, 6], #[0, 5, 4, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1047. -/
def maskMove1047 : CheckedMaskMove where
  level := 5
  source := 1649631
  destination := 376062
  witness := ⟨#[2, 3, 4, 5, 1, 0, 6], #[5, 4, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1048. -/
def maskMove1048 : CheckedMaskMove where
  level := 5
  source := 1649631
  destination := 376062
  witness := ⟨#[3, 2, 4, 5, 1, 0, 6], #[5, 4, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1049. -/
def maskMove1049 : CheckedMaskMove where
  level := 5
  source := 1649663
  destination := 380863
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1050. -/
def maskMove1050 : CheckedMaskMove where
  level := 5
  source := 1649663
  destination := 380863
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1051. -/
def maskMove1051 : CheckedMaskMove where
  level := 5
  source := 1649663
  destination := 380863
  witness := ⟨#[0, 3, 4, 5, 2, 1, 6], #[0, 5, 4, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1052. -/
def maskMove1052 : CheckedMaskMove where
  level := 5
  source := 1649663
  destination := 380863
  witness := ⟨#[0, 3, 5, 4, 2, 1, 6], #[0, 5, 4, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1053. -/
def maskMove1053 : CheckedMaskMove where
  level := 5
  source := 1650127
  destination := 380731
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1054. -/
def maskMove1054 : CheckedMaskMove where
  level := 5
  source := 1650127
  destination := 380731
  witness := ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1055. -/
def maskMove1055 : CheckedMaskMove where
  level := 5
  source := 1650143
  destination := 380797
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1056. -/
def maskMove1056 : CheckedMaskMove where
  level := 5
  source := 1650143
  destination := 380797
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1057. -/
def maskMove1057 : CheckedMaskMove where
  level := 5
  source := 1650159
  destination := 380795
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1058. -/
def maskMove1058 : CheckedMaskMove where
  level := 5
  source := 1650159
  destination := 380795
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1059. -/
def maskMove1059 : CheckedMaskMove where
  level := 5
  source := 1650159
  destination := 380795
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1060. -/
def maskMove1060 : CheckedMaskMove where
  level := 5
  source := 1650175
  destination := 380799
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1061. -/
def maskMove1061 : CheckedMaskMove where
  level := 5
  source := 1650175
  destination := 380799
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1062. -/
def maskMove1062 : CheckedMaskMove where
  level := 5
  source := 1650655
  destination := 380863
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1063. -/
def maskMove1063 : CheckedMaskMove where
  level := 5
  source := 1650655
  destination := 380863
  witness := ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1064. -/
def maskMove1064 : CheckedMaskMove where
  level := 5
  source := 1650655
  destination := 380863
  witness := ⟨#[3, 0, 4, 5, 2, 1, 6], #[1, 5, 4, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1065. -/
def maskMove1065 : CheckedMaskMove where
  level := 5
  source := 1650687
  destination := 380927
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1066. -/
def maskMove1066 : CheckedMaskMove where
  level := 5
  source := 1650687
  destination := 380927
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1067. -/
def maskMove1067 : CheckedMaskMove where
  level := 5
  source := 1650687
  destination := 380927
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1068. -/
def maskMove1068 : CheckedMaskMove where
  level := 5
  source := 1665487
  destination := 380731
  witness := ⟨#[4, 5, 0, 1, 3, 6, 2], #[2, 3, 6, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1069. -/
def maskMove1069 : CheckedMaskMove where
  level := 5
  source := 1665487
  destination := 380731
  witness := ⟨#[5, 4, 0, 1, 3, 6, 2], #[2, 3, 6, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1070. -/
def maskMove1070 : CheckedMaskMove where
  level := 5
  source := 1665503
  destination := 384701
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1071. -/
def maskMove1071 : CheckedMaskMove where
  level := 5
  source := 1665503
  destination := 384701
  witness := ⟨#[3, 4, 0, 5, 2, 1, 6], #[2, 5, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1072. -/
def maskMove1072 : CheckedMaskMove where
  level := 5
  source := 1665519
  destination := 384501
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1073. -/
def maskMove1073 : CheckedMaskMove where
  level := 5
  source := 1665519
  destination := 384501
  witness := ⟨#[3, 4, 1, 2, 5, 6, 0], #[6, 2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1074. -/
def maskMove1074 : CheckedMaskMove where
  level := 5
  source := 1665535
  destination := 384703
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1075. -/
def maskMove1075 : CheckedMaskMove where
  level := 5
  source := 1665535
  destination := 384703
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1076. -/
def maskMove1076 : CheckedMaskMove where
  level := 5
  source := 1666015
  destination := 384957
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1077. -/
def maskMove1077 : CheckedMaskMove where
  level := 5
  source := 1666015
  destination := 384957
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1078. -/
def maskMove1078 : CheckedMaskMove where
  level := 5
  source := 1666015
  destination := 384957
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1079. -/
def maskMove1079 : CheckedMaskMove where
  level := 5
  source := 1666015
  destination := 384957
  witness := ⟨#[3, 4, 0, 5, 2, 1, 6], #[2, 5, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1080. -/
def maskMove1080 : CheckedMaskMove where
  level := 5
  source := 1666015
  destination := 384957
  witness := ⟨#[3, 4, 1, 5, 2, 0, 6], #[5, 2, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1081. -/
def maskMove1081 : CheckedMaskMove where
  level := 5
  source := 1666047
  destination := 384959
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1082. -/
def maskMove1082 : CheckedMaskMove where
  level := 5
  source := 1666047
  destination := 384959
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1083. -/
def maskMove1083 : CheckedMaskMove where
  level := 5
  source := 1666511
  destination := 384501
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1084. -/
def maskMove1084 : CheckedMaskMove where
  level := 5
  source := 1666511
  destination := 384501
  witness := ⟨#[4, 3, 1, 2, 5, 6, 0], #[6, 2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1085. -/
def maskMove1085 : CheckedMaskMove where
  level := 5
  source := 1666527
  destination := 384765
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1086. -/
def maskMove1086 : CheckedMaskMove where
  level := 5
  source := 1666543
  destination := 384503
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1087. -/
def maskMove1087 : CheckedMaskMove where
  level := 5
  source := 1666543
  destination := 384503
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1088. -/
def maskMove1088 : CheckedMaskMove where
  level := 5
  source := 1666559
  destination := 384767
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1089. -/
def maskMove1089 : CheckedMaskMove where
  level := 5
  source := 1666559
  destination := 384767
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1090. -/
def maskMove1090 : CheckedMaskMove where
  level := 5
  source := 1667039
  destination := 384959
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1091. -/
def maskMove1091 : CheckedMaskMove where
  level := 5
  source := 1667039
  destination := 384959
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1092. -/
def maskMove1092 : CheckedMaskMove where
  level := 5
  source := 1667071
  destination := 385023
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1093. -/
def maskMove1093 : CheckedMaskMove where
  level := 5
  source := 1667071
  destination := 385023
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1094. -/
def maskMove1094 : CheckedMaskMove where
  level := 5
  source := 1667071
  destination := 385023
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1095. -/
def maskMove1095 : CheckedMaskMove where
  level := 5
  source := 1667071
  destination := 385023
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1096. -/
def maskMove1096 : CheckedMaskMove where
  level := 5
  source := 1706463
  destination := 48830
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1097. -/
def maskMove1097 : CheckedMaskMove where
  level := 5
  source := 1706495
  destination := 48831
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1098. -/
def maskMove1098 : CheckedMaskMove where
  level := 5
  source := 1706975
  destination := 61373
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1099. -/
def maskMove1099 : CheckedMaskMove where
  level := 5
  source := 1706975
  destination := 61373
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1100. -/
def maskMove1100 : CheckedMaskMove where
  level := 5
  source := 1707007
  destination := 61375
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1101. -/
def maskMove1101 : CheckedMaskMove where
  level := 5
  source := 1707487
  destination := 48894
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1102. -/
def maskMove1102 : CheckedMaskMove where
  level := 5
  source := 1707519
  destination := 48895
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1103. -/
def maskMove1103 : CheckedMaskMove where
  level := 5
  source := 1707999
  destination := 61375
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1104. -/
def maskMove1104 : CheckedMaskMove where
  level := 5
  source := 1708031
  destination := 61439
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1105. -/
def maskMove1105 : CheckedMaskMove where
  level := 5
  source := 1708031
  destination := 61439
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1106. -/
def maskMove1106 : CheckedMaskMove where
  level := 5
  source := 1714639
  destination := 114168
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1107. -/
def maskMove1107 : CheckedMaskMove where
  level := 5
  source := 1714639
  destination := 114168
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1108. -/
def maskMove1108 : CheckedMaskMove where
  level := 5
  source := 1714655
  destination := 122686
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1109. -/
def maskMove1109 : CheckedMaskMove where
  level := 5
  source := 1714655
  destination := 122686
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1110. -/
def maskMove1110 : CheckedMaskMove where
  level := 5
  source := 1714671
  destination := 114170
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1111. -/
def maskMove1111 : CheckedMaskMove where
  level := 5
  source := 1714687
  destination := 122687
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1112. -/
def maskMove1112 : CheckedMaskMove where
  level := 5
  source := 1714687
  destination := 122687
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1113. -/
def maskMove1113 : CheckedMaskMove where
  level := 5
  source := 1715167
  destination := 128957
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1114. -/
def maskMove1114 : CheckedMaskMove where
  level := 5
  source := 1715167
  destination := 128957
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1115. -/
def maskMove1115 : CheckedMaskMove where
  level := 5
  source := 1715167
  destination := 128957
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1116. -/
def maskMove1116 : CheckedMaskMove where
  level := 5
  source := 1715167
  destination := 128957
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1117. -/
def maskMove1117 : CheckedMaskMove where
  level := 5
  source := 1715199
  destination := 128959
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1118. -/
def maskMove1118 : CheckedMaskMove where
  level := 5
  source := 1715199
  destination := 128959
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1119. -/
def maskMove1119 : CheckedMaskMove where
  level := 5
  source := 1715663
  destination := 114170
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1120. -/
def maskMove1120 : CheckedMaskMove where
  level := 5
  source := 1715679
  destination := 122750
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1121. -/
def maskMove1121 : CheckedMaskMove where
  level := 5
  source := 1715695
  destination := 114174
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1122. -/
def maskMove1122 : CheckedMaskMove where
  level := 5
  source := 1715695
  destination := 114174
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1123. -/
def maskMove1123 : CheckedMaskMove where
  level := 5
  source := 1715711
  destination := 122751
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1124. -/
def maskMove1124 : CheckedMaskMove where
  level := 5
  source := 1716191
  destination := 128959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1125. -/
def maskMove1125 : CheckedMaskMove where
  level := 5
  source := 1716191
  destination := 128959
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1126. -/
def maskMove1126 : CheckedMaskMove where
  level := 5
  source := 1716223
  destination := 129023
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1127. -/
def maskMove1127 : CheckedMaskMove where
  level := 5
  source := 1716223
  destination := 129023
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1128. -/
def maskMove1128 : CheckedMaskMove where
  level := 5
  source := 1716223
  destination := 129023
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1129. -/
def maskMove1129 : CheckedMaskMove where
  level := 5
  source := 1716223
  destination := 129023
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1130. -/
def maskMove1130 : CheckedMaskMove where
  level := 5
  source := 1722847
  destination := 49086
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1131. -/
def maskMove1131 : CheckedMaskMove where
  level := 5
  source := 1722847
  destination := 49086
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1132. -/
def maskMove1132 : CheckedMaskMove where
  level := 5
  source := 1722879
  destination := 49087
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1133. -/
def maskMove1133 : CheckedMaskMove where
  level := 5
  source := 1722879
  destination := 49087
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1134. -/
def maskMove1134 : CheckedMaskMove where
  level := 5
  source := 1723359
  destination := 65469
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1135. -/
def maskMove1135 : CheckedMaskMove where
  level := 5
  source := 1723359
  destination := 65469
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1136. -/
def maskMove1136 : CheckedMaskMove where
  level := 5
  source := 1723359
  destination := 65469
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1137. -/
def maskMove1137 : CheckedMaskMove where
  level := 5
  source := 1723359
  destination := 65469
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1138. -/
def maskMove1138 : CheckedMaskMove where
  level := 5
  source := 1723391
  destination := 65471
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1139. -/
def maskMove1139 : CheckedMaskMove where
  level := 5
  source := 1723391
  destination := 65471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1140. -/
def maskMove1140 : CheckedMaskMove where
  level := 5
  source := 1723391
  destination := 65471
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1141. -/
def maskMove1141 : CheckedMaskMove where
  level := 5
  source := 1723391
  destination := 65471
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1142. -/
def maskMove1142 : CheckedMaskMove where
  level := 5
  source := 1723871
  destination := 49150
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1143. -/
def maskMove1143 : CheckedMaskMove where
  level := 5
  source := 1723871
  destination := 49150
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1144. -/
def maskMove1144 : CheckedMaskMove where
  level := 5
  source := 1723871
  destination := 49150
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1145. -/
def maskMove1145 : CheckedMaskMove where
  level := 5
  source := 1723871
  destination := 49150
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1146. -/
def maskMove1146 : CheckedMaskMove where
  level := 5
  source := 1723903
  destination := 49151
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1147. -/
def maskMove1147 : CheckedMaskMove where
  level := 5
  source := 1723903
  destination := 49151
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1148. -/
def maskMove1148 : CheckedMaskMove where
  level := 5
  source := 1723903
  destination := 49151
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1149. -/
def maskMove1149 : CheckedMaskMove where
  level := 5
  source := 1723903
  destination := 49151
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1150. -/
def maskMove1150 : CheckedMaskMove where
  level := 5
  source := 1724383
  destination := 65471
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1151. -/
def maskMove1151 : CheckedMaskMove where
  level := 5
  source := 1724383
  destination := 65471
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0008
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0009


/-- The checked mask and mark relabeling witness at position 1152. -/
def maskMove1152 : CheckedMaskMove where
  level := 5
  source := 1724383
  destination := 65471
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1153. -/
def maskMove1153 : CheckedMaskMove where
  level := 5
  source := 1724383
  destination := 65471
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1154. -/
def maskMove1154 : CheckedMaskMove where
  level := 5
  source := 1724383
  destination := 65471
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1155. -/
def maskMove1155 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1156. -/
def maskMove1156 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1157. -/
def maskMove1157 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1158. -/
def maskMove1158 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1159. -/
def maskMove1159 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1160. -/
def maskMove1160 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1161. -/
def maskMove1161 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1162. -/
def maskMove1162 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1163. -/
def maskMove1163 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1164. -/
def maskMove1164 : CheckedMaskMove where
  level := 5
  source := 1724415
  destination := 65535
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1165. -/
def maskMove1165 : CheckedMaskMove where
  level := 5
  source := 1731023
  destination := 114169
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1166. -/
def maskMove1166 : CheckedMaskMove where
  level := 5
  source := 1731023
  destination := 114169
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1167. -/
def maskMove1167 : CheckedMaskMove where
  level := 5
  source := 1731039
  destination := 122750
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1168. -/
def maskMove1168 : CheckedMaskMove where
  level := 5
  source := 1731055
  destination := 114171
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1169. -/
def maskMove1169 : CheckedMaskMove where
  level := 5
  source := 1731071
  destination := 122751
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1170. -/
def maskMove1170 : CheckedMaskMove where
  level := 5
  source := 1731551
  destination := 131005
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1171. -/
def maskMove1171 : CheckedMaskMove where
  level := 5
  source := 1731551
  destination := 131005
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1172. -/
def maskMove1172 : CheckedMaskMove where
  level := 5
  source := 1731551
  destination := 131005
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1173. -/
def maskMove1173 : CheckedMaskMove where
  level := 5
  source := 1731551
  destination := 131005
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1174. -/
def maskMove1174 : CheckedMaskMove where
  level := 5
  source := 1731583
  destination := 131007
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1175. -/
def maskMove1175 : CheckedMaskMove where
  level := 5
  source := 1731583
  destination := 131007
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1176. -/
def maskMove1176 : CheckedMaskMove where
  level := 5
  source := 1731583
  destination := 131007
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1177. -/
def maskMove1177 : CheckedMaskMove where
  level := 5
  source := 1731583
  destination := 131007
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1178. -/
def maskMove1178 : CheckedMaskMove where
  level := 5
  source := 1732047
  destination := 114171
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1179. -/
def maskMove1179 : CheckedMaskMove where
  level := 5
  source := 1732063
  destination := 122878
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1180. -/
def maskMove1180 : CheckedMaskMove where
  level := 5
  source := 1732063
  destination := 122878
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1181. -/
def maskMove1181 : CheckedMaskMove where
  level := 5
  source := 1732063
  destination := 122878
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1182. -/
def maskMove1182 : CheckedMaskMove where
  level := 5
  source := 1732063
  destination := 122878
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1183. -/
def maskMove1183 : CheckedMaskMove where
  level := 5
  source := 1732079
  destination := 114175
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1184. -/
def maskMove1184 : CheckedMaskMove where
  level := 5
  source := 1732079
  destination := 114175
  witness := ⟨#[3, 2, 1, 4, 5, 6, 0], #[6, 2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1185. -/
def maskMove1185 : CheckedMaskMove where
  level := 5
  source := 1732095
  destination := 122879
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1186. -/
def maskMove1186 : CheckedMaskMove where
  level := 5
  source := 1732095
  destination := 122879
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1187. -/
def maskMove1187 : CheckedMaskMove where
  level := 5
  source := 1732095
  destination := 122879
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1188. -/
def maskMove1188 : CheckedMaskMove where
  level := 5
  source := 1732095
  destination := 122879
  witness := ⟨#[1, 3, 2, 4, 5, 6, 0], #[6, 0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1189. -/
def maskMove1189 : CheckedMaskMove where
  level := 5
  source := 1732575
  destination := 131007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1190. -/
def maskMove1190 : CheckedMaskMove where
  level := 5
  source := 1732575
  destination := 131007
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1191. -/
def maskMove1191 : CheckedMaskMove where
  level := 5
  source := 1732575
  destination := 131007
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1192. -/
def maskMove1192 : CheckedMaskMove where
  level := 5
  source := 1732575
  destination := 131007
  witness := ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1193. -/
def maskMove1193 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1194. -/
def maskMove1194 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1195. -/
def maskMove1195 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1196. -/
def maskMove1196 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1197. -/
def maskMove1197 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1198. -/
def maskMove1198 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1199. -/
def maskMove1199 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1200. -/
def maskMove1200 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1201. -/
def maskMove1201 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1202. -/
def maskMove1202 : CheckedMaskMove where
  level := 5
  source := 1732607
  destination := 131071
  witness := ⟨#[2, 1, 3, 5, 6, 4, 0], #[6, 1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1203. -/
def maskMove1203 : CheckedMaskMove where
  level := 5
  source := 1780175
  destination := 380731
  witness := ⟨#[4, 5, 1, 0, 3, 6, 2], #[3, 2, 6, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1204. -/
def maskMove1204 : CheckedMaskMove where
  level := 5
  source := 1780175
  destination := 380731
  witness := ⟨#[5, 4, 1, 0, 3, 6, 2], #[3, 2, 6, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1205. -/
def maskMove1205 : CheckedMaskMove where
  level := 5
  source := 1780191
  destination := 384701
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1206. -/
def maskMove1206 : CheckedMaskMove where
  level := 5
  source := 1780191
  destination := 384701
  witness := ⟨#[3, 4, 5, 0, 2, 1, 6], #[3, 5, 4, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1207. -/
def maskMove1207 : CheckedMaskMove where
  level := 5
  source := 1780207
  destination := 384501
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1208. -/
def maskMove1208 : CheckedMaskMove where
  level := 5
  source := 1780207
  destination := 384501
  witness := ⟨#[3, 4, 2, 1, 5, 6, 0], #[6, 3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1209. -/
def maskMove1209 : CheckedMaskMove where
  level := 5
  source := 1780223
  destination := 384703
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1210. -/
def maskMove1210 : CheckedMaskMove where
  level := 5
  source := 1780223
  destination := 384703
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1211. -/
def maskMove1211 : CheckedMaskMove where
  level := 5
  source := 1780703
  destination := 384957
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1212. -/
def maskMove1212 : CheckedMaskMove where
  level := 5
  source := 1780703
  destination := 384957
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1213. -/
def maskMove1213 : CheckedMaskMove where
  level := 5
  source := 1780703
  destination := 384957
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1214. -/
def maskMove1214 : CheckedMaskMove where
  level := 5
  source := 1780703
  destination := 384957
  witness := ⟨#[3, 4, 5, 0, 2, 1, 6], #[3, 5, 4, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1215. -/
def maskMove1215 : CheckedMaskMove where
  level := 5
  source := 1780703
  destination := 384957
  witness := ⟨#[3, 4, 5, 1, 2, 0, 6], #[5, 3, 4, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1216. -/
def maskMove1216 : CheckedMaskMove where
  level := 5
  source := 1780735
  destination := 384959
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1217. -/
def maskMove1217 : CheckedMaskMove where
  level := 5
  source := 1780735
  destination := 384959
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1218. -/
def maskMove1218 : CheckedMaskMove where
  level := 5
  source := 1781199
  destination := 384501
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1219. -/
def maskMove1219 : CheckedMaskMove where
  level := 5
  source := 1781199
  destination := 384501
  witness := ⟨#[4, 3, 2, 1, 5, 6, 0], #[6, 3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1220. -/
def maskMove1220 : CheckedMaskMove where
  level := 5
  source := 1781215
  destination := 384765
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1221. -/
def maskMove1221 : CheckedMaskMove where
  level := 5
  source := 1781231
  destination := 384503
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1222. -/
def maskMove1222 : CheckedMaskMove where
  level := 5
  source := 1781231
  destination := 384503
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1223. -/
def maskMove1223 : CheckedMaskMove where
  level := 5
  source := 1781247
  destination := 384767
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1224. -/
def maskMove1224 : CheckedMaskMove where
  level := 5
  source := 1781247
  destination := 384767
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1225. -/
def maskMove1225 : CheckedMaskMove where
  level := 5
  source := 1781727
  destination := 384959
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1226. -/
def maskMove1226 : CheckedMaskMove where
  level := 5
  source := 1781759
  destination := 385023
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1227. -/
def maskMove1227 : CheckedMaskMove where
  level := 5
  source := 1781759
  destination := 385023
  witness := ⟨#[0, 1, 5, 4, 6, 3, 2], #[0, 1, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1228. -/
def maskMove1228 : CheckedMaskMove where
  level := 5
  source := 1781759
  destination := 385023
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1229. -/
def maskMove1229 : CheckedMaskMove where
  level := 5
  source := 1796559
  destination := 380795
  witness := ⟨#[4, 5, 0, 1, 3, 6, 2], #[2, 3, 6, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1230. -/
def maskMove1230 : CheckedMaskMove where
  level := 5
  source := 1796559
  destination := 380795
  witness := ⟨#[4, 5, 1, 0, 3, 6, 2], #[3, 2, 6, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1231. -/
def maskMove1231 : CheckedMaskMove where
  level := 5
  source := 1796559
  destination := 380795
  witness := ⟨#[5, 4, 0, 1, 3, 6, 2], #[2, 3, 6, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1232. -/
def maskMove1232 : CheckedMaskMove where
  level := 5
  source := 1796575
  destination := 384958
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1233. -/
def maskMove1233 : CheckedMaskMove where
  level := 5
  source := 1796575
  destination := 384958
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1234. -/
def maskMove1234 : CheckedMaskMove where
  level := 5
  source := 1796591
  destination := 384503
  witness := ⟨#[3, 4, 1, 2, 5, 6, 0], #[6, 2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1235. -/
def maskMove1235 : CheckedMaskMove where
  level := 5
  source := 1796591
  destination := 384503
  witness := ⟨#[3, 4, 2, 1, 5, 6, 0], #[6, 3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1236. -/
def maskMove1236 : CheckedMaskMove where
  level := 5
  source := 1796607
  destination := 384959
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1237. -/
def maskMove1237 : CheckedMaskMove where
  level := 5
  source := 1796607
  destination := 384959
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1238. -/
def maskMove1238 : CheckedMaskMove where
  level := 5
  source := 1797087
  destination := 393149
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1239. -/
def maskMove1239 : CheckedMaskMove where
  level := 5
  source := 1797087
  destination := 393149
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1240. -/
def maskMove1240 : CheckedMaskMove where
  level := 5
  source := 1797087
  destination := 393149
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1241. -/
def maskMove1241 : CheckedMaskMove where
  level := 5
  source := 1797087
  destination := 393149
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1242. -/
def maskMove1242 : CheckedMaskMove where
  level := 5
  source := 1797087
  destination := 393149
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1243. -/
def maskMove1243 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1244. -/
def maskMove1244 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1245. -/
def maskMove1245 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1246. -/
def maskMove1246 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1247. -/
def maskMove1247 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1248. -/
def maskMove1248 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1249. -/
def maskMove1249 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1250. -/
def maskMove1250 : CheckedMaskMove where
  level := 5
  source := 1797119
  destination := 393151
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1251. -/
def maskMove1251 : CheckedMaskMove where
  level := 5
  source := 1797583
  destination := 384503
  witness := ⟨#[4, 3, 1, 2, 5, 6, 0], #[6, 2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1252. -/
def maskMove1252 : CheckedMaskMove where
  level := 5
  source := 1797583
  destination := 384503
  witness := ⟨#[4, 3, 2, 1, 5, 6, 0], #[6, 3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1253. -/
def maskMove1253 : CheckedMaskMove where
  level := 5
  source := 1797599
  destination := 385022
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1254. -/
def maskMove1254 : CheckedMaskMove where
  level := 5
  source := 1797599
  destination := 385022
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1255. -/
def maskMove1255 : CheckedMaskMove where
  level := 5
  source := 1797599
  destination := 385022
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1256. -/
def maskMove1256 : CheckedMaskMove where
  level := 5
  source := 1797599
  destination := 385022
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1257. -/
def maskMove1257 : CheckedMaskMove where
  level := 5
  source := 1797615
  destination := 384511
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1258. -/
def maskMove1258 : CheckedMaskMove where
  level := 5
  source := 1797615
  destination := 384511
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1259. -/
def maskMove1259 : CheckedMaskMove where
  level := 5
  source := 1797615
  destination := 384511
  witness := ⟨#[3, 4, 1, 2, 5, 6, 0], #[6, 2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1260. -/
def maskMove1260 : CheckedMaskMove where
  level := 5
  source := 1797615
  destination := 384511
  witness := ⟨#[3, 4, 2, 1, 5, 6, 0], #[6, 3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1261. -/
def maskMove1261 : CheckedMaskMove where
  level := 5
  source := 1797631
  destination := 385023
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1262. -/
def maskMove1262 : CheckedMaskMove where
  level := 5
  source := 1797631
  destination := 385023
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1263. -/
def maskMove1263 : CheckedMaskMove where
  level := 5
  source := 1797631
  destination := 385023
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1264. -/
def maskMove1264 : CheckedMaskMove where
  level := 5
  source := 1797631
  destination := 385023
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1265. -/
def maskMove1265 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1266. -/
def maskMove1266 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1267. -/
def maskMove1267 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1268. -/
def maskMove1268 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1269. -/
def maskMove1269 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1270. -/
def maskMove1270 : CheckedMaskMove where
  level := 5
  source := 1798111
  destination := 393151
  witness := ⟨#[2, 0, 4, 5, 6, 3, 1], #[1, 6, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1271. -/
def maskMove1271 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1272. -/
def maskMove1272 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1273. -/
def maskMove1273 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1274. -/
def maskMove1274 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1275. -/
def maskMove1275 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1276. -/
def maskMove1276 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1277. -/
def maskMove1277 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1278. -/
def maskMove1278 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1279. -/
def maskMove1279 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0009
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010


/-- The checked mask and mark relabeling witness at position 1280. -/
def maskMove1280 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1281. -/
def maskMove1281 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1282. -/
def maskMove1282 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1283. -/
def maskMove1283 : CheckedMaskMove where
  level := 5
  source := 1798143
  destination := 393215
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1284. -/
def maskMove1284 : CheckedMaskMove where
  level := 5
  source := 1837519
  destination := 375847
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1285. -/
def maskMove1285 : CheckedMaskMove where
  level := 5
  source := 1837519
  destination := 375847
  witness := ⟨#[2, 3, 4, 5, 0, 6, 1], #[4, 6, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1286. -/
def maskMove1286 : CheckedMaskMove where
  level := 5
  source := 1837519
  destination := 375847
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1287. -/
def maskMove1287 : CheckedMaskMove where
  level := 5
  source := 1837551
  destination := 375911
  witness := ⟨#[2, 3, 4, 5, 0, 6, 1], #[4, 6, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1288. -/
def maskMove1288 : CheckedMaskMove where
  level := 5
  source := 1837567
  destination := 378111
  witness := ⟨#[0, 1, 2, 6, 3, 4, 5], #[0, 1, 2, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1289. -/
def maskMove1289 : CheckedMaskMove where
  level := 5
  source := 1837567
  destination := 378111
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1290. -/
def maskMove1290 : CheckedMaskMove where
  level := 5
  source := 1837567
  destination := 378111
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1291. -/
def maskMove1291 : CheckedMaskMove where
  level := 5
  source := 1837567
  destination := 378111
  witness := ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1292. -/
def maskMove1292 : CheckedMaskMove where
  level := 5
  source := 1838543
  destination := 375911
  witness := ⟨#[3, 2, 4, 5, 0, 6, 1], #[4, 6, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1293. -/
def maskMove1293 : CheckedMaskMove where
  level := 5
  source := 1838543
  destination := 375911
  witness := ⟨#[3, 2, 5, 4, 0, 6, 1], #[4, 6, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1294. -/
def maskMove1294 : CheckedMaskMove where
  level := 5
  source := 1838559
  destination := 378359
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1295. -/
def maskMove1295 : CheckedMaskMove where
  level := 5
  source := 1838559
  destination := 378359
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1296. -/
def maskMove1296 : CheckedMaskMove where
  level := 5
  source := 1838559
  destination := 378359
  witness := ⟨#[1, 0, 2, 6, 3, 4, 5], #[1, 0, 2, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1297. -/
def maskMove1297 : CheckedMaskMove where
  level := 5
  source := 1838575
  destination := 376039
  witness := ⟨#[2, 3, 4, 5, 0, 6, 1], #[4, 6, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1298. -/
def maskMove1298 : CheckedMaskMove where
  level := 5
  source := 1838575
  destination := 376039
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1299. -/
def maskMove1299 : CheckedMaskMove where
  level := 5
  source := 1838575
  destination := 376039
  witness := ⟨#[3, 2, 4, 5, 0, 6, 1], #[4, 6, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1300. -/
def maskMove1300 : CheckedMaskMove where
  level := 5
  source := 1838575
  destination := 376039
  witness := ⟨#[3, 2, 4, 5, 1, 6, 0], #[6, 4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1301. -/
def maskMove1301 : CheckedMaskMove where
  level := 5
  source := 1838591
  destination := 378367
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1302. -/
def maskMove1302 : CheckedMaskMove where
  level := 5
  source := 1838591
  destination := 378367
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1303. -/
def maskMove1303 : CheckedMaskMove where
  level := 5
  source := 1838591
  destination := 378367
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1304. -/
def maskMove1304 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 3, 4, 5], #[0, 1, 2, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1305. -/
def maskMove1305 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1306. -/
def maskMove1306 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 4, 3, 5], #[0, 1, 2, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1307. -/
def maskMove1307 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1308. -/
def maskMove1308 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 5, 3, 4], #[0, 1, 2, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1309. -/
def maskMove1309 : CheckedMaskMove where
  level := 5
  source := 1839103
  destination := 378879
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1310. -/
def maskMove1310 : CheckedMaskMove where
  level := 5
  source := 1853903
  destination := 375917
  witness := ⟨#[3, 4, 2, 5, 0, 6, 1], #[4, 6, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1311. -/
def maskMove1311 : CheckedMaskMove where
  level := 5
  source := 1853903
  destination := 375917
  witness := ⟨#[4, 3, 2, 5, 0, 6, 1], #[4, 6, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1312. -/
def maskMove1312 : CheckedMaskMove where
  level := 5
  source := 1853919
  destination := 380279
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1313. -/
def maskMove1313 : CheckedMaskMove where
  level := 5
  source := 1853935
  destination := 376043
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1314. -/
def maskMove1314 : CheckedMaskMove where
  level := 5
  source := 1853935
  destination := 376043
  witness := ⟨#[2, 4, 3, 5, 0, 6, 1], #[4, 6, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1315. -/
def maskMove1315 : CheckedMaskMove where
  level := 5
  source := 1853951
  destination := 380287
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1316. -/
def maskMove1316 : CheckedMaskMove where
  level := 5
  source := 1853951
  destination := 380287
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1317. -/
def maskMove1317 : CheckedMaskMove where
  level := 5
  source := 1853951
  destination := 380287
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1318. -/
def maskMove1318 : CheckedMaskMove where
  level := 5
  source := 1853951
  destination := 380287
  witness := ⟨#[0, 4, 3, 5, 1, 6, 2], #[0, 4, 6, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1319. -/
def maskMove1319 : CheckedMaskMove where
  level := 5
  source := 1854431
  destination := 380795
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1320. -/
def maskMove1320 : CheckedMaskMove where
  level := 5
  source := 1854431
  destination := 380795
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1321. -/
def maskMove1321 : CheckedMaskMove where
  level := 5
  source := 1854431
  destination := 380795
  witness := ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1322. -/
def maskMove1322 : CheckedMaskMove where
  level := 5
  source := 1854431
  destination := 380795
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1323. -/
def maskMove1323 : CheckedMaskMove where
  level := 5
  source := 1854463
  destination := 380799
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1324. -/
def maskMove1324 : CheckedMaskMove where
  level := 5
  source := 1854463
  destination := 380799
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1325. -/
def maskMove1325 : CheckedMaskMove where
  level := 5
  source := 1854927
  destination := 376043
  witness := ⟨#[3, 2, 4, 5, 1, 6, 0], #[6, 4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1326. -/
def maskMove1326 : CheckedMaskMove where
  level := 5
  source := 1854927
  destination := 376043
  witness := ⟨#[4, 2, 3, 5, 0, 6, 1], #[4, 6, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1327. -/
def maskMove1327 : CheckedMaskMove where
  level := 5
  source := 1854943
  destination := 380411
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1328. -/
def maskMove1328 : CheckedMaskMove where
  level := 5
  source := 1854959
  destination := 376047
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1329. -/
def maskMove1329 : CheckedMaskMove where
  level := 5
  source := 1854959
  destination := 376047
  witness := ⟨#[3, 2, 4, 5, 1, 6, 0], #[6, 4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1330. -/
def maskMove1330 : CheckedMaskMove where
  level := 5
  source := 1854975
  destination := 380415
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1331. -/
def maskMove1331 : CheckedMaskMove where
  level := 5
  source := 1854975
  destination := 380415
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1332. -/
def maskMove1332 : CheckedMaskMove where
  level := 5
  source := 1855455
  destination := 380799
  witness := ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1333. -/
def maskMove1333 : CheckedMaskMove where
  level := 5
  source := 1855455
  destination := 380799
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1334. -/
def maskMove1334 : CheckedMaskMove where
  level := 5
  source := 1855487
  destination := 380927
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1335. -/
def maskMove1335 : CheckedMaskMove where
  level := 5
  source := 1855487
  destination := 380927
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1336. -/
def maskMove1336 : CheckedMaskMove where
  level := 5
  source := 1855487
  destination := 380927
  witness := ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1337. -/
def maskMove1337 : CheckedMaskMove where
  level := 5
  source := 1855487
  destination := 380927
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1338. -/
def maskMove1338 : CheckedMaskMove where
  level := 5
  source := 1862095
  destination := 378366
  witness := ⟨#[3, 4, 0, 5, 1, 2, 6], #[2, 4, 5, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1339. -/
def maskMove1339 : CheckedMaskMove where
  level := 5
  source := 1862095
  destination := 378366
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1340. -/
def maskMove1340 : CheckedMaskMove where
  level := 5
  source := 1862095
  destination := 378366
  witness := ⟨#[4, 3, 0, 5, 1, 2, 6], #[2, 4, 5, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1341. -/
def maskMove1341 : CheckedMaskMove where
  level := 5
  source := 1862127
  destination := 380411
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1342. -/
def maskMove1342 : CheckedMaskMove where
  level := 5
  source := 1862143
  destination := 380799
  witness := ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1343. -/
def maskMove1343 : CheckedMaskMove where
  level := 5
  source := 1862143
  destination := 380799
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1344. -/
def maskMove1344 : CheckedMaskMove where
  level := 5
  source := 1863119
  destination := 380411
  witness := ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1345. -/
def maskMove1345 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1346. -/
def maskMove1346 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1347. -/
def maskMove1347 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1348. -/
def maskMove1348 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1349. -/
def maskMove1349 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[2, 0, 1, 6, 4, 3, 5], #[1, 2, 0, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1350. -/
def maskMove1350 : CheckedMaskMove where
  level := 5
  source := 1863135
  destination := 384763
  witness := ⟨#[2, 1, 0, 6, 3, 4, 5], #[2, 1, 0, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1351. -/
def maskMove1351 : CheckedMaskMove where
  level := 5
  source := 1863151
  destination := 384503
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1352. -/
def maskMove1352 : CheckedMaskMove where
  level := 5
  source := 1863151
  destination := 384503
  witness := ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1353. -/
def maskMove1353 : CheckedMaskMove where
  level := 5
  source := 1863167
  destination := 384767
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1354. -/
def maskMove1354 : CheckedMaskMove where
  level := 5
  source := 1863167
  destination := 384767
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1355. -/
def maskMove1355 : CheckedMaskMove where
  level := 5
  source := 1863679
  destination := 385023
  witness := ⟨#[0, 1, 2, 6, 5, 3, 4], #[0, 1, 2, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1356. -/
def maskMove1356 : CheckedMaskMove where
  level := 5
  source := 1863679
  destination := 385023
  witness := ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1357. -/
def maskMove1357 : CheckedMaskMove where
  level := 5
  source := 1863679
  destination := 385023
  witness := ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1358. -/
def maskMove1358 : CheckedMaskMove where
  level := 5
  source := 1863679
  destination := 385023
  witness := ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1359. -/
def maskMove1359 : CheckedMaskMove where
  level := 5
  source := 1968591
  destination := 375917
  witness := ⟨#[3, 4, 5, 2, 0, 6, 1], #[4, 6, 3, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1360. -/
def maskMove1360 : CheckedMaskMove where
  level := 5
  source := 1968591
  destination := 375917
  witness := ⟨#[4, 3, 5, 2, 0, 6, 1], #[4, 6, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1361. -/
def maskMove1361 : CheckedMaskMove where
  level := 5
  source := 1968607
  destination := 380279
  witness := ⟨#[0, 2, 6, 1, 3, 5, 4], #[0, 3, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1362. -/
def maskMove1362 : CheckedMaskMove where
  level := 5
  source := 1968623
  destination := 376043
  witness := ⟨#[2, 3, 5, 4, 1, 6, 0], #[6, 4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1363. -/
def maskMove1363 : CheckedMaskMove where
  level := 5
  source := 1968623
  destination := 376043
  witness := ⟨#[2, 4, 5, 3, 0, 6, 1], #[4, 6, 0, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1364. -/
def maskMove1364 : CheckedMaskMove where
  level := 5
  source := 1968639
  destination := 380287
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1365. -/
def maskMove1365 : CheckedMaskMove where
  level := 5
  source := 1968639
  destination := 380287
  witness := ⟨#[0, 2, 6, 1, 3, 5, 4], #[0, 3, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1366. -/
def maskMove1366 : CheckedMaskMove where
  level := 5
  source := 1968639
  destination := 380287
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1367. -/
def maskMove1367 : CheckedMaskMove where
  level := 5
  source := 1968639
  destination := 380287
  witness := ⟨#[0, 4, 5, 3, 1, 6, 2], #[0, 4, 6, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1368. -/
def maskMove1368 : CheckedMaskMove where
  level := 5
  source := 1969119
  destination := 380795
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1369. -/
def maskMove1369 : CheckedMaskMove where
  level := 5
  source := 1969119
  destination := 380795
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1370. -/
def maskMove1370 : CheckedMaskMove where
  level := 5
  source := 1969151
  destination := 380799
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1371. -/
def maskMove1371 : CheckedMaskMove where
  level := 5
  source := 1969615
  destination := 376043
  witness := ⟨#[3, 2, 5, 4, 1, 6, 0], #[6, 4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1372. -/
def maskMove1372 : CheckedMaskMove where
  level := 5
  source := 1969615
  destination := 376043
  witness := ⟨#[4, 2, 5, 3, 0, 6, 1], #[4, 6, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1373. -/
def maskMove1373 : CheckedMaskMove where
  level := 5
  source := 1969631
  destination := 380411
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1374. -/
def maskMove1374 : CheckedMaskMove where
  level := 5
  source := 1969647
  destination := 376047
  witness := ⟨#[2, 3, 5, 4, 1, 6, 0], #[6, 4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1375. -/
def maskMove1375 : CheckedMaskMove where
  level := 5
  source := 1969647
  destination := 376047
  witness := ⟨#[3, 2, 5, 4, 1, 6, 0], #[6, 4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1376. -/
def maskMove1376 : CheckedMaskMove where
  level := 5
  source := 1969663
  destination := 380415
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1377. -/
def maskMove1377 : CheckedMaskMove where
  level := 5
  source := 1969663
  destination := 380415
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1378. -/
def maskMove1378 : CheckedMaskMove where
  level := 5
  source := 1970143
  destination := 380799
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1379. -/
def maskMove1379 : CheckedMaskMove where
  level := 5
  source := 1970175
  destination := 380927
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1380. -/
def maskMove1380 : CheckedMaskMove where
  level := 5
  source := 1970175
  destination := 380927
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1381. -/
def maskMove1381 : CheckedMaskMove where
  level := 5
  source := 1976783
  destination := 380796
  witness := ⟨#[4, 5, 0, 3, 1, 6, 2], #[2, 4, 6, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1382. -/
def maskMove1382 : CheckedMaskMove where
  level := 5
  source := 1976783
  destination := 380796
  witness := ⟨#[4, 5, 3, 0, 1, 2, 6], #[3, 4, 5, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1383. -/
def maskMove1383 : CheckedMaskMove where
  level := 5
  source := 1976783
  destination := 380796
  witness := ⟨#[5, 4, 3, 0, 1, 2, 6], #[3, 4, 5, 2, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1384. -/
def maskMove1384 : CheckedMaskMove where
  level := 5
  source := 1976815
  destination := 384764
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1385. -/
def maskMove1385 : CheckedMaskMove where
  level := 5
  source := 1976815
  destination := 384764
  witness := ⟨#[3, 5, 0, 4, 1, 6, 2], #[2, 4, 6, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1386. -/
def maskMove1386 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1387. -/
def maskMove1387 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 1, 5, 4, 6, 2, 3], #[0, 1, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1388. -/
def maskMove1388 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 2, 6, 3, 5, 1, 4], #[0, 5, 1, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1389. -/
def maskMove1389 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1390. -/
def maskMove1390 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1391. -/
def maskMove1391 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 4, 5, 1, 3, 2, 6], #[0, 3, 5, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1392. -/
def maskMove1392 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1393. -/
def maskMove1393 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 5, 4, 1, 2, 3, 6], #[0, 3, 4, 5, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1394. -/
def maskMove1394 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 6, 2, 3, 1, 5, 4], #[0, 4, 2, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1395. -/
def maskMove1395 : CheckedMaskMove where
  level := 5
  source := 1976831
  destination := 454463
  witness := ⟨#[0, 6, 3, 2, 1, 4, 5], #[0, 4, 3, 2, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1396. -/
def maskMove1396 : CheckedMaskMove where
  level := 5
  source := 1977807
  destination := 384764
  witness := ⟨#[4, 3, 0, 5, 2, 6, 1], #[2, 6, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1397. -/
def maskMove1397 : CheckedMaskMove where
  level := 5
  source := 1977807
  destination := 384764
  witness := ⟨#[5, 3, 0, 4, 1, 6, 2], #[2, 4, 6, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1398. -/
def maskMove1398 : CheckedMaskMove where
  level := 5
  source := 1977823
  destination := 454525
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1399. -/
def maskMove1399 : CheckedMaskMove where
  level := 5
  source := 1977823
  destination := 454525
  witness := ⟨#[1, 0, 5, 4, 6, 2, 3], #[1, 0, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1400. -/
def maskMove1400 : CheckedMaskMove where
  level := 5
  source := 1977839
  destination := 384958
  witness := ⟨#[3, 4, 1, 5, 2, 6, 0], #[6, 2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1401. -/
def maskMove1401 : CheckedMaskMove where
  level := 5
  source := 1977839
  destination := 384958
  witness := ⟨#[4, 3, 1, 5, 2, 6, 0], #[6, 2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1402. -/
def maskMove1402 : CheckedMaskMove where
  level := 5
  source := 1977855
  destination := 454527
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1403. -/
def maskMove1403 : CheckedMaskMove where
  level := 5
  source := 1977855
  destination := 454527
  witness := ⟨#[0, 2, 3, 6, 5, 4, 1], #[0, 6, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1404. -/
def maskMove1404 : CheckedMaskMove where
  level := 5
  source := 1978367
  destination := 454655
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1405. -/
def maskMove1405 : CheckedMaskMove where
  level := 5
  source := 1978367
  destination := 454655
  witness := ⟨#[0, 1, 5, 4, 6, 2, 3], #[0, 1, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1406. -/
def maskMove1406 : CheckedMaskMove where
  level := 5
  source := 1978367
  destination := 454655
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1407. -/
def maskMove1407 : CheckedMaskMove where
  level := 5
  source := 1984975
  destination := 376057
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0010
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011


/-- The checked mask and mark relabeling witness at position 1408. -/
def maskMove1408 : CheckedMaskMove where
  level := 5
  source := 1984975
  destination := 376057
  witness := ⟨#[2, 3, 5, 4, 1, 6, 0], #[6, 4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1409. -/
def maskMove1409 : CheckedMaskMove where
  level := 5
  source := 1984975
  destination := 376057
  witness := ⟨#[4, 5, 2, 3, 0, 6, 1], #[4, 6, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1410. -/
def maskMove1410 : CheckedMaskMove where
  level := 5
  source := 1984975
  destination := 376057
  witness := ⟨#[5, 4, 2, 3, 0, 6, 1], #[4, 6, 2, 3, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1411. -/
def maskMove1411 : CheckedMaskMove where
  level := 5
  source := 1984991
  destination := 380798
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1412. -/
def maskMove1412 : CheckedMaskMove where
  level := 5
  source := 1984991
  destination := 380798
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1413. -/
def maskMove1413 : CheckedMaskMove where
  level := 5
  source := 1985007
  destination := 376059
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1414. -/
def maskMove1414 : CheckedMaskMove where
  level := 5
  source := 1985007
  destination := 376059
  witness := ⟨#[2, 3, 5, 4, 1, 6, 0], #[6, 4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1415. -/
def maskMove1415 : CheckedMaskMove where
  level := 5
  source := 1985023
  destination := 380799
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1416. -/
def maskMove1416 : CheckedMaskMove where
  level := 5
  source := 1985023
  destination := 380799
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1417. -/
def maskMove1417 : CheckedMaskMove where
  level := 5
  source := 1985503
  destination := 425917
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1418. -/
def maskMove1418 : CheckedMaskMove where
  level := 5
  source := 1985503
  destination := 425917
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1419. -/
def maskMove1419 : CheckedMaskMove where
  level := 5
  source := 1985503
  destination := 425917
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1420. -/
def maskMove1420 : CheckedMaskMove where
  level := 5
  source := 1985503
  destination := 425917
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1421. -/
def maskMove1421 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1422. -/
def maskMove1422 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1423. -/
def maskMove1423 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1424. -/
def maskMove1424 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1425. -/
def maskMove1425 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1426. -/
def maskMove1426 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1427. -/
def maskMove1427 : CheckedMaskMove where
  level := 5
  source := 1985535
  destination := 425919
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1428. -/
def maskMove1428 : CheckedMaskMove where
  level := 5
  source := 1985999
  destination := 376059
  witness := ⟨#[3, 2, 4, 5, 1, 6, 0], #[6, 4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1429. -/
def maskMove1429 : CheckedMaskMove where
  level := 5
  source := 1985999
  destination := 376059
  witness := ⟨#[3, 2, 5, 4, 1, 6, 0], #[6, 4, 1, 0, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1430. -/
def maskMove1430 : CheckedMaskMove where
  level := 5
  source := 1986015
  destination := 380926
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1431. -/
def maskMove1431 : CheckedMaskMove where
  level := 5
  source := 1986015
  destination := 380926
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1432. -/
def maskMove1432 : CheckedMaskMove where
  level := 5
  source := 1986015
  destination := 380926
  witness := ⟨#[1, 3, 4, 5, 2, 6, 0], #[6, 0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1433. -/
def maskMove1433 : CheckedMaskMove where
  level := 5
  source := 1986015
  destination := 380926
  witness := ⟨#[1, 3, 5, 4, 2, 6, 0], #[6, 0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1434. -/
def maskMove1434 : CheckedMaskMove where
  level := 5
  source := 1986031
  destination := 376063
  witness := ⟨#[2, 3, 4, 5, 1, 6, 0], #[6, 4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1435. -/
def maskMove1435 : CheckedMaskMove where
  level := 5
  source := 1986031
  destination := 376063
  witness := ⟨#[2, 3, 5, 4, 1, 6, 0], #[6, 4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1436. -/
def maskMove1436 : CheckedMaskMove where
  level := 5
  source := 1986031
  destination := 376063
  witness := ⟨#[3, 2, 4, 5, 1, 6, 0], #[6, 4, 1, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1437. -/
def maskMove1437 : CheckedMaskMove where
  level := 5
  source := 1986047
  destination := 380927
  witness := ⟨#[0, 3, 4, 5, 2, 6, 1], #[0, 6, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1438. -/
def maskMove1438 : CheckedMaskMove where
  level := 5
  source := 1986047
  destination := 380927
  witness := ⟨#[0, 3, 5, 4, 2, 6, 1], #[0, 6, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1439. -/
def maskMove1439 : CheckedMaskMove where
  level := 5
  source := 1986047
  destination := 380927
  witness := ⟨#[1, 3, 4, 5, 2, 6, 0], #[6, 0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1440. -/
def maskMove1440 : CheckedMaskMove where
  level := 5
  source := 1986047
  destination := 380927
  witness := ⟨#[1, 3, 5, 4, 2, 6, 0], #[6, 0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1441. -/
def maskMove1441 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1442. -/
def maskMove1442 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1443. -/
def maskMove1443 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[1, 0, 4, 5, 3, 6, 2], #[1, 0, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1444. -/
def maskMove1444 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1445. -/
def maskMove1445 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1446. -/
def maskMove1446 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[2, 0, 3, 6, 4, 5, 1], #[1, 6, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1447. -/
def maskMove1447 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[2, 0, 4, 5, 3, 6, 1], #[1, 6, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1448. -/
def maskMove1448 : CheckedMaskMove where
  level := 5
  source := 1986527
  destination := 425919
  witness := ⟨#[2, 0, 4, 5, 6, 3, 1], #[1, 6, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1449. -/
def maskMove1449 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1450. -/
def maskMove1450 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1451. -/
def maskMove1451 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1452. -/
def maskMove1452 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1453. -/
def maskMove1453 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1454. -/
def maskMove1454 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1455. -/
def maskMove1455 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1456. -/
def maskMove1456 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[1, 2, 3, 6, 4, 5, 0], #[6, 0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1457. -/
def maskMove1457 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[1, 2, 4, 5, 3, 6, 0], #[6, 0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1458. -/
def maskMove1458 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[2, 1, 3, 6, 4, 5, 0], #[6, 1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1459. -/
def maskMove1459 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[2, 1, 4, 5, 3, 6, 0], #[6, 1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1460. -/
def maskMove1460 : CheckedMaskMove where
  level := 5
  source := 1986559
  destination := 425983
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1461. -/
def maskMove1461 : CheckedMaskMove where
  level := 5
  source := 1993167
  destination := 380798
  witness := ⟨#[4, 5, 0, 3, 1, 6, 2], #[2, 4, 6, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1462. -/
def maskMove1462 : CheckedMaskMove where
  level := 5
  source := 1993167
  destination := 380798
  witness := ⟨#[5, 4, 0, 3, 1, 6, 2], #[2, 4, 6, 3, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1463. -/
def maskMove1463 : CheckedMaskMove where
  level := 5
  source := 1993183
  destination := 454525
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1464. -/
def maskMove1464 : CheckedMaskMove where
  level := 5
  source := 1993183
  destination := 454525
  witness := ⟨#[1, 5, 0, 4, 2, 6, 3], #[2, 0, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1465. -/
def maskMove1465 : CheckedMaskMove where
  level := 5
  source := 1993199
  destination := 384765
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1466. -/
def maskMove1466 : CheckedMaskMove where
  level := 5
  source := 1993215
  destination := 454527
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1467. -/
def maskMove1467 : CheckedMaskMove where
  level := 5
  source := 1993215
  destination := 454527
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1468. -/
def maskMove1468 : CheckedMaskMove where
  level := 5
  source := 1993695
  destination := 458685
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1469. -/
def maskMove1469 : CheckedMaskMove where
  level := 5
  source := 1993695
  destination := 458685
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1470. -/
def maskMove1470 : CheckedMaskMove where
  level := 5
  source := 1993695
  destination := 458685
  witness := ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1471. -/
def maskMove1471 : CheckedMaskMove where
  level := 5
  source := 1993727
  destination := 458687
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1472. -/
def maskMove1472 : CheckedMaskMove where
  level := 5
  source := 1993727
  destination := 458687
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1473. -/
def maskMove1473 : CheckedMaskMove where
  level := 5
  source := 1993727
  destination := 458687
  witness := ⟨#[0, 2, 3, 6, 5, 4, 1], #[0, 6, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1474. -/
def maskMove1474 : CheckedMaskMove where
  level := 5
  source := 1993727
  destination := 458687
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1475. -/
def maskMove1475 : CheckedMaskMove where
  level := 5
  source := 1994191
  destination := 384765
  witness := ⟨#[4, 3, 0, 5, 2, 6, 1], #[2, 6, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1476. -/
def maskMove1476 : CheckedMaskMove where
  level := 5
  source := 1994207
  destination := 454654
  witness := ⟨#[0, 2, 3, 6, 5, 4, 1], #[0, 6, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1477. -/
def maskMove1477 : CheckedMaskMove where
  level := 5
  source := 1994207
  destination := 454654
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1478. -/
def maskMove1478 : CheckedMaskMove where
  level := 5
  source := 1994207
  destination := 454654
  witness := ⟨#[1, 2, 3, 6, 5, 4, 0], #[6, 0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1479. -/
def maskMove1479 : CheckedMaskMove where
  level := 5
  source := 1994207
  destination := 454654
  witness := ⟨#[1, 3, 2, 6, 4, 5, 0], #[6, 0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1480. -/
def maskMove1480 : CheckedMaskMove where
  level := 5
  source := 1994223
  destination := 384959
  witness := ⟨#[3, 4, 1, 5, 2, 6, 0], #[6, 2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1481. -/
def maskMove1481 : CheckedMaskMove where
  level := 5
  source := 1994223
  destination := 384959
  witness := ⟨#[4, 3, 1, 5, 2, 6, 0], #[6, 2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1482. -/
def maskMove1482 : CheckedMaskMove where
  level := 5
  source := 1994239
  destination := 454655
  witness := ⟨#[0, 2, 3, 6, 5, 4, 1], #[0, 6, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1483. -/
def maskMove1483 : CheckedMaskMove where
  level := 5
  source := 1994239
  destination := 454655
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1484. -/
def maskMove1484 : CheckedMaskMove where
  level := 5
  source := 1994239
  destination := 454655
  witness := ⟨#[1, 2, 3, 6, 5, 4, 0], #[6, 0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1485. -/
def maskMove1485 : CheckedMaskMove where
  level := 5
  source := 1994239
  destination := 454655
  witness := ⟨#[1, 3, 2, 6, 4, 5, 0], #[6, 0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1486. -/
def maskMove1486 : CheckedMaskMove where
  level := 5
  source := 1994719
  destination := 458687
  witness := ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1487. -/
def maskMove1487 : CheckedMaskMove where
  level := 5
  source := 1994719
  destination := 458687
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1488. -/
def maskMove1488 : CheckedMaskMove where
  level := 5
  source := 1994719
  destination := 458687
  witness := ⟨#[2, 0, 3, 6, 5, 4, 1], #[1, 6, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1489. -/
def maskMove1489 : CheckedMaskMove where
  level := 5
  source := 1994719
  destination := 458687
  witness := ⟨#[2, 0, 4, 5, 6, 3, 1], #[1, 6, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1490. -/
def maskMove1490 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1491. -/
def maskMove1491 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1492. -/
def maskMove1492 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[0, 2, 3, 6, 5, 4, 1], #[0, 6, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1493. -/
def maskMove1493 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1494. -/
def maskMove1494 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1495. -/
def maskMove1495 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[1, 2, 3, 6, 5, 4, 0], #[6, 0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1496. -/
def maskMove1496 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1497. -/
def maskMove1497 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[2, 1, 3, 6, 5, 4, 0], #[6, 1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1498. -/
def maskMove1498 : CheckedMaskMove where
  level := 5
  source := 1994751
  destination := 458751
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1499. -/
def maskMove1499 : CheckedMaskMove where
  level := 5
  source := 2058703
  destination := 425917
  witness := ⟨#[3, 6, 0, 1, 2, 4, 5], #[2, 3, 4, 0, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1500. -/
def maskMove1500 : CheckedMaskMove where
  level := 5
  source := 2058703
  destination := 425917
  witness := ⟨#[3, 6, 0, 1, 2, 5, 4], #[2, 3, 4, 0, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1501. -/
def maskMove1501 : CheckedMaskMove where
  level := 5
  source := 2058703
  destination := 425917
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1502. -/
def maskMove1502 : CheckedMaskMove where
  level := 5
  source := 2058703
  destination := 425917
  witness := ⟨#[4, 5, 0, 1, 2, 6, 3], #[2, 3, 4, 6, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1503. -/
def maskMove1503 : CheckedMaskMove where
  level := 5
  source := 2058735
  destination := 458685
  witness := ⟨#[3, 6, 0, 1, 2, 5, 4], #[2, 3, 4, 0, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1504. -/
def maskMove1504 : CheckedMaskMove where
  level := 5
  source := 2058735
  destination := 458685
  witness := ⟨#[3, 6, 1, 0, 2, 5, 4], #[3, 2, 4, 0, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1505. -/
def maskMove1505 : CheckedMaskMove where
  level := 5
  source := 2058735
  destination := 458685
  witness := ⟨#[4, 5, 0, 1, 2, 6, 3], #[2, 3, 4, 6, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1506. -/
def maskMove1506 : CheckedMaskMove where
  level := 5
  source := 2058735
  destination := 458685
  witness := ⟨#[4, 5, 1, 0, 2, 6, 3], #[3, 2, 4, 6, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1507. -/
def maskMove1507 : CheckedMaskMove where
  level := 5
  source := 2058751
  destination := 522111
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1508. -/
def maskMove1508 : CheckedMaskMove where
  level := 5
  source := 2058751
  destination := 522111
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1509. -/
def maskMove1509 : CheckedMaskMove where
  level := 5
  source := 2058751
  destination := 522111
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1510. -/
def maskMove1510 : CheckedMaskMove where
  level := 5
  source := 2058751
  destination := 522111
  witness := ⟨#[0, 6, 1, 2, 3, 5, 4], #[0, 2, 3, 4, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1511. -/
def maskMove1511 : CheckedMaskMove where
  level := 5
  source := 2058751
  destination := 522111
  witness := ⟨#[0, 6, 2, 1, 3, 5, 4], #[0, 3, 2, 4, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1512. -/
def maskMove1512 : CheckedMaskMove where
  level := 5
  source := 2059727
  destination := 458685
  witness := ⟨#[5, 4, 0, 1, 2, 6, 3], #[2, 3, 4, 6, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1513. -/
def maskMove1513 : CheckedMaskMove where
  level := 5
  source := 2059727
  destination := 458685
  witness := ⟨#[5, 4, 1, 0, 2, 6, 3], #[3, 2, 4, 6, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1514. -/
def maskMove1514 : CheckedMaskMove where
  level := 5
  source := 2059727
  destination := 458685
  witness := ⟨#[6, 3, 0, 1, 2, 5, 4], #[2, 3, 4, 1, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1515. -/
def maskMove1515 : CheckedMaskMove where
  level := 5
  source := 2059727
  destination := 458685
  witness := ⟨#[6, 3, 1, 0, 2, 5, 4], #[3, 2, 4, 1, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1516. -/
def maskMove1516 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1517. -/
def maskMove1517 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1518. -/
def maskMove1518 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1519. -/
def maskMove1519 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[2, 0, 4, 5, 6, 1, 3], #[1, 5, 0, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1520. -/
def maskMove1520 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[2, 0, 5, 4, 6, 1, 3], #[1, 5, 0, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1521. -/
def maskMove1521 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[2, 1, 4, 5, 6, 0, 3], #[5, 1, 0, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1522. -/
def maskMove1522 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[3, 0, 4, 5, 6, 1, 2], #[1, 5, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1523. -/
def maskMove1523 : CheckedMaskMove where
  level := 5
  source := 2059743
  destination := 522238
  witness := ⟨#[3, 1, 4, 5, 6, 0, 2], #[5, 1, 6, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1524. -/
def maskMove1524 : CheckedMaskMove where
  level := 5
  source := 2059759
  destination := 522111
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1525. -/
def maskMove1525 : CheckedMaskMove where
  level := 5
  source := 2059759
  destination := 522111
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1526. -/
def maskMove1526 : CheckedMaskMove where
  level := 5
  source := 2059759
  destination := 522111
  witness := ⟨#[4, 5, 1, 2, 3, 6, 0], #[6, 2, 3, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1527. -/
def maskMove1527 : CheckedMaskMove where
  level := 5
  source := 2059759
  destination := 522111
  witness := ⟨#[4, 5, 2, 1, 3, 6, 0], #[6, 3, 2, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1528. -/
def maskMove1528 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1529. -/
def maskMove1529 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1530. -/
def maskMove1530 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1531. -/
def maskMove1531 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1532. -/
def maskMove1532 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1533. -/
def maskMove1533 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1534. -/
def maskMove1534 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1535. -/
def maskMove1535 : CheckedMaskMove where
  level := 5
  source := 2059775
  destination := 522239
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0011
end

section
namespace EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0012


/-- The checked mask and mark relabeling witness at position 1536. -/
def maskMove1536 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1537. -/
def maskMove1537 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1538. -/
def maskMove1538 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 2, 4, 5, 6, 1, 3], #[0, 5, 1, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1539. -/
def maskMove1539 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1540. -/
def maskMove1540 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1541. -/
def maskMove1541 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1542. -/
def maskMove1542 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1543. -/
def maskMove1543 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[2, 1, 4, 5, 6, 3, 0], #[6, 1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1544. -/
def maskMove1544 : CheckedMaskMove where
  level := 5
  source := 2060287
  destination := 524287
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block347.MaskMoves.Part0012
end
