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
namespace EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0008


/-- The checked mask and mark relabeling witness at position 1024. -/
def maskMove1024 : CheckedMaskMove where
  level := 5
  source := 1600217
  destination := 111981
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1025. -/
def maskMove1025 : CheckedMaskMove where
  level := 5
  source := 1600233
  destination := 48757
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1026. -/
def maskMove1026 : CheckedMaskMove where
  level := 5
  source := 1600249
  destination := 114029
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1027. -/
def maskMove1027 : CheckedMaskMove where
  level := 5
  source := 1600249
  destination := 114029
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1028. -/
def maskMove1028 : CheckedMaskMove where
  level := 5
  source := 1600249
  destination := 114029
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1029. -/
def maskMove1029 : CheckedMaskMove where
  level := 5
  source := 1600249
  destination := 114029
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1030. -/
def maskMove1030 : CheckedMaskMove where
  level := 5
  source := 1600713
  destination := 44403
  witness := ⟨#[3, 2, 0, 5, 4, 6, 1], #[2, 6, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1031. -/
def maskMove1031 : CheckedMaskMove where
  level := 5
  source := 1600713
  destination := 44403
  witness := ⟨#[4, 1, 0, 6, 3, 5, 2], #[2, 1, 6, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1032. -/
def maskMove1032 : CheckedMaskMove where
  level := 5
  source := 1600729
  destination := 48822
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1033. -/
def maskMove1033 : CheckedMaskMove where
  level := 5
  source := 1600745
  destination := 44471
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1034. -/
def maskMove1034 : CheckedMaskMove where
  level := 5
  source := 1600761
  destination := 48823
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1035. -/
def maskMove1035 : CheckedMaskMove where
  level := 5
  source := 1601225
  destination := 44477
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1036. -/
def maskMove1036 : CheckedMaskMove where
  level := 5
  source := 1601241
  destination := 111983
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1037. -/
def maskMove1037 : CheckedMaskMove where
  level := 5
  source := 1601257
  destination := 48759
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1038. -/
def maskMove1038 : CheckedMaskMove where
  level := 5
  source := 1601273
  destination := 114031
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1039. -/
def maskMove1039 : CheckedMaskMove where
  level := 5
  source := 1601273
  destination := 114031
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1040. -/
def maskMove1040 : CheckedMaskMove where
  level := 5
  source := 1648841
  destination := 48560
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1041. -/
def maskMove1041 : CheckedMaskMove where
  level := 5
  source := 1648841
  destination := 48560
  witness := ⟨#[6, 1, 3, 4, 0, 2, 5], #[4, 1, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1042. -/
def maskMove1042 : CheckedMaskMove where
  level := 5
  source := 1648841
  destination := 48560
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1043. -/
def maskMove1043 : CheckedMaskMove where
  level := 5
  source := 1648857
  destination := 48700
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1044. -/
def maskMove1044 : CheckedMaskMove where
  level := 5
  source := 1648873
  destination := 113969
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1045. -/
def maskMove1045 : CheckedMaskMove where
  level := 5
  source := 1648873
  destination := 113969
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1046. -/
def maskMove1046 : CheckedMaskMove where
  level := 5
  source := 1648889
  destination := 113977
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1047. -/
def maskMove1047 : CheckedMaskMove where
  level := 5
  source := 1649353
  destination := 48624
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1048. -/
def maskMove1048 : CheckedMaskMove where
  level := 5
  source := 1649353
  destination := 48624
  witness := ⟨#[6, 1, 3, 4, 0, 2, 5], #[4, 1, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1049. -/
def maskMove1049 : CheckedMaskMove where
  level := 5
  source := 1649353
  destination := 48624
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1050. -/
def maskMove1050 : CheckedMaskMove where
  level := 5
  source := 1649369
  destination := 48702
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1051. -/
def maskMove1051 : CheckedMaskMove where
  level := 5
  source := 1649385
  destination := 375909
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1052. -/
def maskMove1052 : CheckedMaskMove where
  level := 5
  source := 1649385
  destination := 375909
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1053. -/
def maskMove1053 : CheckedMaskMove where
  level := 5
  source := 1649401
  destination := 375911
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1054. -/
def maskMove1054 : CheckedMaskMove where
  level := 5
  source := 1649865
  destination := 48700
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1055. -/
def maskMove1055 : CheckedMaskMove where
  level := 5
  source := 1649865
  destination := 48700
  witness := ⟨#[6, 0, 4, 3, 1, 2, 5], #[1, 4, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1056. -/
def maskMove1056 : CheckedMaskMove where
  level := 5
  source := 1649881
  destination := 59324
  witness := ⟨#[5, 0, 3, 4, 2, 1, 6], #[1, 5, 4, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1057. -/
def maskMove1057 : CheckedMaskMove where
  level := 5
  source := 1649881
  destination := 59324
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1058. -/
def maskMove1058 : CheckedMaskMove where
  level := 5
  source := 1649881
  destination := 59324
  witness := ⟨#[5, 1, 3, 4, 2, 0, 6], #[5, 1, 4, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1059. -/
def maskMove1059 : CheckedMaskMove where
  level := 5
  source := 1649881
  destination := 59324
  witness := ⟨#[6, 0, 3, 4, 2, 1, 5], #[1, 5, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1060. -/
def maskMove1060 : CheckedMaskMove where
  level := 5
  source := 1649881
  destination := 59324
  witness := ⟨#[6, 1, 3, 4, 2, 0, 5], #[5, 1, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1061. -/
def maskMove1061 : CheckedMaskMove where
  level := 5
  source := 1649897
  destination := 113977
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1062. -/
def maskMove1062 : CheckedMaskMove where
  level := 5
  source := 1649897
  destination := 113977
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1063. -/
def maskMove1063 : CheckedMaskMove where
  level := 5
  source := 1649913
  destination := 114489
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1064. -/
def maskMove1064 : CheckedMaskMove where
  level := 5
  source := 1649913
  destination := 114489
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1065. -/
def maskMove1065 : CheckedMaskMove where
  level := 5
  source := 1649913
  destination := 114489
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1066. -/
def maskMove1066 : CheckedMaskMove where
  level := 5
  source := 1649913
  destination := 114489
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1067. -/
def maskMove1067 : CheckedMaskMove where
  level := 5
  source := 1650377
  destination := 48702
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1068. -/
def maskMove1068 : CheckedMaskMove where
  level := 5
  source := 1650377
  destination := 48702
  witness := ⟨#[6, 0, 4, 3, 1, 2, 5], #[1, 4, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1069. -/
def maskMove1069 : CheckedMaskMove where
  level := 5
  source := 1650393
  destination := 59325
  witness := ⟨#[5, 0, 3, 4, 2, 1, 6], #[1, 5, 4, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1070. -/
def maskMove1070 : CheckedMaskMove where
  level := 5
  source := 1650393
  destination := 59325
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1071. -/
def maskMove1071 : CheckedMaskMove where
  level := 5
  source := 1650393
  destination := 59325
  witness := ⟨#[5, 1, 3, 4, 2, 0, 6], #[5, 1, 4, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1072. -/
def maskMove1072 : CheckedMaskMove where
  level := 5
  source := 1650393
  destination := 59325
  witness := ⟨#[6, 0, 3, 4, 2, 1, 5], #[1, 5, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1073. -/
def maskMove1073 : CheckedMaskMove where
  level := 5
  source := 1650393
  destination := 59325
  witness := ⟨#[6, 1, 3, 4, 2, 0, 5], #[5, 1, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1074. -/
def maskMove1074 : CheckedMaskMove where
  level := 5
  source := 1650409
  destination := 375911
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1075. -/
def maskMove1075 : CheckedMaskMove where
  level := 5
  source := 1650409
  destination := 375911
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1076. -/
def maskMove1076 : CheckedMaskMove where
  level := 5
  source := 1650425
  destination := 376039
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1077. -/
def maskMove1077 : CheckedMaskMove where
  level := 5
  source := 1650425
  destination := 376039
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1078. -/
def maskMove1078 : CheckedMaskMove where
  level := 5
  source := 1650425
  destination := 376039
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1079. -/
def maskMove1079 : CheckedMaskMove where
  level := 5
  source := 1650425
  destination := 376039
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1080. -/
def maskMove1080 : CheckedMaskMove where
  level := 5
  source := 1650425
  destination := 376039
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1081. -/
def maskMove1081 : CheckedMaskMove where
  level := 5
  source := 1665225
  destination := 113970
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1082. -/
def maskMove1082 : CheckedMaskMove where
  level := 5
  source := 1665225
  destination := 113970
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1083. -/
def maskMove1083 : CheckedMaskMove where
  level := 5
  source := 1665241
  destination := 114040
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1084. -/
def maskMove1084 : CheckedMaskMove where
  level := 5
  source := 1665257
  destination := 113971
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1085. -/
def maskMove1085 : CheckedMaskMove where
  level := 5
  source := 1665273
  destination := 114041
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1086. -/
def maskMove1086 : CheckedMaskMove where
  level := 5
  source := 1665737
  destination := 113974
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1087. -/
def maskMove1087 : CheckedMaskMove where
  level := 5
  source := 1665737
  destination := 113974
  witness := ⟨#[6, 0, 3, 5, 1, 2, 4], #[1, 4, 5, 2, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1088. -/
def maskMove1088 : CheckedMaskMove where
  level := 5
  source := 1665753
  destination := 120443
  witness := ⟨#[4, 2, 1, 6, 3, 0, 5], #[5, 2, 1, 4, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1089. -/
def maskMove1089 : CheckedMaskMove where
  level := 5
  source := 1665753
  destination := 120443
  witness := ⟨#[5, 1, 2, 6, 3, 0, 4], #[5, 1, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1090. -/
def maskMove1090 : CheckedMaskMove where
  level := 5
  source := 1665769
  destination := 375917
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1091. -/
def maskMove1091 : CheckedMaskMove where
  level := 5
  source := 1665769
  destination := 375917
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1092. -/
def maskMove1092 : CheckedMaskMove where
  level := 5
  source := 1665785
  destination := 376043
  witness := ⟨#[0, 4, 3, 5, 6, 2, 1], #[0, 6, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1093. -/
def maskMove1093 : CheckedMaskMove where
  level := 5
  source := 1665785
  destination := 376043
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1094. -/
def maskMove1094 : CheckedMaskMove where
  level := 5
  source := 1666249
  destination := 113978
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1095. -/
def maskMove1095 : CheckedMaskMove where
  level := 5
  source := 1666249
  destination := 113978
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1096. -/
def maskMove1096 : CheckedMaskMove where
  level := 5
  source := 1666265
  destination := 114490
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1097. -/
def maskMove1097 : CheckedMaskMove where
  level := 5
  source := 1666265
  destination := 114490
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1098. -/
def maskMove1098 : CheckedMaskMove where
  level := 5
  source := 1666281
  destination := 113979
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1099. -/
def maskMove1099 : CheckedMaskMove where
  level := 5
  source := 1666297
  destination := 114491
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1100. -/
def maskMove1100 : CheckedMaskMove where
  level := 5
  source := 1666297
  destination := 114491
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1101. -/
def maskMove1101 : CheckedMaskMove where
  level := 5
  source := 1666761
  destination := 113982
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1102. -/
def maskMove1102 : CheckedMaskMove where
  level := 5
  source := 1666761
  destination := 113982
  witness := ⟨#[6, 0, 3, 5, 1, 2, 4], #[1, 4, 5, 2, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1103. -/
def maskMove1103 : CheckedMaskMove where
  level := 5
  source := 1666777
  destination := 120699
  witness := ⟨#[5, 0, 2, 6, 3, 1, 4], #[1, 5, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1104. -/
def maskMove1104 : CheckedMaskMove where
  level := 5
  source := 1666777
  destination := 120699
  witness := ⟨#[5, 1, 2, 6, 3, 0, 4], #[5, 1, 2, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1105. -/
def maskMove1105 : CheckedMaskMove where
  level := 5
  source := 1666793
  destination := 375919
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1106. -/
def maskMove1106 : CheckedMaskMove where
  level := 5
  source := 1666793
  destination := 375919
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1107. -/
def maskMove1107 : CheckedMaskMove where
  level := 5
  source := 1666809
  destination := 376047
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1108. -/
def maskMove1108 : CheckedMaskMove where
  level := 5
  source := 1666809
  destination := 376047
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1109. -/
def maskMove1109 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1110. -/
def maskMove1110 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1111. -/
def maskMove1111 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1112. -/
def maskMove1112 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1113. -/
def maskMove1113 : CheckedMaskMove where
  level := 5
  source := 1706697
  destination := 42234
  witness := ⟨#[4, 0, 5, 2, 3, 6, 1], #[1, 6, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1114. -/
def maskMove1114 : CheckedMaskMove where
  level := 5
  source := 1706713
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1115. -/
def maskMove1115 : CheckedMaskMove where
  level := 5
  source := 1706729
  destination := 42486
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1116. -/
def maskMove1116 : CheckedMaskMove where
  level := 5
  source := 1706729
  destination := 42486
  witness := ⟨#[3, 0, 5, 2, 4, 6, 1], #[1, 6, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1117. -/
def maskMove1117 : CheckedMaskMove where
  level := 5
  source := 1706745
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1118. -/
def maskMove1118 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1119. -/
def maskMove1119 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1120. -/
def maskMove1120 : CheckedMaskMove where
  level := 5
  source := 1707721
  destination := 42235
  witness := ⟨#[4, 0, 5, 2, 3, 6, 1], #[1, 6, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1121. -/
def maskMove1121 : CheckedMaskMove where
  level := 5
  source := 1707737
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1122. -/
def maskMove1122 : CheckedMaskMove where
  level := 5
  source := 1707753
  destination := 42487
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1123. -/
def maskMove1123 : CheckedMaskMove where
  level := 5
  source := 1707753
  destination := 42487
  witness := ⟨#[3, 0, 5, 2, 4, 6, 1], #[1, 6, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1124. -/
def maskMove1124 : CheckedMaskMove where
  level := 5
  source := 1707769
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1125. -/
def maskMove1125 : CheckedMaskMove where
  level := 5
  source := 1714377
  destination := 44472
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1126. -/
def maskMove1126 : CheckedMaskMove where
  level := 5
  source := 1714393
  destination := 48824
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1127. -/
def maskMove1127 : CheckedMaskMove where
  level := 5
  source := 1714393
  destination := 48824
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1128. -/
def maskMove1128 : CheckedMaskMove where
  level := 5
  source := 1714409
  destination := 44474
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1129. -/
def maskMove1129 : CheckedMaskMove where
  level := 5
  source := 1714425
  destination := 48825
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1130. -/
def maskMove1130 : CheckedMaskMove where
  level := 5
  source := 1714425
  destination := 48825
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1131. -/
def maskMove1131 : CheckedMaskMove where
  level := 5
  source := 1714889
  destination := 59066
  witness := ⟨#[4, 0, 2, 5, 3, 6, 1], #[1, 6, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1132. -/
def maskMove1132 : CheckedMaskMove where
  level := 5
  source := 1714889
  destination := 59066
  witness := ⟨#[4, 0, 2, 6, 3, 5, 1], #[1, 6, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1133. -/
def maskMove1133 : CheckedMaskMove where
  level := 5
  source := 1714905
  destination := 114040
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1134. -/
def maskMove1134 : CheckedMaskMove where
  level := 5
  source := 1714921
  destination := 59132
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1135. -/
def maskMove1135 : CheckedMaskMove where
  level := 5
  source := 1714921
  destination := 59132
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1136. -/
def maskMove1136 : CheckedMaskMove where
  level := 5
  source := 1714937
  destination := 114041
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1137. -/
def maskMove1137 : CheckedMaskMove where
  level := 5
  source := 1715401
  destination := 44476
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1138. -/
def maskMove1138 : CheckedMaskMove where
  level := 5
  source := 1715417
  destination := 48828
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1139. -/
def maskMove1139 : CheckedMaskMove where
  level := 5
  source := 1715433
  destination := 44478
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1140. -/
def maskMove1140 : CheckedMaskMove where
  level := 5
  source := 1715449
  destination := 48829
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1141. -/
def maskMove1141 : CheckedMaskMove where
  level := 5
  source := 1715913
  destination := 59067
  witness := ⟨#[4, 0, 2, 5, 3, 6, 1], #[1, 6, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1142. -/
def maskMove1142 : CheckedMaskMove where
  level := 5
  source := 1715913
  destination := 59067
  witness := ⟨#[4, 0, 2, 6, 3, 5, 1], #[1, 6, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1143. -/
def maskMove1143 : CheckedMaskMove where
  level := 5
  source := 1715929
  destination := 114042
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1144. -/
def maskMove1144 : CheckedMaskMove where
  level := 5
  source := 1715945
  destination := 59133
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1145. -/
def maskMove1145 : CheckedMaskMove where
  level := 5
  source := 1715945
  destination := 59133
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1146. -/
def maskMove1146 : CheckedMaskMove where
  level := 5
  source := 1715961
  destination := 114043
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1147. -/
def maskMove1147 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1148. -/
def maskMove1148 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1149. -/
def maskMove1149 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1150. -/
def maskMove1150 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1151. -/
def maskMove1151 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0008
end

section
namespace EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0009


/-- The checked mask and mark relabeling witness at position 1152. -/
def maskMove1152 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1153. -/
def maskMove1153 : CheckedMaskMove where
  level := 5
  source := 1723081
  destination := 42492
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1154. -/
def maskMove1154 : CheckedMaskMove where
  level := 5
  source := 1723081
  destination := 42492
  witness := ⟨#[5, 0, 3, 4, 2, 6, 1], #[1, 6, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1155. -/
def maskMove1155 : CheckedMaskMove where
  level := 5
  source := 1723097
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1156. -/
def maskMove1156 : CheckedMaskMove where
  level := 5
  source := 1723097
  destination := 48764
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1157. -/
def maskMove1157 : CheckedMaskMove where
  level := 5
  source := 1723113
  destination := 42494
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1158. -/
def maskMove1158 : CheckedMaskMove where
  level := 5
  source := 1723113
  destination := 42494
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1159. -/
def maskMove1159 : CheckedMaskMove where
  level := 5
  source := 1723129
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1160. -/
def maskMove1160 : CheckedMaskMove where
  level := 5
  source := 1723129
  destination := 48765
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1161. -/
def maskMove1161 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1162. -/
def maskMove1162 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1163. -/
def maskMove1163 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1164. -/
def maskMove1164 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1165. -/
def maskMove1165 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1166. -/
def maskMove1166 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1167. -/
def maskMove1167 : CheckedMaskMove where
  level := 5
  source := 1724105
  destination := 42493
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1168. -/
def maskMove1168 : CheckedMaskMove where
  level := 5
  source := 1724105
  destination := 42493
  witness := ⟨#[5, 0, 3, 4, 2, 6, 1], #[1, 6, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1169. -/
def maskMove1169 : CheckedMaskMove where
  level := 5
  source := 1724121
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1170. -/
def maskMove1170 : CheckedMaskMove where
  level := 5
  source := 1724121
  destination := 48766
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1171. -/
def maskMove1171 : CheckedMaskMove where
  level := 5
  source := 1724137
  destination := 42495
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1172. -/
def maskMove1172 : CheckedMaskMove where
  level := 5
  source := 1724137
  destination := 42495
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1173. -/
def maskMove1173 : CheckedMaskMove where
  level := 5
  source := 1724153
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1174. -/
def maskMove1174 : CheckedMaskMove where
  level := 5
  source := 1724153
  destination := 48767
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1175. -/
def maskMove1175 : CheckedMaskMove where
  level := 5
  source := 1730761
  destination := 44473
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1176. -/
def maskMove1176 : CheckedMaskMove where
  level := 5
  source := 1730777
  destination := 48826
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1177. -/
def maskMove1177 : CheckedMaskMove where
  level := 5
  source := 1730793
  destination := 44475
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1178. -/
def maskMove1178 : CheckedMaskMove where
  level := 5
  source := 1730809
  destination := 48827
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1179. -/
def maskMove1179 : CheckedMaskMove where
  level := 5
  source := 1731273
  destination := 59130
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1180. -/
def maskMove1180 : CheckedMaskMove where
  level := 5
  source := 1731273
  destination := 59130
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1181. -/
def maskMove1181 : CheckedMaskMove where
  level := 5
  source := 1731273
  destination := 59130
  witness := ⟨#[4, 0, 2, 5, 3, 6, 1], #[1, 6, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1182. -/
def maskMove1182 : CheckedMaskMove where
  level := 5
  source := 1731273
  destination := 59130
  witness := ⟨#[4, 0, 2, 6, 3, 5, 1], #[1, 6, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1183. -/
def maskMove1183 : CheckedMaskMove where
  level := 5
  source := 1731289
  destination := 114044
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1184. -/
def maskMove1184 : CheckedMaskMove where
  level := 5
  source := 1731305
  destination := 59134
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1185. -/
def maskMove1185 : CheckedMaskMove where
  level := 5
  source := 1731305
  destination := 59134
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1186. -/
def maskMove1186 : CheckedMaskMove where
  level := 5
  source := 1731321
  destination := 114045
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1187. -/
def maskMove1187 : CheckedMaskMove where
  level := 5
  source := 1731785
  destination := 44477
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1188. -/
def maskMove1188 : CheckedMaskMove where
  level := 5
  source := 1731801
  destination := 48830
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1189. -/
def maskMove1189 : CheckedMaskMove where
  level := 5
  source := 1731817
  destination := 44479
  witness := ⟨#[2, 3, 1, 4, 5, 6, 0], #[6, 2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1190. -/
def maskMove1190 : CheckedMaskMove where
  level := 5
  source := 1731833
  destination := 48831
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1191. -/
def maskMove1191 : CheckedMaskMove where
  level := 5
  source := 1732297
  destination := 59131
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1192. -/
def maskMove1192 : CheckedMaskMove where
  level := 5
  source := 1732297
  destination := 59131
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1193. -/
def maskMove1193 : CheckedMaskMove where
  level := 5
  source := 1732297
  destination := 59131
  witness := ⟨#[4, 0, 2, 5, 3, 6, 1], #[1, 6, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1194. -/
def maskMove1194 : CheckedMaskMove where
  level := 5
  source := 1732297
  destination := 59131
  witness := ⟨#[4, 0, 2, 6, 3, 5, 1], #[1, 6, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1195. -/
def maskMove1195 : CheckedMaskMove where
  level := 5
  source := 1732313
  destination := 114046
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1196. -/
def maskMove1196 : CheckedMaskMove where
  level := 5
  source := 1732329
  destination := 59135
  witness := ⟨#[3, 1, 2, 5, 4, 6, 0], #[6, 1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1197. -/
def maskMove1197 : CheckedMaskMove where
  level := 5
  source := 1732329
  destination := 59135
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1198. -/
def maskMove1198 : CheckedMaskMove where
  level := 5
  source := 1732345
  destination := 114047
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1199. -/
def maskMove1199 : CheckedMaskMove where
  level := 5
  source := 1779913
  destination := 113970
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1200. -/
def maskMove1200 : CheckedMaskMove where
  level := 5
  source := 1779913
  destination := 113970
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1201. -/
def maskMove1201 : CheckedMaskMove where
  level := 5
  source := 1779929
  destination := 114040
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1202. -/
def maskMove1202 : CheckedMaskMove where
  level := 5
  source := 1779945
  destination := 113971
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1203. -/
def maskMove1203 : CheckedMaskMove where
  level := 5
  source := 1779961
  destination := 114041
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1204. -/
def maskMove1204 : CheckedMaskMove where
  level := 5
  source := 1780425
  destination := 113974
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1205. -/
def maskMove1205 : CheckedMaskMove where
  level := 5
  source := 1780425
  destination := 113974
  witness := ⟨#[6, 0, 5, 3, 1, 2, 4], #[1, 4, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1206. -/
def maskMove1206 : CheckedMaskMove where
  level := 5
  source := 1780441
  destination := 120443
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1207. -/
def maskMove1207 : CheckedMaskMove where
  level := 5
  source := 1780441
  destination := 120443
  witness := ⟨#[5, 1, 6, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1208. -/
def maskMove1208 : CheckedMaskMove where
  level := 5
  source := 1780457
  destination := 375917
  witness := ⟨#[1, 2, 5, 3, 6, 4, 0], #[6, 0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1209. -/
def maskMove1209 : CheckedMaskMove where
  level := 5
  source := 1780457
  destination := 375917
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1210. -/
def maskMove1210 : CheckedMaskMove where
  level := 5
  source := 1780473
  destination := 376043
  witness := ⟨#[0, 4, 5, 3, 6, 2, 1], #[0, 6, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1211. -/
def maskMove1211 : CheckedMaskMove where
  level := 5
  source := 1780473
  destination := 376043
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1212. -/
def maskMove1212 : CheckedMaskMove where
  level := 5
  source := 1780937
  destination := 113978
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1213. -/
def maskMove1213 : CheckedMaskMove where
  level := 5
  source := 1780937
  destination := 113978
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1214. -/
def maskMove1214 : CheckedMaskMove where
  level := 5
  source := 1780953
  destination := 114490
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1215. -/
def maskMove1215 : CheckedMaskMove where
  level := 5
  source := 1780953
  destination := 114490
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1216. -/
def maskMove1216 : CheckedMaskMove where
  level := 5
  source := 1780969
  destination := 113979
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1217. -/
def maskMove1217 : CheckedMaskMove where
  level := 5
  source := 1780985
  destination := 114491
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1218. -/
def maskMove1218 : CheckedMaskMove where
  level := 5
  source := 1780985
  destination := 114491
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1219. -/
def maskMove1219 : CheckedMaskMove where
  level := 5
  source := 1781449
  destination := 113982
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1220. -/
def maskMove1220 : CheckedMaskMove where
  level := 5
  source := 1781449
  destination := 113982
  witness := ⟨#[6, 0, 5, 3, 1, 2, 4], #[1, 4, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1221. -/
def maskMove1221 : CheckedMaskMove where
  level := 5
  source := 1781465
  destination := 120699
  witness := ⟨#[5, 0, 6, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1222. -/
def maskMove1222 : CheckedMaskMove where
  level := 5
  source := 1781465
  destination := 120699
  witness := ⟨#[5, 1, 6, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1223. -/
def maskMove1223 : CheckedMaskMove where
  level := 5
  source := 1781481
  destination := 375919
  witness := ⟨#[1, 2, 5, 3, 6, 4, 0], #[6, 0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1224. -/
def maskMove1224 : CheckedMaskMove where
  level := 5
  source := 1781481
  destination := 375919
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1225. -/
def maskMove1225 : CheckedMaskMove where
  level := 5
  source := 1781497
  destination := 376047
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1226. -/
def maskMove1226 : CheckedMaskMove where
  level := 5
  source := 1781497
  destination := 376047
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1227. -/
def maskMove1227 : CheckedMaskMove where
  level := 5
  source := 1796297
  destination := 113974
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1228. -/
def maskMove1228 : CheckedMaskMove where
  level := 5
  source := 1796297
  destination := 113974
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1229. -/
def maskMove1229 : CheckedMaskMove where
  level := 5
  source := 1796313
  destination := 114168
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1230. -/
def maskMove1230 : CheckedMaskMove where
  level := 5
  source := 1796313
  destination := 114168
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1231. -/
def maskMove1231 : CheckedMaskMove where
  level := 5
  source := 1796329
  destination := 113975
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1232. -/
def maskMove1232 : CheckedMaskMove where
  level := 5
  source := 1796329
  destination := 113975
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1233. -/
def maskMove1233 : CheckedMaskMove where
  level := 5
  source := 1796345
  destination := 114169
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1234. -/
def maskMove1234 : CheckedMaskMove where
  level := 5
  source := 1796345
  destination := 114169
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1235. -/
def maskMove1235 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1236. -/
def maskMove1236 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1237. -/
def maskMove1237 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1238. -/
def maskMove1238 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[6, 0, 3, 4, 1, 5, 2], #[1, 4, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1239. -/
def maskMove1239 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1240. -/
def maskMove1240 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[6, 0, 4, 3, 1, 5, 2], #[1, 4, 6, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1241. -/
def maskMove1241 : CheckedMaskMove where
  level := 5
  source := 1796809
  destination := 375932
  witness := ⟨#[6, 0, 4, 5, 1, 3, 2], #[1, 4, 6, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1242. -/
def maskMove1242 : CheckedMaskMove where
  level := 5
  source := 1796825
  destination := 376058
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1243. -/
def maskMove1243 : CheckedMaskMove where
  level := 5
  source := 1796825
  destination := 376058
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1244. -/
def maskMove1244 : CheckedMaskMove where
  level := 5
  source := 1796841
  destination := 375933
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1245. -/
def maskMove1245 : CheckedMaskMove where
  level := 5
  source := 1796841
  destination := 375933
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1246. -/
def maskMove1246 : CheckedMaskMove where
  level := 5
  source := 1796841
  destination := 375933
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1247. -/
def maskMove1247 : CheckedMaskMove where
  level := 5
  source := 1796841
  destination := 375933
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1248. -/
def maskMove1248 : CheckedMaskMove where
  level := 5
  source := 1796857
  destination := 376059
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1249. -/
def maskMove1249 : CheckedMaskMove where
  level := 5
  source := 1796857
  destination := 376059
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1250. -/
def maskMove1250 : CheckedMaskMove where
  level := 5
  source := 1797321
  destination := 113982
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1251. -/
def maskMove1251 : CheckedMaskMove where
  level := 5
  source := 1797321
  destination := 113982
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1252. -/
def maskMove1252 : CheckedMaskMove where
  level := 5
  source := 1797337
  destination := 114494
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1253. -/
def maskMove1253 : CheckedMaskMove where
  level := 5
  source := 1797337
  destination := 114494
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1254. -/
def maskMove1254 : CheckedMaskMove where
  level := 5
  source := 1797337
  destination := 114494
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1255. -/
def maskMove1255 : CheckedMaskMove where
  level := 5
  source := 1797337
  destination := 114494
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1256. -/
def maskMove1256 : CheckedMaskMove where
  level := 5
  source := 1797353
  destination := 113983
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1257. -/
def maskMove1257 : CheckedMaskMove where
  level := 5
  source := 1797353
  destination := 113983
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1258. -/
def maskMove1258 : CheckedMaskMove where
  level := 5
  source := 1797369
  destination := 114495
  witness := ⟨#[1, 4, 2, 3, 6, 5, 0], #[6, 0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1259. -/
def maskMove1259 : CheckedMaskMove where
  level := 5
  source := 1797369
  destination := 114495
  witness := ⟨#[1, 4, 3, 2, 6, 5, 0], #[6, 0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1260. -/
def maskMove1260 : CheckedMaskMove where
  level := 5
  source := 1797369
  destination := 114495
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1261. -/
def maskMove1261 : CheckedMaskMove where
  level := 5
  source := 1797369
  destination := 114495
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1262. -/
def maskMove1262 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1263. -/
def maskMove1263 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1264. -/
def maskMove1264 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1265. -/
def maskMove1265 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[6, 0, 3, 4, 1, 5, 2], #[1, 4, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1266. -/
def maskMove1266 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1267. -/
def maskMove1267 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[6, 0, 4, 3, 1, 5, 2], #[1, 4, 6, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1268. -/
def maskMove1268 : CheckedMaskMove where
  level := 5
  source := 1797833
  destination := 375934
  witness := ⟨#[6, 0, 4, 5, 1, 3, 2], #[1, 4, 6, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1269. -/
def maskMove1269 : CheckedMaskMove where
  level := 5
  source := 1797849
  destination := 376062
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1270. -/
def maskMove1270 : CheckedMaskMove where
  level := 5
  source := 1797849
  destination := 376062
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1271. -/
def maskMove1271 : CheckedMaskMove where
  level := 5
  source := 1797849
  destination := 376062
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1272. -/
def maskMove1272 : CheckedMaskMove where
  level := 5
  source := 1797849
  destination := 376062
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1273. -/
def maskMove1273 : CheckedMaskMove where
  level := 5
  source := 1797865
  destination := 375935
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1274. -/
def maskMove1274 : CheckedMaskMove where
  level := 5
  source := 1797865
  destination := 375935
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1275. -/
def maskMove1275 : CheckedMaskMove where
  level := 5
  source := 1797865
  destination := 375935
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1276. -/
def maskMove1276 : CheckedMaskMove where
  level := 5
  source := 1797865
  destination := 375935
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1277. -/
def maskMove1277 : CheckedMaskMove where
  level := 5
  source := 1797881
  destination := 376063
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1278. -/
def maskMove1278 : CheckedMaskMove where
  level := 5
  source := 1797881
  destination := 376063
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1279. -/
def maskMove1279 : CheckedMaskMove where
  level := 5
  source := 1797881
  destination := 376063
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0009
end

section
namespace EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0010


/-- The checked mask and mark relabeling witness at position 1280. -/
def maskMove1280 : CheckedMaskMove where
  level := 5
  source := 1797881
  destination := 376063
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1281. -/
def maskMove1281 : CheckedMaskMove where
  level := 5
  source := 1837257
  destination := 42418
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1282. -/
def maskMove1282 : CheckedMaskMove where
  level := 5
  source := 1837257
  destination := 42418
  witness := ⟨#[6, 1, 3, 4, 0, 2, 5], #[4, 1, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1283. -/
def maskMove1283 : CheckedMaskMove where
  level := 5
  source := 1837257
  destination := 42418
  witness := ⟨#[6, 1, 3, 4, 0, 5, 2], #[4, 1, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1284. -/
def maskMove1284 : CheckedMaskMove where
  level := 5
  source := 1837289
  destination := 48689
  witness := ⟨#[5, 2, 3, 4, 0, 6, 1], #[4, 6, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1285. -/
def maskMove1285 : CheckedMaskMove where
  level := 5
  source := 1837289
  destination := 48689
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1286. -/
def maskMove1286 : CheckedMaskMove where
  level := 5
  source := 1837305
  destination := 375843
  witness := ⟨#[2, 0, 1, 6, 3, 4, 5], #[1, 2, 0, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1287. -/
def maskMove1287 : CheckedMaskMove where
  level := 5
  source := 1837305
  destination := 375843
  witness := ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1288. -/
def maskMove1288 : CheckedMaskMove where
  level := 5
  source := 1837305
  destination := 375843
  witness := ⟨#[2, 0, 1, 6, 4, 3, 5], #[1, 2, 0, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1289. -/
def maskMove1289 : CheckedMaskMove where
  level := 5
  source := 1837305
  destination := 375843
  witness := ⟨#[2, 0, 1, 6, 4, 5, 3], #[1, 2, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1290. -/
def maskMove1290 : CheckedMaskMove where
  level := 5
  source := 1837305
  destination := 375843
  witness := ⟨#[2, 0, 1, 6, 5, 4, 3], #[1, 2, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1291. -/
def maskMove1291 : CheckedMaskMove where
  level := 5
  source := 1838281
  destination := 42422
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1292. -/
def maskMove1292 : CheckedMaskMove where
  level := 5
  source := 1838297
  destination := 59004
  witness := ⟨#[5, 0, 3, 4, 1, 2, 6], #[1, 4, 5, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1293. -/
def maskMove1293 : CheckedMaskMove where
  level := 5
  source := 1838297
  destination := 59004
  witness := ⟨#[5, 0, 3, 4, 2, 1, 6], #[1, 5, 4, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1294. -/
def maskMove1294 : CheckedMaskMove where
  level := 5
  source := 1838297
  destination := 59004
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1295. -/
def maskMove1295 : CheckedMaskMove where
  level := 5
  source := 1838297
  destination := 59004
  witness := ⟨#[6, 0, 3, 4, 2, 1, 5], #[1, 5, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1296. -/
def maskMove1296 : CheckedMaskMove where
  level := 5
  source := 1838313
  destination := 48691
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1297. -/
def maskMove1297 : CheckedMaskMove where
  level := 5
  source := 1838329
  destination := 375847
  witness := ⟨#[2, 0, 1, 6, 4, 5, 3], #[1, 2, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1298. -/
def maskMove1298 : CheckedMaskMove where
  level := 5
  source := 1838329
  destination := 375847
  witness := ⟨#[2, 0, 1, 6, 5, 4, 3], #[1, 2, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1299. -/
def maskMove1299 : CheckedMaskMove where
  level := 5
  source := 1838329
  destination := 375847
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1300. -/
def maskMove1300 : CheckedMaskMove where
  level := 5
  source := 1838329
  destination := 375847
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1301. -/
def maskMove1301 : CheckedMaskMove where
  level := 5
  source := 1838793
  destination := 42430
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1302. -/
def maskMove1302 : CheckedMaskMove where
  level := 5
  source := 1838793
  destination := 42430
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1303. -/
def maskMove1303 : CheckedMaskMove where
  level := 5
  source := 1838825
  destination := 59005
  witness := ⟨#[5, 0, 3, 4, 2, 6, 1], #[1, 6, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1304. -/
def maskMove1304 : CheckedMaskMove where
  level := 5
  source := 1838825
  destination := 59005
  witness := ⟨#[6, 0, 3, 4, 2, 5, 1], #[1, 6, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1305. -/
def maskMove1305 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1306. -/
def maskMove1306 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[2, 0, 1, 6, 5, 4, 3], #[1, 2, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1307. -/
def maskMove1307 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[3, 0, 1, 6, 5, 2, 4], #[1, 2, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1308. -/
def maskMove1308 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1309. -/
def maskMove1309 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[4, 0, 1, 6, 5, 2, 3], #[1, 2, 5, 6, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1310. -/
def maskMove1310 : CheckedMaskMove where
  level := 5
  source := 1838841
  destination := 375855
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1311. -/
def maskMove1311 : CheckedMaskMove where
  level := 5
  source := 1853641
  destination := 44466
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1312. -/
def maskMove1312 : CheckedMaskMove where
  level := 5
  source := 1853641
  destination := 44466
  witness := ⟨#[6, 1, 3, 4, 0, 5, 2], #[4, 1, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1313. -/
def maskMove1313 : CheckedMaskMove where
  level := 5
  source := 1853657
  destination := 113969
  witness := ⟨#[4, 1, 0, 6, 2, 3, 5], #[2, 1, 4, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1314. -/
def maskMove1314 : CheckedMaskMove where
  level := 5
  source := 1853657
  destination := 113969
  witness := ⟨#[4, 1, 0, 6, 3, 2, 5], #[2, 1, 5, 4, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1315. -/
def maskMove1315 : CheckedMaskMove where
  level := 5
  source := 1853657
  destination := 113969
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1316. -/
def maskMove1316 : CheckedMaskMove where
  level := 5
  source := 1853657
  destination := 113969
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1317. -/
def maskMove1317 : CheckedMaskMove where
  level := 5
  source := 1853673
  destination := 48693
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1318. -/
def maskMove1318 : CheckedMaskMove where
  level := 5
  source := 1853689
  destination := 375909
  witness := ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1319. -/
def maskMove1319 : CheckedMaskMove where
  level := 5
  source := 1853689
  destination := 375909
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1320. -/
def maskMove1320 : CheckedMaskMove where
  level := 5
  source := 1853689
  destination := 375909
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1321. -/
def maskMove1321 : CheckedMaskMove where
  level := 5
  source := 1853689
  destination := 375909
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1322. -/
def maskMove1322 : CheckedMaskMove where
  level := 5
  source := 1854153
  destination := 44474
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1323. -/
def maskMove1323 : CheckedMaskMove where
  level := 5
  source := 1854169
  destination := 113971
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1324. -/
def maskMove1324 : CheckedMaskMove where
  level := 5
  source := 1854185
  destination := 59132
  witness := ⟨#[5, 0, 3, 4, 2, 6, 1], #[1, 6, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1325. -/
def maskMove1325 : CheckedMaskMove where
  level := 5
  source := 1854185
  destination := 59132
  witness := ⟨#[6, 0, 3, 4, 2, 5, 1], #[1, 6, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1326. -/
def maskMove1326 : CheckedMaskMove where
  level := 5
  source := 1854201
  destination := 375917
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1327. -/
def maskMove1327 : CheckedMaskMove where
  level := 5
  source := 1854201
  destination := 375917
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1328. -/
def maskMove1328 : CheckedMaskMove where
  level := 5
  source := 1854665
  destination := 44470
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1329. -/
def maskMove1329 : CheckedMaskMove where
  level := 5
  source := 1854681
  destination := 113977
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1330. -/
def maskMove1330 : CheckedMaskMove where
  level := 5
  source := 1854681
  destination := 113977
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1331. -/
def maskMove1331 : CheckedMaskMove where
  level := 5
  source := 1854697
  destination := 48695
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1332. -/
def maskMove1332 : CheckedMaskMove where
  level := 5
  source := 1854713
  destination := 375911
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1333. -/
def maskMove1333 : CheckedMaskMove where
  level := 5
  source := 1854713
  destination := 375911
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1334. -/
def maskMove1334 : CheckedMaskMove where
  level := 5
  source := 1855177
  destination := 44478
  witness := ⟨#[6, 0, 2, 5, 1, 4, 3], #[1, 4, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1335. -/
def maskMove1335 : CheckedMaskMove where
  level := 5
  source := 1855193
  destination := 113979
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1336. -/
def maskMove1336 : CheckedMaskMove where
  level := 5
  source := 1855209
  destination := 59133
  witness := ⟨#[5, 0, 3, 4, 2, 6, 1], #[1, 6, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1337. -/
def maskMove1337 : CheckedMaskMove where
  level := 5
  source := 1855209
  destination := 59133
  witness := ⟨#[6, 0, 3, 4, 2, 5, 1], #[1, 6, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1338. -/
def maskMove1338 : CheckedMaskMove where
  level := 5
  source := 1855225
  destination := 375919
  witness := ⟨#[3, 0, 1, 6, 5, 4, 2], #[1, 2, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1339. -/
def maskMove1339 : CheckedMaskMove where
  level := 5
  source := 1855225
  destination := 375919
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1340. -/
def maskMove1340 : CheckedMaskMove where
  level := 5
  source := 1861833
  destination := 48561
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1341. -/
def maskMove1341 : CheckedMaskMove where
  level := 5
  source := 1861833
  destination := 48561
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1342. -/
def maskMove1342 : CheckedMaskMove where
  level := 5
  source := 1861865
  destination := 113971
  witness := ⟨#[4, 1, 0, 6, 3, 5, 2], #[2, 1, 6, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1343. -/
def maskMove1343 : CheckedMaskMove where
  level := 5
  source := 1861881
  destination := 375917
  witness := ⟨#[2, 1, 0, 6, 5, 3, 4], #[2, 1, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1344. -/
def maskMove1344 : CheckedMaskMove where
  level := 5
  source := 1861881
  destination := 375917
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1345. -/
def maskMove1345 : CheckedMaskMove where
  level := 5
  source := 1862857
  destination := 48565
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1346. -/
def maskMove1346 : CheckedMaskMove where
  level := 5
  source := 1862873
  destination := 114041
  witness := ⟨#[5, 0, 1, 6, 3, 2, 4], #[1, 2, 5, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1347. -/
def maskMove1347 : CheckedMaskMove where
  level := 5
  source := 1862889
  destination := 114035
  witness := ⟨#[4, 1, 0, 6, 3, 5, 2], #[2, 1, 6, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1348. -/
def maskMove1348 : CheckedMaskMove where
  level := 5
  source := 1862889
  destination := 114035
  witness := ⟨#[5, 0, 1, 6, 3, 4, 2], #[1, 2, 6, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1349. -/
def maskMove1349 : CheckedMaskMove where
  level := 5
  source := 1862905
  destination := 376043
  witness := ⟨#[3, 1, 0, 6, 5, 4, 2], #[2, 1, 6, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1350. -/
def maskMove1350 : CheckedMaskMove where
  level := 5
  source := 1862905
  destination := 376043
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1351. -/
def maskMove1351 : CheckedMaskMove where
  level := 5
  source := 1863369
  destination := 48573
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1352. -/
def maskMove1352 : CheckedMaskMove where
  level := 5
  source := 1863369
  destination := 48573
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1353. -/
def maskMove1353 : CheckedMaskMove where
  level := 5
  source := 1863401
  destination := 114043
  witness := ⟨#[5, 0, 1, 6, 3, 4, 2], #[1, 2, 6, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1354. -/
def maskMove1354 : CheckedMaskMove where
  level := 5
  source := 1863417
  destination := 376047
  witness := ⟨#[4, 0, 1, 6, 5, 2, 3], #[1, 2, 5, 6, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1355. -/
def maskMove1355 : CheckedMaskMove where
  level := 5
  source := 1863417
  destination := 376047
  witness := ⟨#[4, 0, 1, 6, 5, 3, 2], #[1, 2, 6, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1356. -/
def maskMove1356 : CheckedMaskMove where
  level := 5
  source := 1968329
  destination := 44466
  witness := ⟨#[6, 0, 5, 2, 1, 4, 3], #[1, 4, 3, 6, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1357. -/
def maskMove1357 : CheckedMaskMove where
  level := 5
  source := 1968329
  destination := 44466
  witness := ⟨#[6, 1, 4, 3, 0, 5, 2], #[4, 1, 6, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1358. -/
def maskMove1358 : CheckedMaskMove where
  level := 5
  source := 1968345
  destination := 113969
  witness := ⟨#[4, 1, 6, 0, 2, 3, 5], #[3, 1, 4, 5, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1359. -/
def maskMove1359 : CheckedMaskMove where
  level := 5
  source := 1968345
  destination := 113969
  witness := ⟨#[5, 0, 6, 1, 2, 3, 4], #[1, 3, 4, 5, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1360. -/
def maskMove1360 : CheckedMaskMove where
  level := 5
  source := 1968361
  destination := 48693
  witness := ⟨#[5, 2, 4, 3, 1, 6, 0], #[6, 4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1361. -/
def maskMove1361 : CheckedMaskMove where
  level := 5
  source := 1968377
  destination := 375909
  witness := ⟨#[2, 1, 6, 0, 4, 5, 3], #[3, 1, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1362. -/
def maskMove1362 : CheckedMaskMove where
  level := 5
  source := 1968377
  destination := 375909
  witness := ⟨#[3, 0, 6, 1, 4, 5, 2], #[1, 3, 6, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1363. -/
def maskMove1363 : CheckedMaskMove where
  level := 5
  source := 1968841
  destination := 44474
  witness := ⟨#[6, 0, 5, 2, 1, 4, 3], #[1, 4, 3, 6, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1364. -/
def maskMove1364 : CheckedMaskMove where
  level := 5
  source := 1968857
  destination := 113971
  witness := ⟨#[5, 0, 6, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1365. -/
def maskMove1365 : CheckedMaskMove where
  level := 5
  source := 1968873
  destination := 59132
  witness := ⟨#[5, 0, 4, 3, 2, 6, 1], #[1, 6, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1366. -/
def maskMove1366 : CheckedMaskMove where
  level := 5
  source := 1968889
  destination := 375917
  witness := ⟨#[3, 0, 6, 1, 5, 4, 2], #[1, 3, 6, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1367. -/
def maskMove1367 : CheckedMaskMove where
  level := 5
  source := 1969353
  destination := 44470
  witness := ⟨#[6, 0, 5, 2, 1, 4, 3], #[1, 4, 3, 6, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1368. -/
def maskMove1368 : CheckedMaskMove where
  level := 5
  source := 1969369
  destination := 113977
  witness := ⟨#[5, 0, 6, 1, 2, 3, 4], #[1, 3, 4, 5, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1369. -/
def maskMove1369 : CheckedMaskMove where
  level := 5
  source := 1969385
  destination := 48695
  witness := ⟨#[5, 2, 4, 3, 1, 6, 0], #[6, 4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1370. -/
def maskMove1370 : CheckedMaskMove where
  level := 5
  source := 1969401
  destination := 375911
  witness := ⟨#[3, 0, 6, 1, 4, 5, 2], #[1, 3, 6, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1371. -/
def maskMove1371 : CheckedMaskMove where
  level := 5
  source := 1969865
  destination := 44478
  witness := ⟨#[6, 0, 5, 2, 1, 4, 3], #[1, 4, 3, 6, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1372. -/
def maskMove1372 : CheckedMaskMove where
  level := 5
  source := 1969881
  destination := 113979
  witness := ⟨#[5, 0, 6, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1373. -/
def maskMove1373 : CheckedMaskMove where
  level := 5
  source := 1969897
  destination := 59133
  witness := ⟨#[5, 0, 4, 3, 2, 6, 1], #[1, 6, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1374. -/
def maskMove1374 : CheckedMaskMove where
  level := 5
  source := 1969913
  destination := 375919
  witness := ⟨#[3, 0, 6, 1, 5, 4, 2], #[1, 3, 6, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1375. -/
def maskMove1375 : CheckedMaskMove where
  level := 5
  source := 1976521
  destination := 111988
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1376. -/
def maskMove1376 : CheckedMaskMove where
  level := 5
  source := 1976521
  destination := 111988
  witness := ⟨#[6, 0, 5, 3, 1, 2, 4], #[1, 4, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1377. -/
def maskMove1377 : CheckedMaskMove where
  level := 5
  source := 1976521
  destination := 111988
  witness := ⟨#[6, 1, 2, 4, 0, 5, 3], #[4, 1, 2, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1378. -/
def maskMove1378 : CheckedMaskMove where
  level := 5
  source := 1976521
  destination := 111988
  witness := ⟨#[6, 1, 4, 2, 0, 3, 5], #[4, 1, 3, 5, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1379. -/
def maskMove1379 : CheckedMaskMove where
  level := 5
  source := 1976553
  destination := 120444
  witness := ⟨#[4, 2, 1, 6, 3, 5, 0], #[6, 2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1380. -/
def maskMove1380 : CheckedMaskMove where
  level := 5
  source := 1976553
  destination := 120444
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1381. -/
def maskMove1381 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[0, 5, 3, 4, 6, 2, 1], #[0, 6, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1382. -/
def maskMove1382 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[0, 5, 4, 3, 6, 1, 2], #[0, 5, 6, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1383. -/
def maskMove1383 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[1, 4, 3, 5, 6, 2, 0], #[6, 0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1384. -/
def maskMove1384 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[1, 4, 5, 3, 6, 0, 2], #[5, 0, 6, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1385. -/
def maskMove1385 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1386. -/
def maskMove1386 : CheckedMaskMove where
  level := 5
  source := 1976569
  destination := 380275
  witness := ⟨#[2, 3, 5, 4, 6, 0, 1], #[5, 6, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1387. -/
def maskMove1387 : CheckedMaskMove where
  level := 5
  source := 1977545
  destination := 111990
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1388. -/
def maskMove1388 : CheckedMaskMove where
  level := 5
  source := 1977561
  destination := 120700
  witness := ⟨#[5, 1, 6, 2, 3, 0, 4], #[5, 1, 3, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1389. -/
def maskMove1389 : CheckedMaskMove where
  level := 5
  source := 1977561
  destination := 120700
  witness := ⟨#[6, 0, 5, 3, 2, 1, 4], #[1, 5, 4, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1390. -/
def maskMove1390 : CheckedMaskMove where
  level := 5
  source := 1977577
  destination := 120445
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1391. -/
def maskMove1391 : CheckedMaskMove where
  level := 5
  source := 1977593
  destination := 380279
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1392. -/
def maskMove1392 : CheckedMaskMove where
  level := 5
  source := 1978057
  destination := 111998
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1393. -/
def maskMove1393 : CheckedMaskMove where
  level := 5
  source := 1978057
  destination := 111998
  witness := ⟨#[6, 0, 5, 3, 1, 2, 4], #[1, 4, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1394. -/
def maskMove1394 : CheckedMaskMove where
  level := 5
  source := 1978089
  destination := 120701
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1395. -/
def maskMove1395 : CheckedMaskMove where
  level := 5
  source := 1978089
  destination := 120701
  witness := ⟨#[6, 0, 3, 5, 2, 4, 1], #[1, 6, 4, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1396. -/
def maskMove1396 : CheckedMaskMove where
  level := 5
  source := 1978105
  destination := 380407
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1397. -/
def maskMove1397 : CheckedMaskMove where
  level := 5
  source := 1978105
  destination := 380407
  witness := ⟨#[2, 3, 5, 4, 6, 0, 1], #[5, 6, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1398. -/
def maskMove1398 : CheckedMaskMove where
  level := 5
  source := 1984713
  destination := 48561
  witness := ⟨#[5, 2, 3, 4, 0, 6, 1], #[4, 6, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1399. -/
def maskMove1399 : CheckedMaskMove where
  level := 5
  source := 1984713
  destination := 48561
  witness := ⟨#[5, 2, 4, 3, 0, 6, 1], #[4, 6, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1400. -/
def maskMove1400 : CheckedMaskMove where
  level := 5
  source := 1984729
  destination := 378106
  witness := ⟨#[1, 3, 4, 5, 2, 6, 0], #[6, 0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1401. -/
def maskMove1401 : CheckedMaskMove where
  level := 5
  source := 1984729
  destination := 378106
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1402. -/
def maskMove1402 : CheckedMaskMove where
  level := 5
  source := 1984729
  destination := 378106
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1403. -/
def maskMove1403 : CheckedMaskMove where
  level := 5
  source := 1984729
  destination := 378106
  witness := ⟨#[3, 1, 2, 6, 5, 4, 0], #[6, 1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1404. -/
def maskMove1404 : CheckedMaskMove where
  level := 5
  source := 1984729
  destination := 378106
  witness := ⟨#[3, 1, 6, 2, 4, 5, 0], #[6, 1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1405. -/
def maskMove1405 : CheckedMaskMove where
  level := 5
  source := 1984745
  destination := 48701
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1406. -/
def maskMove1406 : CheckedMaskMove where
  level := 5
  source := 1984745
  destination := 48701
  witness := ⟨#[5, 2, 4, 3, 1, 6, 0], #[6, 4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1407. -/
def maskMove1407 : CheckedMaskMove where
  level := 5
  source := 1984761
  destination := 378107
  witness := ⟨#[1, 3, 4, 5, 2, 6, 0], #[6, 0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0010
end

section
namespace EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0011


/-- The checked mask and mark relabeling witness at position 1408. -/
def maskMove1408 : CheckedMaskMove where
  level := 5
  source := 1984761
  destination := 378107
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1409. -/
def maskMove1409 : CheckedMaskMove where
  level := 5
  source := 1984761
  destination := 378107
  witness := ⟨#[1, 3, 5, 4, 2, 6, 0], #[6, 0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1410. -/
def maskMove1410 : CheckedMaskMove where
  level := 5
  source := 1985225
  destination := 48764
  witness := ⟨#[6, 0, 3, 4, 1, 5, 2], #[1, 4, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1411. -/
def maskMove1411 : CheckedMaskMove where
  level := 5
  source := 1985241
  destination := 378358
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1412. -/
def maskMove1412 : CheckedMaskMove where
  level := 5
  source := 1985241
  destination := 378358
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1413. -/
def maskMove1413 : CheckedMaskMove where
  level := 5
  source := 1985257
  destination := 59326
  witness := ⟨#[5, 1, 3, 4, 2, 6, 0], #[6, 1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1414. -/
def maskMove1414 : CheckedMaskMove where
  level := 5
  source := 1985257
  destination := 59326
  witness := ⟨#[5, 1, 4, 3, 2, 6, 0], #[6, 1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1415. -/
def maskMove1415 : CheckedMaskMove where
  level := 5
  source := 1985257
  destination := 59326
  witness := ⟨#[6, 1, 3, 4, 2, 5, 0], #[6, 1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1416. -/
def maskMove1416 : CheckedMaskMove where
  level := 5
  source := 1985273
  destination := 378366
  witness := ⟨#[3, 1, 2, 6, 5, 4, 0], #[6, 1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1417. -/
def maskMove1417 : CheckedMaskMove where
  level := 5
  source := 1985273
  destination := 378366
  witness := ⟨#[3, 1, 6, 2, 5, 4, 0], #[6, 1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1418. -/
def maskMove1418 : CheckedMaskMove where
  level := 5
  source := 1985273
  destination := 378366
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1419. -/
def maskMove1419 : CheckedMaskMove where
  level := 5
  source := 1985737
  destination := 48625
  witness := ⟨#[5, 2, 3, 4, 0, 6, 1], #[4, 6, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1420. -/
def maskMove1420 : CheckedMaskMove where
  level := 5
  source := 1985737
  destination := 48625
  witness := ⟨#[5, 2, 4, 3, 0, 6, 1], #[4, 6, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1421. -/
def maskMove1421 : CheckedMaskMove where
  level := 5
  source := 1985753
  destination := 378107
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1422. -/
def maskMove1422 : CheckedMaskMove where
  level := 5
  source := 1985753
  destination := 378107
  witness := ⟨#[3, 1, 2, 6, 5, 4, 0], #[6, 1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1423. -/
def maskMove1423 : CheckedMaskMove where
  level := 5
  source := 1985753
  destination := 378107
  witness := ⟨#[3, 1, 6, 2, 4, 5, 0], #[6, 1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1424. -/
def maskMove1424 : CheckedMaskMove where
  level := 5
  source := 1985769
  destination := 48703
  witness := ⟨#[5, 2, 3, 4, 1, 6, 0], #[6, 4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1425. -/
def maskMove1425 : CheckedMaskMove where
  level := 5
  source := 1985769
  destination := 48703
  witness := ⟨#[5, 2, 4, 3, 1, 6, 0], #[6, 4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1426. -/
def maskMove1426 : CheckedMaskMove where
  level := 5
  source := 1985785
  destination := 378111
  witness := ⟨#[1, 3, 4, 5, 2, 6, 0], #[6, 0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1427. -/
def maskMove1427 : CheckedMaskMove where
  level := 5
  source := 1985785
  destination := 378111
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1428. -/
def maskMove1428 : CheckedMaskMove where
  level := 5
  source := 1985785
  destination := 378111
  witness := ⟨#[3, 1, 2, 6, 4, 5, 0], #[6, 1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1429. -/
def maskMove1429 : CheckedMaskMove where
  level := 5
  source := 1985785
  destination := 378111
  witness := ⟨#[3, 1, 2, 6, 5, 4, 0], #[6, 1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1430. -/
def maskMove1430 : CheckedMaskMove where
  level := 5
  source := 1985785
  destination := 378111
  witness := ⟨#[3, 1, 6, 2, 4, 5, 0], #[6, 1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1431. -/
def maskMove1431 : CheckedMaskMove where
  level := 5
  source := 1986249
  destination := 48766
  witness := ⟨#[6, 0, 3, 4, 1, 5, 2], #[1, 4, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1432. -/
def maskMove1432 : CheckedMaskMove where
  level := 5
  source := 1986265
  destination := 378359
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1433. -/
def maskMove1433 : CheckedMaskMove where
  level := 5
  source := 1986265
  destination := 378359
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1434. -/
def maskMove1434 : CheckedMaskMove where
  level := 5
  source := 1986281
  destination := 59327
  witness := ⟨#[5, 1, 3, 4, 2, 6, 0], #[6, 1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1435. -/
def maskMove1435 : CheckedMaskMove where
  level := 5
  source := 1986281
  destination := 59327
  witness := ⟨#[5, 1, 4, 3, 2, 6, 0], #[6, 1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1436. -/
def maskMove1436 : CheckedMaskMove where
  level := 5
  source := 1986281
  destination := 59327
  witness := ⟨#[6, 1, 3, 4, 2, 5, 0], #[6, 1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1437. -/
def maskMove1437 : CheckedMaskMove where
  level := 5
  source := 1986297
  destination := 378367
  witness := ⟨#[3, 1, 2, 6, 5, 4, 0], #[6, 1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1438. -/
def maskMove1438 : CheckedMaskMove where
  level := 5
  source := 1986297
  destination := 378367
  witness := ⟨#[3, 1, 6, 2, 5, 4, 0], #[6, 1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1439. -/
def maskMove1439 : CheckedMaskMove where
  level := 5
  source := 1986297
  destination := 378367
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1440. -/
def maskMove1440 : CheckedMaskMove where
  level := 5
  source := 1992905
  destination := 114036
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1441. -/
def maskMove1441 : CheckedMaskMove where
  level := 5
  source := 1992905
  destination := 114036
  witness := ⟨#[6, 1, 2, 4, 0, 5, 3], #[4, 1, 2, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1442. -/
def maskMove1442 : CheckedMaskMove where
  level := 5
  source := 1992921
  destination := 380278
  witness := ⟨#[1, 4, 3, 5, 6, 2, 0], #[6, 0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1443. -/
def maskMove1443 : CheckedMaskMove where
  level := 5
  source := 1992921
  destination := 380278
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1444. -/
def maskMove1444 : CheckedMaskMove where
  level := 5
  source := 1992937
  destination := 120445
  witness := ⟨#[4, 2, 1, 6, 3, 5, 0], #[6, 2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1445. -/
def maskMove1445 : CheckedMaskMove where
  level := 5
  source := 1992953
  destination := 380279
  witness := ⟨#[1, 4, 3, 5, 6, 2, 0], #[6, 0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1446. -/
def maskMove1446 : CheckedMaskMove where
  level := 5
  source := 1993417
  destination := 114044
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1447. -/
def maskMove1447 : CheckedMaskMove where
  level := 5
  source := 1993433
  destination := 380406
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1448. -/
def maskMove1448 : CheckedMaskMove where
  level := 5
  source := 1993433
  destination := 380406
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1449. -/
def maskMove1449 : CheckedMaskMove where
  level := 5
  source := 1993449
  destination := 120702
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1450. -/
def maskMove1450 : CheckedMaskMove where
  level := 5
  source := 1993465
  destination := 380411
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1451. -/
def maskMove1451 : CheckedMaskMove where
  level := 5
  source := 1993929
  destination := 114038
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1452. -/
def maskMove1452 : CheckedMaskMove where
  level := 5
  source := 1993945
  destination := 380279
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1453. -/
def maskMove1453 : CheckedMaskMove where
  level := 5
  source := 1993961
  destination := 120447
  witness := ⟨#[4, 2, 1, 6, 3, 5, 0], #[6, 2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1454. -/
def maskMove1454 : CheckedMaskMove where
  level := 5
  source := 1993961
  destination := 120447
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1455. -/
def maskMove1455 : CheckedMaskMove where
  level := 5
  source := 1993977
  destination := 380287
  witness := ⟨#[1, 4, 3, 5, 6, 2, 0], #[6, 0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1456. -/
def maskMove1456 : CheckedMaskMove where
  level := 5
  source := 1993977
  destination := 380287
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1457. -/
def maskMove1457 : CheckedMaskMove where
  level := 5
  source := 1993977
  destination := 380287
  witness := ⟨#[3, 2, 1, 6, 5, 4, 0], #[6, 2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1458. -/
def maskMove1458 : CheckedMaskMove where
  level := 5
  source := 1993977
  destination := 380287
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1459. -/
def maskMove1459 : CheckedMaskMove where
  level := 5
  source := 1994441
  destination := 114046
  witness := ⟨#[6, 0, 3, 5, 1, 4, 2], #[1, 4, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1460. -/
def maskMove1460 : CheckedMaskMove where
  level := 5
  source := 1994457
  destination := 380407
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1461. -/
def maskMove1461 : CheckedMaskMove where
  level := 5
  source := 1994457
  destination := 380407
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1462. -/
def maskMove1462 : CheckedMaskMove where
  level := 5
  source := 1994473
  destination := 120703
  witness := ⟨#[5, 1, 2, 6, 3, 4, 0], #[6, 1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1463. -/
def maskMove1463 : CheckedMaskMove where
  level := 5
  source := 1994489
  destination := 380415
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1464. -/
def maskMove1464 : CheckedMaskMove where
  level := 5
  source := 1994489
  destination := 380415
  witness := ⟨#[4, 1, 2, 6, 5, 3, 0], #[6, 1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1465. -/
def maskMove1465 : CheckedMaskMove where
  level := 5
  source := 2058441
  destination := 376056
  witness := ⟨#[6, 0, 4, 5, 1, 2, 3], #[1, 4, 5, 6, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1466. -/
def maskMove1466 : CheckedMaskMove where
  level := 5
  source := 2058441
  destination := 376056
  witness := ⟨#[6, 0, 4, 5, 1, 3, 2], #[1, 4, 6, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1467. -/
def maskMove1467 : CheckedMaskMove where
  level := 5
  source := 2058441
  destination := 376056
  witness := ⟨#[6, 1, 2, 3, 0, 4, 5], #[4, 1, 2, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1468. -/
def maskMove1468 : CheckedMaskMove where
  level := 5
  source := 2058441
  destination := 376056
  witness := ⟨#[6, 1, 2, 3, 0, 5, 4], #[4, 1, 2, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1469. -/
def maskMove1469 : CheckedMaskMove where
  level := 5
  source := 2058441
  destination := 376056
  witness := ⟨#[6, 1, 3, 2, 0, 5, 4], #[4, 1, 3, 2, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1470. -/
def maskMove1470 : CheckedMaskMove where
  level := 5
  source := 2058473
  destination := 380731
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1471. -/
def maskMove1471 : CheckedMaskMove where
  level := 5
  source := 2058473
  destination := 380731
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1472. -/
def maskMove1472 : CheckedMaskMove where
  level := 5
  source := 2058489
  destination := 380795
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1473. -/
def maskMove1473 : CheckedMaskMove where
  level := 5
  source := 2058489
  destination := 380795
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1474. -/
def maskMove1474 : CheckedMaskMove where
  level := 5
  source := 2058489
  destination := 380795
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1475. -/
def maskMove1475 : CheckedMaskMove where
  level := 5
  source := 2059465
  destination := 376058
  witness := ⟨#[6, 0, 4, 5, 1, 3, 2], #[1, 4, 6, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1476. -/
def maskMove1476 : CheckedMaskMove where
  level := 5
  source := 2059465
  destination := 376058
  witness := ⟨#[6, 0, 5, 4, 1, 3, 2], #[1, 4, 6, 5, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1477. -/
def maskMove1477 : CheckedMaskMove where
  level := 5
  source := 2059481
  destination := 380797
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1478. -/
def maskMove1478 : CheckedMaskMove where
  level := 5
  source := 2059481
  destination := 380797
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1479. -/
def maskMove1479 : CheckedMaskMove where
  level := 5
  source := 2059497
  destination := 380735
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1480. -/
def maskMove1480 : CheckedMaskMove where
  level := 5
  source := 2059497
  destination := 380735
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1481. -/
def maskMove1481 : CheckedMaskMove where
  level := 5
  source := 2059497
  destination := 380735
  witness := ⟨#[6, 1, 4, 5, 2, 3, 0], #[6, 1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1482. -/
def maskMove1482 : CheckedMaskMove where
  level := 5
  source := 2059497
  destination := 380735
  witness := ⟨#[6, 1, 5, 4, 2, 3, 0], #[6, 1, 4, 5, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1483. -/
def maskMove1483 : CheckedMaskMove where
  level := 5
  source := 2059513
  destination := 380799
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1484. -/
def maskMove1484 : CheckedMaskMove where
  level := 5
  source := 2059513
  destination := 380799
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1485. -/
def maskMove1485 : CheckedMaskMove where
  level := 5
  source := 2059977
  destination := 376062
  witness := ⟨#[6, 0, 4, 5, 1, 2, 3], #[1, 4, 5, 6, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1486. -/
def maskMove1486 : CheckedMaskMove where
  level := 5
  source := 2059977
  destination := 376062
  witness := ⟨#[6, 0, 4, 5, 1, 3, 2], #[1, 4, 6, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1487. -/
def maskMove1487 : CheckedMaskMove where
  level := 5
  source := 2060009
  destination := 380863
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1488. -/
def maskMove1488 : CheckedMaskMove where
  level := 5
  source := 2060009
  destination := 380863
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1489. -/
def maskMove1489 : CheckedMaskMove where
  level := 5
  source := 2060009
  destination := 380863
  witness := ⟨#[6, 1, 4, 5, 2, 3, 0], #[6, 1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1490. -/
def maskMove1490 : CheckedMaskMove where
  level := 5
  source := 2060009
  destination := 380863
  witness := ⟨#[6, 1, 5, 4, 2, 3, 0], #[6, 1, 4, 5, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1491. -/
def maskMove1491 : CheckedMaskMove where
  level := 5
  source := 2060025
  destination := 380927
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1492. -/
def maskMove1492 : CheckedMaskMove where
  level := 5
  source := 2060025
  destination := 380927
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1493. -/
def maskMove1493 : CheckedMaskMove where
  level := 5
  source := 2060025
  destination := 380927
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block337.MaskMoves.Part0011
end
