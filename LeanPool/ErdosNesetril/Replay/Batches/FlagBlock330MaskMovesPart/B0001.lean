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
namespace EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0008


/-- The checked mask and mark relabeling witness at position 1024. -/
def maskMove1024 : CheckedMaskMove where
  level := 5
  source := 1271550
  destination := 113659
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1025. -/
def maskMove1025 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1026. -/
def maskMove1026 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1027. -/
def maskMove1027 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1028. -/
def maskMove1028 : CheckedMaskMove where
  level := 5
  source := 1573086
  destination := 7740
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1029. -/
def maskMove1029 : CheckedMaskMove where
  level := 5
  source := 1573118
  destination := 7741
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1030. -/
def maskMove1030 : CheckedMaskMove where
  level := 5
  source := 1573118
  destination := 7741
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1031. -/
def maskMove1031 : CheckedMaskMove where
  level := 5
  source := 1573118
  destination := 7741
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1032. -/
def maskMove1032 : CheckedMaskMove where
  level := 5
  source := 1573582
  destination := 7864
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1033. -/
def maskMove1033 : CheckedMaskMove where
  level := 5
  source := 1573582
  destination := 7864
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1034. -/
def maskMove1034 : CheckedMaskMove where
  level := 5
  source := 1573582
  destination := 7864
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1035. -/
def maskMove1035 : CheckedMaskMove where
  level := 5
  source := 1573598
  destination := 7868
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1036. -/
def maskMove1036 : CheckedMaskMove where
  level := 5
  source := 1573598
  destination := 7868
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1037. -/
def maskMove1037 : CheckedMaskMove where
  level := 5
  source := 1573614
  destination := 7866
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1038. -/
def maskMove1038 : CheckedMaskMove where
  level := 5
  source := 1573614
  destination := 7866
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1039. -/
def maskMove1039 : CheckedMaskMove where
  level := 5
  source := 1573630
  destination := 7870
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1040. -/
def maskMove1040 : CheckedMaskMove where
  level := 5
  source := 1573630
  destination := 7870
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1041. -/
def maskMove1041 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1042. -/
def maskMove1042 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1043. -/
def maskMove1043 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1044. -/
def maskMove1044 : CheckedMaskMove where
  level := 5
  source := 1574110
  destination := 7804
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1045. -/
def maskMove1045 : CheckedMaskMove where
  level := 5
  source := 1574142
  destination := 7805
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1046. -/
def maskMove1046 : CheckedMaskMove where
  level := 5
  source := 1574142
  destination := 7805
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1047. -/
def maskMove1047 : CheckedMaskMove where
  level := 5
  source := 1574142
  destination := 7805
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1048. -/
def maskMove1048 : CheckedMaskMove where
  level := 5
  source := 1574606
  destination := 7866
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1049. -/
def maskMove1049 : CheckedMaskMove where
  level := 5
  source := 1574606
  destination := 7866
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1050. -/
def maskMove1050 : CheckedMaskMove where
  level := 5
  source := 1574622
  destination := 7932
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1051. -/
def maskMove1051 : CheckedMaskMove where
  level := 5
  source := 1574622
  destination := 7932
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1052. -/
def maskMove1052 : CheckedMaskMove where
  level := 5
  source := 1574638
  destination := 7930
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1053. -/
def maskMove1053 : CheckedMaskMove where
  level := 5
  source := 1574638
  destination := 7930
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1054. -/
def maskMove1054 : CheckedMaskMove where
  level := 5
  source := 1574638
  destination := 7930
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1055. -/
def maskMove1055 : CheckedMaskMove where
  level := 5
  source := 1574654
  destination := 7934
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1056. -/
def maskMove1056 : CheckedMaskMove where
  level := 5
  source := 1574654
  destination := 7934
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1057. -/
def maskMove1057 : CheckedMaskMove where
  level := 5
  source := 1581262
  destination := 44340
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1058. -/
def maskMove1058 : CheckedMaskMove where
  level := 5
  source := 1581262
  destination := 44340
  witness := ⟨#[3, 5, 0, 2, 4, 6, 1], #[2, 6, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1059. -/
def maskMove1059 : CheckedMaskMove where
  level := 5
  source := 1581278
  destination := 44348
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1060. -/
def maskMove1060 : CheckedMaskMove where
  level := 5
  source := 1581278
  destination := 44348
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1061. -/
def maskMove1061 : CheckedMaskMove where
  level := 5
  source := 1581294
  destination := 44341
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1062. -/
def maskMove1062 : CheckedMaskMove where
  level := 5
  source := 1581310
  destination := 44349
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1063. -/
def maskMove1063 : CheckedMaskMove where
  level := 5
  source := 1581774
  destination := 44472
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1064. -/
def maskMove1064 : CheckedMaskMove where
  level := 5
  source := 1581790
  destination := 44476
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1065. -/
def maskMove1065 : CheckedMaskMove where
  level := 5
  source := 1581806
  destination := 44474
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1066. -/
def maskMove1066 : CheckedMaskMove where
  level := 5
  source := 1581822
  destination := 44478
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1067. -/
def maskMove1067 : CheckedMaskMove where
  level := 5
  source := 1582286
  destination := 44404
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1068. -/
def maskMove1068 : CheckedMaskMove where
  level := 5
  source := 1582286
  destination := 44404
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1069. -/
def maskMove1069 : CheckedMaskMove where
  level := 5
  source := 1582302
  destination := 44412
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1070. -/
def maskMove1070 : CheckedMaskMove where
  level := 5
  source := 1582302
  destination := 44412
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1071. -/
def maskMove1071 : CheckedMaskMove where
  level := 5
  source := 1582318
  destination := 44405
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1072. -/
def maskMove1072 : CheckedMaskMove where
  level := 5
  source := 1582318
  destination := 44405
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1073. -/
def maskMove1073 : CheckedMaskMove where
  level := 5
  source := 1582334
  destination := 44413
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1074. -/
def maskMove1074 : CheckedMaskMove where
  level := 5
  source := 1582798
  destination := 44536
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1075. -/
def maskMove1075 : CheckedMaskMove where
  level := 5
  source := 1582814
  destination := 44540
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1076. -/
def maskMove1076 : CheckedMaskMove where
  level := 5
  source := 1582830
  destination := 44538
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1077. -/
def maskMove1077 : CheckedMaskMove where
  level := 5
  source := 1582846
  destination := 44542
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1078. -/
def maskMove1078 : CheckedMaskMove where
  level := 5
  source := 1589470
  destination := 7868
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1079. -/
def maskMove1079 : CheckedMaskMove where
  level := 5
  source := 1589470
  destination := 7868
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1080. -/
def maskMove1080 : CheckedMaskMove where
  level := 5
  source := 1589502
  destination := 7869
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1081. -/
def maskMove1081 : CheckedMaskMove where
  level := 5
  source := 1589502
  destination := 7869
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1082. -/
def maskMove1082 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1083. -/
def maskMove1083 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1084. -/
def maskMove1084 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[1, 0, 3, 6, 4, 5, 2], #[1, 0, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1085. -/
def maskMove1085 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1086. -/
def maskMove1086 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[2, 0, 3, 5, 4, 6, 1], #[1, 6, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1087. -/
def maskMove1087 : CheckedMaskMove where
  level := 5
  source := 1589966
  destination := 15796
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1088. -/
def maskMove1088 : CheckedMaskMove where
  level := 5
  source := 1589982
  destination := 15804
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1089. -/
def maskMove1089 : CheckedMaskMove where
  level := 5
  source := 1589982
  destination := 15804
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1090. -/
def maskMove1090 : CheckedMaskMove where
  level := 5
  source := 1589982
  destination := 15804
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1091. -/
def maskMove1091 : CheckedMaskMove where
  level := 5
  source := 1589982
  destination := 15804
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1092. -/
def maskMove1092 : CheckedMaskMove where
  level := 5
  source := 1589998
  destination := 15797
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1093. -/
def maskMove1093 : CheckedMaskMove where
  level := 5
  source := 1589998
  destination := 15797
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1094. -/
def maskMove1094 : CheckedMaskMove where
  level := 5
  source := 1590014
  destination := 15805
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1095. -/
def maskMove1095 : CheckedMaskMove where
  level := 5
  source := 1590014
  destination := 15805
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1096. -/
def maskMove1096 : CheckedMaskMove where
  level := 5
  source := 1590494
  destination := 7932
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1097. -/
def maskMove1097 : CheckedMaskMove where
  level := 5
  source := 1590494
  destination := 7932
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1098. -/
def maskMove1098 : CheckedMaskMove where
  level := 5
  source := 1590526
  destination := 7933
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1099. -/
def maskMove1099 : CheckedMaskMove where
  level := 5
  source := 1590526
  destination := 7933
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1100. -/
def maskMove1100 : CheckedMaskMove where
  level := 5
  source := 1590990
  destination := 15797
  witness := ⟨#[2, 0, 3, 5, 4, 6, 1], #[1, 6, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1101. -/
def maskMove1101 : CheckedMaskMove where
  level := 5
  source := 1590990
  destination := 15797
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1102. -/
def maskMove1102 : CheckedMaskMove where
  level := 5
  source := 1591006
  destination := 15868
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1103. -/
def maskMove1103 : CheckedMaskMove where
  level := 5
  source := 1591006
  destination := 15868
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1104. -/
def maskMove1104 : CheckedMaskMove where
  level := 5
  source := 1591006
  destination := 15868
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1105. -/
def maskMove1105 : CheckedMaskMove where
  level := 5
  source := 1591006
  destination := 15868
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1106. -/
def maskMove1106 : CheckedMaskMove where
  level := 5
  source := 1591022
  destination := 15799
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1107. -/
def maskMove1107 : CheckedMaskMove where
  level := 5
  source := 1591022
  destination := 15799
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1108. -/
def maskMove1108 : CheckedMaskMove where
  level := 5
  source := 1591038
  destination := 15869
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1109. -/
def maskMove1109 : CheckedMaskMove where
  level := 5
  source := 1591038
  destination := 15869
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1110. -/
def maskMove1110 : CheckedMaskMove where
  level := 5
  source := 1597646
  destination := 44341
  witness := ⟨#[3, 5, 0, 2, 4, 6, 1], #[2, 6, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1111. -/
def maskMove1111 : CheckedMaskMove where
  level := 5
  source := 1597662
  destination := 44476
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1112. -/
def maskMove1112 : CheckedMaskMove where
  level := 5
  source := 1597678
  destination := 44403
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1113. -/
def maskMove1113 : CheckedMaskMove where
  level := 5
  source := 1597678
  destination := 44403
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1114. -/
def maskMove1114 : CheckedMaskMove where
  level := 5
  source := 1597694
  destination := 44477
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1115. -/
def maskMove1115 : CheckedMaskMove where
  level := 5
  source := 1598158
  destination := 48564
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1116. -/
def maskMove1116 : CheckedMaskMove where
  level := 5
  source := 1598158
  destination := 48564
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1117. -/
def maskMove1117 : CheckedMaskMove where
  level := 5
  source := 1598174
  destination := 48572
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1118. -/
def maskMove1118 : CheckedMaskMove where
  level := 5
  source := 1598174
  destination := 48572
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1119. -/
def maskMove1119 : CheckedMaskMove where
  level := 5
  source := 1598174
  destination := 48572
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1120. -/
def maskMove1120 : CheckedMaskMove where
  level := 5
  source := 1598174
  destination := 48572
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1121. -/
def maskMove1121 : CheckedMaskMove where
  level := 5
  source := 1598190
  destination := 48565
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1122. -/
def maskMove1122 : CheckedMaskMove where
  level := 5
  source := 1598206
  destination := 48573
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1123. -/
def maskMove1123 : CheckedMaskMove where
  level := 5
  source := 1598206
  destination := 48573
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1124. -/
def maskMove1124 : CheckedMaskMove where
  level := 5
  source := 1598670
  destination := 44406
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1125. -/
def maskMove1125 : CheckedMaskMove where
  level := 5
  source := 1598686
  destination := 44540
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1126. -/
def maskMove1126 : CheckedMaskMove where
  level := 5
  source := 1598702
  destination := 44407
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1127. -/
def maskMove1127 : CheckedMaskMove where
  level := 5
  source := 1598718
  destination := 44541
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1128. -/
def maskMove1128 : CheckedMaskMove where
  level := 5
  source := 1599182
  destination := 48628
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1129. -/
def maskMove1129 : CheckedMaskMove where
  level := 5
  source := 1599182
  destination := 48628
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1130. -/
def maskMove1130 : CheckedMaskMove where
  level := 5
  source := 1599198
  destination := 48636
  witness := ⟨#[0, 1, 3, 6, 5, 4, 2], #[0, 1, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1131. -/
def maskMove1131 : CheckedMaskMove where
  level := 5
  source := 1599198
  destination := 48636
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1132. -/
def maskMove1132 : CheckedMaskMove where
  level := 5
  source := 1599198
  destination := 48636
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1133. -/
def maskMove1133 : CheckedMaskMove where
  level := 5
  source := 1599198
  destination := 48636
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1134. -/
def maskMove1134 : CheckedMaskMove where
  level := 5
  source := 1599214
  destination := 48629
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1135. -/
def maskMove1135 : CheckedMaskMove where
  level := 5
  source := 1599230
  destination := 48637
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1136. -/
def maskMove1136 : CheckedMaskMove where
  level := 5
  source := 1599230
  destination := 48637
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1137. -/
def maskMove1137 : CheckedMaskMove where
  level := 5
  source := 1646798
  destination := 44856
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1138. -/
def maskMove1138 : CheckedMaskMove where
  level := 5
  source := 1646798
  destination := 44856
  witness := ⟨#[4, 6, 1, 0, 3, 5, 2], #[3, 2, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1139. -/
def maskMove1139 : CheckedMaskMove where
  level := 5
  source := 1646798
  destination := 44856
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1140. -/
def maskMove1140 : CheckedMaskMove where
  level := 5
  source := 1646814
  destination := 59065
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1141. -/
def maskMove1141 : CheckedMaskMove where
  level := 5
  source := 1646814
  destination := 59065
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1142. -/
def maskMove1142 : CheckedMaskMove where
  level := 5
  source := 1646814
  destination := 59065
  witness := ⟨#[1, 2, 5, 6, 3, 0, 4], #[5, 0, 1, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1143. -/
def maskMove1143 : CheckedMaskMove where
  level := 5
  source := 1646830
  destination := 48820
  witness := ⟨#[3, 6, 0, 1, 4, 5, 2], #[2, 3, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1144. -/
def maskMove1144 : CheckedMaskMove where
  level := 5
  source := 1646830
  destination := 48820
  witness := ⟨#[3, 6, 1, 0, 4, 5, 2], #[3, 2, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1145. -/
def maskMove1145 : CheckedMaskMove where
  level := 5
  source := 1646846
  destination := 59069
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1146. -/
def maskMove1146 : CheckedMaskMove where
  level := 5
  source := 1646846
  destination := 59069
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1147. -/
def maskMove1147 : CheckedMaskMove where
  level := 5
  source := 1647310
  destination := 59066
  witness := ⟨#[1, 2, 5, 6, 3, 0, 4], #[5, 0, 1, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1148. -/
def maskMove1148 : CheckedMaskMove where
  level := 5
  source := 1647310
  destination := 59066
  witness := ⟨#[1, 2, 6, 5, 3, 0, 4], #[5, 0, 1, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1149. -/
def maskMove1149 : CheckedMaskMove where
  level := 5
  source := 1647326
  destination := 59067
  witness := ⟨#[1, 2, 5, 6, 3, 0, 4], #[5, 0, 1, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1150. -/
def maskMove1150 : CheckedMaskMove where
  level := 5
  source := 1647326
  destination := 59067
  witness := ⟨#[1, 2, 6, 5, 3, 0, 4], #[5, 0, 1, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1151. -/
def maskMove1151 : CheckedMaskMove where
  level := 5
  source := 1647342
  destination := 59132
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0008
end

section
namespace EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0009


/-- The checked mask and mark relabeling witness at position 1152. -/
def maskMove1152 : CheckedMaskMove where
  level := 5
  source := 1647342
  destination := 59132
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1153. -/
def maskMove1153 : CheckedMaskMove where
  level := 5
  source := 1647358
  destination := 59133
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1154. -/
def maskMove1154 : CheckedMaskMove where
  level := 5
  source := 1647358
  destination := 59133
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1155. -/
def maskMove1155 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[0, 1, 5, 6, 4, 2, 3], #[0, 1, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1156. -/
def maskMove1156 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1157. -/
def maskMove1157 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1158. -/
def maskMove1158 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1159. -/
def maskMove1159 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1160. -/
def maskMove1160 : CheckedMaskMove where
  level := 5
  source := 1647822
  destination := 61112
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1161. -/
def maskMove1161 : CheckedMaskMove where
  level := 5
  source := 1647838
  destination := 61113
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1162. -/
def maskMove1162 : CheckedMaskMove where
  level := 5
  source := 1647838
  destination := 61113
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1163. -/
def maskMove1163 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[0, 1, 5, 6, 4, 2, 3], #[0, 1, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1164. -/
def maskMove1164 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1165. -/
def maskMove1165 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1166. -/
def maskMove1166 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1167. -/
def maskMove1167 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1168. -/
def maskMove1168 : CheckedMaskMove where
  level := 5
  source := 1647854
  destination := 61116
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1169. -/
def maskMove1169 : CheckedMaskMove where
  level := 5
  source := 1647870
  destination := 61117
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1170. -/
def maskMove1170 : CheckedMaskMove where
  level := 5
  source := 1647870
  destination := 61117
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1171. -/
def maskMove1171 : CheckedMaskMove where
  level := 5
  source := 1648334
  destination := 61176
  witness := ⟨#[0, 1, 5, 6, 4, 2, 3], #[0, 1, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1172. -/
def maskMove1172 : CheckedMaskMove where
  level := 5
  source := 1648334
  destination := 61176
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1173. -/
def maskMove1173 : CheckedMaskMove where
  level := 5
  source := 1648334
  destination := 61176
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1174. -/
def maskMove1174 : CheckedMaskMove where
  level := 5
  source := 1648334
  destination := 61176
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1175. -/
def maskMove1175 : CheckedMaskMove where
  level := 5
  source := 1648350
  destination := 61177
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1176. -/
def maskMove1176 : CheckedMaskMove where
  level := 5
  source := 1648350
  destination := 61177
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1177. -/
def maskMove1177 : CheckedMaskMove where
  level := 5
  source := 1648366
  destination := 61180
  witness := ⟨#[0, 1, 5, 6, 4, 2, 3], #[0, 1, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1178. -/
def maskMove1178 : CheckedMaskMove where
  level := 5
  source := 1648366
  destination := 61180
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1179. -/
def maskMove1179 : CheckedMaskMove where
  level := 5
  source := 1648366
  destination := 61180
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1180. -/
def maskMove1180 : CheckedMaskMove where
  level := 5
  source := 1648366
  destination := 61180
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1181. -/
def maskMove1181 : CheckedMaskMove where
  level := 5
  source := 1648382
  destination := 61181
  witness := ⟨#[0, 2, 5, 6, 4, 1, 3], #[0, 5, 1, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1182. -/
def maskMove1182 : CheckedMaskMove where
  level := 5
  source := 1648382
  destination := 61181
  witness := ⟨#[0, 2, 6, 5, 4, 1, 3], #[0, 5, 1, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1183. -/
def maskMove1183 : CheckedMaskMove where
  level := 5
  source := 1663182
  destination := 44858
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1184. -/
def maskMove1184 : CheckedMaskMove where
  level := 5
  source := 1663198
  destination := 111982
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1185. -/
def maskMove1185 : CheckedMaskMove where
  level := 5
  source := 1663198
  destination := 111982
  witness := ⟨#[2, 6, 0, 1, 5, 4, 3], #[2, 3, 0, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1186. -/
def maskMove1186 : CheckedMaskMove where
  level := 5
  source := 1663214
  destination := 48822
  witness := ⟨#[3, 6, 0, 1, 4, 5, 2], #[2, 3, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1187. -/
def maskMove1187 : CheckedMaskMove where
  level := 5
  source := 1663230
  destination := 111983
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1188. -/
def maskMove1188 : CheckedMaskMove where
  level := 5
  source := 1663694
  destination := 114040
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1189. -/
def maskMove1189 : CheckedMaskMove where
  level := 5
  source := 1663710
  destination := 114042
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1190. -/
def maskMove1190 : CheckedMaskMove where
  level := 5
  source := 1663726
  destination := 114041
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1191. -/
def maskMove1191 : CheckedMaskMove where
  level := 5
  source := 1663742
  destination := 114043
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1192. -/
def maskMove1192 : CheckedMaskMove where
  level := 5
  source := 1664206
  destination := 61113
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1193. -/
def maskMove1193 : CheckedMaskMove where
  level := 5
  source := 1664206
  destination := 61113
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1194. -/
def maskMove1194 : CheckedMaskMove where
  level := 5
  source := 1664222
  destination := 112122
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1195. -/
def maskMove1195 : CheckedMaskMove where
  level := 5
  source := 1664222
  destination := 112122
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1196. -/
def maskMove1196 : CheckedMaskMove where
  level := 5
  source := 1664238
  destination := 61117
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1197. -/
def maskMove1197 : CheckedMaskMove where
  level := 5
  source := 1664238
  destination := 61117
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1198. -/
def maskMove1198 : CheckedMaskMove where
  level := 5
  source := 1664254
  destination := 112123
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1199. -/
def maskMove1199 : CheckedMaskMove where
  level := 5
  source := 1664254
  destination := 112123
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1200. -/
def maskMove1200 : CheckedMaskMove where
  level := 5
  source := 1664718
  destination := 114168
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1201. -/
def maskMove1201 : CheckedMaskMove where
  level := 5
  source := 1664718
  destination := 114168
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1202. -/
def maskMove1202 : CheckedMaskMove where
  level := 5
  source := 1664734
  destination := 114170
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1203. -/
def maskMove1203 : CheckedMaskMove where
  level := 5
  source := 1664750
  destination := 114169
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1204. -/
def maskMove1204 : CheckedMaskMove where
  level := 5
  source := 1664750
  destination := 114169
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1205. -/
def maskMove1205 : CheckedMaskMove where
  level := 5
  source := 1664766
  destination := 114171
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1206. -/
def maskMove1206 : CheckedMaskMove where
  level := 5
  source := 1704158
  destination := 7868
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1207. -/
def maskMove1207 : CheckedMaskMove where
  level := 5
  source := 1704190
  destination := 7869
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1208. -/
def maskMove1208 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1209. -/
def maskMove1209 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1210. -/
def maskMove1210 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1211. -/
def maskMove1211 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1212. -/
def maskMove1212 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[2, 0, 5, 3, 4, 6, 1], #[1, 6, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1213. -/
def maskMove1213 : CheckedMaskMove where
  level := 5
  source := 1704654
  destination := 15796
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1214. -/
def maskMove1214 : CheckedMaskMove where
  level := 5
  source := 1704670
  destination := 15804
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1215. -/
def maskMove1215 : CheckedMaskMove where
  level := 5
  source := 1704670
  destination := 15804
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1216. -/
def maskMove1216 : CheckedMaskMove where
  level := 5
  source := 1704686
  destination := 15797
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1217. -/
def maskMove1217 : CheckedMaskMove where
  level := 5
  source := 1704686
  destination := 15797
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1218. -/
def maskMove1218 : CheckedMaskMove where
  level := 5
  source := 1704702
  destination := 15805
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1219. -/
def maskMove1219 : CheckedMaskMove where
  level := 5
  source := 1705182
  destination := 7932
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1220. -/
def maskMove1220 : CheckedMaskMove where
  level := 5
  source := 1705214
  destination := 7933
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1221. -/
def maskMove1221 : CheckedMaskMove where
  level := 5
  source := 1705678
  destination := 15797
  witness := ⟨#[2, 0, 5, 3, 4, 6, 1], #[1, 6, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1222. -/
def maskMove1222 : CheckedMaskMove where
  level := 5
  source := 1705678
  destination := 15797
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1223. -/
def maskMove1223 : CheckedMaskMove where
  level := 5
  source := 1705694
  destination := 15868
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1224. -/
def maskMove1224 : CheckedMaskMove where
  level := 5
  source := 1705694
  destination := 15868
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1225. -/
def maskMove1225 : CheckedMaskMove where
  level := 5
  source := 1705710
  destination := 15799
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1226. -/
def maskMove1226 : CheckedMaskMove where
  level := 5
  source := 1705710
  destination := 15799
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1227. -/
def maskMove1227 : CheckedMaskMove where
  level := 5
  source := 1705726
  destination := 15869
  witness := ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1228. -/
def maskMove1228 : CheckedMaskMove where
  level := 5
  source := 1712334
  destination := 44404
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1229. -/
def maskMove1229 : CheckedMaskMove where
  level := 5
  source := 1712334
  destination := 44404
  witness := ⟨#[3, 5, 0, 2, 4, 6, 1], #[2, 6, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1230. -/
def maskMove1230 : CheckedMaskMove where
  level := 5
  source := 1712350
  destination := 44858
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1231. -/
def maskMove1231 : CheckedMaskMove where
  level := 5
  source := 1712366
  destination := 44406
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1232. -/
def maskMove1232 : CheckedMaskMove where
  level := 5
  source := 1712382
  destination := 44859
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1233. -/
def maskMove1233 : CheckedMaskMove where
  level := 5
  source := 1712846
  destination := 48824
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1234. -/
def maskMove1234 : CheckedMaskMove where
  level := 5
  source := 1712846
  destination := 48824
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1235. -/
def maskMove1235 : CheckedMaskMove where
  level := 5
  source := 1712862
  destination := 48828
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1236. -/
def maskMove1236 : CheckedMaskMove where
  level := 5
  source := 1712878
  destination := 48825
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1237. -/
def maskMove1237 : CheckedMaskMove where
  level := 5
  source := 1712878
  destination := 48825
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1238. -/
def maskMove1238 : CheckedMaskMove where
  level := 5
  source := 1712894
  destination := 48829
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1239. -/
def maskMove1239 : CheckedMaskMove where
  level := 5
  source := 1713358
  destination := 44412
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1240. -/
def maskMove1240 : CheckedMaskMove where
  level := 5
  source := 1713358
  destination := 44412
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1241. -/
def maskMove1241 : CheckedMaskMove where
  level := 5
  source := 1713374
  destination := 44924
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1242. -/
def maskMove1242 : CheckedMaskMove where
  level := 5
  source := 1713374
  destination := 44924
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1243. -/
def maskMove1243 : CheckedMaskMove where
  level := 5
  source := 1713390
  destination := 44413
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1244. -/
def maskMove1244 : CheckedMaskMove where
  level := 5
  source := 1713406
  destination := 44925
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1245. -/
def maskMove1245 : CheckedMaskMove where
  level := 5
  source := 1713406
  destination := 44925
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1246. -/
def maskMove1246 : CheckedMaskMove where
  level := 5
  source := 1713870
  destination := 48826
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1247. -/
def maskMove1247 : CheckedMaskMove where
  level := 5
  source := 1713886
  destination := 48892
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1248. -/
def maskMove1248 : CheckedMaskMove where
  level := 5
  source := 1713902
  destination := 48827
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1249. -/
def maskMove1249 : CheckedMaskMove where
  level := 5
  source := 1713918
  destination := 48893
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1250. -/
def maskMove1250 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1251. -/
def maskMove1251 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1252. -/
def maskMove1252 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1253. -/
def maskMove1253 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1254. -/
def maskMove1254 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1255. -/
def maskMove1255 : CheckedMaskMove where
  level := 5
  source := 1720542
  destination := 8124
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1256. -/
def maskMove1256 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1257. -/
def maskMove1257 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1258. -/
def maskMove1258 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1259. -/
def maskMove1259 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1260. -/
def maskMove1260 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1261. -/
def maskMove1261 : CheckedMaskMove where
  level := 5
  source := 1720574
  destination := 8125
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1262. -/
def maskMove1262 : CheckedMaskMove where
  level := 5
  source := 1721038
  destination := 15804
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1263. -/
def maskMove1263 : CheckedMaskMove where
  level := 5
  source := 1721038
  destination := 15804
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1264. -/
def maskMove1264 : CheckedMaskMove where
  level := 5
  source := 1721038
  destination := 15804
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1265. -/
def maskMove1265 : CheckedMaskMove where
  level := 5
  source := 1721038
  destination := 15804
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1266. -/
def maskMove1266 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1267. -/
def maskMove1267 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1268. -/
def maskMove1268 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1269. -/
def maskMove1269 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1270. -/
def maskMove1270 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1271. -/
def maskMove1271 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1272. -/
def maskMove1272 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1273. -/
def maskMove1273 : CheckedMaskMove where
  level := 5
  source := 1721054
  destination := 16316
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1274. -/
def maskMove1274 : CheckedMaskMove where
  level := 5
  source := 1721070
  destination := 15805
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1275. -/
def maskMove1275 : CheckedMaskMove where
  level := 5
  source := 1721070
  destination := 15805
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1276. -/
def maskMove1276 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1277. -/
def maskMove1277 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1278. -/
def maskMove1278 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1279. -/
def maskMove1279 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0009
end

section
namespace EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0010


/-- The checked mask and mark relabeling witness at position 1280. -/
def maskMove1280 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1281. -/
def maskMove1281 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1282. -/
def maskMove1282 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1283. -/
def maskMove1283 : CheckedMaskMove where
  level := 5
  source := 1721086
  destination := 16317
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1284. -/
def maskMove1284 : CheckedMaskMove where
  level := 5
  source := 1721566
  destination := 8126
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1285. -/
def maskMove1285 : CheckedMaskMove where
  level := 5
  source := 1721566
  destination := 8126
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1286. -/
def maskMove1286 : CheckedMaskMove where
  level := 5
  source := 1721566
  destination := 8126
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1287. -/
def maskMove1287 : CheckedMaskMove where
  level := 5
  source := 1721598
  destination := 8127
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1288. -/
def maskMove1288 : CheckedMaskMove where
  level := 5
  source := 1721598
  destination := 8127
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1289. -/
def maskMove1289 : CheckedMaskMove where
  level := 5
  source := 1721598
  destination := 8127
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1290. -/
def maskMove1290 : CheckedMaskMove where
  level := 5
  source := 1722062
  destination := 15805
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1291. -/
def maskMove1291 : CheckedMaskMove where
  level := 5
  source := 1722062
  destination := 15805
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1292. -/
def maskMove1292 : CheckedMaskMove where
  level := 5
  source := 1722078
  destination := 16318
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1293. -/
def maskMove1293 : CheckedMaskMove where
  level := 5
  source := 1722078
  destination := 16318
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1294. -/
def maskMove1294 : CheckedMaskMove where
  level := 5
  source := 1722078
  destination := 16318
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1295. -/
def maskMove1295 : CheckedMaskMove where
  level := 5
  source := 1722078
  destination := 16318
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1296. -/
def maskMove1296 : CheckedMaskMove where
  level := 5
  source := 1722094
  destination := 15807
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1297. -/
def maskMove1297 : CheckedMaskMove where
  level := 5
  source := 1722094
  destination := 15807
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1298. -/
def maskMove1298 : CheckedMaskMove where
  level := 5
  source := 1722094
  destination := 15807
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1299. -/
def maskMove1299 : CheckedMaskMove where
  level := 5
  source := 1722094
  destination := 15807
  witness := ⟨#[2, 1, 4, 3, 5, 6, 0], #[6, 1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1300. -/
def maskMove1300 : CheckedMaskMove where
  level := 5
  source := 1722110
  destination := 16319
  witness := ⟨#[1, 2, 3, 4, 6, 5, 0], #[6, 0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1301. -/
def maskMove1301 : CheckedMaskMove where
  level := 5
  source := 1722110
  destination := 16319
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1302. -/
def maskMove1302 : CheckedMaskMove where
  level := 5
  source := 1722110
  destination := 16319
  witness := ⟨#[1, 2, 4, 3, 6, 5, 0], #[6, 0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1303. -/
def maskMove1303 : CheckedMaskMove where
  level := 5
  source := 1722110
  destination := 16319
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1304. -/
def maskMove1304 : CheckedMaskMove where
  level := 5
  source := 1728718
  destination := 44405
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1305. -/
def maskMove1305 : CheckedMaskMove where
  level := 5
  source := 1728718
  destination := 44405
  witness := ⟨#[3, 5, 0, 2, 4, 6, 1], #[2, 6, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1306. -/
def maskMove1306 : CheckedMaskMove where
  level := 5
  source := 1728734
  destination := 44922
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1307. -/
def maskMove1307 : CheckedMaskMove where
  level := 5
  source := 1728734
  destination := 44922
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1308. -/
def maskMove1308 : CheckedMaskMove where
  level := 5
  source := 1728750
  destination := 44407
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1309. -/
def maskMove1309 : CheckedMaskMove where
  level := 5
  source := 1728766
  destination := 44923
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1310. -/
def maskMove1310 : CheckedMaskMove where
  level := 5
  source := 1728766
  destination := 44923
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1311. -/
def maskMove1311 : CheckedMaskMove where
  level := 5
  source := 1729230
  destination := 48828
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1312. -/
def maskMove1312 : CheckedMaskMove where
  level := 5
  source := 1729246
  destination := 49084
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1313. -/
def maskMove1313 : CheckedMaskMove where
  level := 5
  source := 1729246
  destination := 49084
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1314. -/
def maskMove1314 : CheckedMaskMove where
  level := 5
  source := 1729246
  destination := 49084
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1315. -/
def maskMove1315 : CheckedMaskMove where
  level := 5
  source := 1729246
  destination := 49084
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1316. -/
def maskMove1316 : CheckedMaskMove where
  level := 5
  source := 1729262
  destination := 48829
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1317. -/
def maskMove1317 : CheckedMaskMove where
  level := 5
  source := 1729278
  destination := 49085
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1318. -/
def maskMove1318 : CheckedMaskMove where
  level := 5
  source := 1729278
  destination := 49085
  witness := ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1319. -/
def maskMove1319 : CheckedMaskMove where
  level := 5
  source := 1729278
  destination := 49085
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1320. -/
def maskMove1320 : CheckedMaskMove where
  level := 5
  source := 1729278
  destination := 49085
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1321. -/
def maskMove1321 : CheckedMaskMove where
  level := 5
  source := 1729742
  destination := 44413
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1322. -/
def maskMove1322 : CheckedMaskMove where
  level := 5
  source := 1729758
  destination := 44926
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1323. -/
def maskMove1323 : CheckedMaskMove where
  level := 5
  source := 1729774
  destination := 44415
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1324. -/
def maskMove1324 : CheckedMaskMove where
  level := 5
  source := 1729774
  destination := 44415
  witness := ⟨#[2, 4, 1, 3, 5, 6, 0], #[6, 2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1325. -/
def maskMove1325 : CheckedMaskMove where
  level := 5
  source := 1729790
  destination := 44927
  witness := ⟨#[1, 3, 2, 4, 6, 5, 0], #[6, 0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1326. -/
def maskMove1326 : CheckedMaskMove where
  level := 5
  source := 1730254
  destination := 48830
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1327. -/
def maskMove1327 : CheckedMaskMove where
  level := 5
  source := 1730270
  destination := 49086
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1328. -/
def maskMove1328 : CheckedMaskMove where
  level := 5
  source := 1730270
  destination := 49086
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1329. -/
def maskMove1329 : CheckedMaskMove where
  level := 5
  source := 1730286
  destination := 48831
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1330. -/
def maskMove1330 : CheckedMaskMove where
  level := 5
  source := 1730302
  destination := 49087
  witness := ⟨#[1, 2, 3, 5, 6, 4, 0], #[6, 0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1331. -/
def maskMove1331 : CheckedMaskMove where
  level := 5
  source := 1730302
  destination := 49087
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1332. -/
def maskMove1332 : CheckedMaskMove where
  level := 5
  source := 1777870
  destination := 44858
  witness := ⟨#[4, 6, 1, 0, 3, 5, 2], #[3, 2, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1333. -/
def maskMove1333 : CheckedMaskMove where
  level := 5
  source := 1777886
  destination := 111982
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1334. -/
def maskMove1334 : CheckedMaskMove where
  level := 5
  source := 1777886
  destination := 111982
  witness := ⟨#[2, 6, 1, 0, 5, 4, 3], #[3, 2, 0, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1335. -/
def maskMove1335 : CheckedMaskMove where
  level := 5
  source := 1777902
  destination := 48822
  witness := ⟨#[3, 6, 1, 0, 4, 5, 2], #[3, 2, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1336. -/
def maskMove1336 : CheckedMaskMove where
  level := 5
  source := 1777918
  destination := 111983
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1337. -/
def maskMove1337 : CheckedMaskMove where
  level := 5
  source := 1778382
  destination := 114040
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1338. -/
def maskMove1338 : CheckedMaskMove where
  level := 5
  source := 1778398
  destination := 114042
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1339. -/
def maskMove1339 : CheckedMaskMove where
  level := 5
  source := 1778414
  destination := 114041
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1340. -/
def maskMove1340 : CheckedMaskMove where
  level := 5
  source := 1778430
  destination := 114043
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1341. -/
def maskMove1341 : CheckedMaskMove where
  level := 5
  source := 1778894
  destination := 61113
  witness := ⟨#[3, 5, 2, 1, 4, 6, 0], #[6, 3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1342. -/
def maskMove1342 : CheckedMaskMove where
  level := 5
  source := 1778894
  destination := 61113
  witness := ⟨#[3, 6, 2, 1, 4, 5, 0], #[6, 3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1343. -/
def maskMove1343 : CheckedMaskMove where
  level := 5
  source := 1778910
  destination := 112122
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1344. -/
def maskMove1344 : CheckedMaskMove where
  level := 5
  source := 1778910
  destination := 112122
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1345. -/
def maskMove1345 : CheckedMaskMove where
  level := 5
  source := 1778926
  destination := 61117
  witness := ⟨#[3, 5, 2, 1, 4, 6, 0], #[6, 3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1346. -/
def maskMove1346 : CheckedMaskMove where
  level := 5
  source := 1778926
  destination := 61117
  witness := ⟨#[3, 6, 2, 1, 4, 5, 0], #[6, 3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1347. -/
def maskMove1347 : CheckedMaskMove where
  level := 5
  source := 1778942
  destination := 112123
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1348. -/
def maskMove1348 : CheckedMaskMove where
  level := 5
  source := 1778942
  destination := 112123
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1349. -/
def maskMove1349 : CheckedMaskMove where
  level := 5
  source := 1779406
  destination := 114168
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1350. -/
def maskMove1350 : CheckedMaskMove where
  level := 5
  source := 1779406
  destination := 114168
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1351. -/
def maskMove1351 : CheckedMaskMove where
  level := 5
  source := 1779422
  destination := 114170
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1352. -/
def maskMove1352 : CheckedMaskMove where
  level := 5
  source := 1779438
  destination := 114169
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1353. -/
def maskMove1353 : CheckedMaskMove where
  level := 5
  source := 1779438
  destination := 114169
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1354. -/
def maskMove1354 : CheckedMaskMove where
  level := 5
  source := 1779454
  destination := 114171
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1355. -/
def maskMove1355 : CheckedMaskMove where
  level := 5
  source := 1794254
  destination := 44922
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1356. -/
def maskMove1356 : CheckedMaskMove where
  level := 5
  source := 1794254
  destination := 44922
  witness := ⟨#[4, 6, 1, 0, 3, 5, 2], #[3, 2, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1357. -/
def maskMove1357 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1358. -/
def maskMove1358 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1359. -/
def maskMove1359 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[2, 6, 0, 1, 5, 4, 3], #[2, 3, 0, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1360. -/
def maskMove1360 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[2, 6, 1, 0, 5, 4, 3], #[3, 2, 0, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1361. -/
def maskMove1361 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[3, 6, 0, 1, 5, 4, 2], #[2, 3, 6, 0, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1362. -/
def maskMove1362 : CheckedMaskMove where
  level := 5
  source := 1794270
  destination := 112110
  witness := ⟨#[3, 6, 1, 0, 5, 4, 2], #[3, 2, 6, 0, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1363. -/
def maskMove1363 : CheckedMaskMove where
  level := 5
  source := 1794286
  destination := 48886
  witness := ⟨#[3, 6, 0, 1, 4, 5, 2], #[2, 3, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1364. -/
def maskMove1364 : CheckedMaskMove where
  level := 5
  source := 1794286
  destination := 48886
  witness := ⟨#[3, 6, 1, 0, 4, 5, 2], #[3, 2, 6, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1365. -/
def maskMove1365 : CheckedMaskMove where
  level := 5
  source := 1794302
  destination := 112111
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1366. -/
def maskMove1366 : CheckedMaskMove where
  level := 5
  source := 1794302
  destination := 112111
  witness := ⟨#[0, 5, 3, 2, 6, 4, 1], #[0, 6, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1367. -/
def maskMove1367 : CheckedMaskMove where
  level := 5
  source := 1794302
  destination := 112111
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1368. -/
def maskMove1368 : CheckedMaskMove where
  level := 5
  source := 1794302
  destination := 112111
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1369. -/
def maskMove1369 : CheckedMaskMove where
  level := 5
  source := 1794766
  destination := 114490
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1370. -/
def maskMove1370 : CheckedMaskMove where
  level := 5
  source := 1794766
  destination := 114490
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1371. -/
def maskMove1371 : CheckedMaskMove where
  level := 5
  source := 1794782
  destination := 114554
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1372. -/
def maskMove1372 : CheckedMaskMove where
  level := 5
  source := 1794782
  destination := 114554
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1373. -/
def maskMove1373 : CheckedMaskMove where
  level := 5
  source := 1794782
  destination := 114554
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1374. -/
def maskMove1374 : CheckedMaskMove where
  level := 5
  source := 1794782
  destination := 114554
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1375. -/
def maskMove1375 : CheckedMaskMove where
  level := 5
  source := 1794798
  destination := 114491
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1376. -/
def maskMove1376 : CheckedMaskMove where
  level := 5
  source := 1794798
  destination := 114491
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1377. -/
def maskMove1377 : CheckedMaskMove where
  level := 5
  source := 1794814
  destination := 114555
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1378. -/
def maskMove1378 : CheckedMaskMove where
  level := 5
  source := 1794814
  destination := 114555
  witness := ⟨#[0, 3, 5, 4, 6, 2, 1], #[0, 6, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1379. -/
def maskMove1379 : CheckedMaskMove where
  level := 5
  source := 1794814
  destination := 114555
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1380. -/
def maskMove1380 : CheckedMaskMove where
  level := 5
  source := 1794814
  destination := 114555
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1381. -/
def maskMove1381 : CheckedMaskMove where
  level := 5
  source := 1795278
  destination := 61115
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1382. -/
def maskMove1382 : CheckedMaskMove where
  level := 5
  source := 1795278
  destination := 61115
  witness := ⟨#[3, 5, 2, 1, 4, 6, 0], #[6, 3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1383. -/
def maskMove1383 : CheckedMaskMove where
  level := 5
  source := 1795278
  destination := 61115
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1384. -/
def maskMove1384 : CheckedMaskMove where
  level := 5
  source := 1795278
  destination := 61115
  witness := ⟨#[3, 6, 2, 1, 4, 5, 0], #[6, 3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1385. -/
def maskMove1385 : CheckedMaskMove where
  level := 5
  source := 1795294
  destination := 112126
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1386. -/
def maskMove1386 : CheckedMaskMove where
  level := 5
  source := 1795294
  destination := 112126
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1387. -/
def maskMove1387 : CheckedMaskMove where
  level := 5
  source := 1795310
  destination := 61119
  witness := ⟨#[3, 5, 1, 2, 4, 6, 0], #[6, 2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1388. -/
def maskMove1388 : CheckedMaskMove where
  level := 5
  source := 1795310
  destination := 61119
  witness := ⟨#[3, 5, 2, 1, 4, 6, 0], #[6, 3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1389. -/
def maskMove1389 : CheckedMaskMove where
  level := 5
  source := 1795310
  destination := 61119
  witness := ⟨#[3, 6, 1, 2, 4, 5, 0], #[6, 2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1390. -/
def maskMove1390 : CheckedMaskMove where
  level := 5
  source := 1795310
  destination := 61119
  witness := ⟨#[3, 6, 2, 1, 4, 5, 0], #[6, 3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1391. -/
def maskMove1391 : CheckedMaskMove where
  level := 5
  source := 1795326
  destination := 112127
  witness := ⟨#[1, 5, 2, 3, 6, 4, 0], #[6, 0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1392. -/
def maskMove1392 : CheckedMaskMove where
  level := 5
  source := 1795326
  destination := 112127
  witness := ⟨#[1, 5, 3, 2, 6, 4, 0], #[6, 0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1393. -/
def maskMove1393 : CheckedMaskMove where
  level := 5
  source := 1795790
  destination := 114494
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1394. -/
def maskMove1394 : CheckedMaskMove where
  level := 5
  source := 1795790
  destination := 114494
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1395. -/
def maskMove1395 : CheckedMaskMove where
  level := 5
  source := 1795790
  destination := 114494
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1396. -/
def maskMove1396 : CheckedMaskMove where
  level := 5
  source := 1795790
  destination := 114494
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1397. -/
def maskMove1397 : CheckedMaskMove where
  level := 5
  source := 1795806
  destination := 114558
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1398. -/
def maskMove1398 : CheckedMaskMove where
  level := 5
  source := 1795806
  destination := 114558
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1399. -/
def maskMove1399 : CheckedMaskMove where
  level := 5
  source := 1795822
  destination := 114495
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1400. -/
def maskMove1400 : CheckedMaskMove where
  level := 5
  source := 1795822
  destination := 114495
  witness := ⟨#[1, 2, 5, 4, 6, 3, 0], #[6, 0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1401. -/
def maskMove1401 : CheckedMaskMove where
  level := 5
  source := 1795822
  destination := 114495
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1402. -/
def maskMove1402 : CheckedMaskMove where
  level := 5
  source := 1795822
  destination := 114495
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1403. -/
def maskMove1403 : CheckedMaskMove where
  level := 5
  source := 1795838
  destination := 114559
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1404. -/
def maskMove1404 : CheckedMaskMove where
  level := 5
  source := 1795838
  destination := 114559
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1405. -/
def maskMove1405 : CheckedMaskMove where
  level := 5
  source := 1835214
  destination := 40498
  witness := ⟨#[0, 1, 5, 6, 2, 3, 4], #[0, 1, 4, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1406. -/
def maskMove1406 : CheckedMaskMove where
  level := 5
  source := 1835214
  destination := 40498
  witness := ⟨#[0, 1, 5, 6, 2, 4, 3], #[0, 1, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1407. -/
def maskMove1407 : CheckedMaskMove where
  level := 5
  source := 1835246
  destination := 40502
  witness := ⟨#[0, 1, 5, 6, 2, 4, 3], #[0, 1, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0010
end

section
namespace EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0011


/-- The checked mask and mark relabeling witness at position 1408. -/
def maskMove1408 : CheckedMaskMove where
  level := 5
  source := 1835246
  destination := 40502
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1409. -/
def maskMove1409 : CheckedMaskMove where
  level := 5
  source := 1835246
  destination := 40502
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1410. -/
def maskMove1410 : CheckedMaskMove where
  level := 5
  source := 1835262
  destination := 40510
  witness := ⟨#[0, 1, 5, 6, 2, 3, 4], #[0, 1, 4, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1411. -/
def maskMove1411 : CheckedMaskMove where
  level := 5
  source := 1835262
  destination := 40510
  witness := ⟨#[0, 1, 5, 6, 2, 4, 3], #[0, 1, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1412. -/
def maskMove1412 : CheckedMaskMove where
  level := 5
  source := 1835262
  destination := 40510
  witness := ⟨#[0, 1, 5, 6, 3, 2, 4], #[0, 1, 5, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1413. -/
def maskMove1413 : CheckedMaskMove where
  level := 5
  source := 1835262
  destination := 40510
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1414. -/
def maskMove1414 : CheckedMaskMove where
  level := 5
  source := 1835262
  destination := 40510
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1415. -/
def maskMove1415 : CheckedMaskMove where
  level := 5
  source := 1836238
  destination := 40564
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1416. -/
def maskMove1416 : CheckedMaskMove where
  level := 5
  source := 1836238
  destination := 40564
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1417. -/
def maskMove1417 : CheckedMaskMove where
  level := 5
  source := 1836238
  destination := 40564
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1418. -/
def maskMove1418 : CheckedMaskMove where
  level := 5
  source := 1836254
  destination := 40572
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1419. -/
def maskMove1419 : CheckedMaskMove where
  level := 5
  source := 1836254
  destination := 40572
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1420. -/
def maskMove1420 : CheckedMaskMove where
  level := 5
  source := 1836254
  destination := 40572
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1421. -/
def maskMove1421 : CheckedMaskMove where
  level := 5
  source := 1836270
  destination := 40566
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1422. -/
def maskMove1422 : CheckedMaskMove where
  level := 5
  source := 1836270
  destination := 40566
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1423. -/
def maskMove1423 : CheckedMaskMove where
  level := 5
  source := 1836286
  destination := 40574
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1424. -/
def maskMove1424 : CheckedMaskMove where
  level := 5
  source := 1836286
  destination := 40574
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1425. -/
def maskMove1425 : CheckedMaskMove where
  level := 5
  source := 1836286
  destination := 40574
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1426. -/
def maskMove1426 : CheckedMaskMove where
  level := 5
  source := 1836750
  destination := 40572
  witness := ⟨#[1, 0, 5, 6, 2, 3, 4], #[1, 0, 4, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1427. -/
def maskMove1427 : CheckedMaskMove where
  level := 5
  source := 1836750
  destination := 40572
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1428. -/
def maskMove1428 : CheckedMaskMove where
  level := 5
  source := 1836750
  destination := 40572
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1429. -/
def maskMove1429 : CheckedMaskMove where
  level := 5
  source := 1836782
  destination := 40698
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1430. -/
def maskMove1430 : CheckedMaskMove where
  level := 5
  source := 1836782
  destination := 40698
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1431. -/
def maskMove1431 : CheckedMaskMove where
  level := 5
  source := 1836782
  destination := 40698
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1432. -/
def maskMove1432 : CheckedMaskMove where
  level := 5
  source := 1836798
  destination := 40702
  witness := ⟨#[0, 1, 5, 6, 4, 2, 3], #[0, 1, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1433. -/
def maskMove1433 : CheckedMaskMove where
  level := 5
  source := 1836798
  destination := 40702
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1434. -/
def maskMove1434 : CheckedMaskMove where
  level := 5
  source := 1851598
  destination := 48692
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1435. -/
def maskMove1435 : CheckedMaskMove where
  level := 5
  source := 1851598
  destination := 48692
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1436. -/
def maskMove1436 : CheckedMaskMove where
  level := 5
  source := 1851614
  destination := 48700
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1437. -/
def maskMove1437 : CheckedMaskMove where
  level := 5
  source := 1851614
  destination := 48700
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1438. -/
def maskMove1438 : CheckedMaskMove where
  level := 5
  source := 1851630
  destination := 48694
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1439. -/
def maskMove1439 : CheckedMaskMove where
  level := 5
  source := 1851646
  destination := 48702
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1440. -/
def maskMove1440 : CheckedMaskMove where
  level := 5
  source := 1851646
  destination := 48702
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1441. -/
def maskMove1441 : CheckedMaskMove where
  level := 5
  source := 1852110
  destination := 48824
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1442. -/
def maskMove1442 : CheckedMaskMove where
  level := 5
  source := 1852110
  destination := 48824
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1443. -/
def maskMove1443 : CheckedMaskMove where
  level := 5
  source := 1852126
  destination := 48828
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1444. -/
def maskMove1444 : CheckedMaskMove where
  level := 5
  source := 1852142
  destination := 48826
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1445. -/
def maskMove1445 : CheckedMaskMove where
  level := 5
  source := 1852158
  destination := 48830
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1446. -/
def maskMove1446 : CheckedMaskMove where
  level := 5
  source := 1852622
  destination := 48756
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1447. -/
def maskMove1447 : CheckedMaskMove where
  level := 5
  source := 1852638
  destination := 48764
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1448. -/
def maskMove1448 : CheckedMaskMove where
  level := 5
  source := 1852638
  destination := 48764
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1449. -/
def maskMove1449 : CheckedMaskMove where
  level := 5
  source := 1852654
  destination := 48758
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1450. -/
def maskMove1450 : CheckedMaskMove where
  level := 5
  source := 1852670
  destination := 48766
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1451. -/
def maskMove1451 : CheckedMaskMove where
  level := 5
  source := 1852670
  destination := 48766
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1452. -/
def maskMove1452 : CheckedMaskMove where
  level := 5
  source := 1853134
  destination := 48826
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1453. -/
def maskMove1453 : CheckedMaskMove where
  level := 5
  source := 1853150
  destination := 48892
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1454. -/
def maskMove1454 : CheckedMaskMove where
  level := 5
  source := 1853166
  destination := 48890
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1455. -/
def maskMove1455 : CheckedMaskMove where
  level := 5
  source := 1853166
  destination := 48890
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1456. -/
def maskMove1456 : CheckedMaskMove where
  level := 5
  source := 1853182
  destination := 48894
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1457. -/
def maskMove1457 : CheckedMaskMove where
  level := 5
  source := 1859790
  destination := 48700
  witness := ⟨#[5, 6, 0, 1, 2, 3, 4], #[2, 3, 4, 5, 6, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1458. -/
def maskMove1458 : CheckedMaskMove where
  level := 5
  source := 1859790
  destination := 48700
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1459. -/
def maskMove1459 : CheckedMaskMove where
  level := 5
  source := 1859822
  destination := 113978
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1460. -/
def maskMove1460 : CheckedMaskMove where
  level := 5
  source := 1859822
  destination := 113978
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1461. -/
def maskMove1461 : CheckedMaskMove where
  level := 5
  source := 1859838
  destination := 113982
  witness := ⟨#[0, 1, 4, 6, 5, 2, 3], #[0, 1, 5, 6, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1462. -/
def maskMove1462 : CheckedMaskMove where
  level := 5
  source := 1859838
  destination := 113982
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1463. -/
def maskMove1463 : CheckedMaskMove where
  level := 5
  source := 1860814
  destination := 114040
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1464. -/
def maskMove1464 : CheckedMaskMove where
  level := 5
  source := 1860830
  destination := 114044
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1465. -/
def maskMove1465 : CheckedMaskMove where
  level := 5
  source := 1860846
  destination := 114042
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1466. -/
def maskMove1466 : CheckedMaskMove where
  level := 5
  source := 1860862
  destination := 114046
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1467. -/
def maskMove1467 : CheckedMaskMove where
  level := 5
  source := 1861326
  destination := 114168
  witness := ⟨#[0, 1, 4, 6, 5, 2, 3], #[0, 1, 5, 6, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1468. -/
def maskMove1468 : CheckedMaskMove where
  level := 5
  source := 1861326
  destination := 114168
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1469. -/
def maskMove1469 : CheckedMaskMove where
  level := 5
  source := 1861358
  destination := 114170
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1470. -/
def maskMove1470 : CheckedMaskMove where
  level := 5
  source := 1861374
  destination := 114174
  witness := ⟨#[0, 1, 4, 6, 5, 2, 3], #[0, 1, 5, 6, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1471. -/
def maskMove1471 : CheckedMaskMove where
  level := 5
  source := 1861374
  destination := 114174
  witness := ⟨#[0, 1, 4, 6, 5, 3, 2], #[0, 1, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1472. -/
def maskMove1472 : CheckedMaskMove where
  level := 5
  source := 1966286
  destination := 48692
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1473. -/
def maskMove1473 : CheckedMaskMove where
  level := 5
  source := 1966286
  destination := 48692
  witness := ⟨#[5, 6, 1, 0, 2, 4, 3], #[3, 2, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1474. -/
def maskMove1474 : CheckedMaskMove where
  level := 5
  source := 1966302
  destination := 48700
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1475. -/
def maskMove1475 : CheckedMaskMove where
  level := 5
  source := 1966318
  destination := 48694
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1476. -/
def maskMove1476 : CheckedMaskMove where
  level := 5
  source := 1966334
  destination := 48702
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1477. -/
def maskMove1477 : CheckedMaskMove where
  level := 5
  source := 1966798
  destination := 48824
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1478. -/
def maskMove1478 : CheckedMaskMove where
  level := 5
  source := 1966798
  destination := 48824
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1479. -/
def maskMove1479 : CheckedMaskMove where
  level := 5
  source := 1966814
  destination := 48828
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1480. -/
def maskMove1480 : CheckedMaskMove where
  level := 5
  source := 1966830
  destination := 48826
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1481. -/
def maskMove1481 : CheckedMaskMove where
  level := 5
  source := 1966846
  destination := 48830
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1482. -/
def maskMove1482 : CheckedMaskMove where
  level := 5
  source := 1967310
  destination := 48756
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1483. -/
def maskMove1483 : CheckedMaskMove where
  level := 5
  source := 1967326
  destination := 48764
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1484. -/
def maskMove1484 : CheckedMaskMove where
  level := 5
  source := 1967342
  destination := 48758
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1485. -/
def maskMove1485 : CheckedMaskMove where
  level := 5
  source := 1967358
  destination := 48766
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1486. -/
def maskMove1486 : CheckedMaskMove where
  level := 5
  source := 1967822
  destination := 48826
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1487. -/
def maskMove1487 : CheckedMaskMove where
  level := 5
  source := 1967838
  destination := 48892
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1488. -/
def maskMove1488 : CheckedMaskMove where
  level := 5
  source := 1967854
  destination := 48890
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1489. -/
def maskMove1489 : CheckedMaskMove where
  level := 5
  source := 1967854
  destination := 48890
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1490. -/
def maskMove1490 : CheckedMaskMove where
  level := 5
  source := 1967870
  destination := 48894
  witness := ⟨#[0, 1, 6, 5, 4, 3, 2], #[0, 1, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1491. -/
def maskMove1491 : CheckedMaskMove where
  level := 5
  source := 1974478
  destination := 48824
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1492. -/
def maskMove1492 : CheckedMaskMove where
  level := 5
  source := 1974478
  destination := 48824
  witness := ⟨#[5, 6, 1, 0, 2, 3, 4], #[3, 2, 4, 5, 6, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1493. -/
def maskMove1493 : CheckedMaskMove where
  level := 5
  source := 1974510
  destination := 114040
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1494. -/
def maskMove1494 : CheckedMaskMove where
  level := 5
  source := 1974526
  destination := 120443
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1495. -/
def maskMove1495 : CheckedMaskMove where
  level := 5
  source := 1974526
  destination := 120443
  witness := ⟨#[0, 3, 5, 4, 6, 1, 2], #[0, 5, 6, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1496. -/
def maskMove1496 : CheckedMaskMove where
  level := 5
  source := 1975502
  destination := 120568
  witness := ⟨#[0, 2, 4, 6, 5, 3, 1], #[0, 6, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1497. -/
def maskMove1497 : CheckedMaskMove where
  level := 5
  source := 1975502
  destination := 120568
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1498. -/
def maskMove1498 : CheckedMaskMove where
  level := 5
  source := 1975502
  destination := 120568
  witness := ⟨#[4, 5, 0, 3, 2, 6, 1], #[2, 6, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1499. -/
def maskMove1499 : CheckedMaskMove where
  level := 5
  source := 1975502
  destination := 120568
  witness := ⟨#[4, 6, 0, 2, 3, 5, 1], #[2, 6, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1500. -/
def maskMove1500 : CheckedMaskMove where
  level := 5
  source := 1975518
  destination := 120570
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1501. -/
def maskMove1501 : CheckedMaskMove where
  level := 5
  source := 1975534
  destination := 120569
  witness := ⟨#[0, 2, 4, 6, 5, 3, 1], #[0, 6, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1502. -/
def maskMove1502 : CheckedMaskMove where
  level := 5
  source := 1975534
  destination := 120569
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1503. -/
def maskMove1503 : CheckedMaskMove where
  level := 5
  source := 1975550
  destination := 120571
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1504. -/
def maskMove1504 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 1, 5, 6, 4, 3, 2], #[0, 1, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1505. -/
def maskMove1505 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1506. -/
def maskMove1506 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 2, 4, 6, 5, 3, 1], #[0, 6, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1507. -/
def maskMove1507 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 2, 6, 4, 5, 1, 3], #[0, 5, 1, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1508. -/
def maskMove1508 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1509. -/
def maskMove1509 : CheckedMaskMove where
  level := 5
  source := 1976014
  destination := 122616
  witness := ⟨#[0, 3, 5, 4, 6, 1, 2], #[0, 5, 6, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1510. -/
def maskMove1510 : CheckedMaskMove where
  level := 5
  source := 1976046
  destination := 122617
  witness := ⟨#[0, 2, 4, 6, 5, 3, 1], #[0, 6, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1511. -/
def maskMove1511 : CheckedMaskMove where
  level := 5
  source := 1976046
  destination := 122617
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1512. -/
def maskMove1512 : CheckedMaskMove where
  level := 5
  source := 1976062
  destination := 122619
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1513. -/
def maskMove1513 : CheckedMaskMove where
  level := 5
  source := 1976062
  destination := 122619
  witness := ⟨#[0, 3, 5, 4, 6, 1, 2], #[0, 5, 6, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1514. -/
def maskMove1514 : CheckedMaskMove where
  level := 5
  source := 1982670
  destination := 48820
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1515. -/
def maskMove1515 : CheckedMaskMove where
  level := 5
  source := 1982670
  destination := 48820
  witness := ⟨#[5, 6, 1, 0, 2, 4, 3], #[3, 2, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1516. -/
def maskMove1516 : CheckedMaskMove where
  level := 5
  source := 1982686
  destination := 59324
  witness := ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1517. -/
def maskMove1517 : CheckedMaskMove where
  level := 5
  source := 1982686
  destination := 59324
  witness := ⟨#[0, 2, 5, 6, 4, 3, 1], #[0, 6, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1518. -/
def maskMove1518 : CheckedMaskMove where
  level := 5
  source := 1982686
  destination := 59324
  witness := ⟨#[0, 2, 6, 5, 3, 4, 1], #[0, 6, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1519. -/
def maskMove1519 : CheckedMaskMove where
  level := 5
  source := 1982686
  destination := 59324
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1520. -/
def maskMove1520 : CheckedMaskMove where
  level := 5
  source := 1982686
  destination := 59324
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1521. -/
def maskMove1521 : CheckedMaskMove where
  level := 5
  source := 1982702
  destination := 59069
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1522. -/
def maskMove1522 : CheckedMaskMove where
  level := 5
  source := 1982702
  destination := 59069
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1523. -/
def maskMove1523 : CheckedMaskMove where
  level := 5
  source := 1982718
  destination := 59325
  witness := ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1524. -/
def maskMove1524 : CheckedMaskMove where
  level := 5
  source := 1982718
  destination := 59325
  witness := ⟨#[0, 2, 5, 6, 4, 3, 1], #[0, 6, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1525. -/
def maskMove1525 : CheckedMaskMove where
  level := 5
  source := 1982718
  destination := 59325
  witness := ⟨#[0, 2, 6, 5, 3, 4, 1], #[0, 6, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1526. -/
def maskMove1526 : CheckedMaskMove where
  level := 5
  source := 1982718
  destination := 59325
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1527. -/
def maskMove1527 : CheckedMaskMove where
  level := 5
  source := 1982718
  destination := 59325
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1528. -/
def maskMove1528 : CheckedMaskMove where
  level := 5
  source := 1983182
  destination := 61244
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1529. -/
def maskMove1529 : CheckedMaskMove where
  level := 5
  source := 1983182
  destination := 61244
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1530. -/
def maskMove1530 : CheckedMaskMove where
  level := 5
  source := 1983182
  destination := 61244
  witness := ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1531. -/
def maskMove1531 : CheckedMaskMove where
  level := 5
  source := 1983182
  destination := 61244
  witness := ⟨#[2, 1, 6, 5, 3, 4, 0], #[6, 1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1532. -/
def maskMove1532 : CheckedMaskMove where
  level := 5
  source := 1983198
  destination := 61372
  witness := ⟨#[0, 2, 5, 6, 4, 3, 1], #[0, 6, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1533. -/
def maskMove1533 : CheckedMaskMove where
  level := 5
  source := 1983198
  destination := 61372
  witness := ⟨#[0, 2, 6, 5, 4, 3, 1], #[0, 6, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1534. -/
def maskMove1534 : CheckedMaskMove where
  level := 5
  source := 1983198
  destination := 61372
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1535. -/
def maskMove1535 : CheckedMaskMove where
  level := 5
  source := 1983198
  destination := 61372
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0011
end

section
namespace EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0012


/-- The checked mask and mark relabeling witness at position 1536. -/
def maskMove1536 : CheckedMaskMove where
  level := 5
  source := 1983214
  destination := 61245
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1537. -/
def maskMove1537 : CheckedMaskMove where
  level := 5
  source := 1983214
  destination := 61245
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1538. -/
def maskMove1538 : CheckedMaskMove where
  level := 5
  source := 1983230
  destination := 61373
  witness := ⟨#[0, 2, 5, 6, 4, 3, 1], #[0, 6, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1539. -/
def maskMove1539 : CheckedMaskMove where
  level := 5
  source := 1983230
  destination := 61373
  witness := ⟨#[0, 2, 6, 5, 4, 3, 1], #[0, 6, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1540. -/
def maskMove1540 : CheckedMaskMove where
  level := 5
  source := 1983230
  destination := 61373
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1541. -/
def maskMove1541 : CheckedMaskMove where
  level := 5
  source := 1983230
  destination := 61373
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1542. -/
def maskMove1542 : CheckedMaskMove where
  level := 5
  source := 1983694
  destination := 59070
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1543. -/
def maskMove1543 : CheckedMaskMove where
  level := 5
  source := 1983694
  destination := 59070
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1544. -/
def maskMove1544 : CheckedMaskMove where
  level := 5
  source := 1983710
  destination := 59326
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1545. -/
def maskMove1545 : CheckedMaskMove where
  level := 5
  source := 1983710
  destination := 59326
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1546. -/
def maskMove1546 : CheckedMaskMove where
  level := 5
  source := 1983710
  destination := 59326
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1547. -/
def maskMove1547 : CheckedMaskMove where
  level := 5
  source := 1983726
  destination := 59071
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1548. -/
def maskMove1548 : CheckedMaskMove where
  level := 5
  source := 1983726
  destination := 59071
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1549. -/
def maskMove1549 : CheckedMaskMove where
  level := 5
  source := 1983742
  destination := 59327
  witness := ⟨#[1, 2, 5, 6, 3, 4, 0], #[6, 0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1550. -/
def maskMove1550 : CheckedMaskMove where
  level := 5
  source := 1983742
  destination := 59327
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1551. -/
def maskMove1551 : CheckedMaskMove where
  level := 5
  source := 1983742
  destination := 59327
  witness := ⟨#[1, 2, 6, 5, 3, 4, 0], #[6, 0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1552. -/
def maskMove1552 : CheckedMaskMove where
  level := 5
  source := 1984206
  destination := 61245
  witness := ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1553. -/
def maskMove1553 : CheckedMaskMove where
  level := 5
  source := 1984206
  destination := 61245
  witness := ⟨#[2, 1, 6, 5, 3, 4, 0], #[6, 1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1554. -/
def maskMove1554 : CheckedMaskMove where
  level := 5
  source := 1984222
  destination := 61374
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1555. -/
def maskMove1555 : CheckedMaskMove where
  level := 5
  source := 1984222
  destination := 61374
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1556. -/
def maskMove1556 : CheckedMaskMove where
  level := 5
  source := 1984238
  destination := 61247
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1557. -/
def maskMove1557 : CheckedMaskMove where
  level := 5
  source := 1984238
  destination := 61247
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1558. -/
def maskMove1558 : CheckedMaskMove where
  level := 5
  source := 1984238
  destination := 61247
  witness := ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1559. -/
def maskMove1559 : CheckedMaskMove where
  level := 5
  source := 1984238
  destination := 61247
  witness := ⟨#[2, 1, 6, 5, 3, 4, 0], #[6, 1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1560. -/
def maskMove1560 : CheckedMaskMove where
  level := 5
  source := 1984254
  destination := 61375
  witness := ⟨#[1, 2, 5, 6, 4, 3, 0], #[6, 0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1561. -/
def maskMove1561 : CheckedMaskMove where
  level := 5
  source := 1984254
  destination := 61375
  witness := ⟨#[1, 2, 6, 5, 4, 3, 0], #[6, 0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1562. -/
def maskMove1562 : CheckedMaskMove where
  level := 5
  source := 1990862
  destination := 48828
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1563. -/
def maskMove1563 : CheckedMaskMove where
  level := 5
  source := 1990878
  destination := 114490
  witness := ⟨#[4, 6, 0, 1, 3, 2, 5], #[2, 3, 5, 4, 0, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1564. -/
def maskMove1564 : CheckedMaskMove where
  level := 5
  source := 1990878
  destination := 114490
  witness := ⟨#[5, 6, 0, 1, 3, 2, 4], #[2, 3, 5, 4, 6, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1565. -/
def maskMove1565 : CheckedMaskMove where
  level := 5
  source := 1990894
  destination := 114042
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1566. -/
def maskMove1566 : CheckedMaskMove where
  level := 5
  source := 1990910
  destination := 120699
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1567. -/
def maskMove1567 : CheckedMaskMove where
  level := 5
  source := 1990910
  destination := 120699
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1568. -/
def maskMove1568 : CheckedMaskMove where
  level := 5
  source := 1991374
  destination := 122682
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1569. -/
def maskMove1569 : CheckedMaskMove where
  level := 5
  source := 1991374
  destination := 122682
  witness := ⟨#[5, 6, 0, 1, 3, 2, 4], #[2, 3, 5, 4, 6, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1570. -/
def maskMove1570 : CheckedMaskMove where
  level := 5
  source := 1991390
  destination := 122746
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1571. -/
def maskMove1571 : CheckedMaskMove where
  level := 5
  source := 1991390
  destination := 122746
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1572. -/
def maskMove1572 : CheckedMaskMove where
  level := 5
  source := 1991406
  destination := 122683
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1573. -/
def maskMove1573 : CheckedMaskMove where
  level := 5
  source := 1991422
  destination := 122747
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1574. -/
def maskMove1574 : CheckedMaskMove where
  level := 5
  source := 1991422
  destination := 122747
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1575. -/
def maskMove1575 : CheckedMaskMove where
  level := 5
  source := 1991886
  destination := 120569
  witness := ⟨#[4, 5, 0, 3, 2, 6, 1], #[2, 6, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1576. -/
def maskMove1576 : CheckedMaskMove where
  level := 5
  source := 1991886
  destination := 120569
  witness := ⟨#[4, 6, 0, 2, 3, 5, 1], #[2, 6, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1577. -/
def maskMove1577 : CheckedMaskMove where
  level := 5
  source := 1991902
  destination := 120702
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1578. -/
def maskMove1578 : CheckedMaskMove where
  level := 5
  source := 1991918
  destination := 120639
  witness := ⟨#[1, 2, 4, 6, 5, 3, 0], #[6, 0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1579. -/
def maskMove1579 : CheckedMaskMove where
  level := 5
  source := 1991918
  destination := 120639
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1580. -/
def maskMove1580 : CheckedMaskMove where
  level := 5
  source := 1991918
  destination := 120639
  witness := ⟨#[4, 5, 1, 3, 2, 6, 0], #[6, 2, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1581. -/
def maskMove1581 : CheckedMaskMove where
  level := 5
  source := 1991918
  destination := 120639
  witness := ⟨#[4, 6, 1, 2, 3, 5, 0], #[6, 2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1582. -/
def maskMove1582 : CheckedMaskMove where
  level := 5
  source := 1991934
  destination := 120703
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1583. -/
def maskMove1583 : CheckedMaskMove where
  level := 5
  source := 1992398
  destination := 122686
  witness := ⟨#[1, 2, 4, 6, 5, 3, 0], #[6, 0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1584. -/
def maskMove1584 : CheckedMaskMove where
  level := 5
  source := 1992398
  destination := 122686
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1585. -/
def maskMove1585 : CheckedMaskMove where
  level := 5
  source := 1992414
  destination := 122750
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1586. -/
def maskMove1586 : CheckedMaskMove where
  level := 5
  source := 1992430
  destination := 122687
  witness := ⟨#[1, 2, 4, 6, 5, 3, 0], #[6, 0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1587. -/
def maskMove1587 : CheckedMaskMove where
  level := 5
  source := 1992430
  destination := 122687
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1588. -/
def maskMove1588 : CheckedMaskMove where
  level := 5
  source := 1992446
  destination := 122751
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1589. -/
def maskMove1589 : CheckedMaskMove where
  level := 5
  source := 2056398
  destination := 49084
  witness := ⟨#[5, 6, 0, 1, 2, 3, 4], #[2, 3, 4, 5, 6, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1590. -/
def maskMove1590 : CheckedMaskMove where
  level := 5
  source := 2056398
  destination := 49084
  witness := ⟨#[5, 6, 0, 1, 2, 4, 3], #[2, 3, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1591. -/
def maskMove1591 : CheckedMaskMove where
  level := 5
  source := 2056398
  destination := 49084
  witness := ⟨#[5, 6, 1, 0, 2, 4, 3], #[3, 2, 4, 6, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1592. -/
def maskMove1592 : CheckedMaskMove where
  level := 5
  source := 2056430
  destination := 114554
  witness := ⟨#[4, 6, 0, 1, 3, 5, 2], #[2, 3, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1593. -/
def maskMove1593 : CheckedMaskMove where
  level := 5
  source := 2056430
  destination := 114554
  witness := ⟨#[4, 6, 1, 0, 3, 5, 2], #[3, 2, 6, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1594. -/
def maskMove1594 : CheckedMaskMove where
  level := 5
  source := 2056430
  destination := 114554
  witness := ⟨#[5, 6, 0, 1, 3, 4, 2], #[2, 3, 6, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1595. -/
def maskMove1595 : CheckedMaskMove where
  level := 5
  source := 2056430
  destination := 114554
  witness := ⟨#[5, 6, 1, 0, 3, 4, 2], #[3, 2, 6, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1596. -/
def maskMove1596 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1597. -/
def maskMove1597 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1598. -/
def maskMove1598 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1599. -/
def maskMove1599 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1600. -/
def maskMove1600 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1601. -/
def maskMove1601 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1602. -/
def maskMove1602 : CheckedMaskMove where
  level := 5
  source := 2056446
  destination := 128891
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1603. -/
def maskMove1603 : CheckedMaskMove where
  level := 5
  source := 2057422
  destination := 122746
  witness := ⟨#[5, 6, 0, 1, 3, 4, 2], #[2, 3, 6, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1604. -/
def maskMove1604 : CheckedMaskMove where
  level := 5
  source := 2057422
  destination := 122746
  witness := ⟨#[5, 6, 1, 0, 3, 4, 2], #[3, 2, 6, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1605. -/
def maskMove1605 : CheckedMaskMove where
  level := 5
  source := 2057438
  destination := 128893
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1606. -/
def maskMove1606 : CheckedMaskMove where
  level := 5
  source := 2057438
  destination := 128893
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1607. -/
def maskMove1607 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1608. -/
def maskMove1608 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1609. -/
def maskMove1609 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[4, 6, 1, 2, 3, 5, 0], #[6, 2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1610. -/
def maskMove1610 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[4, 6, 2, 1, 3, 5, 0], #[6, 3, 2, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1611. -/
def maskMove1611 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[5, 6, 1, 2, 3, 4, 0], #[6, 2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1612. -/
def maskMove1612 : CheckedMaskMove where
  level := 5
  source := 2057454
  destination := 128831
  witness := ⟨#[5, 6, 2, 1, 3, 4, 0], #[6, 3, 2, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1613. -/
def maskMove1613 : CheckedMaskMove where
  level := 5
  source := 2057470
  destination := 128895
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1614. -/
def maskMove1614 : CheckedMaskMove where
  level := 5
  source := 2057470
  destination := 128895
  witness := ⟨#[1, 3, 5, 4, 6, 2, 0], #[6, 0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1615. -/
def maskMove1615 : CheckedMaskMove where
  level := 5
  source := 2057470
  destination := 128895
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1616. -/
def maskMove1616 : CheckedMaskMove where
  level := 5
  source := 2057470
  destination := 128895
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1617. -/
def maskMove1617 : CheckedMaskMove where
  level := 5
  source := 2057934
  destination := 128957
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1618. -/
def maskMove1618 : CheckedMaskMove where
  level := 5
  source := 2057934
  destination := 128957
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1619. -/
def maskMove1619 : CheckedMaskMove where
  level := 5
  source := 2057934
  destination := 128957
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1620. -/
def maskMove1620 : CheckedMaskMove where
  level := 5
  source := 2057966
  destination := 128959
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1621. -/
def maskMove1621 : CheckedMaskMove where
  level := 5
  source := 2057966
  destination := 128959
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1622. -/
def maskMove1622 : CheckedMaskMove where
  level := 5
  source := 2057982
  destination := 129023
  witness := ⟨#[2, 3, 4, 5, 6, 0, 1], #[5, 6, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1623. -/
def maskMove1623 : CheckedMaskMove where
  level := 5
  source := 2057982
  destination := 129023
  witness := ⟨#[2, 3, 4, 5, 6, 1, 0], #[6, 5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1624. -/
def maskMove1624 : CheckedMaskMove where
  level := 5
  source := 2057982
  destination := 129023
  witness := ⟨#[2, 3, 5, 4, 6, 1, 0], #[6, 5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block330.MaskMoves.Part0012
end
