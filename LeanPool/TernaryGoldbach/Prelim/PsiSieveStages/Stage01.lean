/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0120
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0126
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0132
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0138
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0144
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0150
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0156
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0162
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0168
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Range0174
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0180
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0196
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0212
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0228
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage00

/-! Sieve estimates for checkpoints 120 through 239. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg120 : (∀ t : ℝ, 1000000 ≤ t → t < 8218266 → RtT 2 1 1 10 t) ∧ InvT 8218266
  8215017885962469 8215244096142961 ∧
    ((15921868522 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8218266 : ℕ) : ℝ) ∧ Real.log ((8218266 :
      ℕ) : ℝ) ≤ ((15921871076 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg119
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs120 8135567 8132028099135045 8132252974411804 15911754515 15911757471 8218266 8215017885962469
      8215244096142961 15921868522 15921871076 (by norm_num) I0 L0 H0 (resEqT_spec chunk120)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8135567 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg121 : (∀ t : ℝ, 1000000 ≤ t → t < 8312636 → RtT 2 1 1 10 t) ∧ InvT 8312636
  8309356226253174 8309584141341119 ∧
    ((15933285710 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8312636 : ℕ) : ℝ) ∧ Real.log ((8312636 :
      ℕ) : ℝ) ≤ ((15933288935 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg120
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs121 8218266 8215017885962469 8215244096142961 15921868522 15921871076 8312636 8309356226253174
      8309584141341119 15933285710 15933288935 (by norm_num) I0 L0 H0 (resEqT_spec chunk121)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8218266 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg122 : (∀ t : ℝ, 1000000 ≤ t → t < 8407774 → RtT 2 1 1 10 t) ∧ InvT 8407774
  8404208270254489 8404437892433666 ∧
    ((15944665708 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8407774 : ℕ) : ℝ) ∧ Real.log ((8407774 :
      ℕ) : ℝ) ≤ ((15944668915 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg121
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs122 8312636 8309356226253174 8309584141341119 15933285710 15933288935 8407774 8404208270254489
      8404437892433666 15944665708 15944668915 (by norm_num) I0 L0 H0 (resEqT_spec chunk122)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8312636 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg123 : (∀ t : ℝ, 1000000 ≤ t → t < 8483046 → RtT 2 1 1 10 t) ∧ InvT 8483046
  8478977299014317 8479207992900772 ∧
    ((15953579137 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8483046 : ℕ) : ℝ) ∧ Real.log ((8483046 :
      ℕ) : ℝ) ≤ ((15953581144 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg122
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs123 8407774 8404208270254489 8404437892433666 15944665708 15944668915 8483046 8478977299014317
      8479207992900772 15953579137 15953581144 (by norm_num) I0 L0 H0 (resEqT_spec chunk123)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8407774 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg124 : (∀ t : ℝ, 1000000 ≤ t → t < 8572524 → RtT 2 1 1 10 t) ∧ InvT 8572524
  8569303499104206 8569535700886353 ∧
    ((15964071368 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8572524 : ℕ) : ℝ) ∧ Real.log ((8572524 :
      ℕ) : ℝ) ≤ ((15964074155 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg123
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs124 8483046 8478977299014317 8479207992900772 15953579137 15953581144 8572524 8569303499104206
      8569535700886353 15964071368 15964074155 (by norm_num) I0 L0 H0 (resEqT_spec chunk124)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8483046 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg125 : (∀ t : ℝ, 1000000 ≤ t → t < 8686350 → RtT 2 1 1 10 t) ∧ InvT 8686350
  8683556483828749 8683791060914659 ∧
    ((15977261234 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8686350 : ℕ) : ℝ) ∧ Real.log ((8686350 :
      ℕ) : ℝ) ≤ ((15977265540 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg124
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs125 8572524 8569303499104206 8569535700886353 15964071368 15964074155 8686350 8683556483828749
      8683791060914659 15977261234 15977265540 (by norm_num) I0 L0 H0 (resEqT_spec chunk125)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8572524 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg126 : (∀ t : ℝ, 1000000 ≤ t → t < 8788320 → RtT 2 1 1 10 t) ∧ InvT 8788320
  8786422959593484 8786659441155335 ∧
    ((15988932440 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8788320 : ℕ) : ℝ) ∧ Real.log ((8788320 :
      ℕ) : ℝ) ≤ ((15988935811 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg125
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs126 8686350 8683556483828749 8683791060914659 15977261234 15977265540 8788320 8786422959593484
      8786659441155335 15988932440 15988935811 (by norm_num) I0 L0 H0 (resEqT_spec chunk126)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8686350 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg127 : (∀ t : ℝ, 1000000 ≤ t → t < 8893632 → RtT 2 1 1 10 t) ∧ InvT 8893632
  8890724874610519 8890963326029026 ∧
    ((16000844292 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((8893632 : ℕ) : ℝ) ∧ Real.log ((8893632 :
      ℕ) : ℝ) ≤ ((16000847854 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg126
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs127 8788320 8786422959593484 8786659441155335 15988932440 15988935811 8893632 8890724874610519
      8890963326029026 16000844292 16000847854 (by norm_num) I0 L0 H0 (resEqT_spec chunk127)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8788320 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg128 : (∀ t : ℝ, 1000000 ≤ t → t < 9005080 → RtT 2 1 1 10 t) ∧ InvT 9005080
  9002132971019308 9002373608432809 ∧
    ((16013297506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9005080 : ℕ) : ℝ) ∧ Real.log ((9005080 :
      ℕ) : ℝ) ≤ ((16013301335 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg127
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs128 8893632 8890724874610519 8890963326029026 16000844292 16000847854 9005080 9002132971019308
      9002373608432809 16013297506 16013301335 (by norm_num) I0 L0 H0 (resEqT_spec chunk128)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 8893632 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg129 : (∀ t : ℝ, 1000000 ≤ t → t < 9106954 → RtT 2 1 1 10 t) ∧ InvT 9106954
  9103772483573358 9104014923048574 ∧
    ((16024547298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9106954 : ℕ) : ℝ) ∧ Real.log ((9106954 :
      ℕ) : ℝ) ≤ ((16024550415 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg128
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs129 9005080 9002132971019308 9002373608432809 16013297506 16013301335 9106954 9103772483573358
      9104014923048574 16024547298 16024550415 (by norm_num) I0 L0 H0 (resEqT_spec chunk129)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9005080 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg130 : (∀ t : ℝ, 1000000 ≤ t → t < 9203997 → RtT 2 1 1 10 t) ∧ InvT 9203997
  9200383774487271 9200627825798148 ∧
    ((16035147016 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9203997 : ℕ) : ℝ) ∧ Real.log ((9203997 :
      ℕ) : ℝ) ≤ ((16035149790 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg129
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs130 9106954 9103772483573358 9104014923048574 16024547298 16024550415 9203997 9200383774487271
      9200627825798148 16035147016 16035149790 (by norm_num) I0 L0 H0 (resEqT_spec chunk130)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9106954 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg131 : (∀ t : ℝ, 1000000 ≤ t → t < 9320598 → RtT 2 1 1 10 t) ∧ InvT 9320598
  9317533164598679 9317779535154511 ∧
    ((16047735373 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9320598 : ℕ) : ℝ) ∧ Real.log ((9320598 :
      ℕ) : ℝ) ≤ ((16047739324 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg130
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs131 9203997 9200383774487271 9200627825798148 16035147016 16035149790 9320598 9317533164598679
      9317779535154511 16047735373 16047739324 (by norm_num) I0 L0 H0 (resEqT_spec chunk131)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9203997 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg132 : (∀ t : ℝ, 1000000 ≤ t → t < 9438284 → RtT 2 1 1 10 t) ∧ InvT 9438284
  9434645897421930 9434894573362686 ∧
    ((16060282801 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9438284 : ℕ) : ℝ) ∧ Real.log ((9438284 :
      ℕ) : ℝ) ≤ ((16060286683 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg131
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs132 9320598 9317533164598679 9317779535154511 16047735373 16047739324 9438284 9434645897421930
      9434894573362686 16060282801 16060286683 (by norm_num) I0 L0 H0 (resEqT_spec chunk132)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9320598 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg133 : (∀ t : ℝ, 1000000 ≤ t → t < 9538097 → RtT 2 1 1 10 t) ∧ InvT 9538097
  9534347878214337 9534598197046764 ∧
    ((16070803172 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9538097 : ℕ) : ℝ) ∧ Real.log ((9538097 :
      ℕ) : ℝ) ≤ ((16070805925 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg132
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs133 9438284 9434645897421930 9434894573362686 16060282801 16060286683 9538097 9534347878214337
      9534598197046764 16070803172 16070805925 (by norm_num) I0 L0 H0 (resEqT_spec chunk133)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9438284 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg134 : (∀ t : ℝ, 1000000 ≤ t → t < 9648720 → RtT 2 1 1 10 t) ∧ InvT 9648720
  9645628920745811 9645881260556238 ∧
    ((16082334157 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9648720 : ℕ) : ℝ) ∧ Real.log ((9648720 :
      ℕ) : ℝ) ≤ ((16082337489 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg133
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs134 9538097 9534347878214337 9534598197046764 16070803172 16070805925 9648720 9645628920745811
      9645881260556238 16082334157 16082337489 (by norm_num) I0 L0 H0 (resEqT_spec chunk134)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9538097 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg135 : (∀ t : ℝ, 1000000 ≤ t → t < 9769484 → RtT 2 1 1 10 t) ∧ InvT 9769484
  9766002298144949 9766256981184571 ∧
    ((16094772306 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9769484 : ℕ) : ℝ) ∧ Real.log ((9769484 :
      ℕ) : ℝ) ≤ ((16094776117 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg134
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs135 9648720 9645628920745811 9645881260556238 16082334157 16082337489 9769484 9766002298144949
      9766256981184571 16094772306 16094776117 (by norm_num) I0 L0 H0 (resEqT_spec chunk135)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9648720 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg136 : (∀ t : ℝ, 1000000 ≤ t → t < 9882027 → RtT 2 1 1 10 t) ∧ InvT 9882027
  9878302237390673 9878558938572134 ∧
    ((16106226581 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9882027 : ℕ) : ℝ) ∧ Real.log ((9882027 :
      ℕ) : ℝ) ≤ ((16106229843 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg135
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs136 9769484 9766002298144949 9766256981184571 16094772306 16094776117 9882027 9878302237390673
      9878558938572134 16106226581 16106229843 (by norm_num) I0 L0 H0 (resEqT_spec chunk136)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9769484 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg137 : (∀ t : ℝ, 1000000 ≤ t → t < 9972113 → RtT 2 1 1 10 t) ∧ InvT 9972113
  9967796951664150 9968054926248703 ∧
    ((16115302030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((9972113 : ℕ) : ℝ) ∧ Real.log ((9972113 :
      ℕ) : ℝ) ≤ ((16115304082 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg136
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs137 9882027 9878302237390673 9878558938572134 16106226581 16106229843 9972113 9967796951664150
      9968054926248703 16115302030 16115304082 (by norm_num) I0 L0 H0 (resEqT_spec chunk137)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9882027 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg138 : (∀ t : ℝ, 1000000 ≤ t → t < 10032914 → RtT 2 1 1 10 t) ∧ InvT 10032914
  10028063231848748 10028321784993598 ∧
    ((16121381175 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10032914 : ℕ) : ℝ) ∧ Real.log ((10032914
      : ℕ) : ℝ) ≤ ((16121382118 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg137
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs138 9972113 9967796951664150 9968054926248703 16115302030 16115304082 10032914
      10028063231848748 10028321784993598 16121381175 16121382118 (by norm_num) I0 L0 H0
      (resEqT_spec chunk138)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 9972113 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg139 : (∀ t : ℝ, 1000000 ≤ t → t < 10107757 → RtT 2 1 1 10 t) ∧ InvT 10107757
  10103270173637062 10103529600896980 ∧
    ((16128812997 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10107757 : ℕ) : ℝ) ∧ Real.log ((10107757
      : ℕ) : ℝ) ≤ ((16128814413 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg138
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs139 10032914 10028063231848748 10028321784993598 16121381175 16121382118 10107757
      10103270173637062 10103529600896980 16128812997 16128814413 (by norm_num) I0 L0 H0
      (resEqT_spec chunk139)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10032914 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg140 : (∀ t : ℝ, 1000000 ≤ t → t < 10186830 → RtT 2 1 1 10 t) ∧ InvT 10186830
  10182352211308110 10182612601635136 ∧
    ((16136605496 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10186830 : ℕ) : ℝ) ∧ Real.log ((10186830
      : ℕ) : ℝ) ≤ ((16136607038 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg139
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs140 10107757 10103270173637062 10103529600896980 16128812997 16128814413 10186830
      10182352211308110 10182612601635136 16136605496 16136607038 (by norm_num) I0 L0 H0
      (resEqT_spec chunk140)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10107757 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg141 : (∀ t : ℝ, 1000000 ≤ t → t < 10241236 → RtT 2 1 1 10 t) ∧ InvT 10241236
  10236144251157196 10236405095333034 ∧
    ((16141932507 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10241236 : ℕ) : ℝ) ∧ Real.log ((10241236
      : ℕ) : ℝ) ≤ ((16141933241 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg140
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs141 10186830 10182352211308110 10182612601635136 16136605496 16136607038 10241236
      10236144251157196 10236405095333034 16141932507 16141933241 (by norm_num) I0 L0 H0
      (resEqT_spec chunk141)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10186830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg142 : (∀ t : ℝ, 1000000 ≤ t → t < 10302444 → RtT 2 1 1 10 t) ∧ InvT 10302444
  10297397691968116 10297659111366319 ∧
    ((16147891243 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10302444 : ℕ) : ℝ) ∧ Real.log ((10302444
      : ℕ) : ℝ) ≤ ((16147892169 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg141
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs142 10241236 10236144251157196 10236405095333034 16141932507 16141933241 10302444
      10297397691968116 10297659111366319 16147891243 16147892169 (by norm_num) I0 L0 H0
      (resEqT_spec chunk142)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10241236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg143 : (∀ t : ℝ, 1000000 ≤ t → t < 10358164 → RtT 2 1 1 10 t) ∧ InvT 10358164
  10352955453345829 10353217343015974 ∧
    ((16153285174 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10358164 : ℕ) : ℝ) ∧ Real.log ((10358164
      : ℕ) : ℝ) ≤ ((16153285939 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg142
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs143 10302444 10297397691968116 10297659111366319 16147891243 16147892169 10358164
      10352955453345829 10353217343015974 16153285174 16153285939 (by norm_num) I0 L0 H0
      (resEqT_spec chunk143)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10302444 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg144 : (∀ t : ℝ, 1000000 ≤ t → t < 10420869 → RtT 2 1 1 10 t) ∧ InvT 10420869
  10416352490934479 10416614982900196 ∧
    ((16159320508 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10420869 : ℕ) : ℝ) ∧ Real.log ((10420869
      : ℕ) : ℝ) ≤ ((16159321465 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg143
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs144 10358164 10352955453345829 10353217343015974 16153285174 16153285939 10420869
      10416352490934479 10416614982900196 16159320508 16159321465 (by norm_num) I0 L0 H0
      (resEqT_spec chunk144)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10358164 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg145 : (∀ t : ℝ, 1000000 ≤ t → t < 10505104 → RtT 2 1 1 10 t) ∧ InvT 10505104
  10501080280450570 10501343839190539 ∧
    ((16167370968 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10505104 : ℕ) : ℝ) ∧ Real.log ((10505104
      : ℕ) : ℝ) ≤ ((16167372614 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg144
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs145 10420869 10416352490934479 10416614982900196 16159320508 16159321465 10505104
      10501080280450570 10501343839190539 16167370968 16167372614 (by norm_num) I0 L0 H0
      (resEqT_spec chunk145)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10420869 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg146 : (∀ t : ℝ, 1000000 ≤ t → t < 10601678 → RtT 2 1 1 10 t) ∧ InvT 10601678
  10597577647502769 10597842582109200 ∧
    ((16176521804 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10601678 : ℕ) : ℝ) ∧ Real.log ((10601678
      : ℕ) : ℝ) ≤ ((16176523893 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg145
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs146 10505104 10501080280450570 10501343839190539 16167370968 16167372614 10601678
      10597577647502769 10597842582109200 16176521804 16176523893 (by norm_num) I0 L0 H0
      (resEqT_spec chunk146)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10505104 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg147 : (∀ t : ℝ, 1000000 ≤ t → t < 10701917 → RtT 2 1 1 10 t) ∧ InvT 10701917
  10698450828756113 10698717259173430 ∧
    ((16185932320 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10701917 : ℕ) : ℝ) ∧ Real.log ((10701917
      : ℕ) : ℝ) ≤ ((16185934564 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg146
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs147 10601678 10597577647502769 10597842582109200 16176521804 16176523893 10701917
      10698450828756113 10698717259173430 16185932320 16185934564 (by norm_num) I0 L0 H0
      (resEqT_spec chunk147)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10601678 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg148 : (∀ t : ℝ, 1000000 ≤ t → t < 10819321 → RtT 2 1 1 10 t) ∧ InvT 10819321
  10815416388592474 10815684816054950 ∧
    ((16196842595 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10819321 : ℕ) : ℝ) ∧ Real.log ((10819321
      : ℕ) : ℝ) ≤ ((16196845557 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg147
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs148 10701917 10698450828756113 10698717259173430 16185932320 16185934564 10819321
      10815416388592474 10815684816054950 16196842595 16196845557 (by norm_num) I0 L0 H0
      (resEqT_spec chunk148)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10701917 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg149 : (∀ t : ℝ, 1000000 ≤ t → t < 10929136 → RtT 2 1 1 10 t) ∧ InvT 10929136
  10925604725481643 10925874884942056 ∧
    ((16206941537 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((10929136 : ℕ) : ℝ) ∧ Real.log ((10929136
      : ℕ) : ℝ) ≤ ((16206944080 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg148
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs149 10819321 10815416388592474 10815684816054950 16196842595 16196845557 10929136
      10925604725481643 10925874884942056 16206941537 16206944080 (by norm_num) I0 L0 H0
      (resEqT_spec chunk149)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10819321 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg150 : (∀ t : ℝ, 1000000 ≤ t → t < 11046708 → RtT 2 1 1 10 t) ∧ InvT 11046708
  11042851102313622 11043123217847768 ∧
    ((16217641600 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11046708 : ℕ) : ℝ) ∧ Real.log ((11046708
      : ℕ) : ℝ) ≤ ((16217644446 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg149
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs150 10929136 10925604725481643 10925874884942056 16206941537 16206944080 11046708
      11042851102313622 11043123217847768 16217641600 16217644446 (by norm_num) I0 L0 H0
      (resEqT_spec chunk150)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 10929136 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg151 : (∀ t : ℝ, 1000000 ≤ t → t < 11169681 → RtT 2 1 1 10 t) ∧ InvT 11169681
  11166243528591046 11166517766737514 ∧
    ((16228712083 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11169681 : ℕ) : ℝ) ∧ Real.log ((11169681
      : ℕ) : ℝ) ≤ ((16228715143 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg150
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs151 11046708 11042851102313622 11043123217847768 16217641600 16217644446 11169681
      11166243528591046 11166517766737514 16228712083 16228715143 (by norm_num) I0 L0 H0
      (resEqT_spec chunk151)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11046708 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg152 : (∀ t : ℝ, 1000000 ≤ t → t < 11297334 → RtT 2 1 1 10 t) ∧ InvT 11297334
  11293861019063652 11294137505272935 ∧
    ((16240075730 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11297334 : ℕ) : ℝ) ∧ Real.log ((11297334
      : ℕ) : ℝ) ≤ ((16240078926 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg151
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs152 11169681 11166243528591046 11166517766737514 16228712083 16228715143 11297334
      11293861019063652 11294137505272935 16240075730 16240078926 (by norm_num) I0 L0 H0
      (resEqT_spec chunk152)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11169681 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg153 : (∀ t : ℝ, 1000000 ≤ t → t < 11410382 → RtT 2 1 1 10 t) ∧ InvT 11410382
  11406178564622190 11406456786197698 ∧
    ((16250032973 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11410382 : ℕ) : ℝ) ∧ Real.log ((11410382
      : ℕ) : ℝ) ≤ ((16250035428 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg152
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs153 11297334 11293861019063652 11294137505272935 16240075730 16240078926 11410382
      11406178564622190 11406456786197698 16250032973 16250035428 (by norm_num) I0 L0 H0
      (resEqT_spec chunk153)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11297334 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg154 : (∀ t : ℝ, 1000000 ≤ t → t < 11515009 → RtT 2 1 1 10 t) ∧ InvT 11515009
  11510694861856519 11510974566890156 ∧
    ((16259160824 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11515009 : ℕ) : ℝ) ∧ Real.log ((11515009
      : ℕ) : ℝ) ≤ ((16259162917 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg153
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs154 11410382 11406178564622190 11406456786197698 16250032973 16250035428 11515009
      11510694861856519 11510974566890156 16259160824 16259162917 (by norm_num) I0 L0 H0
      (resEqT_spec chunk154)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11410382 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg155 : (∀ t : ℝ, 1000000 ≤ t → t < 11633316 → RtT 2 1 1 10 t) ∧ InvT 11633316
  11630415259383623 11630696871352686 ∧
    ((16269382291 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11633316 : ℕ) : ℝ) ∧ Real.log ((11633316
      : ℕ) : ℝ) ≤ ((16269384928 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg154
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs155 11515009 11510694861856519 11510974566890156 16259160824 16259162917 11633316
      11630415259383623 11630696871352686 16269382291 16269384928 (by norm_num) I0 L0 H0
      (resEqT_spec chunk155)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11515009 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg156 : (∀ t : ℝ, 1000000 ≤ t → t < 11766024 → RtT 2 1 1 10 t) ∧ InvT 11766024
  11762242107725648 11762526031396100 ∧
    ((16280725018 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11766024 : ℕ) : ℝ) ∧ Real.log ((11766024
      : ℕ) : ℝ) ≤ ((16280728209 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg155
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs156 11633316 11630415259383623 11630696871352686 16269382291 16269384928 11766024
      11762242107725648 11762526031396100 16280725018 16280728209 (by norm_num) I0 L0 H0
      (resEqT_spec chunk156)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11633316 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg157 : (∀ t : ℝ, 1000000 ≤ t → t < 11897228 → RtT 2 1 1 10 t) ∧ InvT 11897228
  11893736293502886 11894022469819042 ∧
    ((16291814461 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((11897228 : ℕ) : ℝ) ∧ Real.log ((11897228
      : ℕ) : ℝ) ≤ ((16291817520 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg156
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs157 11766024 11762242107725648 11762526031396100 16280725018 16280728209 11897228
      11893736293502886 11894022469819042 16291814461 16291817520 (by norm_num) I0 L0 H0
      (resEqT_spec chunk157)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11766024 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg158 : (∀ t : ℝ, 1000000 ≤ t → t < 12023866 → RtT 2 1 1 10 t) ∧ InvT 12023866
  12020689680181356 12020977937406397 ∧
    ((16302402677 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12023866 : ℕ) : ℝ) ∧ Real.log ((12023866
      : ℕ) : ℝ) ≤ ((16302405456 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg157
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs158 11897228 11893736293502886 11894022469819042 16291814461 16291817520 12023866
      12020689680181356 12020977937406397 16302402677 16302405456 (by norm_num) I0 L0 H0
      (resEqT_spec chunk158)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 11897228 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg159 : (∀ t : ℝ, 1000000 ≤ t → t < 12158326 → RtT 2 1 1 10 t) ∧ InvT 12158326
  12155050048354959 12155340609987945 ∧
    ((16313523234 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12158326 : ℕ) : ℝ) ∧ Real.log ((12158326
      : ℕ) : ℝ) ≤ ((16313526283 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg158
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs159 12023866 12020689680181356 12020977937406397 16302402677 16302405456 12158326
      12155050048354959 12155340609987945 16313523234 16313526283 (by norm_num) I0 L0 H0
      (resEqT_spec chunk159)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12023866 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg160 : (∀ t : ℝ, 1000000 ≤ t → t < 12293084 → RtT 2 1 1 10 t) ∧ InvT 12293084
  12289681201008352 12289974049311576 ∧
    ((16324545882 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12293084 : ℕ) : ℝ) ∧ Real.log ((12293084
      : ℕ) : ℝ) ≤ ((16324548888 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg159
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs160 12158326 12155050048354959 12155340609987945 16313523234 16313526283 12293084
      12289681201008352 12289974049311576 16324545882 16324548888 (by norm_num) I0 L0 H0
      (resEqT_spec chunk160)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12158326 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg161 : (∀ t : ℝ, 1000000 ≤ t → t < 12413718 → RtT 2 1 1 10 t) ∧ InvT 12413718
  12411318339636525 12411613034891158 ∧
    ((16334311521 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12413718 : ℕ) : ℝ) ∧ Real.log ((12413718
      : ℕ) : ℝ) ≤ ((16334313894 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg160
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs161 12293084 12289681201008352 12289974049311576 16324545882 16324548888 12413718
      12411318339636525 12411613034891158 16334311521 16334313894 (by norm_num) I0 L0 H0
      (resEqT_spec chunk161)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12293084 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg162 : (∀ t : ℝ, 1000000 ≤ t → t < 12520168 → RtT 2 1 1 10 t) ∧ InvT 12520168
  12517273372707424 12517569473131792 ∧
    ((16342850415 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12520168 : ℕ) : ℝ) ∧ Real.log ((12520168
      : ℕ) : ℝ) ≤ ((16342852269 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg161
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs162 12413718 12411318339636525 12411613034891158 16334311521 16334313894 12520168
      12517273372707424 12517569473131792 16342850415 16342852269 (by norm_num) I0 L0 H0
      (resEqT_spec chunk162)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12413718 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg163 : (∀ t : ℝ, 1000000 ≤ t → t < 12646218 → RtT 2 1 1 10 t) ∧ InvT 12646218
  12643151065417032 12643449112285041 ∧
    ((16352867501 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12646218 : ℕ) : ℝ) ∧ Real.log ((12646218
      : ℕ) : ℝ) ≤ ((16352870017 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg162
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs163 12520168 12517273372707424 12517569473131792 16342850415 16342852269 12646218
      12643151065417032 12643449112285041 16352867501 16352870017 (by norm_num) I0 L0 H0
      (resEqT_spec chunk163)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12520168 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg164 : (∀ t : ℝ, 1000000 ≤ t → t < 12764172 → RtT 2 1 1 10 t) ∧ InvT 12764172
  12761775047508950 12762074807230364 ∧
    ((16362151653 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12764172 : ℕ) : ℝ) ∧ Real.log ((12764172
      : ℕ) : ℝ) ≤ ((16362153830 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg163
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs164 12646218 12643151065417032 12643449112285041 16352867501 16352870017 12764172
      12761775047508950 12762074807230364 16362151653 16362153830 (by norm_num) I0 L0 H0
      (resEqT_spec chunk164)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12646218 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg165 : (∀ t : ℝ, 1000000 ≤ t → t < 12855370 → RtT 2 1 1 10 t) ∧ InvT 12855370
  12853357111656257 12853657873368131 ∧
    ((16369271539 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12855370 : ℕ) : ℝ) ∧ Real.log ((12855370
      : ℕ) : ℝ) ≤ ((16369272824 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg164
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs165 12764172 12761775047508950 12762074807230364 16362151653 16362153830 12855370
      12853357111656257 12853657873368131 16369271539 16369272824 (by norm_num) I0 L0 H0
      (resEqT_spec chunk165)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12764172 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg166 : (∀ t : ℝ, 1000000 ≤ t → t < 12955080 → RtT 2 1 1 10 t) ∧ InvT 12955080
  12952053792090285 12952355758392094 ∧
    ((16376997766 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((12955080 : ℕ) : ℝ) ∧ Real.log ((12955080
      : ℕ) : ℝ) ≤ ((16376999328 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg165
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs166 12855370 12853357111656257 12853657873368131 16369271539 16369272824 12955080
      12952053792090285 12952355758392094 16376997766 16376999328 (by norm_num) I0 L0 H0
      (resEqT_spec chunk166)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12855370 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg167 : (∀ t : ℝ, 1000000 ≤ t → t < 13088197 → RtT 2 1 1 10 t) ∧ InvT 13088197
  13084174472288547 13084478514151548 ∧
    ((16387220088 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13088197 : ℕ) : ℝ) ∧ Real.log ((13088197
      : ℕ) : ℝ) ≤ ((16387222693 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg166
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs167 12955080 12952053792090285 12952355758392094 16376997766 16376999328 13088197
      13084174472288547 13084478514151548 16387220088 16387222693 (by norm_num) I0 L0 H0
      (resEqT_spec chunk167)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 12955080 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg168 : (∀ t : ℝ, 1000000 ≤ t → t < 13204115 → RtT 2 1 1 10 t) ∧ InvT 13204115
  13200046326129863 13200351936795689 ∧
    ((16396038114 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13204115 : ℕ) : ℝ) ∧ Real.log ((13204115
      : ℕ) : ℝ) ≤ ((16396040048 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg167
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs168 13088197 13084174472288547 13084478514151548 16387220088 16387222693 13204115
      13200046326129863 13200351936795689 16396038114 16396040048 (by norm_num) I0 L0 H0
      (resEqT_spec chunk168)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13088197 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg169 : (∀ t : ℝ, 1000000 ≤ t → t < 13325872 → RtT 2 1 1 10 t) ∧ InvT 13325872
  13321508583386970 13321815905746067 ∧
    ((16405216916 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13325872 : ℕ) : ℝ) ∧ Real.log ((13325872
      : ℕ) : ℝ) ≤ ((16405219016 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg168
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs169 13204115 13200046326129863 13200351936795689 16396038114 16396040048 13325872
      13321508583386970 13321815905746067 16405216916 16405219016 (by norm_num) I0 L0 H0
      (resEqT_spec chunk169)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13204115 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg170 : (∀ t : ℝ, 1000000 ≤ t → t < 13448714 → RtT 2 1 1 10 t) ∧ InvT 13448714
  13444285849078944 13444594899515956 ∧
    ((16414392990 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13448714 : ℕ) : ℝ) ∧ Real.log ((13448714
      : ℕ) : ℝ) ≤ ((16414395100 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg169
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs170 13325872 13321508583386970 13321815905746067 16405216916 16405219016 13448714
      13444285849078944 13444594899515956 16414392990 16414395100 (by norm_num) I0 L0 H0
      (resEqT_spec chunk170)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13325872 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg171 : (∀ t : ℝ, 1000000 ≤ t → t < 13545161 → RtT 2 1 1 10 t) ∧ InvT 13545161
  13539903626757511 13540213726479890 ∧
    ((16421539277 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13545161 : ℕ) : ℝ) ∧ Real.log ((13545161
      : ℕ) : ℝ) ≤ ((16421540557 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg170
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs171 13448714 13444285849078944 13444594899515956 16414392990 16414395100 13545161
      13539903626757511 13540213726479890 16421539277 16421540557 (by norm_num) I0 L0 H0
      (resEqT_spec chunk171)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13448714 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg172 : (∀ t : ℝ, 1000000 ≤ t → t < 13632448 → RtT 2 1 1 10 t) ∧ InvT 13632448
  13627594998227873 13627905967894774 ∧
    ((16427962861 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13632448 : ℕ) : ℝ) ∧ Real.log ((13632448
      : ℕ) : ℝ) ≤ ((16427963922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg171
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs172 13545161 13539903626757511 13540213726479890 16421539277 16421540557 13632448
      13627594998227873 13627905967894774 16427962861 16427963922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk172)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13545161 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg173 : (∀ t : ℝ, 1000000 ≤ t → t < 13745908 → RtT 2 1 1 10 t) ∧ InvT 13745908
  13741140041165089 13741452456660267 ∧
    ((16436250875 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13745908 : ℕ) : ℝ) ∧ Real.log ((13745908
      : ℕ) : ℝ) ≤ ((16436252607 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg172
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs173 13632448 13627594998227873 13627905967894774 16427962861 16427963922 13745908
      13741140041165089 13741452456660267 16436250875 16436252607 (by norm_num) I0 L0 H0
      (resEqT_spec chunk173)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13632448 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg174 : (∀ t : ℝ, 1000000 ≤ t → t < 13868059 → RtT 2 1 1 10 t) ∧ InvT 13868059
  13863786602091115 13864100682536097 ∧
    ((16445097852 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((13868059 : ℕ) : ℝ) ∧ Real.log ((13868059
      : ℕ) : ℝ) ≤ ((16445099827 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg173
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs174 13745908 13741140041165089 13741452456660267 16436250875 16436252607 13868059
      13863786602091115 13864100682536097 16445097852 16445099827 (by norm_num) I0 L0 H0
      (resEqT_spec chunk174)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13745908 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg175 : (∀ t : ℝ, 1000000 ≤ t → t < 14004216 → RtT 2 1 1 10 t) ∧ InvT 14004216
  13999382459289720 13999698572751462 ∧
    ((16454867789 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14004216 : ℕ) : ℝ) ∧ Real.log ((14004216
      : ℕ) : ℝ) ≤ ((16454870183 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg174
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs175 13868059 13863786602091115 13864100682536097 16445097852 16445099827 14004216
      13999382459289720 13999698572751462 16454867789 16454870183 (by norm_num) I0 L0 H0
      (resEqT_spec chunk175)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 13868059 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg176 : (∀ t : ℝ, 1000000 ≤ t → t < 14115934 → RtT 2 1 1 10 t) ∧ InvT 14115934
  14111631170665540 14111948648503266 ∧
    ((16462813991 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14115934 : ℕ) : ℝ) ∧ Real.log ((14115934
      : ℕ) : ℝ) ≤ ((16462815583 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg175
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs176 14004216 13999382459289720 13999698572751462 16454867789 16454870183 14115934
      14111631170665540 14111948648503266 16462813991 16462815583 (by norm_num) I0 L0 H0
      (resEqT_spec chunk176)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14004216 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg177 : (∀ t : ℝ, 1000000 ≤ t → t < 14228792 → RtT 2 1 1 10 t) ∧ InvT 14228792
  14223472931403426 14223791787868716 ∧
    ((16470777272 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14228792 : ℕ) : ℝ) ∧ Real.log ((14228792
      : ℕ) : ℝ) ≤ ((16470778877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg176
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs177 14115934 14111631170665540 14111948648503266 16462813991 16462815583 14228792
      14223472931403426 14223791787868716 16470777272 16470778877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk177)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14115934 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg178 : (∀ t : ℝ, 1000000 ≤ t → t < 14339974 → RtT 2 1 1 10 t) ∧ InvT 14339974
  14335499980654157 14335820173122825 ∧
    ((16478560806 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14339974 : ℕ) : ℝ) ∧ Real.log ((14339974
      : ℕ) : ℝ) ≤ ((16478562352 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg177
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs178 14228792 14223472931403426 14223791787868716 16470777272 16470778877 14339974
      14335499980654157 14335820173122825 16478560806 16478562352 (by norm_num) I0 L0 H0
      (resEqT_spec chunk178)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14228792 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg179 : (∀ t : ℝ, 1000000 ≤ t → t < 14484760 → RtT 2 1 1 10 t) ∧ InvT 14484760
  14481180722523932 14481503152609206 ∧
    ((16488606352 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14484760 : ℕ) : ℝ) ∧ Real.log ((14484760
      : ℕ) : ℝ) ≤ ((16488608886 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg178
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs179 14339974 14335499980654157 14335820173122825 16478560806 16478562352 14484760
      14481180722523932 14481503152609206 16488606352 16488608886 (by norm_num) I0 L0 H0
      (resEqT_spec chunk179)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14339974 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg180 : (∀ t : ℝ, 1000000 ≤ t → t < 14627125 → RtT 2 1 1 10 t) ∧ InvT 14627125
  14622578484794095 14622903024863515 ∧
    ((16498387056 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14627125 : ℕ) : ℝ) ∧ Real.log ((14627125
      : ℕ) : ℝ) ≤ ((16498389425 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg179
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs180 14484760 14481180722523932 14481503152609206 16488606352 16488608886 14627125
      14622578484794095 14622903024863515 16498387056 16498389425 (by norm_num) I0 L0 H0
      (resEqT_spec chunk180)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14484760 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg181 : (∀ t : ℝ, 1000000 ≤ t → t < 14756009 → RtT 2 1 1 10 t) ∧ InvT 14756009
  14751893460909413 14752219730750034 ∧
    ((16507159984 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14756009 : ℕ) : ℝ) ∧ Real.log ((14756009
      : ℕ) : ℝ) ≤ ((16507161913 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg180
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs181 14627125 14622578484794095 14622903024863515 16498387056 16498389425 14756009
      14751893460909413 14752219730750034 16507159984 16507161913 (by norm_num) I0 L0 H0
      (resEqT_spec chunk181)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14627125 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg182 : (∀ t : ℝ, 1000000 ≤ t → t < 14904786 → RtT 2 1 1 10 t) ∧ InvT 14904786
  14900551361911022 14900879903601170 ∧
    ((16517191675 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((14904786 : ℕ) : ℝ) ∧ Real.log ((14904786
      : ℕ) : ℝ) ≤ ((16517194179 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg181
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs182 14756009 14751893460909413 14752219730750034 16507159984 16507161913 14904786
      14900551361911022 14900879903601170 16517191675 16517194179 (by norm_num) I0 L0 H0
      (resEqT_spec chunk182)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14756009 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg183 : (∀ t : ℝ, 1000000 ≤ t → t < 15027387 → RtT 2 1 1 10 t) ∧ InvT 15027387
  15022676093710452 15023006165672209 ∧
    ((16525384054 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15027387 : ℕ) : ℝ) ∧ Real.log ((15027387
      : ℕ) : ℝ) ≤ ((16525385734 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg182
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs183 14904786 14900551361911022 14900879903601170 16517191675 16517194179 15027387
      15022676093710452 15023006165672209 16525384054 16525385734 (by norm_num) I0 L0 H0
      (resEqT_spec chunk183)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 14904786 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg184 : (∀ t : ℝ, 1000000 ≤ t → t < 15143087 → RtT 2 1 1 10 t) ∧ InvT 15143087
  15137801413234600 15138132828416896 ∧
    ((16533053947 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15143087 : ℕ) : ℝ) ∧ Real.log ((15143087
      : ℕ) : ℝ) ≤ ((16533055423 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg183
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs184 15027387 15022676093710452 15023006165672209 16525384054 16525385734 15143087
      15137801413234600 15138132828416896 16533053947 16533055423 (by norm_num) I0 L0 H0
      (resEqT_spec chunk184)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15027387 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg185 : (∀ t : ℝ, 1000000 ≤ t → t < 15245654 → RtT 2 1 1 10 t) ∧ InvT 15245654
  15240591363779321 15240923841502842 ∧
    ((16539804449 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15245654 : ℕ) : ℝ) ∧ Real.log ((15245654
      : ℕ) : ℝ) ≤ ((16539805621 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg184
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs185 15143087 15137801413234600 15138132828416896 16533053947 16533055423 15245654
      15240591363779321 15240923841502842 16539804449 16539805621 (by norm_num) I0 L0 H0
      (resEqT_spec chunk185)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15143087 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg186 : (∀ t : ℝ, 1000000 ≤ t → t < 15364383 → RtT 2 1 1 10 t) ∧ InvT 15364383
  15359821037932789 15360154921540980 ∧
    ((16547561838 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15364383 : ℕ) : ℝ) ∧ Real.log ((15364383
      : ℕ) : ℝ) ≤ ((16547563359 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg185
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs186 15245654 15240591363779321 15240923841502842 16539804449 16539805621 15364383
      15359821037932789 15360154921540980 16547561838 16547563359 (by norm_num) I0 L0 H0
      (resEqT_spec chunk186)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15245654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg187 : (∀ t : ℝ, 1000000 ≤ t → t < 15450118 → RtT 2 1 1 10 t) ∧ InvT 15450118
  15443697890074468 15444032503183016 ∧
    ((16553126798 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15450118 : ℕ) : ℝ) ∧ Real.log ((15450118
      : ℕ) : ℝ) ≤ ((16553127601 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg186
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs187 15364383 15359821037932789 15360154921540980 16547561838 16547563359 15450118
      15443697890074468 15444032503183016 16553126798 16553127601 (by norm_num) I0 L0 H0
      (resEqT_spec chunk187)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15364383 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg188 : (∀ t : ℝ, 1000000 ≤ t → t < 15521804 → RtT 2 1 1 10 t) ∧ InvT 15521804
  15516376061690483 15516711190439200 ∧
    ((16557756011 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15521804 : ℕ) : ℝ) ∧ Real.log ((15521804
      : ℕ) : ℝ) ≤ ((16557756593 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg187
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs188 15450118 15443697890074468 15444032503183016 16553126798 16553127601 15521804
      15516376061690483 15516711190439200 16557756011 16557756593 (by norm_num) I0 L0 H0
      (resEqT_spec chunk188)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15450118 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg189 : (∀ t : ℝ, 1000000 ≤ t → t < 15633769 → RtT 2 1 1 10 t) ∧ InvT 15633769
  15628909811460983 15629246174210096 ∧
    ((16564943154 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15633769 : ℕ) : ℝ) ∧ Real.log ((15633769
      : ℕ) : ℝ) ≤ ((16564944470 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg188
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs189 15521804 15516376061690483 15516711190439200 16557756011 16557756593 15633769
      15628909811460983 15629246174210096 16564943154 16564944470 (by norm_num) I0 L0 H0
      (resEqT_spec chunk189)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15521804 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg190 : (∀ t : ℝ, 1000000 ≤ t → t < 15757832 → RtT 2 1 1 10 t) ∧ InvT 15757832
  15752894114439628 15753231963419972 ∧
    ((16572847283 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15757832 : ℕ) : ℝ) ∧ Real.log ((15757832
      : ℕ) : ℝ) ≤ ((16572848858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg189
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs190 15633769 15628909811460983 15629246174210096 16564943154 16564944470 15757832
      15752894114439628 15753231963419972 16572847283 16572848858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk190)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15633769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg191 : (∀ t : ℝ, 1000000 ≤ t → t < 15867942 → RtT 2 1 1 10 t) ∧ InvT 15867942
  15863441280617035 15863780307028620 ∧
    ((16579810791 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((15867942 : ℕ) : ℝ) ∧ Real.log ((15867942
      : ℕ) : ℝ) ≤ ((16579812023 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg190
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs191 15757832 15752894114439628 15753231963419972 16572847283 16572848858 15867942
      15863441280617035 15863780307028620 16579810791 16579812023 (by norm_num) I0 L0 H0
      (resEqT_spec chunk191)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15757832 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg192 : (∀ t : ℝ, 1000000 ≤ t → t < 16005141 → RtT 2 1 1 10 t) ∧ InvT 16005141
  16000392025834735 16000732839731640 ∧
    ((16588419615 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16005141 : ℕ) : ℝ) ∧ Real.log ((16005141
      : ℕ) : ℝ) ≤ ((16588421469 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg191
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs192 15867942 15863441280617035 15863780307028620 16579810791 16579812023 16005141
      16000392025834735 16000732839731640 16588419615 16588421469 (by norm_num) I0 L0 H0
      (resEqT_spec chunk192)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 15867942 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg193 : (∀ t : ℝ, 1000000 ≤ t → t < 16125927 → RtT 2 1 1 10 t) ∧ InvT 16125927
  16120817436731384 16121159625750379 ∧
    ((16595938199 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16125927 : ℕ) : ℝ) ∧ Real.log ((16125927
      : ℕ) : ℝ) ≤ ((16595939617 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg192
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs193 16005141 16000392025834735 16000732839731640 16588419615 16588421469 16125927
      16120817436731384 16121159625750379 16595938199 16595939617 (by norm_num) I0 L0 H0
      (resEqT_spec chunk193)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16005141 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg194 : (∀ t : ℝ, 1000000 ≤ t → t < 16234312 → RtT 2 1 1 10 t) ∧ InvT 16234312
  16228977909044793 16229321200414774 ∧
    ((16602637010 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16234312 : ℕ) : ℝ) ∧ Real.log ((16234312
      : ℕ) : ℝ) ≤ ((16602638156 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg193
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs194 16125927 16120817436731384 16121159625750379 16595938199 16595939617 16234312
      16228977909044793 16229321200414774 16602637010 16602638156 (by norm_num) I0 L0 H0
      (resEqT_spec chunk194)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16125927 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg195 : (∀ t : ℝ, 1000000 ≤ t → t < 16350649 → RtT 2 1 1 10 t) ∧ InvT 16350649
  16344971503808180 16345316062232728 ∧
    ((16609777491 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16350649 : ℕ) : ℝ) ∧ Real.log ((16350649
      : ℕ) : ℝ) ≤ ((16609778802 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg194
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs195 16234312 16228977909044793 16229321200414774 16602637010 16602638156 16350649
      16344971503808180 16345316062232728 16609777491 16609778802 (by norm_num) I0 L0 H0
      (resEqT_spec chunk195)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16234312 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg196 : (∀ t : ℝ, 1000000 ≤ t → t < 16443602 → RtT 2 1 1 10 t) ∧ InvT 16443602
  16438184557345056 16438529917553316 ∧
    ((16615446606 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16443602 : ℕ) : ℝ) ∧ Real.log ((16443602
      : ℕ) : ℝ) ≤ ((16615447438 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg195
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs196 16350649 16344971503808180 16345316062232728 16609777491 16609778802 16443602
      16438184557345056 16438529917553316 16615446606 16615447438 (by norm_num) I0 L0 H0
      (resEqT_spec chunk196)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16350649 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg197 : (∀ t : ℝ, 1000000 ≤ t → t < 16546844 → RtT 2 1 1 10 t) ∧ InvT 16546844
  16541119535037646 16541465872355124 ∧
    ((16621705445 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16546844 : ℕ) : ℝ) ∧ Real.log ((16546844
      : ℕ) : ℝ) ≤ ((16621706447 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg196
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs197 16443602 16438184557345056 16438529917553316 16615446606 16615447438 16546844
      16541119535037646 16541465872355124 16621705445 16621706447 (by norm_num) I0 L0 H0
      (resEqT_spec chunk197)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16443602 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg198 : (∀ t : ℝ, 1000000 ≤ t → t < 16634841 → RtT 2 1 1 10 t) ∧ InvT 16634841
  16629178477551377 16629525532848816 ∧
    ((16627009542 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16634841 : ℕ) : ℝ) ∧ Real.log ((16634841
      : ℕ) : ℝ) ≤ ((16627010277 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg197
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs198 16546844 16541119535037646 16541465872355124 16621705445 16621706447 16634841
      16629178477551377 16629525532848816 16627009542 16627010277 (by norm_num) I0 L0 H0
      (resEqT_spec chunk198)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16546844 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg199 : (∀ t : ℝ, 1000000 ≤ t → t < 16739435 → RtT 2 1 1 10 t) ∧ InvT 16739435
  16734114227751496 16734462276713973 ∧
    ((16633277366 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16739435 : ℕ) : ℝ) ∧ Real.log ((16739435
      : ℕ) : ℝ) ≤ ((16633278374 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg198
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs199 16634841 16629178477551377 16629525532848816 16627009542 16627010277 16739435
      16734114227751496 16734462276713973 16633277366 16633278374 (by norm_num) I0 L0 H0
      (resEqT_spec chunk199)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16634841 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg200 : (∀ t : ℝ, 1000000 ≤ t → t < 16864390 → RtT 2 1 1 10 t) ∧ InvT 16864390
  16859340164569749 16859689626559314 ∧
    ((16640714152 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16864390 : ℕ) : ℝ) ∧ Real.log ((16864390
      : ℕ) : ℝ) ≤ ((16640715559 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg199
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs200 16739435 16734114227751496 16734462276713973 16633277366 16633278374 16864390
      16859340164569749 16859689626559314 16640714152 16640715559 (by norm_num) I0 L0 H0
      (resEqT_spec chunk200)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16739435 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg201 : (∀ t : ℝ, 1000000 ≤ t → t < 16994264 → RtT 2 1 1 10 t) ∧ InvT 16994264
  16990065870952702 16990416867461407 ∧
    ((16648385681 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((16994264 : ℕ) : ℝ) ∧ Real.log ((16994264
      : ℕ) : ℝ) ≤ ((16648387187 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg200
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs201 16864390 16859340164569749 16859689626559314 16640714152 16640715559 16994264
      16990065870952702 16990416867461407 16648385681 16648387187 (by norm_num) I0 L0 H0
      (resEqT_spec chunk201)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16864390 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg202 : (∀ t : ℝ, 1000000 ≤ t → t < 17152619 → RtT 2 1 1 10 t) ∧ InvT 17152619
  17148201741060410 17148554950530622 ∧
    ((16657660362 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17152619 : ℕ) : ℝ) ∧ Real.log ((17152619
      : ℕ) : ℝ) ≤ ((16657662505 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg201
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs202 16994264 16990065870952702 16990416867461407 16648385681 16648387187 17152619
      17148201741060410 17148554950530622 16657660362 16657662505 (by norm_num) I0 L0 H0
      (resEqT_spec chunk202)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 16994264 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg203 : (∀ t : ℝ, 1000000 ≤ t → t < 17279307 → RtT 2 1 1 10 t) ∧ InvT 17279307
  17273994299566495 17274348917292309 ∧
    ((16665019538 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17279307 : ℕ) : ℝ) ∧ Real.log ((17279307
      : ℕ) : ℝ) ≤ ((16665020899 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg202
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs203 17152619 17148201741060410 17148554950530622 16657660362 16657662505 17279307
      17273994299566495 17274348917292309 16665019538 16665020899 (by norm_num) I0 L0 H0
      (resEqT_spec chunk203)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17152619 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg204 : (∀ t : ℝ, 1000000 ≤ t → t < 17429020 → RtT 2 1 1 10 t) ∧ InvT 17429020
  17425134087969062 17425490685812854 ∧
    ((16673646246 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17429020 : ℕ) : ℝ) ∧ Real.log ((17429020
      : ℕ) : ℝ) ≤ ((16673648134 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg203
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs204 17279307 17273994299566495 17274348917292309 16665019538 16665020899 17429020
      17425134087969062 17425490685812854 16673646246 16673648134 (by norm_num) I0 L0 H0
      (resEqT_spec chunk204)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17279307 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg205 : (∀ t : ℝ, 1000000 ≤ t → t < 17564236 → RtT 2 1 1 10 t) ∧ InvT 17564236
  17561171742278988 17561529945244465 ∧
    ((16681374596 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17564236 : ℕ) : ℝ) ∧ Real.log ((17564236
      : ℕ) : ℝ) ≤ ((16681376099 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg204
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs205 17429020 17425134087969062 17425490685812854 16673646246 16673648134 17564236
      17561171742278988 17561529945244465 16681374596 16681376099 (by norm_num) I0 L0 H0
      (resEqT_spec chunk205)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17429020 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg206 : (∀ t : ℝ, 1000000 ≤ t → t < 17685250 → RtT 2 1 1 10 t) ∧ InvT 17685250
  17681785510778391 17682144969073886 ∧
    ((16688240913 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17685250 : ℕ) : ℝ) ∧ Real.log ((17685250
      : ℕ) : ℝ) ≤ ((16688242119 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg205
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs206 17564236 17561171742278988 17561529945244465 16681374596 16681376099 17685250
      17681785510778391 17682144969073886 16688240913 16688242119 (by norm_num) I0 L0 H0
      (resEqT_spec chunk206)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17564236 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg207 : (∀ t : ℝ, 1000000 ≤ t → t < 17833530 → RtT 2 1 1 10 t) ∧ InvT 17833530
  17829712837647115 17830074163536237 ∧
    ((16696590072 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17833530 : ℕ) : ℝ) ∧ Real.log ((17833530
      : ℕ) : ℝ) ≤ ((16696591834 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg206
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs207 17685250 17681785510778391 17682144969073886 16688240913 16688242119 17833530
      17829712837647115 17830074163536237 16696590072 16696591834 (by norm_num) I0 L0 H0
      (resEqT_spec chunk207)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17685250 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg208 : (∀ t : ℝ, 1000000 ≤ t → t < 17984580 → RtT 2 1 1 10 t) ∧ InvT 17984580
  17981906660239676 17982269946451321 ∧
    ((16705024379 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((17984580 : ℕ) : ℝ) ∧ Real.log ((17984580
      : ℕ) : ℝ) ≤ ((16705026184 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg207
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs208 17833530 17829712837647115 17830074163536237 16696590072 16696591834 17984580
      17981906660239676 17982269946451321 16705024379 16705026184 (by norm_num) I0 L0 H0
      (resEqT_spec chunk208)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17833530 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg209 : (∀ t : ℝ, 1000000 ≤ t → t < 18123492 → RtT 2 1 1 10 t) ∧ InvT 18123492
  18119336398939972 18119701303166467 ∧
    ((16712718790 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18123492 : ℕ) : ℝ) ∧ Real.log ((18123492
      : ℕ) : ℝ) ≤ ((16712720321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg208
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs209 17984580 17981906660239676 17982269946451321 16705024379 16705026184 18123492
      18119336398939972 18119701303166467 16712718790 16712720321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk209)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 17984580 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg210 : (∀ t : ℝ, 1000000 ≤ t → t < 18281128 → RtT 2 1 1 10 t) ∧ InvT 18281128
  18277629410436501 18277996379512328 ∧
    ((16721378894 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18281128 : ℕ) : ℝ) ∧ Real.log ((18281128
      : ℕ) : ℝ) ≤ ((16721380768 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg209
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs210 18123492 18119336398939972 18119701303166467 16712718790 16712720321 18281128
      18277629410436501 18277996379512328 16721378894 16721380768 (by norm_num) I0 L0 H0
      (resEqT_spec chunk210)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18123492 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg211 : (∀ t : ℝ, 1000000 ≤ t → t < 18426226 → RtT 2 1 1 10 t) ∧ InvT 18426226
  18422369579971592 18422738279219801 ∧
    ((16729284745 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18426226 : ℕ) : ℝ) ∧ Real.log ((18426226
      : ℕ) : ℝ) ≤ ((16729286324 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg210
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs211 18281128 18277629410436501 18277996379512328 16721378894 16721380768 18426226
      18422369579971592 18422738279219801 16729284745 16729286324 (by norm_num) I0 L0 H0
      (resEqT_spec chunk211)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18281128 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg212 : (∀ t : ℝ, 1000000 ≤ t → t < 18582778 → RtT 2 1 1 10 t) ∧ InvT 18582778
  18577889997306525 18578260673841718 ∧
    ((16737744903 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18582778 : ℕ) : ℝ) ∧ Real.log ((18582778
      : ℕ) : ℝ) ≤ ((16737746687 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg211
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs212 18426226 18422369579971592 18422738279219801 16729284745 16729286324 18582778
      18577889997306525 18578260673841718 16737744903 16737746687 (by norm_num) I0 L0 H0
      (resEqT_spec chunk212)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18426226 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg213 : (∀ t : ℝ, 1000000 ≤ t → t < 18745786 → RtT 2 1 1 10 t) ∧ InvT 18745786
  18741827609833924 18742200439965771 ∧
    ((16746478581 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18745786 : ℕ) : ℝ) ∧ Real.log ((18745786
      : ℕ) : ℝ) ≤ ((16746480497 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg212
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs213 18582778 18577889997306525 18578260673841718 16737744903 16737746687 18745786
      18741827609833924 18742200439965771 16746478581 16746480497 (by norm_num) I0 L0 H0
      (resEqT_spec chunk213)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18582778 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg214 : (∀ t : ℝ, 1000000 ≤ t → t < 18909654 → RtT 2 1 1 10 t) ∧ InvT 18909654
  18904812037011962 18905186995878857 ∧
    ((16755182193 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((18909654 : ℕ) : ℝ) ∧ Real.log ((18909654
      : ℕ) : ℝ) ≤ ((16755184093 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg213
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs214 18745786 18741827609833924 18742200439965771 16746478581 16746480497 18909654
      18904812037011962 18905186995878857 16755182193 16755184093 (by norm_num) I0 L0 H0
      (resEqT_spec chunk214)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18745786 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg215 : (∀ t : ℝ, 1000000 ≤ t → t < 19076832 → RtT 2 1 1 10 t) ∧ InvT 19076832
  19072306068805225 19072683237593904 ∧
    ((16763984202 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19076832 : ℕ) : ℝ) ∧ Real.log ((19076832
      : ℕ) : ℝ) ≤ ((16763986143 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg214
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs215 18909654 18904812037011962 18905186995878857 16755182193 16755184093 19076832
      19072306068805225 19072683237593904 16763984202 16763986143 (by norm_num) I0 L0 H0
      (resEqT_spec chunk215)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 18909654 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg216 : (∀ t : ℝ, 1000000 ≤ t → t < 19238982 → RtT 2 1 1 10 t) ∧ InvT 19238982
  19233732626914805 19234111845965877 ∧
    ((16772448194 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19238982 : ℕ) : ℝ) ∧ Real.log ((19238982
      : ℕ) : ℝ) ≤ ((16772449986 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg215
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs216 19076832 19072306068805225 19072683237593904 16763984202 16763986143 19238982
      19233732626914805 19234111845965877 16772448194 16772449986 (by norm_num) I0 L0 H0
      (resEqT_spec chunk216)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19076832 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg217 : (∀ t : ℝ, 1000000 ≤ t → t < 19395832 → RtT 2 1 1 10 t) ∧ InvT 19395832
  19391565144067903 19391946284848810 ∧
    ((16780567926 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19395832 : ℕ) : ℝ) ∧ Real.log ((19395832
      : ℕ) : ℝ) ≤ ((16780569585 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg216
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs217 19238982 19233732626914805 19234111845965877 16772448194 16772449986 19395832
      19391565144067903 19391946284848810 16780567926 16780569585 (by norm_num) I0 L0 H0
      (resEqT_spec chunk217)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19238982 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg218 : (∀ t : ℝ, 1000000 ≤ t → t < 19560954 → RtT 2 1 1 10 t) ∧ InvT 19560954
  19555786499408998 19556169727675424 ∧
    ((16789045100 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19560954 : ℕ) : ℝ) ∧ Real.log ((19560954
      : ℕ) : ℝ) ≤ ((16789046891 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg217
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs218 19395832 19391565144067903 19391946284848810 16780567926 16780569585 19560954
      19555786499408998 19556169727675424 16789045100 16789046891 (by norm_num) I0 L0 H0
      (resEqT_spec chunk218)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19395832 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg219 : (∀ t : ℝ, 1000000 ≤ t → t < 19693558 → RtT 2 1 1 10 t) ∧ InvT 19693558
  19687858315390998 19688242881718769 ∧
    ((16795801558 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19693558 : ℕ) : ℝ) ∧ Real.log ((19693558
      : ℕ) : ℝ) ≤ ((16795802716 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg218
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs219 19560954 19555786499408998 19556169727675424 16789045100 16789046891 19693558
      19687858315390998 19688242881718769 16795801558 16795802716 (by norm_num) I0 L0 H0
      (resEqT_spec chunk219)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19560954 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg220 : (∀ t : ℝ, 1000000 ≤ t → t < 19844080 → RtT 2 1 1 10 t) ∧ InvT 19844080
  19839255489495044 19839641789337767 ∧
    ((16803415550 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((19844080 : ℕ) : ℝ) ∧ Real.log ((19844080
      : ℕ) : ℝ) ≤ ((16803417024 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg219
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs220 19693558 19687858315390998 19688242881718769 16795801558 16795802716 19844080
      19839255489495044 19839641789337767 16803415550 16803417024 (by norm_num) I0 L0 H0
      (resEqT_spec chunk220)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19693558 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg221 : (∀ t : ℝ, 1000000 ≤ t → t < 20014452 → RtT 2 1 1 10 t) ∧ InvT 20014452
  20010037381486126 20010425864747429 ∧
    ((16811964258 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20014452 : ℕ) : ℝ) ∧ Real.log ((20014452
      : ℕ) : ℝ) ≤ ((16811966088 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg220
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs221 19844080 19839255489495044 19839641789337767 16803415550 16803417024 20014452
      20010037381486126 20010425864747429 16811964258 16811966088 (by norm_num) I0 L0 H0
      (resEqT_spec chunk221)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 19844080 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg222 : (∀ t : ℝ, 1000000 ≤ t → t < 20179582 → RtT 2 1 1 10 t) ∧ InvT 20179582
  20175859730853585 20176250252322168 ∧
    ((16820181016 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20179582 : ℕ) : ℝ) ∧ Real.log ((20179582
      : ℕ) : ℝ) ≤ ((16820182703 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg221
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs222 20014452 20010037381486126 20010425864747429 16811964258 16811966088 20179582
      20175859730853585 20176250252322168 16820181016 16820182703 (by norm_num) I0 L0 H0
      (resEqT_spec chunk222)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20014452 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg223 : (∀ t : ℝ, 1000000 ≤ t → t < 20348411 → RtT 2 1 1 10 t) ∧ InvT 20348411
  20343277912976415 20343670520825420 ∧
    ((16828512506 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20348411 : ℕ) : ℝ) ∧ Real.log ((20348411
      : ℕ) : ℝ) ≤ ((16828514260 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg222
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs223 20179582 20175859730853585 20176250252322168 16820181016 16820182703 20348411
      20343277912976415 20343670520825420 16828512506 16828514260 (by norm_num) I0 L0 H0
      (resEqT_spec chunk223)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20179582 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg224 : (∀ t : ℝ, 1000000 ≤ t → t < 20497457 → RtT 2 1 1 10 t) ∧ InvT 20497457
  20491787246712999 20492181488742499 ∧
    ((16835810711 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20497457 : ℕ) : ℝ) ∧ Real.log ((20497457
      : ℕ) : ℝ) ≤ ((16835812067 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg223
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs224 20348411 20343277912976415 20343670520825420 16828512506 16828514260 20497457
      20491787246712999 20492181488742499 16835810711 16835812067 (by norm_num) I0 L0 H0
      (resEqT_spec chunk224)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20348411 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg225 : (∀ t : ℝ, 1000000 ≤ t → t < 20641597 → RtT 2 1 1 10 t) ∧ InvT 20641597
  20636200457425460 20636596210326943 ∧
    ((16842818247 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20641597 : ℕ) : ℝ) ∧ Real.log ((20641597
      : ℕ) : ℝ) ≤ ((16842819495 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg224
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs225 20497457 20491787246712999 20492181488742499 16835810711 16835812067 20641597
      20636200457425460 20636596210326943 16842818247 16842819495 (by norm_num) I0 L0 H0
      (resEqT_spec chunk225)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20497457 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg226 : (∀ t : ℝ, 1000000 ≤ t → t < 20808195 → RtT 2 1 1 10 t) ∧ InvT 20808195
  20803555880870326 20803953658765655 ∧
    ((16850856635 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20808195 : ℕ) : ℝ) ∧ Real.log ((20808195
      : ℕ) : ℝ) ≤ ((16850858281 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg225
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs226 20641597 20636200457425460 20636596210326943 16842818247 16842819495 20808195
      20803555880870326 20803953658765655 16850856635 16850858281 (by norm_num) I0 L0 H0
      (resEqT_spec chunk226)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20641597 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg227 : (∀ t : ℝ, 1000000 ≤ t → t < 20970826 → RtT 2 1 1 10 t) ∧ InvT 20970826
  20965158295210598 20965557951814294 ∧
    ((16858642033 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((20970826 : ℕ) : ℝ) ∧ Real.log ((20970826
      : ℕ) : ℝ) ≤ ((16858643552 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg226
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs227 20808195 20803555880870326 20803953658765655 16850856635 16850858281 20970826
      20965158295210598 20965557951814294 16858642033 16858643552 (by norm_num) I0 L0 H0
      (resEqT_spec chunk227)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20808195 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg228 : (∀ t : ℝ, 1000000 ≤ t → t < 21136281 → RtT 2 1 1 10 t) ∧ InvT 21136281
  21131118617696394 21131520222993519 ∧
    ((16866500814 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21136281 : ℕ) : ℝ) ∧ Real.log ((21136281
      : ℕ) : ℝ) ≤ ((16866502385 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg227
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs228 20970826 20965158295210598 20965557951814294 16858642033 16858643552 21136281
      21131118617696394 21131520222993519 16866500814 16866502385 (by norm_num) I0 L0 H0
      (resEqT_spec chunk228)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 20970826 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg229 : (∀ t : ℝ, 1000000 ≤ t → t < 21274608 → RtT 2 1 1 10 t) ∧ InvT 21274608
  21268994671484718 21269397628374256 ∧
    ((16873024267 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21274608 : ℕ) : ℝ) ∧ Real.log ((21274608
      : ℕ) : ℝ) ≤ ((16873025345 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg228
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs229 21136281 21131118617696394 21131520222993519 16866500814 16866502385 21274608
      21268994671484718 21269397628374256 16873024267 16873025345 (by norm_num) I0 L0 H0
      (resEqT_spec chunk229)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21136281 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg230 : (∀ t : ℝ, 1000000 ≤ t → t < 21427743 → RtT 2 1 1 10 t) ∧ InvT 21427743
  21422132171109823 21422536762531857 ∧
    ((16880196389 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21427743 : ℕ) : ℝ) ∧ Real.log ((21427743
      : ℕ) : ℝ) ≤ ((16880197689 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg229
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs230 21274608 21268994671484718 21269397628374256 16873024267 16873025345 21427743
      21422132171109823 21422536762531857 16880196389 16880197689 (by norm_num) I0 L0 H0
      (resEqT_spec chunk230)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21274608 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg231 : (∀ t : ℝ, 1000000 ≤ t → t < 21587277 → RtT 2 1 1 10 t) ∧ InvT 21587277
  21581920506068552 21582326871385624 ∧
    ((16887613974 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21587277 : ℕ) : ℝ) ∧ Real.log ((21587277
      : ℕ) : ℝ) ≤ ((16887615373 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg230
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs231 21427743 21422132171109823 21422536762531857 16880196389 16880197689 21587277
      21581920506068552 21582326871385624 16887613974 16887615373 (by norm_num) I0 L0 H0
      (resEqT_spec chunk231)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21427743 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg232 : (∀ t : ℝ, 1000000 ≤ t → t < 21749990 → RtT 2 1 1 10 t) ∧ InvT 21749990
  21745276150617480 21745684342632136 ∧
    ((16895123143 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21749990 : ℕ) : ℝ) ∧ Real.log ((21749990
      : ℕ) : ℝ) ≤ ((16895124569 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg231
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs232 21587277 21581920506068552 21582326871385624 16887613974 16887615373 21749990
      21745276150617480 21745684342632136 16895123143 16895124569 (by norm_num) I0 L0 H0
      (resEqT_spec chunk232)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21587277 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg233 : (∀ t : ℝ, 1000000 ≤ t → t < 21931696 → RtT 2 1 1 10 t) ∧ InvT 21931696
  21927415660402610 21927826103928411 ∧
    ((16903442587 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((21931696 : ℕ) : ℝ) ∧ Real.log ((21931696
      : ℕ) : ℝ) ≤ ((16903444321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg232
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs233 21749990 21745276150617480 21745684342632136 16895123143 16895124569 21931696
      21927415660402610 21927826103928411 16903442587 16903444321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk233)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21749990 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg234 : (∀ t : ℝ, 1000000 ≤ t → t < 22078996 → RtT 2 1 1 10 t) ∧ InvT 22078996
  22075230878416138 22075642798712561 ∧
    ((16910136738 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22078996 : ℕ) : ℝ) ∧ Real.log ((22078996
      : ℕ) : ℝ) ≤ ((16910137877 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg233
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs234 21931696 21927415660402610 21927826103928411 16903442587 16903444321 22078996
      22075230878416138 22075642798712561 16910136738 16910137877 (by norm_num) I0 L0 H0
      (resEqT_spec chunk234)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 21931696 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg235 : (∀ t : ℝ, 1000000 ≤ t → t < 22251705 → RtT 2 1 1 10 t) ∧ InvT 22251705
  22245824898783559 22246238810225850 ∧
    ((16917928423 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22251705 : ℕ) : ℝ) ∧ Real.log ((22251705
      : ℕ) : ℝ) ≤ ((16917929964 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg234
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs235 22078996 22075230878416138 22075642798712561 16910136738 16910137877 22251705
      22245824898783559 22246238810225850 16917928423 16917929964 (by norm_num) I0 L0 H0
      (resEqT_spec chunk235)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22078996 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg236 : (∀ t : ℝ, 1000000 ≤ t → t < 22390722 → RtT 2 1 1 10 t) ∧ InvT 22390722
  22384255260422478 22384670454613969 ∧
    ((16924156741 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22390722 : ℕ) : ℝ) ∧ Real.log ((22390722
      : ℕ) : ℝ) ≤ ((16924157732 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg235
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs236 22251705 22245824898783559 22246238810225850 16917928423 16917929964 22390722
      22384255260422478 22384670454613969 16924156741 16924157732 (by norm_num) I0 L0 H0
      (resEqT_spec chunk236)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22251705 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg237 : (∀ t : ℝ, 1000000 ≤ t → t < 22500327 → RtT 2 1 1 10 t) ∧ InvT 22500327
  22493533023769999 22493949012493464 ∧
    ((16929040092 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22500327 : ℕ) : ℝ) ∧ Real.log ((22500327
      : ℕ) : ℝ) ≤ ((16929040713 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg236
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs237 22390722 22384255260422478 22384670454613969 16924156741 16924157732 22500327
      22493533023769999 22493949012493464 16929040092 16929040713 (by norm_num) I0 L0 H0
      (resEqT_spec chunk237)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22390722 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg238 : (∀ t : ℝ, 1000000 ≤ t → t < 22626308 → RtT 2 1 1 10 t) ∧ InvT 22626308
  22620707531602783 22621124585708042 ∧
    ((16934623446 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22626308 : ℕ) : ℝ) ∧ Real.log ((22626308
      : ℕ) : ℝ) ≤ ((16934624266 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg237
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs238 22500327 22493533023769999 22493949012493464 16929040092 16929040713 22626308
      22620707531602783 22621124585708042 16934623446 16934624266 (by norm_num) I0 L0 H0
      (resEqT_spec chunk238)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22500327 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg239 : (∀ t : ℝ, 1000000 ≤ t → t < 22774916 → RtT 2 1 1 10 t) ∧ InvT 22774916
  22768998139699717 22769416640111565 ∧
    ((16941169765 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((22774916 : ℕ) : ℝ) ∧ Real.log ((22774916
      : ℕ) : ℝ) ≤ ((16941170858 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg238
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs239 22626308 22620707531602783 22621124585708042 16934623446 16934624266 22774916
      22768998139699717 22769416640111565 16941169765 16941170858 (by norm_num) I0 L0 H0
      (resEqT_spec chunk239)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 22626308 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
