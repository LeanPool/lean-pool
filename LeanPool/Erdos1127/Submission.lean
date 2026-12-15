/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Erdos1127 Erdos1127.ZFCLanguage

public theorem problem_erdos1127_independent :
    ¬ (ZFC ⊨ᵇ erdos1127Sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence) :=
      _root_.Erdos1127.erdos1127_independent

public theorem problem_erdos1127Dim_iff_CH :
    ∀ {n : ℕ}, 1 ≤ n → (Erdos1127Dim n ↔ ContinuumHypothesis) :=
      _root_.Erdos1127.erdos1127Dim_iff_CH

public theorem problem_erdos1127_sentence_faithful :
    (ZFSet.{0} ⊨ erdos1127Sentence) ↔ Erdos1127Statement :=
  _root_.Erdos1127.erdos1127_sentence_faithful
