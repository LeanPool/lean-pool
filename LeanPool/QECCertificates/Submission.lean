/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QECCertificates.GF2.HGPKunneth
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hgp_kunneth :
    ∀ {r₁ n₁ r₂ n₂ : ℕ} (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
      (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)),
      n₁ * n₂ + r₁ * r₂ - (QECCertificates.hgpHX A B).rank -
          (QECCertificates.hgpHZ A B).rank =
        (n₁ - A.rank) * (n₂ - B.rank) + (r₁ - A.rank) * (r₂ - B.rank) :=
  _root_.QECCertificates.hgp_kunneth
