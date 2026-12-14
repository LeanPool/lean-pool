/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

module

public import LeanPool.Samc.Connected
meta import LeanPoolLinters.Challenge

/-! # Finite-swap connectivity of fully packed polymer configurations -/

challenge_pair

open Samc
/-- Legal swaps connect fully packed states when the spanning two-factor has long cycles. -/
public theorem connectivity : ∀ {V : Type*} [Fintype V] (G T : SimpleGraph V) (k : ℕ),
    1 ≤ k → G.Connected → G.IsBipartite → IsTwoFactor G T → LongCycles T k →
    ∀ Γ Γ' : SimpleGraph V, IsState G k Γ → IsState G k Γ' →
      Relation.ReflTransGen (Swap G k) Γ Γ' :=
  Samc.thm_samc_connected
