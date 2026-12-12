/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DiscreteHudson
public import LeanPool.DiscreteHudson.Hudson
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_discrete_hudson :
    ∀ {d n : ℕ} [NeZero d],
      Odd d →
        ∀ (ψ : DiscreteHudson.Config d n → ℂ),
          (∀ (a : DiscreteHudson.PhaseSpace d n),
              LE.le (self :=
                Preorder.toLE (self := PartialOrder.toPreorder (self := Complex.partialOrder))) 0
                (DiscreteHudson.wigner ψ a)) ↔
            DiscreteHudson.IsStabilizerState ψ :=
  _root_.DiscreteHudson.discrete_hudson

public theorem problem_isStabilizerState_iff_exists_vec :
    ∀ {d n : ℕ} [NeZero d],
      Odd d →
        ∀ (ψ : DiscreteHudson.Config d n → ℂ),
          DiscreteHudson.IsStabilizerState ψ ↔
            ∃ M : AddSubgroup (DiscreteHudson.PhaseSpace d n),
              (∀ u ∈ M, ∀ v ∈ M, DiscreteHudson.symp u v = 0) ∧
                Nat.card ↥M = d ^ n ∧
                  ∃ v,
                    ∀ m ∈ M,
                      HSMul.hSMul (α := ℂ)
                          ((ZMod.stdAddChar : ZMod d → ℂ) (DiscreteHudson.symp v m) : ℂ)
                          (DiscreteHudson.weyl m ψ) =
                        ψ :=
  _root_.DiscreteHudson.isStabilizerState_iff_exists_vec

public theorem problem_wigner_im :
    ∀ {d n : ℕ} [NeZero d],
      Odd d →
        ∀ (ψ : DiscreteHudson.Config d n → ℂ) (a : DiscreteHudson.PhaseSpace d n),
          (DiscreteHudson.wigner ψ a).im = 0 :=
  _root_.DiscreteHudson.wigner_im

public theorem problem_wigner_eq :
    ∀ {d n : ℕ} [NeZero d],
      Odd d →
        ∀ (ψ : DiscreteHudson.Config d n → ℂ) (p q : DiscreteHudson.Config d n),
          DiscreteHudson.wigner ψ (p, q) =
            (HPow.hPow (α := ℂ) (↑d : ℂ) n)⁻¹ *
              ∑ ξ : DiscreteHudson.Config d n,
                HMul.hMul (α := ℂ) ((ZMod.stdAddChar : ZMod d → ℂ) (p ⬝ᵥ ξ) : ℂ)
                  (Star.star (ψ (q + (2 : ZMod d)⁻¹ • ξ)) * ψ (q - (2 : ZMod d)⁻¹ • ξ)) :=
  _root_.DiscreteHudson.wigner_eq
