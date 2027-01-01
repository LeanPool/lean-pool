/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JuliaWire
public import LeanPool.MandelbrotLocalConnectivity.LoopLength

/-! # [Jas26b, Proposition 12.1] for the components of satellite words

`loopLengths`: `LoopLengths` from `Transported` by the final count `LoopLength.prop_12_1`.
`Transported` is the content of Sections 12.2 to 12.4 for the actual components.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.SatFam

/--
**[Jas26b, Sections 12.2-12.4]** for the charts `ψ w`, NEW, PROVED where used
(`ContainB.transported`): the loop of Proposition 11.6 at the center, of length at most `B^C₁₁`,
is carried to the parameters near `ζ` by a marked motion of dilatation at
most `3^(C(1 + log N))`. The constants do not depend on the component. -/
def Transported (T : TuningData) (ψ : List T.P → ℂ → ℂ) (ℓ : List T.P → ℂ → ℝ) (C₂₁ : ℕ)
    (c₈ εF C C₁₁ : ℝ) : Prop :=
  ∃ p₀ : ℕ,
    ∀ p : ℕ,
      p₀ ≤ p →
        ∀ w,
          w ≠ [] →
            (∀ i ∈ w, T.satellite i) →
              (∀ i ∈ w, T.period i ≤ p) →
                ∀ (δ : ℝ) (ζ : ℂ),
                  1 / p ≤ δ →
                    δ ≤ 1 →
                      ‖ζ‖ = 1 →
                        δ ≤ ‖1 - ζ‖ →
                          ∀ N : ℕ,
                            (LoopLength.Bd p δ + 1 + Real.log N) ^ C₂₁ ≤ N →
                              ⌈4 * LoopLength.Lp p ^ 2⌉₊ + 10 ≤ N →
                                1 / (c₈ * δ) ≤ N →
                                  ∀ μ,
                                    ‖μ - ζ‖ < εF / (16 * (N : ℝ) ^ 2) / 16 →
                                      ψ w μ ∈ Subtype.val '' T.copy w →
                                        ψ w μ ≠ T.root w →
                                          ℓ w (ψ w μ) ≤
                                            (3 : ℝ) ^ (C * (1 + Real.log N)) *
                                              LoopLength.Bp p ^ C₁₁

theorem loopLengths {T : TuningData} {ψ : List T.P → ℂ → ℂ} {ℓ : List T.P → ℂ → ℝ} {C₂₁ : ℕ}
    {c₈ εF C C₁₁ : ℝ} (hc₈ : 0 < c₈) (hεF : 0 < εF) (hC : 0 ≤ C) (hC₁₁ : 0 ≤ C₁₁)
    (h : Transported T ψ ℓ C₂₁ c₈ εF C C₁₁) : ∃ Cs : ℝ, 1 ≤ Cs ∧ LoopLengths T ψ ℓ Cs :=
  by
  obtain ⟨Cs, h1, p₁, hp₁, H⟩ := LoopLength.prop_12_1 C₂₁ hc₈ hεF hC hC₁₁
  obtain ⟨p₀, hp₀⟩ := h
  refine
    ⟨Cs, h1, max p₀ (max 1 ⌈p₁⌉₊), fun p hp w hw hs hle δ ζ μ hδ hδ1 hζ hζ' hμ hc hc' => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (le_max_left 1 _).trans ((le_max_right _ _).trans hp)
  have hδ0 : 0 < δ := (by positivity : (0 : ℝ) < 1 / p).trans_le hδ
  have e : LoopLength.Bd p δ = Bound.Bd p δ := rfl
  have hB : 0 ≤ Bound.Bd p δ := by
    rw [← e]
    unfold LoopLength.Bd
    have := LoopLength.one_le_Bp p
    positivity
  have h2 :=
    H p
      ((Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_right 1 _).trans ((le_max_right _ _).trans hp)))
      δ hδ0 ζ (fun μ => ψ w μ ∈ Subtype.val '' T.copy w ∧ ψ w μ ≠ T.root w)
      (fun μ => ℓ w (ψ w μ))
      (fun N a1 a2 a3 μ a4 a5 =>
        hp₀ p ((le_max_left _ _).trans hp) w hw hs hle δ ζ hδ hδ1 hζ hζ' N a1 a2 a3 μ a4
          a5.1 a5.2)
      μ (by rw [e, ← Real.rpow_neg hB]; exact hμ) ⟨hc, hc'⟩
  rwa [e] at h2

end MLC
