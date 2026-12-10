/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Main
public import LeanPool.SharpSingularity.Janson.GraphCount
public import LeanPool.SharpSingularity.Stopping.Lemma31
public import LeanPool.SharpSingularity.Prop14.Fourier

/-!
# Theorem 1.1 conditional on the witness bounds

Lemma 1.2 (`twinAsymptotic`) and Lemma 3.1 (`stoppingSetBound`) are proved, so the reduction
of `Main.lean` needs only the witness bounds (estimate (5) and Proposition 1.4).
-/

@[expose] public section

namespace SharpSingularity

/-- **Theorem 1.1, conditional on Lemma 3.1 and the witness bounds.** -/
theorem singularityAsymptotic_of_stopping_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ * d < 1 ∧ StoppingSetBound d δ ∧ WitnessBounds d δ) :
    SingularityAsymptotic d :=
  singularityAsymptotic_of_inputs d (by omega) (twinAsymptotic d hd) h

/-- **Theorem 1.1, conditional only on the witness bounds** for all small `δ`. -/
theorem singularityAsymptotic_of_witness (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → WitnessBounds d δ) :
    SingularityAsymptotic d := by
  obtain ⟨δ₀, hδ₀, hS⟩ := stoppingSetBound d hd
  obtain ⟨δ₁, hδ₁, hW⟩ := h
  set δ := min (min δ₀ δ₁) (1 / (2 * d))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by positivity)
  have hδd : δ * d < 1 := by
    calc δ * d ≤ 1 / (2 * d) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  exact singularityAsymptotic_of_stopping_witness d hd ⟨δ, hδ, hδd,
    hS δ hδ ((min_le_left _ _).trans (min_le_left _ _)),
    hW δ hδ ((min_le_left _ _).trans (min_le_right _ _))⟩

/-- **Theorem 1.1, conditional on Proposition 1.4 only** (in the pairing model, for all
small `δ`). -/
theorem singularityAsymptotic_of_fourier (d : ℕ) (hd : 3 ≤ d)
    (h : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → FourierEstimates d δ) :
    SingularityAsymptotic d := by
  obtain ⟨δ₁, hδ₁, hF⟩ := h
  exact singularityAsymptotic_of_witness d hd ⟨δ₁, hδ₁, fun δ hδ hδ' =>
    witnessBounds_of_pairing d (by omega) δ (pairingWitnessBounds_of_fourier d δ (hF δ hδ hδ'))⟩

end SharpSingularity
