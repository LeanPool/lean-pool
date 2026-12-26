/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Decay

/-! # Radilem: Parameters -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `radilem#parameters`: choose the grid parameters from the
uniform excess-decay constants. The decay estimates certify that the same constants
work in every (L) setting. -/
theorem radilem.parameters (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ (c₁ β : ℝ) (cσ c₂ : ℝ → ℝ) (γ ϰ θ : ℝ), 0 < c₁ ∧ 0 < β ∧ β < 1 ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → 0 < cσ σ) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 < c₂ s) ∧
      γ = β / 2 ∧ 0 < γ ∧ ϰ = (n : ℝ) - p + (p - 1) * γ ∧ (n : ℝ) - p < ϰ ∧
      0 < θ ∧ θ < 1 / 4 ∧ c₁ * θ ^ (β - γ) ≤ 1 / 2 ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
        (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
      ∀ m : Radon.LocalSigned Q,
        (∀ (i : Fin I) (φ : C_c(Q, ℝ)),
          Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
            atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) →
      ∀ (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ)),
        IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv →
      ∀ (x₀ : Q) (R : ℝ) (hR : 0 < R)
        (hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))),
        ∃ (hm0 : m.neg = 0) (hvint : ∀ r : ℝ, 0 < r → r ≤ R →
            IntegrableOn v (euclidBall (x₀ : Fin n → ℝ) r : Set (Fin n → ℝ))),
          let Φ := fluxExcess Q v x₀ R hR hBQ (hvint R hR le_rfl)
          let M := fluxDensity Q p hp hpn m hm0 x₀ R hR hBQ
          (∀ (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4),
            fluxExcess Q v x₀ (σ * R) (mul_pos hσ hR)
                (fun y (hy : len (y - (x₀ : Fin n → ℝ)) ≤ σ * R) =>
                  hBQ (show len (y - (x₀ : Fin n → ℝ)) ≤ R from
                    hy.trans (mul_le_of_le_one_left hR.le (by linarith))))
                (hvint (σ * R) (mul_pos hσ hR) (mul_le_of_le_one_left hR.le (by linarith))) ≤
              c₁ * σ ^ β * Φ + cσ σ * M) ∧
          (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
            IntegrableOn (fun x => len (Dv x) ^ s)
              (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)) ∧
            R * (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)),
                len (Dv x) ^ s) ^ (1 / s) ≤ c₂ s * (Φ + M)) := by
  obtain ⟨c₁, β, cσ, c₂, hc₁, hβ, hβ₁, hcσ, hc₂, hdecay⟩ :=
    lem_decay n p hp hpn ν Λ
  let γ := β / 2
  have hγ : 0 < γ := half_pos hβ
  have hgap : β - γ = γ := by dsimp [γ]; ring
  let a := (1 / (2 * c₁)) ^ (1 / γ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  let θ := min (1 / 8) a
  have hθ : 0 < θ := lt_min (by norm_num) ha
  have hθ₁ : θ < 1 / 4 :=
    (min_le_left (1 / 8) a).trans_lt (by norm_num)
  have hsmall : c₁ * θ ^ (β - γ) ≤ 1 / 2 := by
    rw [hgap]
    calc
      c₁ * θ ^ γ ≤ c₁ * a ^ γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hθ.le (min_le_right _ _) hγ.le) hc₁.le
      _ = 1 / 2 := by
        dsimp [a]
        rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * c₁)),
          one_div_mul_cancel (ne_of_gt hγ), Real.rpow_one]
        field_simp
  exact ⟨c₁, β, cσ, c₂, γ, (n : ℝ) - p + (p - 1) * γ, θ,
    hc₁, hβ, hβ₁, hcσ, hc₂, rfl, hγ, rfl,
    lt_add_of_pos_right _ (mul_pos (by linarith) hγ), hθ, hθ₁, hsmall, hdecay⟩

end PLaplace.Paper

end
