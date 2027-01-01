/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.CapSupersolutions
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.SuperharmonicWitness
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.InteriorBounds
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.BandEnergy
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.UpperBound

/-!
# The KKT comparison witness on a ball

Assemble the superharmonic witness with its Wolff bounds and height-band
energy estimate.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Testing

/-- For `2 < p < n` and `ν, Λ > 0` there is `C = C(n, p, ν, Λ) ≥ 1` such that for every ball
`B = B(x₀, 4R)`, structural strictly monotone field `b` on `B` and finite regular positive
measure `μ` on `B` supported in `B(x₀, R)`, some nonnegative superharmonic `w` on `B` with Riesz
measure `μ` and weak gradient `G` has all positive caps in `W^{1,p}_0(B)`, and for each
`0 < r < R` some `L > 0` gives `W^μ(x, r)/C ≤ w(x) ≤ L + C W^μ(x, r)` on `B` and
`ν ∫_{B ∩ {λ < w < 2λ}} |G|^p ≤ λ μ{W^μ(·, r) > λ/L}` for every `λ > L`. -/
theorem exists_comparison_on_ball {n : ℕ} (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure (euclidBall x₀ (4 * R))),
        Positive.StructureOn (euclidBall x₀ (4 * R)) p ν Λ b →
        (∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
          ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η)) →
        μ.Regular → IsFiniteMeasure μ →
        μ.support ⊆ {y : euclidBall x₀ (4 * R) | (y : Fin n → ℝ) ∈ euclidBall x₀ R} →
        ∃ (w : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)),
          Positive.IsSuperharmonic (euclidBall x₀ (4 * R)) p b w ∧
          (∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), 0 ≤ w x) ∧
          Positive.IsRieszMeasure (euclidBall x₀ (4 * R)) b w μ ∧
          MemSobolevLoc (euclidBall x₀ (4 * R)) 1 le_rfl (fun x => (w x).toReal) G ∧
          (∀ k : ℝ, 0 < k → ∃ v ∈ zeroTraceSubspace (euclidBall x₀ (4 * R)) p,
            v.value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
              (fun x => (min (w x) (k : EReal)).toReal)) ∧
          ∀ r : ℝ, 0 < r → r < R →
            ∃ L : ℝ, 0 < L ∧
              (∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
                ((PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r /
                    ENNReal.ofReal C : ENNReal) : EReal) ≤ w x ∧
                w x ≤ ((ENNReal.ofReal L +
                    ENNReal.ofReal C * PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r :
                    ENNReal) : EReal)) ∧
              ∀ lam : ℝ, L < lam →
                ENNReal.ofReal ν *
                    ∫⁻ x in {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)},
                      ENNReal.ofReal (len (G x)) ^ p
                      ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) ≤
                  ENNReal.ofReal lam * μ {y | ENNReal.ofReal (lam / L) <
                    PLaplace.wolff p (by linarith) (μ.map Subtype.val) (y : Fin n → ℝ) r} := by
  obtain ⟨C₁, hC₁, hWI⟩ := exists_wolff_le_value_of_closed_double p hp hpn ν Λ hν hΛ
  obtain ⟨C₂, hC₂, hWU⟩ := exists_value_le_inf_add_wolff p hp hpn ν Λ hν hΛ
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun x₀ R hR b μ hb hm hreg hfin hsupp => ?_⟩
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  have hp1 : 1 < p := by linarith
  obtain ⟨μd, μp, μm, u, G, U, G'', hd, hT, hsh, hnn, hri, hS, hcap, hwae, hG''G⟩ :=
    KB2_witness_data p ν Λ hp hpn hν hΛ (euclidBall x₀ (4 * R)) x₀ (4 * R) (by linarith) rfl b μ
      hb hm hreg hfin hn2 (KB2_isBounded_ball rfl) hp1
  refine ⟨_, G'', hsh, hnn, hri, hS, hcap, fun r hr hrR => ?_⟩
  obtain ⟨L₀, hL₀, hup⟩ := KB2_upper p ν Λ hp hpn hν hΛ C₂ (max C₁ C₂) (by linarith)
    (le_max_right _ _) hWU x₀ R hR b μ hb hm hfin hsupp hn2 hp1 μd μp μm u G U hd hT _ rfl hsh
    hri hnn hwae r hr hrR
  have hL : 0 < max 1 (max (2 * L₀) (2 * max C₁ C₂)) := lt_max_of_lt_left one_pos
  refine ⟨max 1 (max (2 * L₀) (2 * max C₁ C₂)), hL, fun x hx => ⟨KB2_lower p ν Λ hp C₁
    (max C₁ C₂) (by linarith) (le_max_left _ _) hWI x₀ R b μ hb hm hsupp _ hsh hri hnn r hr hrR x
    hx, (hup x hx).trans ?_⟩, KB2_band p ν Λ hp hpn hν hΛ (max C₁ C₂) (le_max_of_le_left hC₁) x₀ R
    hR b μ hb hm hfin hn2 hp1 μd μp μm u G U hd hT _ G'' hsh hri hnn hwae hG''G r L₀ hL₀ hup⟩
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (le_max_of_le_right (le_max_of_le_left (by linarith)))) (le_of_eq rfl)

end PLaplace.Testing
