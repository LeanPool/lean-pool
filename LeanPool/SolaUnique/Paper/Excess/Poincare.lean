/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Paper.Excess.A0.BoundaryStrip
public import LeanPool.SolaUnique.Paper.Excess.Poincare.Exterior
public import LeanPool.SolaUnique.Paper.Excess.Poincare.Strip

/-!
# Poincaré inequalities (`lem:poincare`)

Lemma `lem:poincare`. One constant `c = c(n, p)` serves (i) for
every round ball `B = B_s(x₀)`, every `w ∈ W^{1,p}(B)` and every Lebesgue measurable `Z ⊆ B`
with `|Z| > 0` on which `w = 0` a.e. Then, for the bounded Lipschitz domain `Ω` of the
standing assumptions, constants `C_Γ ≥ 1` and `s_Γ ∈ (0, 1]` depending only on `Ω` and `p` give,
for `0 < s ≤ s_Γ`, (ii) `|B_s(x) ∖ closure Ω| ≥ C_Γ⁻¹ sⁿ` for `x ∈ ∂Ω` and (iii)
`∫_{Γ_s} |v|ᵖ ≤ C_Γ sᵖ ∫_{Γ_{3s}} |Dv|ᵖ` for `v ∈ W₀^{1,p}(Ω)`. The constant `c` is chosen before
`Ω`, on which it does not depend; `C_Γ` and `s_Γ` are chosen after `Ω` and `p`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:poincare`: clauses (i)–(iii). -/
theorem lem_poincare {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧
      -- (i)
      (∀ (x₀ : Fin n → ℝ) (s : ℝ), 0 < s →
        ∀ (w : SobolevSpace (euclidBall x₀ s) p) (Z : Set (Fin n → ℝ)),
          NullMeasurableSet Z volume →
          Z ⊆ (euclidBall x₀ s : Set (Fin n → ℝ)) → 0 < volume Z →
          (∀ᵐ x ∂volume.restrict Z, w.value x = 0) →
          ∫ x in (euclidBall x₀ s : Set (Fin n → ℝ)), |w.value x| ^ p ≤
            c * (volume.real (euclidBall x₀ s : Set (Fin n → ℝ)) / volume.real Z) * s ^ p *
              ∫ x in (euclidBall x₀ s : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p) ∧
      ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
        ∃ CΓ sΓ : ℝ, 1 ≤ CΓ ∧ 0 < sΓ ∧ sΓ ≤ 1 ∧
          ∀ (s : ℝ) (hs : 0 < s), s ≤ sΓ →
            -- (ii)
            (∀ x ∈ frontier (Ω : Set (Fin n → ℝ)),
              ENNReal.ofReal (CΓ⁻¹ * s ^ n) ≤
                volume ((euclidBall x s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ)))) ∧
            -- (iii)
            ∀ v ∈ zeroTraceSubspace Ω p,
              ∫ x in boundaryStrip Ω s hs, |v.value x| ^ p ≤
                CΓ * s ^ p * ∫ x in boundaryStrip Ω (3 * s) (by positivity), ‖v.grad x‖ ^ p := by
  obtain ⟨c, hc, hZero⟩ := lem_poincare.zero_set p hp hpn
  refine ⟨c, hc, ?_, ?_⟩
  · intro x s hs w Z hZ hZB hpos hvan
    obtain ⟨T, hTZ, hT, hTeq⟩ := hZ.exists_measurable_subset_ae_eq
    have hvol : volume T = volume Z := measure_congr hTeq
    have hvolReal : volume.real T = volume.real Z := by
      rw [measureReal_def, measureReal_def, hvol]
    have hvanT : ∀ᵐ y ∂volume.restrict T, w.value y = 0 := by
      rwa [Measure.restrict_congr_set hTeq]
    rw [← hvolReal]
    exact hZero x s hs w T hT (hTZ.trans hZB) (by rwa [hvol]) hvanT
  · intro Ω hΩb hΩc hΩL
    obtain ⟨C, sΓ, hC, hsΓ, hsΓ₁, hExterior⟩ := lem_poincare.exterior Ω hΩb hΩc hΩL
    obtain ⟨D, _hD, hStrip⟩ := lem_poincare.strip p hp hpn Ω hΩb hC hsΓ hsΓ₁ hExterior
    refine ⟨max C D, sΓ, hC.trans (le_max_left ..), hsΓ, hsΓ₁, fun s hs hss => ⟨?_, ?_⟩⟩
    · intro x hx
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        (hExterior s hs hss x hx)
      exact (inv_le_inv₀ (by have := le_max_left C D; linarith) (by linarith)).2 (le_max_left ..)
    · intro v hv
      refine (hStrip s hs hss v hv).trans ?_
      have hn : 0 ≤ ∫ x in boundaryStrip Ω (3 * s) (by positivity), ‖v.grad x‖ ^ p :=
        integral_nonneg fun _ => by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity)) hn

end PLaplace.Paper

end
