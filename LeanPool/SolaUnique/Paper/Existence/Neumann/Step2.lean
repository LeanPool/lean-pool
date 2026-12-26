/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Neumann.LoadTransfer
public import LeanPool.SolaUnique.Paper.Existence.TruncStab
import LeanPool.SolaUnique.Paper.Loads.Loads.Step1

/-! # Neumann: Step2 -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem tendsto_zero_of_power_bound {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) {w : ℕ → E} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hw : ∀ i, ‖w i‖ ^ r ≤ a i) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ha.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε r))] with i hi
  rw [dist_zero_right]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr).1 ((hw i).trans_lt hi)

/-- `prop:neumann#step2`. The slice loads approximate the given
load in dual norm. Their selections are absolute renormalized solutions and differ
from the given selection by elements converging to zero strongly in `W^{1,p}(Ω)`. -/
theorem prop_neumann.step2 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) :
    letI : NeZero n := ⟨by
      intro hn
      subst n
      norm_num at hpn
      linarith only [hp, hpn]⟩
    let Selection (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
        (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) :=
      ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
        (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ L μs ℒs U →
          Selects Ω hΩb p hp hpn b U u
    ∃ c : ℝ, 0 < c ∧
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCenteredFieldWithRecessionRate Ω p hp hpn b →
        ∀ Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
          (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
          IsNeumannBalanced Ω hΩb p μ ℒ →
          ∀ u : (Fin n → ℝ) → ℝ, Selection μ ℒ b u →
            ∃ T : Set ℝ, Dense T ∧
              (∀ t ∈ T, μ.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0) ∧
              let S := Submodule.span ℝ {γ : SignedMeasure ↥(Problem.neumann.carrier Ω) | ∃ t ∈ T,
                ∃ (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
                  (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure .neumann Ω t f hf
                      hfc hfΩ}
              ∃ (γ : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
                (Ls : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
                (∀ i, γ i ∈ S) ∧
                (∀ i, IsEnergyPairing .neumann Ω hΩb hΩL p (γ i) (Ls i)) ∧
                Tendsto Ls atTop (𝓝 ℒ) ∧
                (∀ i, γ i {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} =
                  ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩) ∧
                (∀ i, (γ i).totalVariation ⟂ₘ μ.totalVariation) ∧
                ∃ us : ℕ → (Fin n → ℝ) → ℝ,
                  (∀ i, Selection μ (Ls i) b (us i)) ∧
                  (∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (Ls i) (us
                      i)) ∧
                  ∃ w : ℕ → SobolevSpace Ω p,
                    (∀ i, (w i).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                      (fun x => us i x - u x)) ∧
                    (∀ i, ‖w i‖ ^ (p - 1) ≤ c * ‖Ls i - ℒ‖) ∧
                    Tendsto w atTop (𝓝 0) ∧
                    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ ℒ u := by
  classical
  intro Selection
  let : NeZero n := ⟨by
    intro hn
    subst n
    norm_num at hpn
    linarith only [hp, hpn]⟩
  obtain ⟨c, hc, hLoads⟩ := prop_loads Ω hΩb hΩc hΩL p hp hpn ν
  refine ⟨c, hc, fun b hb Λ hstruct μ ℒ hbal u hu => ?_⟩
  obtain ⟨T, hTd, hT, _, γ, hγ, hPair, hNorm, hMass, hSing, _⟩ :=
    prop_loads.step1 Ω hΩb hΩc hΩL p hp hpn .neumann μ ℒ
  choose Ls hLs using hPair
  have hConvergence : Tendsto Ls atTop (𝓝 ℒ) := by
    let V := Problem.neumann.testSubmodule Ω p
    let : SeminormedAddCommGroup (↥V →L[ℝ] ℝ) :=
      @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ ↥V ℝ _ _ _ _
        (Submodule.normedSpace V) _ (RingHom.id ℝ) _
    exact tendsto_iff_norm_sub_tendsto_zero.2 (hNorm Ls hLs)
  have hTransfer (i : ℕ) :=
    prop_neumann.load_transfer Ω hΩb hΩc hΩL p hp hpn b hb μ ℒ hbal T hTd hT
      (γ i) (hγ i) (hMass i) (Ls i) (hLs i)
  have hPure (i : ℕ) : ∃ v : (Fin n → ℝ) → ℝ,
      ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b (μ + γ i) 0 μs 0 U →
          Selects Ω hΩb p hp hpn b U v := by
    obtain ⟨v, hv, _⟩ := pureprop .neumann Ω hΩb hΩc hΩL p hp hpn b hb (μ + γ i)
      (fun _ => (hTransfer i).1) PUnit.unit
    exact ⟨v, hv⟩
  choose us hUs using hPure
  have hSel (i : ℕ) : Selection μ (Ls i) b (us i) := ((hTransfer i).2.2 (us i) (hUs i)).2.1
  have hSol (i : ℕ) : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (Ls i) (us i) :=
    ((hTransfer i).2.2 (us i) (hUs i)).1
  have hStability := (hLoads .neumann b hb Λ hstruct μ PUnit.unit).2
  have hw (i : ℕ) : ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => us i x - u x) ∧
      ‖w‖ ^ (p - 1) ≤ c * ‖Ls i - ℒ‖ := by
    obtain ⟨w, hw, hBound⟩ :=
      hStability (Ls i) ℒ (hTransfer i).2.1 hbal (us i) u (hSel i) hu
    exact ⟨w, hw, hBound⟩
  choose w hwVal hwBound using hw
  have hRight : Tendsto (fun i => c * ‖Ls i - ℒ‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hNorm Ls hLs).const_mul c
  have hw0 := tendsto_zero_of_power_bound (by linarith only [hp] : 0 < p - 1) hRight hwBound
  have hAbs := (lem_trunc_stab Ω hΩb hΩc hΩL p hp hpn b ⟨ν, Λ, hstruct⟩ μ Ls ℒ
    hConvergence us hSol u w hwVal hw0).2
  exact ⟨T, hTd, hT, γ, Ls, hγ, hLs, hConvergence, hMass, hSing, us, hSel, hSol,
    w, hwVal, hwBound, hw0, hAbs⟩

end PLaplace.Paper

end
