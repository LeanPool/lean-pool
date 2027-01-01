/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm2.Necessity
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Existence
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Uniqueness
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Translates
public import LeanPool.SolaUnique.Paper.Intro.Thm2.Selection
public import LeanPool.SolaUnique.Paper.Intro.Thm2.ApproximationsExist
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-! # Provider: Absolute Renormalized Neumann Well Posed -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ContDiff

namespace PLaplace.Provider

/-- Almost-everywhere equality preserves the integrands in the band limits of (R5). -/
private theorem band_congr {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u v e φ : X → ℝ} (huv : u =ᵐ[m] v) (N : ℝ) :
    (fun x => {y | N < u y ∧ u y < 2 * N}.indicator e x * φ x) =ᵐ[m]
      (fun x => {y | N < v y ∧ v y < 2 * N}.indicator e x * φ x) := by
  filter_upwards [huv] with x hx
  by_cases h : N < v x ∧ v x < 2 * N <;> simp [Set.indicator, hx, h]

/-- The absolute Neumann solution property descends to almost-everywhere equivalence classes. -/
private theorem neumann_solution_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    {u v : (Fin n → ℝ) → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u) :
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v := by
  obtain ⟨hm, G, ut, μd, μp, μm, hdecomp, hW, htrunc, hrep, htest, hpos, hneg⟩ := hu
  refine ⟨hm.congr huv, G, ut, μd, μp, μm, hdecomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsStar
    have hmem := hW s hs hsStar
    exact ⟨(memLp_congr_ae huv).1 hmem.1, hmem.2.1,
      hasWeakGradient_congr_ae hmem.2.2 huv Filter.EventuallyEq.rfl⟩
  · intro k hk
    obtain ⟨w, hw⟩ := htrunc k hk
    exact ⟨w, hw.trans (huv.fun_comp (trunc k hk))⟩
  · intro k hk w hw
    exact hrep k hk w (hw.trans (huv.fun_comp (trunc k hk)).symm)
  · intro f hLip hf η hη w hw ηt hηt
    have heq : (fun x => f (v x) * η.value x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => f (u x) * η.value x) := by
      filter_upwards [huv] with x hx
      rw [hx]
    exact htest f hLip hf η hη w (hw.trans heq) ηt hηt
  · intro φ
    refine ⟨fun N hN => ((hpos φ).1 N hN).congr (band_congr huv N), ?_⟩
    convert (hpos φ).2 using 1
    funext N
    congr 1
    exact (integral_congr_ae (band_congr huv N)).symm
  · intro φ
    refine ⟨fun N hN => ((hneg φ).1 N hN).congr (band_congr huv.neg N), ?_⟩
    convert (hneg φ).2 using 1
    funext N
    congr 1
    exact (integral_congr_ae (band_congr huv.neg N)).symm

/-- `thm2`: the signed Neumann problem. -/
theorem absoluteRenormalized_neumann_wellPosed {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) :
    ((∃ u : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u) ↔
        IsNeumannBalanced Ω hΩb p μ ℒ) ∧
      (IsNeumannBalanced Ω hΩb p μ ℒ →
        ∃ u : (Fin n → ℝ) → ℝ,
          (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
            v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ↔
            ∃ c : ℝ, v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => u x + c) ∧
          (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
            (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
            (U : ℕ → SobolevSpace Ω p),
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U →
            Selects Ω hΩb p hp hpn a U u) ∧
          ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
            (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
              tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ
              (fun j => (volume.comap
                (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
                  (fun x => f j x))
              (fun _ => ℒ) U) := by
  have hex (hbal : IsNeumannBalanced Ω hΩb p μ ℒ) :=
    Paper.thm2.existence Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
      μ ℒ hbal
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, hu⟩
    exact Paper.thm2.necessity Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
      μ ℒ u hu
  · intro hbal
    obtain ⟨u, hu, _⟩ := hex hbal
    exact ⟨u, hu.1⟩
  · intro hbal
    obtain ⟨u, hu, _⟩ := hex hbal
    have huniq := Paper.thm2.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
      hA hhom hrate μ ℒ hbal u hu
    have htrans := Paper.thm2.translates Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
      hA hhom hrate μ ℒ hbal u hu
    have hselect := Paper.thm2.selection Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
      hA hhom hrate μ ℒ hbal u hu
    refine ⟨u, hu, huniq, ?_, hselect, ?_⟩
    · intro v
      constructor
      · intro hv
        refine ⟨(volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (Ω : Set (Fin n → ℝ)), v y, ?_⟩
        filter_upwards [htrans.1 v hv] with x hx
        exact sub_eq_iff_eq_add.mp hx
      · rintro ⟨c, hc⟩
        exact neumann_solution_congr hc.symm (htrans.2 c)
    · exact Paper.thm2.approximations_exist Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
        hA hhom hrate μ ℒ hbal

end PLaplace.Provider

end
