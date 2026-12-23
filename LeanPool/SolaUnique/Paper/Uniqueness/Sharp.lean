/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import Mathlib.MeasureTheory.Integral.Average

import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step1
import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step4
import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step5
import LeanPool.SolaUnique.Paper.Uniqueness.Sharp.RecoveryTrace
import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity

/-!
# Recovery by sharp truncations (`lem:sharp`)

As stated at the start of Section 9, `B` is a Carathéodory field satisfying
(growth), and absolute renormalized solutions for `(B, λ, ℒ)` are those of Definition `defsol` with
`a` replaced by `B`. The standing assumptions are binders: `Ω` a bounded connected
open set with Lipschitz boundary, `2 < p < n`, `0 < ν < Λ`.

Indexing: the manuscript's heights `k_N ∈ (N, 2N)`, `N ∈ ℕ = {1, 2, …}`, are indexed here by
`m : ℕ` with `N = m + 1`, so that the sequences are the `ℕ`-indexed sequences of the frozen
strict energy approximation.

* `w m` is `T_{k_N} u ∈ W^{1,p}(Ω)` (its value is `T_{k_N} u` a.e. in `Ω`).
* In the Dirichlet problem `gs m` is `T_{k_N} g`: the trace of `T_{k_N} G` for every lift `G` of
  `g`; `Tr T_{k_N} u = T_{k_N} g` is part of `IsEnergyDirichletSolution`.
* (sh-iii) is the frozen `Selects` for the field `B`: `T_{k_N} u → u` in `W^{1,s}(Ω)` and
  `B(·, DT_{k_N} u) → B(·, Du)` in `L^q`, `1 ≤ s < s*`, `1 ≤ q < n/(n-1)`.
* In the Neumann problem `(T_{k_N} u)_Ω` is the average `⨍_Ω`, of an `Lᵖ` class on the bounded `Ω`;
  the zero-mean energy solution `T_{k_N} u - (T_{k_N} u)_Ω` is every Sobolev element with that
  value.
* The final clause of each problem is the "In particular".
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

open scoped BoundedContinuousFunction ContDiff

open Classical in
private theorem sharp_band_constant_limit {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (e : (Fin n → ℝ) → ℝ)
    (A : ℝ → Set (Fin n → ℝ))
    (hA : ∀ t, NullMeasurableSet (A t) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (μc : FiniteMeasure ↥(P.carrier Ω))
    (h : Tendsto (fun N : ℝ => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)),
      (A N).indicator e x * (if x ∈ P.carrier Ω then (1 : ℝ) else 0))
      atTop (𝓝 (∫ _, (1 : ℝ) ∂(μc : Measure ↥(P.carrier Ω))))) :
    Tendsto (fun N : ℝ => N⁻¹ * ∫ x in A N, e x ∂volume.restrict (Ω : Set (Fin n → ℝ)))
      atTop (𝓝 ((μc : Measure ↥(P.carrier Ω)).real Set.univ)) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hs : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact Set.Subset.rfl
    · exact subset_closure
  have hc : ∀ᵐ x ∂m, x ∈ P.carrier Ω :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono hs
  rw [integral_const, smul_eq_mul, mul_one] at h
  refine h.congr fun N => congrArg (N⁻¹ * ·) ?_
  rw [← integral_indicator₀ (hA N)]
  exact integral_congr_ae (hc.mono fun x hx => by dsimp only; rw [ite_eq_left hx, mul_one])

private theorem select_neumann_energy {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ))
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω)) (L : ↥(Problem.neumann.testSubmodule Ω p)
        →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ) (α : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (Lₙ : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (w : ℕ → SobolevSpace Ω p)
    (hMeasure : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (α j))
    (hBalanced : ∀ j, IsNeumannBalanced Ω hΩb p (α j) (Lₙ j))
    (hStrict : IsStrictlyConvergent Problem.neumann Ω hΩb α μ)
    (hLoads : Tendsto Lₙ atTop (𝓝 L))
    (hExist : ∀ j, ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => (w j).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w j).value y)
    (hNormalized : ∀ j, ∀ U : SobolevSpace Ω p,
      U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => (w j).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w j).value y) →
        IsEnergyNeumannSolution Ω hΩb hΩL p B (α j) (Lₙ j) U ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0)
    (hSelect : ∀ U : ℕ → SobolevSpace Ω p,
      (∀ j, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => (w j).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w j).value y)) →
      Selects Ω hΩb p hp hpn B U u) :
    ∃ U : ℕ → SobolevSpace Ω p,
      (∀ j, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => (w j).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w j).value y) ∧
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p B μ L α Lₙ U ∧
      Selects Ω hΩb p hp hpn B U u := by
  choose U hU using hExist
  exact ⟨U, hU,
    ⟨hMeasure, fun j => (hNormalized j (U j) (hU j)).1, hStrict, hLoads, hBalanced,
      fun j => (hNormalized j (U j) (hU j)).2⟩, hSelect U hU⟩

private def SharpHeightEnergy {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (α : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (w : SobolevSpace Ω p) : Prop :=
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  IsEnergyMeasure P Ω hΩb p α ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p B α L w ∧
  (match (motive := ∀ Q : Problem, SignedMeasure ↥(Q.carrier Ω) →
    (↥(Q.testSubmodule Ω p) →L[ℝ] ℝ) → Prop) P with
  | .dirichlet => fun _ _ => True
  | .neumann => fun a l => IsNeumannBalanced Ω hΩb p a l ∧
      (∃ W : SobolevSpace Ω p, W.value =ᵐ[m]
        (fun x => w.value x - ⨍ y, w.value y ∂m)) ∧
      ∀ W : SobolevSpace Ω p, W.value =ᵐ[m]
        (fun x => w.value x - ⨍ y, w.value y ∂m) →
          IsEnergyNeumannSolution Ω hΩb hΩL p B a l W ∧ ∫ x, W.value x ∂m = 0)
    α L

private theorem sharp_smooth_test {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : P.IsSmoothTest Ω φ) : lem_sharp.IsSharpSmoothTest P Ω φ := by
  cases P
  · exact hφ
  · have hv : ContDiff ℝ ∞ φ := hφ
    exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hv.of_le (by simp)).contDiffOn⟩

private theorem sharp_selected_data {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (hMean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu1 : MemSobolev Ω 1 le_rfl u Du)
    (ut : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p),
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL v (fun x => trunc k hk (ut x)))
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (hPos : Tendsto (fun N : ℝ => N⁻¹ * ∫ x in {x | N < u x ∧ u x < 2 * N},
      dot (B x (Du x)) (Du x) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 ((μp : Measure ↥(P.carrier Ω)).real Set.univ)))
    (hNeg : Tendsto (fun N : ℝ => N⁻¹ * ∫ x in {x | N < -u x ∧ -u x < 2 * N},
      dot (B x (Du x)) (Du x) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 ((μm : Measure ↥(P.carrier Ω)).real Set.univ))) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    ∃ (k : ℕ → ℝ) (hk : ∀ j : ℕ, (j : ℝ) + 1 < k j ∧ k j < 2 * ((j : ℝ) + 1))
      (α : ℕ → SignedMeasure ↥(P.carrier Ω))
      (Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (w : ℕ → SobolevSpace Ω p),
      (∀ j, (w j).value =ᵐ[m]
        (fun x => trunc (k j) (lt_trans (Nat.cast_add_one_pos j) (hk j).1) (u x))) ∧
      Tendsto k atTop atTop ∧ Tendsto Lk atTop (𝓝 L) ∧
      atTop.limsup (fun j => (α j).totalVariation Set.univ) ≤ μ.totalVariation Set.univ ∧
      (∀ j, SharpHeightEnergy P Ω hΩb hΩL p B (α j) (Lk (k j)) (w j)) ∧
      (∀ j : ℕ, ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
          Integrable (fun x => dot (B x (WithLp.ofLp ((w j).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
          (∫ x, dot (B x (WithLp.ofLp ((w j).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) + Lk (k j) η) := by
  classical
  intro m
  obtain ⟨f, Gℒ, hrep, _⟩ := lem_sharp.step1 P Ω hΩb p hp hpn L
  have hrep' := fun v => (hrep v).2
  obtain ⟨hDens, Z, Θ, S, _, hZ0, hZc, hSlices, hUt⟩ :=
    lem_sharp.step2 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol hMean
      Du hDu1 ut hut μd μp μm hdec Gℒ
  have hSlice := fun i s k hgood => ((hSlices i s).2.2.1 k hgood).1
  have hInt := fun i k hk => (hDens i).2.1 k hk
  obtain ⟨Lk, _, hEq, _, _, hLk⟩ :=
    lem_sharp.step3 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol hMean
      Du hDu1 ut hut μd μp μm hdec hUt f Gℒ hrep' Z S hInt hSlice
  obtain ⟨C₀, hC₀, hco⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  obtain ⟨_, _, _, _, _, k, α, _, hChosen, hTv, hMass⟩ :=
    lem_sharp.step4 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
      C₀ (zero_le_one.trans hC₀) (hco hpn Ω B hB hgrowth) μ L u hsol hMean Du hDu1 ut μd μp μm hdec
      f Gℒ Z hZ0 hZc Θ S (fun i s => (hSlices i s).1) (fun i s => (hSlices i s).2.1)
      (fun i s t ht => ((hSlices i s).2.2.1 t ht).2) hInt (fun i s => (hSlices i s).2.2.2)
      hPos hNeg Lk
  let N := fun j : ℕ => (j : ℝ) + 1
  have hk (j : ℕ) : N j < k j ∧ k j < 2 * N j := (hChosen j).1.1
  have hpK (j : ℕ) : 0 < k j := (Nat.cast_add_one_pos j).trans (hk j).1
  have hkT : Tendsto k atTop atTop := by
    have hN : Tendsto N atTop atTop :=
      tendsto_atTop.2 fun b => ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop b)).mono fun _ hb => hb.trans (le_add_of_nonneg_right zero_le_one)
    exact tendsto_atTop.2 fun b => (hN.eventually (eventually_ge_atTop b)).mono
      fun j hj => hj.trans (hk j).1.le
  choose w hw using fun j => htr (k j) (hpK j)
  have hAg (j : ℕ) : α j = lem_sharp.measureAtHeight μd u ut (⇑f) S (k j) := (hChosen j).2.2.1
  have hGood (j : ℕ) : k j ∉ Z ∧
      μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k j} = 0 ∧ m {x | |u x| = k j} = 0 := by
    have hbad := (hChosen j).1.2
    exact ⟨fun hz => hbad (Or.inl hz),
      le_antisymm (not_lt.mp fun h => hbad (Or.inr ⟨hpK j, Or.inl h⟩)) bot_le,
      le_antisymm (not_lt.mp fun h => hbad (Or.inr ⟨hpK j, Or.inr h⟩)) bot_le⟩
  have hEn (j : ℕ) :=
    hEq (k j) (hpK j) (hGood j).1 (hGood j).2.1 (hGood j).2.2 (w j) (hw j)
  have hSmooth (j : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        Integrable (fun x => dot (B x (WithLp.ofLp ((w j).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) m ∧
        (∫ x, dot (B x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) + Lk (k j) η := by
    obtain ⟨v, hv, _, hi, he⟩ := (hEn j).1 φ (sharp_smooth_test P Ω hφ)
    refine ⟨v, hv, hi, ?_⟩
    rw [hAg j]
    exact he
  refine ⟨k, hk, α, Lk, w, hw, hkT, hLk, hTv.trans_eq hMass, fun j => ?_, hSmooth⟩
  rw [hAg j]
  exact (hEn j).2

private theorem sharp_recovery_data {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (hMean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    ∃ (k : ℕ → ℝ) (hk : ∀ j : ℕ, (j : ℝ) + 1 < k j ∧ k j < 2 * ((j : ℝ) + 1))
      (α : ℕ → SignedMeasure ↥(P.carrier Ω))
      (Lₙ : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (w : ℕ → SobolevSpace Ω p),
      (∀ j, (w j).value =ᵐ[m]
        (fun x => trunc (k j) (lt_trans (Nat.cast_add_one_pos j) (hk j).1) (u x))) ∧
      (∀ j, SharpHeightEnergy P Ω hΩb hΩL p B (α j) (Lₙ j) (w j)) ∧
      IsStrictlyConvergent P Ω hΩb α μ ∧ Tendsto Lₙ atTop (𝓝 L) ∧
      Selects Ω hΩb p hp hpn B w u ∧
      (P = .neumann → Tendsto (fun j => ⨍ x, (w j).value x ∂m) atTop (𝓝 0) ∧
        ∀ U : ℕ → SobolevSpace Ω p,
          (∀ j, (U j).value =ᵐ[m] (fun x => (w j).value x - ⨍ y, (w j).value y ∂m)) →
          Selects Ω hΩb p hp hpn B U u) ∧
      (P = .dirichlet → ∀ (g : TraceSpace Ω hΩb hΩL p) (G : SobolevSpace Ω p),
        Submodule.Quotient.mk G = g → ∀ W : ℕ → SobolevSpace Ω p,
        (∀ j, (W j).value =ᵐ[m]
          (fun x => trunc (k j) (lt_trans (Nat.cast_add_one_pos j) (hk j).1) (G.value x))) →
        Tendsto (fun j => (Submodule.Quotient.mk (W j) : TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)) := by
  classical
  intro m
  have hcommon : SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn B μ L u := by
    cases P
    · exact hsol.choose_spec.1
    · exact hsol
  obtain ⟨hUm, Du, ut, μd, μp, μm, hdec, hDu, htr, hut, _, hR5p, hR5m⟩ := hcommon
  have hS1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    have hn : (0 : ℝ) < n := by linarith
    rw [lt_div_iff₀ (by linarith), one_mul]
    exact (sub_lt_self _ zero_lt_one).trans (lt_mul_of_one_lt_right hn (by linarith))
  have hDu1 := hDu 1 le_rfl hS1
  have hPos := sharp_band_constant_limit P Ω (fun x => dot (B x (Du x)) (Du x))
    (fun N => {x | N < u x ∧ u x < 2 * N}) (fun _ => hUm.nullMeasurable measurableSet_Ioo)
    μp (by simpa using (hR5p (BoundedContinuousFunction.const _ 1)).2)
  have hNeg := sharp_band_constant_limit P Ω (fun x => dot (B x (Du x)) (Du x))
    (fun N => {x | N < -u x ∧ -u x < 2 * N})
    (fun _ => (continuous_neg.measurable.comp_aemeasurable hUm).nullMeasurable measurableSet_Ioo)
    μm (by simpa using (hR5m (BoundedContinuousFunction.const _ 1)).2)
  obtain ⟨k, hk, α, Lk, w, hw, hkT, hLk, hTv, hEn, hSmooth⟩ :=
    sharp_selected_data P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol hMean
      Du hDu1 ut hut μd μp μm hdec htr hPos hNeg
  have hpK (j : ℕ) : 0 < k j := (Nat.cast_add_one_pos j).trans (hk j).1
  obtain ⟨hSel, hMeanT, hStrict, hLoad, hTrace⟩ :=
    lem_sharp.step5 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol
      hMean Du hDu ut hut μd μp μm hdec k hpK hkT w hw α Lk hLk hTv hSmooth
  exact ⟨k, hk, α, Lk ∘ k, w, hw, hEn, hStrict, hLoad, hSel, hMeanT, hTrace⟩


/-- `lem:sharp`. Let `B` satisfy (growth) and let `u` be an absolute
renormalized solution for `(B, λ, ℒ)`, with trace `g` (Dirichlet) or with zero mean (Neumann).
There are heights `k_N ∈ (N, 2N)`, energy measures `α_N` on `𝓜` and loads `ℒ_N ∈ V'` with
(sh-i), (sh-ii), (sh-iii); in particular `u` is selected by a strict energy approximation of
`(λ, ℒ)` for `B`, with traces converging to `g`. -/
theorem lem_sharp {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B) :
    -- Dirichlet problem
    (∀ (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
      (u : (Fin n → ℝ) → ℝ),
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ ℒ g u →
      ∃ (k : ℕ → ℝ) (hk : ∀ m : ℕ, (m : ℝ) + 1 < k m ∧ k m < 2 * ((m : ℝ) + 1))
        (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒN : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (w : ℕ → SobolevSpace Ω p) (gs : ℕ → TraceSpace Ω hΩb hΩL p),
        (∀ m : ℕ, (w m).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => trunc (k m) (lt_trans (Nat.cast_add_one_pos m) (hk m).1) (u x)) ∧
        (∀ m : ℕ, ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∀ W : SobolevSpace Ω p, W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => trunc (k m) (lt_trans (Nat.cast_add_one_pos m) (hk m).1) (G.value x)) →
          Submodule.Quotient.mk W = gs m) ∧
        -- (sh-i)
        (∀ m : ℕ, IsEnergyMeasure Problem.dirichlet Ω hΩb p (α m) ∧
          IsEnergyDirichletSolution Ω hΩb hΩL p B (α m) (ℒN m) (gs m) (w m)) ∧
        -- (sh-ii)
        IsStrictlyConvergent Problem.dirichlet Ω hΩb α μ ∧ Tendsto ℒN atTop (𝓝 ℒ) ∧
        Tendsto gs atTop (𝓝 g) ∧
        -- (sh-iii)
        Selects Ω hΩb p hp hpn B w u ∧
        -- in particular
        (IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p B μ ℒ g α ℒN gs w ∧
          Selects Ω hΩb p hp hpn B w u)) ∧
    -- Neumann problem
    (∀ (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (u : (Fin n → ℝ) → ℝ),
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ u →
      ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0 →
      ∃ (k : ℕ → ℝ) (hk : ∀ m : ℕ, (m : ℝ) + 1 < k m ∧ k m < 2 * ((m : ℝ) + 1))
        (α : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
        (ℒN : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
        (w : ℕ → SobolevSpace Ω p),
        (∀ m : ℕ, (w m).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => trunc (k m) (lt_trans (Nat.cast_add_one_pos m) (hk m).1) (u x)) ∧
        -- (sh-i)
        (∀ m : ℕ, IsEnergyMeasure Problem.neumann Ω hΩb p (α m) ∧
          IsEnergyNeumannSolution Ω hΩb hΩL p B (α m) (ℒN m) (w m) ∧
          IsNeumannBalanced Ω hΩb p (α m) (ℒN m) ∧
          ∀ W : SobolevSpace Ω p, W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => (w m).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w m).value y) →
            IsEnergyNeumannSolution Ω hΩb hΩL p B (α m) (ℒN m) W ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), W.value x = 0) ∧
        -- (sh-ii)
        IsStrictlyConvergent Problem.neumann Ω hΩb α μ ∧ Tendsto ℒN atTop (𝓝 ℒ) ∧
        -- (sh-iii)
        Selects Ω hΩb p hp hpn B w u ∧
        Tendsto (fun m => ⨍ x in (Ω : Set (Fin n → ℝ)), (w m).value x) atTop (𝓝 0) ∧
        -- in particular: the zero-mean energy solutions select `u`
        ∃ U : ℕ → SobolevSpace Ω p,
          (∀ m : ℕ, (U m).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x => (w m).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w m).value y) ∧
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p B μ ℒ α ℒN U ∧
          Selects Ω hΩb p hp hpn B U u) := by
  constructor
  · intro μ L g u hu
    obtain ⟨k, hk, α, Lₙ, w, hw, hEq, hStrict, hL, hSelect, _, hTrace⟩ :=
      sharp_recovery_data .dirichlet Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u
        ⟨g, hu⟩ (fun h => Problem.noConfusion h)
    let gs : ℕ → TraceSpace Ω hΩb hΩL p := fun j => Submodule.Quotient.mk (w j)
    have hgs (j : ℕ) (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g)
        (W : SobolevSpace Ω p)
        (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc (k j) (lt_trans (Nat.cast_add_one_pos j) (hk j).1) (G.value x))) :
        Submodule.Quotient.mk W = gs j :=
      (lem_sharp.recovery_trace Ω hΩb hΩL p u g hu.2 (k j)
        (lt_trans (Nat.cast_add_one_pos j) (hk j).1) (w j) (hw j) G hG W hW).symm
    obtain ⟨G, hG⟩ := Submodule.Quotient.mk_surjective (p := zeroTraceSubspace Ω p) g
    choose T _ hT using fun j => continuous_truncW (Ω := Ω) (r := p) (k j)
      (lt_trans (Nat.cast_add_one_pos j) (hk j).1)
    have hgsT : Tendsto gs atTop (𝓝 g) :=
      (hTrace rfl g G hG (fun j => T j G) (fun j => (hT j G).1)).congr
        (fun j => hgs j G hG (T j G) (hT j G).1)
    have hE (j : ℕ) : IsEnergyDirichletSolution Ω hΩb hΩL p B (α j) (Lₙ j) (gs j) (w j) :=
      ⟨(hEq j).2.1, rfl⟩
    exact ⟨k, hk, α, Lₙ, w, gs, hw, hgs, fun j => ⟨(hEq j).1, hE j⟩,
      hStrict, hL, hgsT, hSelect, ⟨fun j => (hEq j).1, hE, hStrict, hL, hgsT⟩, hSelect⟩
  · intro μ L u hu hMean
    obtain ⟨k, hk, α, Lₙ, w, hw, hEq, hStrict, hL, hSelect, hMeans, _⟩ :=
      sharp_recovery_data .neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hu
        (fun _ => hMean)
    have hn (j : ℕ) :
        IsEnergyMeasure Problem.neumann Ω hΩb p (α j) ∧
        IsEnergyNeumannSolution Ω hΩb hΩL p B (α j) (Lₙ j) (w j) ∧
        IsNeumannBalanced Ω hΩb p (α j) (Lₙ j) ∧
        ∀ W : SobolevSpace Ω p, W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => (w j).value x - ⨍ y in (Ω : Set (Fin n → ℝ)), (w j).value y) →
          IsEnergyNeumannSolution Ω hΩb hΩL p B (α j) (Lₙ j) W ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), W.value x = 0 :=
      ⟨(hEq j).1, (hEq j).2.1, (hEq j).2.2.1, (hEq j).2.2.2.2⟩
    exact ⟨k, hk, α, Lₙ, w, hw, hn, hStrict, hL, hSelect, (hMeans rfl).1,
      select_neumann_energy Ω hΩb hΩL p hp hpn B μ L u α Lₙ w
        (fun j => (hEq j).1) (fun j => (hEq j).2.2.1) hStrict hL
        (fun j => (hEq j).2.2.2.1) (fun j => (hEq j).2.2.2.2) (hMeans rfl).2⟩

end PLaplace.Paper

end
