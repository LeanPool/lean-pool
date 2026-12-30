/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop
public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Thm2: Approximations Exist -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- The discretization density is a finite linear combination of interior unit bumps. -/
private theorem smoothMeasureDiscretization_smooth {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (h : ℝ) (hh : 0 < h) (μ : SignedMeasure ↥(Problem.neumann.carrier Ω)) :
    let f := (smoothMeasureDiscretization Ω hΩb h hh).val Problem.neumann μ
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ (Ω : Set (Fin n → ℝ)) := by
  obtain ⟨I, E, _, ρ, _, _, hρ, hsum⟩ := (smoothMeasureDiscretization Ω hΩb h hh).property
  let g (i : Fin I) (x : Fin n → ℝ) := (μ.map Subtype.val) (E i) * ρ i x
  have hρ' (i : Fin I) : IsUnitBump Ω (ρ i) := (hρ i).2.2.2.2.1
  have hsum' : (smoothMeasureDiscretization Ω hΩb h hh).val Problem.neumann μ =
      fun x => ∑ i, g i x :=
    funext (hsum Problem.neumann μ)
  have hgs (i : Fin I) : tsupport (g i) ⊆ tsupport (ρ i) :=
    tsupport_mul_subset_right
  change ContDiff ℝ ∞ _ ∧ HasCompactSupport _ ∧ tsupport _ ⊆ _
  rw [hsum']
  have hs : tsupport (fun x => ∑ i, g i x) ⊆ ⋃ i, tsupport (ρ i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    intro x hx
    by_contra hn
    have hz (i : Fin I) : g i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hn (Set.mem_iUnion.2 ⟨i, hgs i hm⟩))
    exact hx (by simp [hz])
  have hsΩ := hs.trans (Set.iUnion_subset fun i => (hρ' i).2.2.1)
  exact ⟨ContDiff.sum fun i _ => contDiff_const.mul (hρ' i).1,
    hΩb.isCompact_closure.of_isClosed_subset isClosed_closure (hsΩ.trans subset_closure), hsΩ⟩

/-- `thm2#approximations-exist`:
smooth densities supported compactly in `Ω` give a strict Neumann energy approximation
with fixed load. The approximating solutions have zero mean. -/
theorem thm2.approximations_exist {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hbal : IsNeumannBalanced Ω hΩb p μ ℒ) :
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ
        (fun j => (volume.comap
          (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
            (fun x => f j x))
        (fun _ => ℒ) U := by
  obtain ⟨_, _, C_P, _, _, _, hC_P, ν₂, Λ₂, _, _, hcentering⟩ :=
    centerlem p hp ν Λ hν hνΛ
  obtain ⟨centeredFields, perturbations, hsc, _, hrec⟩ := hcentering hpn Ω hΩb hΩc hΩL a ha hgrowth
    (fun _ => 1) aemeasurable_const (fun _ _ => le_rfl)
  let ξ : (Fin n → ℝ) → (Fin n → ℝ) := fun _ => 0
  have hξ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ 1 := by simp [ξ, len_zero]
  obtain ⟨_, hPf, hsc⟩ := hsc ξ aemeasurable_const hξ
  obtain ⟨hPfbd, hrec⟩ := hrec (fun _ _ => rfl)
  obtain ⟨hb, hbrate⟩ : SatisfiesCenteredStructure Ω p hp hpn ν₂ Λ₂ (centeredFields ξ) ∧
      IsCenteredFieldWithRecessionRate Ω p hp hpn (centeredFields ξ) := by
    obtain ⟨rate, hωbounded, hωmono, hωnonneg, hωrate, hωdini⟩ := hrate
    obtain ⟨hb, _, _, _, hbrate⟩ := hrec A hA hhom rate hωbounded hωmono hωnonneg hωrate hωdini
    exact ⟨hb, hbrate⟩
  have hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = centeredFields ξ x z + perturbations ξ x z := by
    filter_upwards [hsc] with x hx z
    simpa only [ξ, zero_add] using (hx z 0 0).1
  obtain ⟨_, _, happrox, _, _⟩ := (mainprop Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA
      hhom hrate
    (centeredFields ξ) (perturbations ξ) ν₂ Λ₂ C_P hsc1 hb hPf hC_P hPfbd hbrate).2 μ ℒ hbal
  let h (j : ℕ) : ℝ := 1 / (1 + (j : ℝ))
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hh0 : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨⟨U, hU⟩, hstrict⟩ := happrox h hh hh0
  let f (j : ℕ) := (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).val Problem.neumann μ
  exact ⟨f, U, fun j => smoothMeasureDiscretization_smooth Ω hΩb (h j) (hh j) μ, hstrict U hU⟩

end PLaplace.Paper

end
