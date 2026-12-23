/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
import LeanPool.SolaUnique.Paper.Intro.Ssol.SmoothTestDensity
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Ssol: Extend Pairing -/

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- Pairs of an admissible smooth test and its Sobolev class in the problem's test space. -/
private def pairingTestPairs {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] :
    Submodule ℝ (((Fin n → ℝ) → ℝ) × P.testSubmodule Ω p) where
  carrier := {x | P.IsSmoothTest Ω x.1 ∧
    (x.2 : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] x.1}
  zero_mem' := by
    refine ⟨isSmoothTest_zero P Ω, ?_⟩
    change ((0 : SobolevSpace Ω p).value : (Fin n → ℝ) → ℝ) =ᵐ[_] 0
    rw [sobolev_value_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro a b ⟨ha, hva⟩ ⟨hb, hvb⟩
    refine ⟨M4_isSmoothTest_add P Ω ha hb, ?_⟩
    change ((a.2 : SobolevSpace Ω p) + (b.2 : SobolevSpace Ω p)).value =ᵐ[_] a.1 + b.1
    rw [sobolev_value_add]
    exact (Lp.coeFn_add _ _).trans (hva.add hvb)
  smul_mem' := by
    rintro c a ⟨ha, hva⟩
    refine ⟨M4_isSmoothTest_const_mul P Ω c ha, ?_⟩
    change (c • (a.2 : SobolevSpace Ω p)).value =ᵐ[_] c • a.1
    rw [sobolev_value_smul]
    exact (Lp.coeFn_smul _ _).trans (EventuallyEq.fun_comp hva (c • ·))

private noncomputable abbrev pairingTestProjection {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] :
    pairingTestPairs P Ω p →ₗ[ℝ] P.testSubmodule Ω p :=
  (LinearMap.snd ℝ ((Fin n → ℝ) → ℝ) (P.testSubmodule Ω p)).comp
    (pairingTestPairs P Ω p).subtype

private theorem dense_pairingTestProjection {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ p)] :
    DenseRange (fun x => pairingTestProjection P Ω p x) := by
  have hd := ssol.smooth_test_density Ω hΩb hΩc hΩL p hp hpn
  intro w
  have hex : ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → P.testSubmodule Ω p),
      (∀ j, P.IsSmoothTest Ω (φ j) ∧
        (z j : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j) ∧
      Tendsto z atTop (𝓝 w) := by
    cases P with
    | dirichlet =>
      obtain ⟨φ, z, hz, hlim⟩ := hd.1 w
      exact ⟨φ, z, fun j => ⟨(hz j).1, (hz j).2.1⟩, hlim⟩
    | neumann =>
      obtain ⟨φ, z, hz, hlim⟩ := hd.2 w
      exact ⟨φ, z, fun j => ⟨(hz j).1, (hz j).2.1⟩, hlim⟩
  obtain ⟨φ, z, hz, hlim⟩ := hex
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  exact ⟨⟨(φ j, z j), hz j⟩, rfl⟩

private noncomputable def pairingTestIntegral {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (μ : SignedMeasure ↥(P.carrier Ω))
    (hi : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ → μ.Integrable (fun x => φ (x : Fin n → ℝ))) :
    pairingTestPairs P Ω p →ₗ[ℝ] ℝ where
  toFun x := ∫ᵛ y, x.1.1 (y : Fin n → ℝ) ∂<•μ
  map_add' x y := VectorMeasure.integral_fun_add (hi _ x.2.1) (hi _ y.2.1)
  map_smul' c x := VectorMeasure.integral_fun_smul μ _ c (fun y => x.1.1 (y : Fin n → ℝ))

private theorem exists_pairing_test_class {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (μ : SignedMeasure ↥(P.carrier Ω)) (hμ : IsEnergyMeasure P Ω hΩb p μ)
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
    ∃ w : P.testSubmodule Ω p,
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ := by
  cases P with
  | dirichlet =>
    obtain ⟨w, hm, hv, _⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p φ hφ.1 hφ.2.1 hφ.2.2
    exact ⟨⟨w, hm⟩, hv⟩
  | neumann =>
    obtain ⟨_, hc⟩ := hμ
    obtain ⟨w, hv, _, _⟩ := hc φ hφ
    exact ⟨⟨w, Submodule.mem_top⟩, hv⟩

private theorem pairing_apply_testPair {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {μ : SignedMeasure ↥(P.carrier Ω)} {L : P.testSubmodule Ω p →L[ℝ] ℝ}
    (hL : IsEnergyPairing P Ω hΩb hΩL p μ L) (x : pairingTestPairs P Ω p) :
    L (pairingTestProjection P Ω p x) = ∫ᵛ y, x.1.1 (y : Fin n → ℝ) ∂<•μ := by
  obtain ⟨w, hw, _, heval⟩ := hL x.1.1 x.2.1
  have heq : w = x.1.2 := Subtype.ext (DMOP.DL1_ext_of_value hΩb (hw.trans x.2.2.symm))
  exact (congrArg L heq.symm).trans heval

public section

/-- `ssol#extend-pairing`. The action of an energy measure on the
admissible smooth tests extends uniquely to a continuous linear functional on `V`. -/
theorem ssol.extend_pairing {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (μ : SignedMeasure ↥(P.carrier Ω)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    IsEnergyMeasure P Ω hΩb p μ →
      ∃! L : P.testSubmodule Ω p →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hμ
  obtain ⟨c, hc⟩ := hμ
  let S := pairingTestPairs P Ω p
  let : AddCommGroup S := (pairingTestPairs P Ω p).addCommGroup
  let e := pairingTestProjection P Ω p
  have hi (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) :=
    let ⟨_, _, hi, _⟩ := hc φ hφ
    hi
  let f := pairingTestIntegral (p := p) μ hi
  have hnorm (x : S) : ‖f x‖ ≤ c * ‖e x‖ := by
    obtain ⟨w, hw, _, hb⟩ := hc x.1.1 x.2.1
    have heq : w = (x.1.2 : SobolevSpace Ω p) := DMOP.DL1_ext_of_value hΩb (hw.trans x.2.2.symm)
    rw [heq] at hb
    exact (Real.norm_eq_abs _).trans_le hb
  have hdense : DenseRange (fun x : S => e x) := dense_pairingTestProjection P Ω hΩb hΩc hΩL p
      hp hpn
  have hbound : ∃ C : ℝ, ∀ x : S, ‖f x‖ ≤ C * ‖e x‖ := ⟨c, hnorm⟩
  let L : P.testSubmodule Ω p →L[ℝ] ℝ := LinearMap.extendOfNorm (E := S) f e
  refine ⟨L, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨w, hw⟩ := exists_pairing_test_class P Ω hΩb p μ ⟨c, hc⟩ φ hφ
    let x : S := ⟨(φ, w), hφ, hw⟩
    exact ⟨w, hw, hi φ hφ, LinearMap.extendOfNorm_eq (E := S) hdense hbound x⟩
  · intro L' hL'
    refine (LinearMap.extendOfNorm_unique (E := S) hdense c hnorm L' ?_).symm
    exact LinearMap.ext fun x => pairing_apply_testPair hL' x

end

end PLaplace.Paper
