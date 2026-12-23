/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyNeumannSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents

import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# The bounded part of the field as a load (`eq:Pu`)

In the paper: "Let `a(·)` and `A(·)` satisfy (growth)–(rate), and let `a = b + P` be
the decomposition provided by Lemma `centerlem` […]. With `u ∈ W^{1,1}(Ω)`, we define
`𝒫_u(φ) := -∫_Ω P(x, Du)·Dφ dx`, `φ ∈ W^{1,p}(Ω)` (eq:Pu). Then `𝒫_u ∈ (W^{1,p}(Ω))'` (and
therefore `𝒫_u ∈ V'`), `‖𝒫_u‖ ≤ ‖P‖_{L^∞} |Ω|^{1/p'}`, and `𝒫_u(1) = 0`. A function
`U ∈ W^{1,p}(Ω)` is an energy solution for `(a, λ, ℒ)` if and only if it is an energy solution for
`(b, λ, ℒ + 𝒫_U)`."

The standing assumptions are the binders of `transferlem` and `mainprop` (the decomposition of
`centerlem` with `ξ ≡ 0`, `H ≡ 1`; the bounded field `P` is `Pf`, since `P` names the problem).

* `u ∈ W^{1,1}(Ω)` is `MemSobolev Ω 1 le_rfl u G` with gradient `Du = G`. `𝒫_u` is a continuous
  linear functional on `W^{1,p}(Ω)` with the displayed values (the integrand is integrable). Its
  restriction to `V` is the composition with the inclusion; "`𝒫_u ∈ V'`" needs no clause.
* `‖P‖_{L^∞}` is the essential supremum of `|P(x, z)|` over `x ∈ Ω`, uniformly in `z`: the bound is
  stated for every `M` with `|P(x, z)| ≤ M` for a.e. `x` and all `z`. `|Ω|^{1/p'}` is
  `volume.real Ω ^ (1 / p')`, `p' = conjExponent n p hp hpn`.
* `𝒫_u(1) = 0`: the value at every class with value `1` a.e.
* The equivalence is stated for every energy measure `λ` (Definition `ssol`), every load `ℒ ∈ V'`,
  every `U ∈ W^{1,p}(Ω)` and every `𝒫 ∈ V'` with the values of `𝒫_U` on `V`
  (`𝒫(φ) = -∫_Ω P(x, DU)·Dφ`, the form used by `transferlem` and `mainprop`): for the energy
  equation in both problems, for the Dirichlet solution with the same trace `g`, and for the
  Neumann solution (the mean of `U` is unchanged, `U` being the same function).
-/

public section

open MeasureTheory

namespace PLaplace.Paper

private theorem boundedFlux_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : AEStronglyMeasurable B (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : 0 ≤ M)
    (hBd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), len (B x) ≤ M)
    (φ : SobolevSpace Ω p) :
    Integrable (fun x => dot (B x) (WithLp.ofLp (φ.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ‖∫ x in (Ω : Set (Fin n → ℝ)), dot (B x) (WithLp.ofLp (φ.grad x))‖ ≤
      (M * volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / (p / (p - 1)))) * ‖φ‖ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hgrad : MemLp (fun x => ‖φ.grad x‖) (ENNReal.ofReal p) μ := (Lp.memLp φ.grad).norm
  have hI : Integrable (fun x => ‖φ.grad x‖) μ :=
    hgrad.integrable (ENNReal.one_le_ofReal.2 hp.le)
  have hmeas : AEStronglyMeasurable (fun x => dot (B x) (WithLp.ofLp (φ.grad x))) μ :=
    continuous_dot.comp_aestronglyMeasurable
      (hB.prodMk ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable φ.grad)))
  have hpoint : ∀ᵐ x ∂μ, ‖dot (B x) (WithLp.ofLp (φ.grad x))‖ ≤ M * ‖φ.grad x‖ := by
    filter_upwards [hBd] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_dot_le _ _).trans ?_
    rw [← norm_ofLp_eq_len (φ.grad x)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg (φ.grad x))
  -- Hölder with the constant one gives the exact volume factor.
  have hOne : MemLp (fun _ : Fin n → ℝ => (1 : ℝ))
      (ENNReal.ofReal (p / (p - 1))) μ := memLp_const 1
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg (φ.grad x)) hOne hgrad
  have hgNorm : (∫ x, ‖φ.grad x‖ ^ p ∂μ) ^ (1 / p) = ‖φ.grad‖ := by
    rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]
  have hGradBound : ∫ x, ‖φ.grad x‖ ∂μ ≤
      volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / (p / (p - 1))) * ‖φ.grad‖ := by
    rw [hgNorm] at hHolder
    simpa [integral_const, μ, measureReal_def, Measure.restrict_apply_univ] using hHolder
  have hg_le : ‖φ.grad‖ ≤ ‖φ‖ := WithLp.norm_snd_le (x := φ.1)
  refine ⟨(hI.const_mul M).mono' hmeas hpoint, ?_⟩
  calc
    ‖∫ x, dot (B x) (WithLp.ofLp (φ.grad x)) ∂μ‖ ≤ ∫ x, M * ‖φ.grad x‖ ∂μ :=
      norm_integral_le_of_norm_le (hI.const_mul M) hpoint
    _ = M * ∫ x, ‖φ.grad x‖ ∂μ := integral_const_mul _ _
    _ ≤ M * (volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / (p / (p - 1))) * ‖φ.grad‖) :=
      mul_le_mul_of_nonneg_left hGradBound hM
    _ ≤ (M * volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / (p / (p - 1)))) * ‖φ‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hg_le (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))

private theorem energyEquation_add_boundedFlux {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {a b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hsplit : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, a x z = b x z + Pf x z)
    (hPf : IsCaratheodory Ω Pf) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (Pf x z) ≤ C)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω))
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : SobolevSpace Ω p)
    (PU : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hPU : ∀ φ : ↥(P.testSubmodule Ω p), PU φ =
      -∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Pf x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    SatisfiesEnergyEquation P Ω hΩb hΩL p a μ ℒ U ↔
      SatisfiesEnergyEquation P Ω hΩb hΩL p b μ (ℒ + PU) U := by
  let dU := fun x => WithLp.ofLp (U.grad x)
  let flux (field : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (φ : ↥(P.testSubmodule Ω p)) x :=
    dot (field x (dU x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))
  have hPfI (φ : ↥(P.testSubmodule Ω p)) :
      Integrable (flux Pf φ) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (boundedFlux_pairing hΩb hp
      (aestronglyMeasurable_caratheodory_comp hPf
        (memSobolev_of_sobolevSpace U).2.1.aestronglyMeasurable)
      hC (hbound.mono fun x hx => hx (dU x)) (φ : SobolevSpace Ω p)).1
  have hsub (φ : ↥(P.testSubmodule Ω p)) :
      flux b φ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (flux a φ - flux Pf φ) := by
    filter_upwards [hsplit] with x hx
    have e : b x (dU x) = a x (dU x) - Pf x (dU x) := eq_sub_of_add_eq (hx (dU x)).symm
    change dot (b x (dU x)) _ = dot (a x (dU x)) _ - dot (Pf x (dU x)) _
    rw [e, dot_sub_left]
  have hadd (φ : ↥(P.testSubmodule Ω p)) :
      flux a φ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (flux b φ + flux Pf φ) :=
    (hsub φ).mono fun _ hx => eq_add_of_sub_eq hx.symm
  have hPU' (φ : ↥(P.testSubmodule Ω p)) : PU φ =
      -∫ x in (Ω : Set (Fin n → ℝ)), flux Pf φ x := hPU φ
  constructor
  · rintro ⟨L, hL, hEq⟩
    refine ⟨L, hL, fun φ => ?_⟩
    obtain ⟨hI, he⟩ := hEq φ
    change Integrable (flux a φ) _ at hI
    change ∫ x in (Ω : Set (Fin n → ℝ)), flux a φ x = L φ + ℒ φ at he
    change Integrable (flux b φ) _ ∧ ∫ x in (Ω : Set (Fin n → ℝ)), flux b φ x = _
    refine ⟨(hI.sub (hPfI φ)).congr (hsub φ).symm, ?_⟩
    rw [integral_congr_ae (hsub φ)]
    simp only [Pi.sub_apply, integral_sub hI (hPfI φ), he, add_apply, hPU' φ]
    ring
  · rintro ⟨L, hL, hEq⟩
    refine ⟨L, hL, fun φ => ?_⟩
    obtain ⟨hI, he⟩ := hEq φ
    change Integrable (flux b φ) _ at hI
    change ∫ x in (Ω : Set (Fin n → ℝ)), flux b φ x = L φ + (ℒ + PU) φ at he
    change Integrable (flux a φ) _ ∧ ∫ x in (Ω : Set (Fin n → ℝ)), flux a φ x = _
    refine ⟨(hI.add (hPfI φ)).congr (hadd φ).symm, ?_⟩
    rw [integral_congr_ae (hadd φ)]
    simp only [Pi.add_apply, integral_add hI (hPfI φ), he, add_apply, hPU' φ]
    ring

/-- `eq:Pu`: `𝒫_u` is a bounded functional on `W^{1,p}(Ω)` with
`‖𝒫_u‖ ≤ ‖P‖_∞ |Ω|^{1/p'}` and `𝒫_u(1) = 0`, and `U` is an energy solution for `(a, λ, ℒ)` iff it
is one for `(b, λ, ℒ + 𝒫_U)`. -/
theorem eq_Pu {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    -- the decomposition `a = b + P` of Lemma `centerlem`
    (b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (_hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = b x z + Pf x z)
    (_hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (_hPf : IsCaratheodory Ω Pf) (_hC_P : 1 ≤ C_P)
    (_hPfbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, len (Pf x z) ≤ C_P)
    (_hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    -- `𝒫_u ∈ (W^{1,p}(Ω))'`, its norm bound, and `𝒫_u(1) = 0`
    (∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolev Ω 1 le_rfl u G →
      ∃ Pu : SobolevSpace Ω p →L[ℝ] ℝ,
        (∀ φ : SobolevSpace Ω p,
          Integrable (fun x => dot (Pf x (G x)) (WithLp.ofLp (φ.grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Pu φ = -∫ x in (Ω : Set (Fin n → ℝ)), dot (Pf x (G x)) (WithLp.ofLp (φ.grad x))) ∧
        (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
            len (Pf x z) ≤ M) →
          ‖Pu‖ ≤ M * volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / conjExponent n p hp hpn)) ∧
        ∀ one : SobolevSpace Ω p,
          one.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun _ => (1 : ℝ)) → Pu one = 0) ∧
    -- the energy equation for `(a, λ, ℒ)` iff for `(b, λ, ℒ + 𝒫_U)`
    (∀ (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)), IsEnergyMeasure P Ω hΩb p μ →
      ∀ (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : SobolevSpace Ω p)
        (PU : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
        (∀ φ : ↥(P.testSubmodule Ω p), PU φ =
          -∫ x in (Ω : Set (Fin n → ℝ)),
            dot (Pf x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
        (SatisfiesEnergyEquation P Ω hΩb hΩL p a μ ℒ U ↔
          SatisfiesEnergyEquation P Ω hΩb hΩL p b μ (ℒ + PU) U)) ∧
    -- Dirichlet: the same trace `g`
    (∀ (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)),
      IsEnergyMeasure Problem.dirichlet Ω hΩb p μ →
      ∀ (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
        (U : SobolevSpace Ω p) (PU : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ),
        (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p), PU φ =
          -∫ x in (Ω : Set (Fin n → ℝ)),
            dot (Pf x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
        (IsEnergyDirichletSolution Ω hΩb hΩL p a μ ℒ g U ↔
          IsEnergyDirichletSolution Ω hΩb hΩL p b μ (ℒ + PU) g U)) ∧
    -- Neumann
    ∀ (μ : SignedMeasure ↥(Problem.neumann.carrier Ω)),
      IsEnergyMeasure Problem.neumann Ω hΩb p μ →
      ∀ (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
        (U : SobolevSpace Ω p) (PU : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
        (∀ φ : ↥(Problem.neumann.testSubmodule Ω p), PU φ =
          -∫ x in (Ω : Set (Fin n → ℝ)),
            dot (Pf x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
        (IsEnergyNeumannSolution Ω hΩb hΩL p a μ ℒ U ↔
          IsEnergyNeumannSolution Ω hΩb hΩL p b μ (ℒ + PU) U) := by
  have hp₁ : 1 < p := by linarith
  have hEnergy := energyEquation_add_boundedFlux hΩb hΩL hp₁ _hsc1 _hPf
    (zero_le_one.trans _hC_P) _hPfbd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u G hSob
    let B := fun x => Pf x (G x)
    have hB : AEStronglyMeasurable B (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      aestronglyMeasurable_caratheodory_comp _hPf hSob.2.1.aestronglyMeasurable
    have pairing {M : ℝ} (hM : 0 ≤ M)
        (hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (Pf x z) ≤ M)
        (φ : SobolevSpace Ω p) :=
      boundedFlux_pairing hΩb hp₁ hB hM (hbd.mono fun x hx => hx (G x)) φ
    have hI (φ : SobolevSpace Ω p) := (pairing (zero_le_one.trans _hC_P) _hPfbd φ).1
    let L : SobolevSpace Ω p →ₗ[ℝ] ℝ :=
      { toFun := fun φ => ∫ x in (Ω : Set (Fin n → ℝ)), dot (B x) (WithLp.ofLp (φ.grad x))
        map_add' := fun φ ψ => by
          rw [← integral_add (hI φ) (hI ψ)]
          have hg : (φ + ψ).grad = φ.grad + ψ.grad := rfl
          rw [hg]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_add φ.grad ψ.grad] with x hx
          rw [hx, Pi.add_apply, WithLp.ofLp_add, dot_add_right]
        map_smul' := fun c φ => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← integral_const_mul]
          have hg : (c • φ).grad = c • φ.grad := rfl
          rw [hg]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul c φ.grad] with x hx
          rw [hx, Pi.smul_apply, WithLp.ofLp_smul, dot_smul] }
    let K := C_P * volume.real (Ω : Set (Fin n → ℝ)) ^ (1 / conjExponent n p hp hpn)
    have hK (φ : SobolevSpace Ω p) : ‖L φ‖ ≤ K * ‖φ‖ :=
      (pairing (zero_le_one.trans _hC_P) _hPfbd φ).2
    let Pu := -L.mkContinuous K hK
    have hPu (φ : SobolevSpace Ω p) : Pu φ =
        -∫ x in (Ω : Set (Fin n → ℝ)), dot (B x) (WithLp.ofLp (φ.grad x)) := rfl
    refine ⟨Pu, fun φ => ⟨hI φ, hPu φ⟩, ?_, ?_⟩
    · intro M hbd
      -- A nonempty open domain has positive volume, so any a.e. bound is nonnegative.
      have hvol : 0 < volume (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measure_pos volume _hΩc.nonempty
      have : Filter.NeBot (ae (volume.restrict (Ω : Set (Fin n → ℝ)))) :=
        ae_neBot.2 (Measure.restrict_eq_zero.not.2 hvol.ne')
      obtain ⟨x, hx⟩ := hbd.exists
      have hM : 0 ≤ M := (len_nonneg (Pf x 0)).trans (hx 0)
      refine Pu.opNorm_le_bound (mul_nonneg hM (Real.rpow_nonneg (by positivity) _)) fun φ => ?_
      rw [hPu, norm_neg]
      exact (pairing hM hbd φ).2
    · intro one hone
      obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev_fact
        (memSobolev_const Ω hΩb (r := p) Fact.out 1)
      have hg := (sobolev_ofLp_grad_ae_eq (hone.trans hv.symm)).trans hvg
      rw [hPu]
      have he : (∫ x in (Ω : Set (Fin n → ℝ)), dot (B x) (WithLp.ofLp (one.grad x))) = 0 := by
        calc
          _ = ∫ _ in (Ω : Set (Fin n → ℝ)), (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [hg] with x hx
            rw [hx, dot_zero]
          _ = 0 := integral_zero _ _
      rw [he, neg_zero]
  · intro P μ _ ℒ U PU hPU
    exact hEnergy P μ ℒ U PU hPU
  · intro μ _ ℒ g U PU hPU
    exact and_congr_left' (hEnergy Problem.dirichlet μ ℒ U PU hPU)
  · intro μ _ ℒ U PU hPU
    exact hEnergy Problem.neumann μ ℒ U PU hPU

end PLaplace.Paper

end
