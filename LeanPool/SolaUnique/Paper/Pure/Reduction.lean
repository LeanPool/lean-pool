/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import LeanPool.SolaUnique.Paper.Pure.Reduction.Strict
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Stability
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Neumann
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity

/-! # Pure: Reduction -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "E" => (Fin n → ℝ)
local notation "W" => SobolevSpace Ω p
local notation "mΩ" => volume.restrict (Ω : Set E)

/-- Pairings agreeing with the signed measure on the smooth tests agree on the energy space. -/
private theorem reduction_pairing_unique {P : Problem}
    {hΩb : Bornology.IsBounded (Ω : Set E)} {hΩL : IsLipschitzDomain (Ω : Set E)}
    {μ : SignedMeasure ↥(P.carrier Ω)} {L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing P Ω hΩb hΩL p μ L)
    (hF : IsEnergyPairing P Ω hΩb hΩL p μ F) : L = F := by
  ext w
  have hagree (φ : E → ℝ) (hφ : P.IsSmoothTest Ω φ) (z : ↥(P.testSubmodule Ω p))
      (hz : (z : W).value =ᵐ[mΩ] φ) : L z = F z := by
    obtain ⟨zL, hzL, _, hLi⟩ := hL φ hφ
    obtain ⟨zF, hzF, _, hFi⟩ := hF φ hφ
    have huniq (v : ↥(P.testSubmodule Ω p)) (hv : (v : W).value =ᵐ[mΩ] φ) : v = z := by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext (Lp.ext (hv.trans hz.symm))
        (Lp.ext (sobolev_grad_ae_eq_of_isBounded hΩb _ _ (hv.trans hz.symm)))
    simpa only [huniq zL hzL, huniq zF hzF] using hLi.trans hFi.symm
  have hseq : ∃ z : ℕ → ↥(P.testSubmodule Ω p), Tendsto z atTop (𝓝 w) ∧
      ∀ j, L (z j) = F (z j) := by
    cases P with
    | dirichlet =>
      have hw : (w : W) ∈ closure ((Submodule.span ℝ {s : W | ∃ φ : E → ℝ,
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set E) ∧
          s.value =ᵐ[mΩ] φ ∧
          (fun x => WithLp.ofLp (s.grad x)) =ᵐ[mΩ]
            fun x i => fderiv ℝ φ x (Pi.single i 1)} : Submodule ℝ W) : Set W) := w.2
      obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hw
      let z (j : ℕ) : ↥(Problem.dirichlet.testSubmodule Ω p) :=
        ⟨s j, Submodule.le_topologicalClosure _ (hs j)⟩
      refine ⟨z, tendsto_subtype_rng.2 hlim, fun j => ?_⟩
      obtain ⟨φ, hφ, hφc, hφs, hφv, _⟩ := span_smoothTests_dense_zeroTrace (hs j)
      exact hagree φ ⟨hφ, hφc, hφs⟩ (z j) hφv
    | neumann =>
      obtain ⟨φ, _, _, s, hs, _, _, hlim, _⟩ :=
        exists_ambient_smooth_approx Ω hΩb hΩL p (w : W)
      let z (j : ℕ) : ↥(Problem.neumann.testSubmodule Ω p) := ⟨s j, Submodule.mem_top⟩
      exact ⟨z, tendsto_subtype_rng.2 hlim, fun j =>
        hagree (φ j) (hs j).1 (z j) (hs j).2.2.2.2.1⟩
  obtain ⟨z, hz, heq⟩ := hseq
  exact tendsto_nhds_unique ((L.continuous.tendsto w).comp hz)
    (((F.continuous.tendsto w).comp hz).congr (fun j => (heq j).symm))

private theorem reduction_norm_limit {p : ℝ} (hp : 2 < p)
    {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j) {c : ℝ}
    (h : ∀ j, r j ^ (p - 1) ≤ c * (1 / ((j : ℝ) + 1))) :
    Tendsto r atTop (𝓝 0) := by
  have hp' : 0 < p - 1 := by linarith
  have ht : Tendsto (fun j => r j ^ (p - 1)) atTop (𝓝 0) :=
    squeeze_zero (fun j => Real.rpow_nonneg (hr j) _) h
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
  have hc := (Real.continuousAt_rpow_const 0 (p - 1)⁻¹
    (Or.inr (inv_nonneg.mpr hp'.le))).tendsto.comp ht
  rw [Real.zero_rpow (inv_ne_zero hp'.ne')] at hc
  exact hc.congr fun j => Real.rpow_rpow_inv (hr j) hp'.ne'

private def reductionSide (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hΩL : IsLipschitzDomain (Ω : Set E))
    (u v : W) : Prop :=
  match P with
  | .dirichlet => (Submodule.Quotient.mk v : TraceSpace Ω hΩb hΩL p) =
      Submodule.Quotient.mk u
  | .neumann => ∫ x, v.value x ∂mΩ = 0

/-- The energy existence lemma supplies the solutions to which the reduction applies. -/
private theorem reduction_density_solution (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hΩc : IsConnected (Ω : Set E))
    (hΩL : IsLipschitzDomain (Ω : Set E)) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) {b : E → E → E}
    (hcar : IsCaratheodory Ω b) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b)
    (μ : SignedMeasure ↥(P.carrier Ω)) (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hF : IsEnergyPairing P Ω hΩb hΩL p μ F)
    (f : E → ℝ)
    (hrep : ∀ φ : ↥(P.testSubmodule Ω p), F φ = ∫ x, f x * (φ : W).value x ∂mΩ)
    (hbal : P = .neumann → ∫ x, f x ∂mΩ = 0)
    (u : W) :
    ∃ v : W, SatisfiesEnergyEquation P Ω hΩb hΩL p b μ 0 v ∧
      reductionSide P hΩb hΩL u v := by
  cases P with
  | dirichlet =>
    obtain ⟨v, ⟨hv, heq⟩, _⟩ :=
      (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ b hcar hg F
        (Submodule.Quotient.mk u)).2
    refine ⟨v, ⟨F, hF, fun φ => ⟨(heq φ).1, ?_⟩⟩, hv⟩
    rw [zero_apply, add_zero]
    exact (heq φ).2
  | neumann =>
    let e : W →L[ℝ] ↥(Problem.neumann.testSubmodule Ω p) :=
      (ContinuousLinearMap.id ℝ W).codRestrict _ (fun _ => Submodule.mem_top)
    let G : W →L[ℝ] ℝ := F.comp e
    let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hone : (oneSobolev Ω hΩb p).value =ᵐ[mΩ] fun _ => (1 : ℝ) :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    have hG : G (oneSobolev Ω hΩb p) = 0 := by
      change F (e (oneSobolev Ω hΩb p)) = 0
      rw [hrep, ← hbal rfl]
      apply integral_congr_ae
      filter_upwards [hone] with x hx
      change f x * (oneSobolev Ω hΩb p).value x = f x
      rw [hx, mul_one]
    obtain ⟨v, ⟨hv, heq⟩, _⟩ :=
      ((energylem.neumann Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ b hcar hg G).1 hG).1
    refine ⟨v, ⟨F, hF, fun φ => ⟨?_, ?_⟩⟩, hv⟩
    · have hp₁ : 1 < p := one_lt_two.trans hp
      have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (b x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
        filter_upwards [hg] with x hx z
        exact (hx z z z).1
      have hflux := memLp_flux hp₁ hcar.1 hcar.2
        (memLp_const (μ := mΩ) (1 : ℝ)) hgrow (Lp.memLp v.grad)
      have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
        (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
      have hprod := hflux.norm.integrable_mul (Lp.memLp (φ : W).grad).norm
      have hgrad (w : W) : AEStronglyMeasurable (fun x => WithLp.ofLp (w.grad x)) mΩ :=
        (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.grad)
      refine hprod.mono' (continuous_dot.comp_aestronglyMeasurable
        ((aestronglyMeasurable_caratheodory_comp hcar (hgrad v)).prodMk (hgrad (φ : W)))) ?_
      exact Eventually.of_forall fun x => by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, norm_ofLp_eq_len, WithLp.ofLp_toLp] using
          abs_dot_le (b x (WithLp.ofLp (v.grad x))) (WithLp.ofLp ((φ : W).grad x))
    · have he : e (φ : W) = φ := Subtype.ext rfl
      simpa only [G, ContinuousLinearMap.comp_apply, he, zero_apply, add_zero]
        using heq (φ : W)

omit [Fact (1 ≤ p)] in
private theorem reduction_growth (hp : 2 < p) (hpn : p < n) {b : E → E → E}
    (hb : IsCenteredField Ω p hp hpn b) :
    ∃ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ),
      IsCaratheodory Ω b ∧ SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
  obtain ⟨ν, Λ, hcar, hν, hν₁, hΛ₁, hb⟩ := hb
  refine ⟨ν / 2, Λ, by positivity, by linarith, hcar, ?_⟩
  unfold SatisfiesGrowth
  filter_upwards [hb] with x hx z z₁ z₂
  exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)),
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (len_nonneg _) _)).trans
      (hx z z₁ z₂).2⟩

private theorem reduction_flux_eq {P : Problem}
    {hΩb : Bornology.IsBounded (Ω : Set E)} {hΩL : IsLipschitzDomain (Ω : Set E)}
    {b : E → E → E} {u : W} {μ : SignedMeasure ↥(P.carrier Ω)}
    {F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hs : SatisfiesEnergyEquation P Ω hΩb hΩL p b μ 0 u)
    (hF : IsEnergyPairing P Ω hΩb hΩL p μ F)
    (w : ↥(P.testSubmodule Ω p)) :
    ∫ x, dot (b x (WithLp.ofLp (u.grad x))) (WithLp.ofLp ((w : W).grad x)) ∂mΩ = F w := by
  obtain ⟨G, hG, heq⟩ := hs
  rw [← reduction_pairing_unique hG hF]
  rw [(heq w).2, zero_apply, add_zero]

private theorem reduction_stability
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hΩc : IsConnected (Ω : Set E))
    (hΩL : IsLipschitzDomain (Ω : Set E)) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) {b : E → E → E}
    (hcar : IsCaratheodory Ω b) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (u v : W) (μ ξ : SignedMeasure ↥(P.carrier Ω))
        (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
        SatisfiesEnergyEquation P Ω hΩb hΩL p b μ 0 u →
        SatisfiesEnergyEquation P Ω hΩb hΩL p b ξ 0 v →
        IsEnergyPairing P Ω hΩb hΩL p μ L →
        IsEnergyPairing P Ω hΩb hΩL p ξ F →
        (P = .neumann → (∫ x, u.value x ∂mΩ) = 0) →
        reductionSide P hΩb hΩL u v →
        ‖u - v‖ ^ (p - 1) ≤ c * ‖F - L‖ := by
  obtain ⟨c, hc, h⟩ := energylem.stability Ω hΩb hΩc hΩL p hp hpn ν hν
  have h := h Λ hνΛ b hcar hg
  refine ⟨c, hc, fun P u v μ ξ L F hu hv hL hF hm hn => ?_⟩
  rw [norm_sub_rev F (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)]
  cases P
  · exact h.1 L F u v (reduction_flux_eq hu hL) (reduction_flux_eq hv hF) (Eq.symm hn)
  · exact h.2 L F u v (reduction_flux_eq hu hL) (reduction_flux_eq hv hF) (hm rfl) hn

private theorem reduction_solutions (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hΩc : IsConnected (Ω : Set E))
    (hΩL : IsLipschitzDomain (Ω : Set E)) (hp : 2 < p) (hpn : p < n)
    (b : E → E → E) (hb : IsCenteredField Ω p hp hpn b)
    (lams mus : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → W) (f : ℕ → E → ℝ)
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (lams j) 0 (U j))
    (hmean : P = .neumann → ∀ j, (∫ x, (U j).value x ∂mΩ) = 0)
    (hbal : P = .neumann → ∀ j, ∫ x, f j x ∂mΩ = 0)
    (hdual : ∀ j, ∃ L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
      IsEnergyPairing P Ω hΩb hΩL p (lams j) L ∧ IsEnergyPairing P Ω hΩb hΩL p (mus j) F ∧
      (∀ φ : ↥(P.testSubmodule Ω p), F φ = ∫ x, f j x * (φ : W).value x ∂mΩ) ∧
      ‖F - L‖ ≤ 1 / ((j : ℝ) + 1)) :
    let solves (j : ℕ) (v : W) : Prop :=
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (mus j) 0 v ∧
        reductionSide P hΩb hΩL (U j) v
    (∃ Ubar : ℕ → W, ∀ j, solves j (Ubar j)) ∧
      (∀ Ubar : ℕ → W, (∀ j, solves j (Ubar j)) →
        Tendsto (fun j => ‖U j - Ubar j‖) atTop (𝓝 0)) := by
  intro solves
  obtain ⟨ν, Λ, hν, hνΛ, hcar, hg⟩ := reduction_growth hp hpn hb
  constructor
  · have hex (j : ℕ) : ∃ v, solves j v := by
      obtain ⟨_, F, _, hF, hrep, _⟩ := hdual j
      exact reduction_density_solution P hΩb hΩc hΩL hp hpn ν Λ hν hνΛ hcar hg
        (mus j) F hF (f j) hrep (fun hP => hbal hP j) (U j)
    exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
  · intro Ubar hbar
    obtain ⟨c, hc, hstab⟩ := reduction_stability hΩb hΩc hΩL hp hpn ν Λ hν hνΛ hcar hg
    apply reduction_norm_limit hp (fun j => norm_nonneg (U j - Ubar j)) (c := c)
    intro j
    obtain ⟨L, F, hL, hF, _, hdist⟩ := hdual j
    exact (hstab P (U j) (Ubar j) (lams j) (mus j) L F
      (hU j) (hbar j).1 hL hF (fun hP => hmean hP j) (hbar j).2).trans
        (mul_le_mul_of_nonneg_left hdist hc.le)

/-- `lem:reduction`: reduction to smooth densities. Let
`b` be a centered field in `Ω` and `(λ_j, U_j)` a strict energy approximation of `λ` for `b` with
`ℒ_j = ℒ = 0`. Then there are `f_j ∈ C_c^∞(Ω)` with `f_j dx → λ` strictly on `𝓜` and
`∫_Ω f_j dx = 0` in the Neumann problem, such that the energy solutions `Ū_j` for the data
`f_j dx` (field `b`, load `0`), with `Tr Ū_j = Tr U_j` (Dirichlet), respectively zero mean
(Neumann), satisfy `‖U_j - Ū_j‖_{W^{1,p}(Ω)} → 0`. The measure `f_j dx` on `𝓜` is `withDensityᵥ`
of `volume` on the subtype; the energy equation for it is (eq:pure-eq) with the side condition
written out. -/
theorem lem_reduction {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (U : ℕ → SobolevSpace Ω p)
    (happrox : match P, lam, lams with
      | .dirichlet, lam, lams =>
          ∃ (g : TraceSpace Ω hΩb hΩL p) (gs : ℕ → TraceSpace Ω hΩb hΩL p),
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g lams (fun _ => 0) gs U
      | .neumann, lam, lams =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 lams (fun _ => 0) U) :
    let dens (f : (Fin n → ℝ) → ℝ) : SignedMeasure ↥(P.carrier Ω) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))
    ∃ f : ℕ → (Fin n → ℝ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
      IsStrictlyConvergent P Ω hΩb (fun j => dens (f j)) lam ∧
      (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), f j x = 0) ∧
      ∀ Ubar : ℕ → SobolevSpace Ω p,
        (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (dens (f j)) 0 (Ubar j) ∧
          match P with
          | .dirichlet =>
              (Submodule.Quotient.mk (Ubar j) : TraceSpace Ω hΩb hΩL p) =
                Submodule.Quotient.mk (U j)
          | .neumann => ∫ x in (Ω : Set (Fin n → ℝ)), (Ubar j).value x = 0) →
        Tendsto (fun j => ‖U j - Ubar j‖) atTop (𝓝 0) := by
  intro dens
  have heq : (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (lams j) 0 (U j)) ∧
      (P = .neumann → ∀ j, (∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x) = 0) := by
    cases P
    · obtain ⟨_, _, ha⟩ := happrox
      exact ⟨fun j => (ha.2.1 j).1, by simp⟩
    · exact ⟨happrox.2.1, fun _ => happrox.2.2.2.2.2⟩
  obtain ⟨f, hf, _, hdual, hbal, hstrict⟩ :=
    lem_reduction.strict Ω hΩb hΩc hΩL p hp hpn P b hb lam lams U happrox
  refine ⟨f, hf, hstrict, hbal, ?_⟩
  have hs := reduction_solutions P hΩb hΩc hΩL hp hpn b hb lams (fun j => dens (f j)) U f
    heq.1 heq.2 hbal
  have hsol := hs (fun j => by
    obtain ⟨L, F, hL, hF, hrep, hdist⟩ := hdual j
    exact ⟨L, F, hL, hF, fun φ => (hrep φ).2, hdist⟩)
  intro Ubar hbar
  apply hsol.2 Ubar
  intro j
  refine ⟨(hbar j).1, ?_⟩
  have hn := (hbar j).2
  clear hsol hs heq hdual hbal hstrict hf hbar
  cases P <;> exact hn

end PLaplace.Paper

end
