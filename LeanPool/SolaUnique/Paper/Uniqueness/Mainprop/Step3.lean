/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop.Step2
public import LeanPool.SolaUnique.Paper.Uniqueness.Sharp
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Mainprop: Step3 -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper.mainprop

variable {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
  (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
  (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "W" => SobolevSpace Ω p
local notation "V(" P ")" => (Problem.testSubmodule P Ω p)

private theorem weak_gradient_congr {u v : X → ℝ} {D G : X → X}
    (hu : MemSobolev Ω 1 le_rfl u D) (hv : MemSobolev Ω 1 le_rfl v G)
    (he : u =ᵐ[mΩ] v) : D =ᵐ[mΩ] G := by
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨u₁, hu₁, hD⟩ := exists_sobolev_of_memSobolev le_rfl hu
  obtain ⟨v₁, hv₁, hG⟩ := exists_sobolev_of_memSobolev le_rfl hv
  exact hD.symm.trans ((sobolev_ofLp_grad_ae_eq (hu₁.trans (he.trans hv₁.symm))).trans hG)

omit [Fact (1 ≤ p)] in
private theorem selects_unique (hp : 2 < p) (hpn : p < n) (a : X → X → X)
    {U : ℕ → W} {u v : X → ℝ}
    (hu : Selects Ω hΩb p hp hpn a U u) (hv : Selects Ω hΩb p hp hpn a U v) :
    u =ᵐ[mΩ] v := by
  have hs : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  obtain ⟨_, hu, _⟩ := hu
  obtain ⟨_, hv, _⟩ := hv
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by simp) (hu 1 le_rfl hs).2.1)
    (tendstoInMeasure_of_tendsto_eLpNorm (by simp) (hv 1 le_rfl hs).2.1)

omit [Fact (1 ≤ p)] in
private theorem whole_sequence (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : X → X → X) (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (U : ℕ → W) {uStar : X → ℝ} {GStar : X → X}
    {UStar : ℕ → W} (hStar : ClusterConvergence Ω p hp hpn a UStar uStar GStar)
    (hcluster : ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∃ (u : X → ℝ) (G : X → X),
        ClusterConvergence Ω p hp hpn a (fun j => U (k (l j))) u G ∧ u =ᵐ[mΩ] uStar) :
    Selects Ω hΩb p hp hpn a U uStar := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hcrit : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  have hseq (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      ∃ l : ℕ → ℕ, ∃ (u : X → ℝ) (G : X → X),
        ClusterConvergence Ω p hp hpn a (fun j => U (k (l j))) u G ∧
        u =ᵐ[mΩ] uStar ∧ G =ᵐ[mΩ] GStar := by
    obtain ⟨r, _, hkr⟩ := strictMono_subseq_of_tendsto_atTop hk
    obtain ⟨s, _, u, G, hu, he⟩ := hcluster (k ∘ r) hkr
    exact ⟨r ∘ s, u, G, hu, he,
      weak_gradient_congr Ω (hu.sobolev 1 le_rfl hcrit).1 (hStar.sobolev 1 le_rfl hcrit).1 he⟩
  refine ⟨GStar, ?_, ?_⟩
  · intro s hs hs'
    refine ⟨(hStar.sobolev s hs hs').1, ?_, ?_⟩
    · refine tendsto_of_subseq_tendsto fun k hk => ?_
      obtain ⟨l, u, G, hu, he, _⟩ := hseq k hk
      refine ⟨l, (hu.sobolev s hs hs').2.1.congr fun j => eLpNorm_congr_ae ?_⟩
      exact he.mono fun x hx => congrArg (fun t => (U (k (l j))).value x - t) hx
    · refine tendsto_of_subseq_tendsto fun k hk => ?_
      obtain ⟨l, u, G, hu, _, he⟩ := hseq k hk
      refine ⟨l, (hu.sobolev s hs hs').2.2.congr fun j => eLpNorm_congr_ae ?_⟩
      exact he.mono fun x hx => congrArg (fun t => WithLp.ofLp ((U (k (l j))).grad x) - t) hx
  · intro q hq hq'
    have hqP : (n : ℝ) / ((n : ℝ) - 1) < p / (p - 1) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1) (by linarith : 0 < p - 1)]
      nlinarith
    have hme (j : ℕ) : MemLp (fun x => a x (WithLp.ofLp ((U j).grad x))) (ENNReal.ofReal q) mΩ := by
      have hflux := memLp_flux (one_lt_two.trans hp) ha.1 ha.2 (memLp_const (1 : ℝ))
        (hg.mono fun x hx z => (hx z z z).1) (Lp.memLp (U j).grad)
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp_memLp'
        hflux).mono_exponent (ENNReal.ofReal_le_ofReal (hq'.trans hqP).le)
    refine ⟨hme, (hStar.flux q hq hq').2.1, tendsto_of_subseq_tendsto fun k hk => ?_⟩
    obtain ⟨l, u, G, hu, _, he⟩ := hseq k hk
    refine ⟨l, (hu.flux q hq hq').2.2.congr fun j => eLpNorm_congr_ae ?_⟩
    exact he.mono fun x hx => congrArg (fun t => a x (WithLp.ofLp ((U (k (l j))).grad x)) - a x
        t) hx

/-- An absolute renormalized solution with the prescribed trace or zero mean. -/
def AbsoluteNormalized (hp : 2 < p) (hpn : p < n) (P : Problem)
    (a : X → X → X) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (u : X → ℝ) : Prop :=
  match P, μ, ℒ, g with
  | .dirichlet, μ, ℒ, g => IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u
  | .neumann, μ, ℒ, _ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
      ∫ x, u x ∂mΩ = 0

private theorem sharp_approximation (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : X → X → X) (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (u : X → ℝ)
    (hu : AbsoluteNormalized Ω hΩb hΩL p hp hpn P a μ ℒ g u) :
    ∃ μs ℒs gs U, StrictApproximation Ω hΩb hΩL p P a μ ℒ g μs ℒs gs U ∧
      Selects Ω hΩb p hp hpn a U u := by
  have hs := lemSharp Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg
  cases P
  · obtain ⟨_, _, α, ℒN, U, gs, _, _, _, _, _, _, _, hA, hsel⟩ := hs.1 μ ℒ g u hu
    exact ⟨α, ℒN, gs, U, hA, hsel⟩
  · obtain ⟨_, _, α, ℒN, _, _, _, _, _, _, _, U, _, hA, hsel⟩ := hs.2 μ ℒ u hu.1 hu.2
    exact ⟨α, ℒN, fun _ => PUnit.unit, U, hA, hsel⟩

private structure ShiftedSelection (hp : 2 < p) (hpn : p < n) (P : Problem) (b Pf : X → X → X)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (u : X → ℝ) (G : X → X) (Pu : V(P) →L[ℝ] ℝ) : Prop where
  mem : MemSobolev Ω 1 le_rfl u G
  load : IsShiftLoad Ω p P Pf G Pu
  balanced : Balanced Ω hΩb p P μ (ℒ + Pu)
  selects : IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + Pu) g u
  normalized : Normalized Ω hΩb hΩL p P g u

private theorem shifted_selection_unique (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a b Pf : X → X → X) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hab : ∀ᵐ x ∂mΩ, ∀ z, a x z = b x z + Pf x z)
    (ν₁ Λ₁ C_P : ℝ) (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC : 1 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) {u₁ u₂ : X → ℝ} {G₁ G₂ : X → X}
    {L₁ L₂ : V(P) →L[ℝ] ℝ}
    (hs₁ : ShiftedSelection Ω hΩb hΩL p hp hpn P b Pf μ ℒ g u₁ G₁ L₁)
    (hs₂ : ShiftedSelection Ω hΩb hΩL p hp hpn P b Pf μ ℒ g u₂ G₂ L₂) :
    u₁ =ᵐ[mΩ] u₂ := by
  exact (step2 Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a b Pf hgrowth hab ν₁ Λ₁ C_P hb hPf
    (zero_le_one.trans hC) hbd P μ ℒ g u₁ u₂ G₁ G₂ hs₁.mem hs₂.mem L₁ L₂ hs₁.load hs₂.load
    hs₁.selects hs₂.selects hs₁.balanced hs₂.balanced).2

private theorem selection_for_every_gradient (hp : 2 < p) (hpn : p < n)
    (P : Problem) (b Pf : X → X → X) (μ : SignedMeasure ↥(P.carrier Ω))
    (ℒ : V(P) →L[ℝ] ℝ) (g : PrescribedTrace P Ω hΩb hΩL p)
    {u : X → ℝ} {G : X → X} {Pu : V(P) →L[ℝ] ℝ}
    (h : ShiftedSelection Ω hΩb hΩL p hp hpn P b Pf μ ℒ g u G Pu) :
    (∀ D : X → X, MemSobolev Ω 1 le_rfl u D →
      ∀ F : V(P) →L[ℝ] ℝ, IsShiftLoad Ω p P Pf D F →
        IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + F) g u) ∧ Normalized Ω hΩb hΩL p P g u := by
  refine ⟨?_, h.normalized⟩
  intro D hD F hF
  have he := weak_gradient_congr Ω hD h.mem Filter.EventuallyEq.rfl
  have hFP : F = Pu := by
    ext φ
    rw [hF φ, h.load φ]
    congr 1
    exact integral_congr_ae (he.mono fun x hx => by dsimp; rw [hx])
  simpa only [hFP] using h.selects

/-- `mainprop#step3`. The common smoothing gives strict approximations
with fixed load and boundary data. There is one common selection, with convergence along each
whole strict approximation. It is the selection for its shifted centered data, and every absolute
renormalized solution with the prescribed trace or mean agrees with it almost everywhere. -/
theorem step3 (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : X → X → X) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (b Pf : X → X → X) (ν₁ Λ₁ C_P : ℝ)
    (hab : ∀ᵐ x ∂mΩ, ∀ z, a x z = b x z + Pf x z)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC : 1 ≤ C_P)
    (hbd : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ C_P)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (hbal : Balanced Ω hΩb p P μ ℒ) :
    ∃ uStar : X → ℝ,
      IsSelection Ω hΩb hΩL p hp hpn P a μ ℒ g uStar ∧
      (∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
        let μh j := SmoothedMeasure Ω hΩb P μ (h j) (hh j)
        let Solves U := ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (μh j) ℒ (U j) ∧
          EnergyNormalized Ω hΩb hΩL p P g (U j)
        (∃ U : ℕ → W, Solves U) ∧
          ∀ U : ℕ → W, Solves U →
            StrictApproximation Ω hΩb hΩL p P a μ ℒ g μh (fun _ => ℒ) (fun _ => g) U) ∧
      ((∀ G : X → X, MemSobolev Ω 1 le_rfl uStar G →
        ∀ Pu : V(P) →L[ℝ] ℝ, IsShiftLoad Ω p P Pf G Pu →
          IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + Pu) g uStar) ∧
        Normalized Ω hΩb hΩL p P g uStar) ∧
      (∀ u : X → ℝ, AbsoluteNormalized Ω hΩb hΩL p hp hpn P a μ ℒ g u → u =ᵐ[mΩ] uStar) ∧
      ∀ v : X → ℝ, IsSelection Ω hΩb hΩL p hp hpn P a μ ℒ g v → v =ᵐ[mΩ] uStar := by
  classical
  let family := smoothedEnergyFamily Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a ha hgrowth P μ ℒ g hbal
  have hsmooth (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) :
      let μh j := SmoothedMeasure Ω hΩb P μ (h j) (hh j)
      let Solves U := ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (μh j) ℒ (U j) ∧
        EnergyNormalized Ω hΩb hΩL p P g (U j)
      (∃ U : ℕ → W, Solves U) ∧
        ∀ U : ℕ → W, Solves U →
          StrictApproximation Ω hΩb hΩL p P a μ ℒ g μh (fun _ => ℒ) (fun _ => g) U := by
    exact ⟨⟨fun j => family.val (h j) (hh j), fun j => family.property.1 (h j) (hh j)⟩,
      family.property.2 h hh ht⟩
  let h (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  obtain ⟨⟨U, hU⟩, hstrict⟩ := hsmooth h hh tendsto_one_div_add_atTop_nhds_zero_nat
  have hUstrict := hstrict U hU
  have hstep := step1 Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
    b Pf ν₁ Λ₁ C_P hab hb hPf hC hbd hbrate P μ ℒ g hbal
  have hcrit : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  have hshift (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (ℒs : ℕ → V(P) →L[ℝ] ℝ)
      (gs : ℕ → PrescribedTrace P Ω hΩb hΩL p) (Wseq : ℕ → W)
      (hstrict : StrictApproximation Ω hΩb hΩL p P a μ ℒ g μs ℒs gs Wseq)
      (k : ℕ → ℕ) (hk : StrictMono k) (u : X → ℝ) (G : X → X)
      (hc : ClusterConvergence Ω p hp hpn a (fun j => Wseq (k j)) u G) :
      ∃ L, ShiftedSelection Ω hΩb hΩL p hp hpn P b Pf μ ℒ g u G L := by
    obtain ⟨⟨Ls, L, hrep⟩, hshift⟩ := (hstep μs ℒs gs Wseq hstrict).2 k hk u G hc
    obtain ⟨_, hbal, _, hsel, hnormal⟩ := hshift Ls L hrep
    exact ⟨L, (hc.sobolev 1 le_rfl hcrit).1, hrep.2, hbal, hsel, hnormal⟩
  obtain ⟨k, hk, uStar, GStar, hStar⟩ := (hstep _ _ _ _ hUstrict).1 id strictMono_id
  obtain ⟨PuStar, hStarShift⟩ := hshift _ _ _ _ hUstrict k hk uStar GStar hStar
  have hselect : IsSelection Ω hΩb hΩL p hp hpn P a μ ℒ g uStar := by
    intro μs ℒs gs Wseq hstrict
    refine whole_sequence Ω hΩb p hp hpn ν Λ hν hνΛ a ha hgrowth Wseq hStar ?_
    intro k hk
    obtain ⟨l, hl, u, G, hnew⟩ := (hstep μs ℒs gs Wseq hstrict).1 k hk
    obtain ⟨Pu, hnewShift⟩ := hshift μs ℒs gs Wseq hstrict (k ∘ l) (hk.comp hl) u G hnew
    exact ⟨l, hl, u, G, hnew,
      shifted_selection_unique Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a b Pf hgrowth hab ν₁ Λ₁ C_P
        hb hPf hC hbd P μ ℒ g hnewShift hStarShift⟩
  refine ⟨uStar, hselect, hsmooth,
    selection_for_every_gradient Ω hΩb hΩL p hp hpn P b Pf μ ℒ g hStarShift, ?_, ?_⟩
  · intro u hu
    obtain ⟨μs, ℒs, gs, Wseq, hw, hu'⟩ :=
      sharp_approximation Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a ha hgrowth P μ ℒ g u hu
    exact selects_unique Ω hΩb p hp hpn a hu' (hselect μs ℒs gs Wseq hw)
  · intro v hv
    exact selects_unique Ω hΩb p hp hpn a (hv _ _ _ _ hUstrict) (hselect _ _ _ _ hUstrict)

end PLaplace.Paper.mainprop

end
