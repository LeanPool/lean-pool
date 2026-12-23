/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Order.Basic

import LeanPool.SolaUnique.Paper.Loads.Slices
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Approximation of the load (`prop:loads#step1`)

Step 1 of the proof of (lo1) in Proposition `prop:loads`: "Let `𝒮`
and `γ₀` be given by Lemma `lem:slices` with the choice `ϑ₀ ≡ |λ|`. We choose `γ_l ∈ 𝒮` such that
`γ_l → ℒ` in `V'`. In the Neumann problem we replace `γ_l` by `γ_l + (ℒ(1) - γ_l(Ω)) γ₀`; since
`γ_l(Ω) = ⟨γ_l, 1⟩ → ℒ(1)`, the corrected measures still converge to `ℒ` in `(W^{1,p}(Ω))'`, and now
it is `γ_l(Ω) = ℒ(1)`. By Lemma `lem:slices` (sl1) we have `‖λ + γ_l‖ = ‖λ‖ + ‖γ_l‖`."

Readings, following `lem_slices` and `prop_loads`.
* `λ` is a finite signed measure on `𝓜 = P.carrier Ω` and `ℒ ∈ V' = (P.testSubmodule Ω p)'`;
  `ϑ₀ = |λ|` is its total variation. The span `𝒮` of `lem:slices` is formed with a dense set `𝒯`
  of heights admissible for `|λ|`, which is part of the conclusion, so that `lem_slices` can be
  applied to the same `𝒮`.
* `γ₀ ∈ 𝒮` is nonnegative with `γ₀(Ω) = 1` ((sl3)).
* `γ_l → ℒ` in `V'`: every `γ_l` has an energy pairing (`IsEnergyPairing`, unique on the bounded
  Lipschitz domain), and for every choice of the pairings `L_l` of the `γ_l`, `‖L_l - ℒ‖ → 0`.
* `γ_l(Ω) = ℒ(1)` in the Neumann problem, with `1 = oneSobolev` as in `IsNeumannBalanced`.
* `|γ_l| ⟂ |λ|` ((sl1), the reason for the identity) and `‖λ + γ_l‖ = ‖λ‖ + ‖γ_l‖`, total
  variations of the whole carrier.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem tv_add_of_singular {X : Type*} [MeasurableSpace X] {μ η : SignedMeasure X}
    (h : η.totalVariation ⟂ₘ μ.totalVariation) :
    (μ + η).totalVariation Set.univ = μ.totalVariation Set.univ + η.totalVariation Set.univ := by
  obtain ⟨A, hA, hη, hμ⟩ := h
  have restrict_zero_of_null (σ : SignedMeasure X) (B : Set X) (hB : MeasurableSet B)
      (hσ : σ.totalVariation B = 0) : σ.restrict B = 0 := by
    ext E hE
    rw [VectorMeasure.restrict_apply _ hB hE, zero_apply]
    exact σ.null_of_totalVariation_zero
      (measure_mono_null Set.inter_subset_right hσ)
  have heq₁ : (μ + η).restrict A = μ.restrict A := by
    rw [VectorMeasure.restrict_add, restrict_zero_of_null _ _ hA hη, add_zero]
  have heq₂ : (μ + η).restrict Aᶜ = η.restrict Aᶜ := by
    rw [VectorMeasure.restrict_add, restrict_zero_of_null _ _ hA.compl hμ, zero_add]
  have hmass (σ : SignedMeasure X) (B : Set X) (hB : MeasurableSet B) :
      (σ.restrict B).variation Set.univ = σ.totalVariation B := by
    rw [VectorMeasure.variation_restrict hB, Measure.restrict_apply_univ,
      SignedMeasure.totalVariation_eq_variation]
  have hsplit (σ : SignedMeasure X) :
      σ.totalVariation A + σ.totalVariation Aᶜ = σ.totalVariation Set.univ := by
    rw [← measure_union disjoint_compl_right hA.compl, Set.union_compl_self]
  rw [← hsplit (μ + η), ← hmass _ _ hA, ← hmass _ _ hA.compl, heq₁, heq₂,
    hmass _ _ hA, hmass _ _ hA.compl, ← hsplit μ, ← hsplit η, hμ, hη, add_zero, zero_add]

private theorem slice_span_mass {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (T : Set ℝ)
    {γ : SignedMeasure ↥(P.carrier Ω)}
    (hγ : γ ∈ Submodule.span ℝ {σ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure P Ω t φ hφ hc hΩφ}) :
    γ Set.univ = γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} := by
  let A : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
  have hA : MeasurableSet A := measurable_subtype_coe Ω.isOpen.measurableSet
  have hz : γ Aᶜ = 0 := by
    induction hγ using Submodule.span_induction with
    | mem σ hσ =>
      obtain ⟨t, _, φ, hφ, hc, hΩφ, rfl⟩ := hσ
      let μ := ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap
          (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
      apply (μ.withDensityᵥ_absolutelyContinuous (fun x : ↥(P.carrier Ω) => φ x))
        (s := Aᶜ)
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA.compl]
      have hC : MeasurableSet (P.carrier Ω) := by
        cases P
        · exact Ω.isOpen.measurableSet
        · exact isClosed_closure.measurableSet
      let e := MeasurableEmbedding.subtype_coe hC
      change ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap Subtype.val Aᶜ = 0
      rw [e.comap_apply, Measure.restrict_apply
        (e.measurableSet_image.mpr hA.compl)]
      have hempty : Subtype.val '' Aᶜ ∩ ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro _ ⟨⟨x, hx, rfl⟩, hxΩ, _⟩
        exact hx hxΩ
      rw [hempty, measure_empty]
    | zero => exact zero_apply _
    | add a b _ _ ha hb => rw [add_apply, ha, hb, add_zero]
    | smul a σ _ hσ => rw [smul_apply, hσ, smul_zero]
  change γ Set.univ = γ A
  have h := congrArg (fun σ : SignedMeasure ↥(P.carrier Ω) => σ Set.univ)
    (VectorMeasure.restrict_add_restrict_compl (v := γ) hA)
  simpa only [add_apply, VectorMeasure.restrict_apply_univ, hz, add_zero] using h.symm

private theorem pairing_add_smul {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {γ η : SignedMeasure ↥(P.carrier Ω)} {F H : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hF : IsEnergyPairing P Ω hΩb hΩL p γ F) (hH : IsEnergyPairing P Ω hΩb hΩL p η H)
    (a : ℝ) : IsEnergyPairing P Ω hΩb hΩL p (γ + a • η) (F + a • H) := by
  intro φ hφ
  obtain ⟨v, hv, hγ, hFv⟩ := hF φ hφ
  obtain ⟨w, hw, hη, hHw⟩ := hH φ hφ
  have heq : w = v := Subtype.ext (DMOP.DL1_ext_of_value hΩb (hw.trans hv.symm))
  subst w
  have hi := hη.smul_vectorMeasure a
  refine ⟨v, hv, hγ.add_vectorMeasure hi, ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hγ hi, VectorMeasure.integral_smul_vectorMeasure,
    add_apply, smul_apply, hFv, hHw]

private theorem pairing_one {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {γ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hF : IsEnergyPairing Problem.neumann Ω hΩb hΩL p γ F) :
    F ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = γ Set.univ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have htest : Problem.neumann.IsSmoothTest Ω (fun _ => 1) := by
    change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
    exact contDiff_const
  obtain ⟨w, hw, _, hFw⟩ := hF (fun _ => 1) htest
  have hone : (oneSobolev Ω hΩb p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun _ => 1) :=
    (memLp_const (p := ENNReal.ofReal p) (1 : ℝ)).coeFn_toLp
  have heq : w = ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ :=
    Subtype.ext (DMOP.DL1_ext_of_value hΩb (hw.trans hone.symm))
  rw [← heq, hFw]
  exact M5_integral_one γ

private theorem approx_pairing_norm_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (F : ℕ → E →L[ℝ] ℝ)
    (hF : ∀ l, ‖F l - L‖ < 1 / ((l : ℝ) + 1)) :
    Tendsto (fun l => ‖F l - L‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun l => (hF l).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem corrected_pairing_norm_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E) (L : E →L[ℝ] ℝ) (F : ℕ → E →L[ℝ] ℝ) (H : E →L[ℝ] ℝ)
    (hF : Tendsto (fun l => ‖F l - L‖) atTop (𝓝 0)) :
    Tendsto (fun l => ‖F l + (L e - F l e) • H - L‖) atTop (𝓝 0) := by
  let a (l : ℕ) := L e - F l e
  have ha : Tendsto (fun l => ‖a l‖) atTop (𝓝 0) := by
    have hbound (l : ℕ) : ‖a l‖ ≤ ‖F l - L‖ * ‖e‖ := by
      rw [show a l = -(F l - L) e by simp [a], norm_neg]
      exact (F l - L).le_opNorm e
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    simpa only [zero_mul] using hF.mul_const ‖e‖
  have hbound (l : ℕ) : ‖F l + a l • H - L‖ ≤ ‖F l - L‖ + ‖a l‖ * ‖H‖ := by
    rw [add_sub_right_comm, ← norm_smul]
    exact norm_add_le _ _
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  simpa only [zero_mul, add_zero] using hF.add (ha.mul_const ‖H‖)

private theorem corrected_neumann_slices {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (T : Set ℝ)
    (γ₀ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (γ : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (L : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (henergy₀ : IsEnergyMeasure .neumann Ω hΩb p γ₀)
    (hL : ∀ l, IsEnergyPairing .neumann Ω hΩb hΩL p (γ l) (L l))
    (hlim : Tendsto (fun l => ‖L l - ℒ‖) atTop (𝓝 0)) :
    let S := Submodule.span ℝ {σ : SignedMeasure ↥(Problem.neumann.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure .neumann Ω t φ hφ hc hΩφ}
    let A : Set ↥(Problem.neumann.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
    let e : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    γ₀ ∈ S → γ₀ A = 1 → (∀ l, γ l ∈ S) →
    ∃ (η : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (F : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ l, η l ∈ S) ∧ (∀ l, IsEnergyPairing .neumann Ω hΩb hΩL p (η l) (F l)) ∧
        Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧ ∀ l, η l A = ℒ e := by
  intro S A e hγ₀ hmass hγ
  obtain ⟨L₀, hL₀, _⟩ := ssol.extend_pairing .neumann Ω hΩb hΩc hΩL p hp hpn γ₀ henergy₀
  let a (l : ℕ) := ℒ e - L l e
  let η (l : ℕ) := γ l + a l • γ₀
  let F (l : ℕ) := L l + a l • L₀
  have hη (l : ℕ) : η l ∈ S := S.add_mem (hγ l) (S.smul_mem _ hγ₀)
  have hF (l : ℕ) : IsEnergyPairing .neumann Ω hΩb hΩL p (η l) (F l) :=
    pairing_add_smul (hL l) hL₀ _
  let nV : NormedSpace ℝ ↥(Problem.neumann.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (Problem.neumann.testSubmodule Ω p)
  refine ⟨η, F, hη, hF,
    @corrected_pairing_norm_limit ↥(Problem.neumann.testSubmodule Ω p) _ nV e ℒ L L₀ hlim, ?_⟩
  have he₀ : L₀ e = 1 :=
    (pairing_one hL₀).trans ((slice_span_mass _ _ T hγ₀).trans hmass)
  intro l
  calc
    η l A = η l Set.univ := (slice_span_mass _ _ T (hη l)).symm
    _ = F l e := (pairing_one (hF l)).symm
    _ = ℒ e := by
      simp only [F, add_apply, smul_apply, he₀, smul_eq_mul, mul_one, a]
      rw [add_comm, sub_add_cancel]

private theorem corrected_slices {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem) (T : Set ℝ)
    (lam : SignedMeasure ↥(P.carrier Ω)) (γ₀ : SignedMeasure ↥(P.carrier Ω)) (γ : ℕ →
        SignedMeasure ↥(P.carrier Ω))
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (L : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (henergy₀ : IsEnergyMeasure P Ω hΩb p γ₀)
    (hL : ∀ l, IsEnergyPairing P Ω hΩb hΩL p (γ l) (L l))
    (hlim : Tendsto (fun l => ‖L l - ℒ‖) atTop (𝓝 0)) :
    let S := Submodule.span ℝ {σ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure P Ω t φ hφ hc hΩφ}
    let A : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
    let MassIsLoad : SignedMeasure ↥(P.carrier Ω) → Prop :=
      match P, ℒ, lam with
      | .dirichlet, _, _ => fun _ => True
      | .neumann, ℒ, _ => fun η => η {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} =
          ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    γ₀ ∈ S → γ₀ A = 1 → (∀ l, γ l ∈ S) →
    ∃ (η : ℕ → SignedMeasure ↥(P.carrier Ω))
      (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ l, η l ∈ S) ∧ (∀ l, IsEnergyPairing P Ω hΩb hΩL p (η l) (F l)) ∧
        Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧ ∀ l, MassIsLoad (η l) := by
  intro S A MassIsLoad hγ₀ hmass hγ
  cases P with
  | dirichlet => exact ⟨γ, L, hγ, hL, hlim, fun _ => trivial⟩
  | neumann =>
    exact corrected_neumann_slices Ω hΩb hΩc hΩL p hp hpn T γ₀ γ ℒ L henergy₀ hL hlim hγ₀ hmass hγ

/-- `prop:loads#step1`: slice measures `γ_l` in the span `𝒮` of
`lem:slices` for `ϑ₀ = |λ|`, with `γ_l → ℒ` in `V'`, `γ_l(Ω) = ℒ(1)` in the Neumann problem,
`|γ_l| ⟂ |λ|` and `‖λ + γ_l‖ = ‖λ‖ + ‖γ_l‖`, together with the normalized `γ₀ ∈ 𝒮`. -/
theorem prop_loads.step1 {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (lam : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    -- `γ(Ω) = ℒ(1)` in the Neumann problem
    let MassIsLoad : SignedMeasure ↥(P.carrier Ω) → Prop :=
      match P, ℒ with
      | .dirichlet, _ => fun _ => True
      | .neumann, ℒ => fun γ => γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} =
          ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    ∃ T : Set ℝ, Dense T ∧
      (∀ t ∈ T, lam.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0) ∧
      let S := Submodule.span ℝ {γ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
        ∃ (φ₀ : (Fin n → ℝ) → ℝ) (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
          (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure P Ω t φ₀ hφ₀ hφ₀c hφ₀Ω}
      (∃ γ₀ ∈ S, 0 ≤ γ₀ ∧ γ₀ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} = 1) ∧
      ∃ γ : ℕ → SignedMeasure ↥(P.carrier Ω),
        (∀ l, γ l ∈ S) ∧
        -- `γ_l → ℒ` in `V'`
        (∀ l, ∃ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p (γ l) L) ∧
        (∀ L : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
          (∀ l, IsEnergyPairing P Ω hΩb hΩL p (γ l) (L l)) →
          Tendsto (fun l => ‖L l - ℒ‖) atTop (𝓝 0)) ∧
        -- `γ_l(Ω) = ℒ(1)` in the Neumann problem
        (∀ l, MassIsLoad (γ l)) ∧
        -- `|γ_l| ⟂ |λ|` and `(eq:sing-sum)`
        (∀ l, (γ l).totalVariation ⟂ₘ lam.totalVariation) ∧
        ∀ l, (lam + γ l).totalVariation Set.univ =
          lam.totalVariation Set.univ + (γ l).totalVariation Set.univ := by
  classical
  let T : Set ℝ := {t | lam.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0}
  let S := Submodule.span ℝ {γ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
    ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure P Ω t φ hφ hc hΩφ}
  have hslices := lem_slices P Ω hΩb hΩc hΩL p hp hpn lam.totalVariation
  have hTd : Dense T := hslices.1.2
  have hT : ∀ t ∈ T, lam.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0 := fun _ h => h
  obtain ⟨⟨henergy, hsing⟩, hdense, ⟨γ₀, hγ₀, hpos, hmass⟩⟩ := hslices.2 T hTd hT
  let ε (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
  have hε (l : ℕ) : 0 < ε l := by dsimp [ε]; positivity
  choose γ hγ L hL hnear using fun l => hdense P ℒ (ε l) (hε l)
  let nV : NormedSpace ℝ ↥(P.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (P.testSubmodule Ω p)
  have hlim := @approx_pairing_norm_limit ↥(P.testSubmodule Ω p) _ nV ℒ L hnear
  change γ₀ ∈ S at hγ₀
  change (∀ l, γ l ∈ S) at hγ
  change (∀ η ∈ S, η.totalVariation ⟂ₘ lam.totalVariation) at hsing
  have henergyP (η : SignedMeasure ↥(P.carrier Ω)) (hη : η ∈ S) :=
    henergy P η hη
  clear henergy hslices hdense hnear hε
  have finish (η : ℕ → SignedMeasure ↥(P.carrier Ω)) (hη : ∀ l, η l ∈ S)
      (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (hF : ∀ l, IsEnergyPairing P Ω hΩb hΩL p (η l) (F l))
      (hFlim : Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0)) :
      (∀ l, ∃ H, IsEnergyPairing P Ω hΩb hΩL p (η l) H) ∧
        ∀ H : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
          (∀ l, IsEnergyPairing P Ω hΩb hΩL p (η l) (H l)) →
          Tendsto (fun l => ‖H l - ℒ‖) atTop (𝓝 0) := by
    refine ⟨fun l => ⟨F l, hF l⟩, fun H hH => ?_⟩
    have heq : H = F := by
      funext l
      obtain ⟨K, _, hK⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn (η l)
        (henergyP _ (hη l))
      exact (hK _ (hH l)).trans (hK _ (hF l)).symm
    rwa [heq]
  obtain ⟨η, F, hη, hF, hFlim, hηmass⟩ :=
    corrected_slices Ω hΩb hΩc hΩL p hp hpn P T lam γ₀ γ ℒ L (henergyP _ hγ₀) hL hlim hγ₀ hmass hγ
  obtain ⟨he, ht⟩ := finish η hη F hF hFlim
  exact ⟨T, hTd, hT, ⟨γ₀, hγ₀, hpos, hmass⟩, η, hη, he, ht, hηmass,
    fun l => hsing _ (hη l), fun l => tv_add_of_singular (hsing _ (hη l))⟩

end PLaplace.Paper

end
