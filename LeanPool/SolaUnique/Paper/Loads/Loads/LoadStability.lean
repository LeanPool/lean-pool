/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteSelection

import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteExists
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Stability
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence

/-! # Loads: Load Stability -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem load_energy_of_pairing {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n
    → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {σ : SignedMeasure ↥(P.carrier Ω)} {L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing P Ω hΩb hΩL p σ L) : IsEnergyMeasure P Ω hΩb p σ := by
  let nV : NormedSpace ℝ ↥(P.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (P.testSubmodule Ω p)
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := hL φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _ nV _ _ _ L w

private theorem value_in_l1 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ A : SobolevSpace Ω p →L[ℝ] Lp ℝ 1 (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ w, A w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hi (w : SobolevSpace Ω p) : Integrable w.value μ :=
    (Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)
  let A : SobolevSpace Ω p →ₗ[ℝ] Lp ℝ 1 μ := {
    toFun w := (hi w).toL1 w.value
    map_add' v w := by
      apply Lp.ext
      change ((hi (v + w)).toL1 (v + w).value : (Fin n → ℝ) → ℝ) =ᵐ[μ]
        ((hi v).toL1 v.value + (hi w).toL1 w.value : Lp ℝ 1 μ)
      exact (hi (v + w)).coeFn_toL1.trans
        ((Lp.coeFn_add v.value w.value).trans
          ((Lp.coeFn_add ((hi v).toL1 _) ((hi w).toL1 _)).trans
            ((hi v).coeFn_toL1.add (hi w).coeFn_toL1)).symm)
    map_smul' c w := by
      apply Lp.ext
      change ((hi (c • w)).toL1 (c • w).value : (Fin n → ℝ) → ℝ) =ᵐ[μ]
        (c • (hi w).toL1 w.value : Lp ℝ 1 μ)
      exact (hi (c • w)).coeFn_toL1.trans
        ((Lp.coeFn_smul c w.value).trans
          ((Lp.coeFn_smul c ((hi w).toL1 _)).trans
            ((hi w).coeFn_toL1.fun_comp (c • ·))).symm) }
  obtain ⟨K, hK0, hK⟩ := exists_integral_abs_le_Lp_norm (Ω := Ω) hΩb.measure_lt_top.ne p
  refine ⟨A.mkContinuous K (fun w => ?_), fun w => (hi w).coeFn_toL1⟩
  change ‖(hi w).toL1 w.value‖ ≤ K * ‖w‖
  rw [L1.norm_of_fun_eq_integral_norm, show (fun x => ‖w.value x‖) = fun x => |w.value x| from
    funext fun _ => Real.norm_eq_abs _]
  exact (hK _).trans (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hK0)

private theorem selects_value_in_l1 {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    (hu : Selects Ω hΩb p hp hpn b U u)
    (A : SobolevSpace Ω p →L[ℝ] Lp ℝ 1 (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : ∀ w, A w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    ∃ v : Lp ℝ 1 (volume.restrict (Ω : Set (Fin n → ℝ))),
      v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u ∧ Tendsto (fun j => A (U j)) atTop (𝓝 v) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨G, hs, _⟩ := hu
  have h1 : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  obtain ⟨hmem, hlim, _⟩ := hs 1 le_rfl h1
  have hi : Integrable u μ := memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one]
      using hmem.1)
  let v := hi.toL1 u
  refine ⟨v, hi.coeFn_toL1, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  have he (j : ℕ) : (⇑(A (U j)) - ⇑v : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      (fun x => (U j).value x - u x) := (hA (U j)).sub hi.coeFn_toL1
  have hlim' : Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) 1 μ) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_one] using hlim
  exact hlim'.congr (fun j => (eLpNorm_congr_ae (he j)).symm)

private theorem weak_limit_with_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (A : E →L[ℝ] F) (z : ℕ → E) (y : F) (hlim : Tendsto (fun j => A (z j)) atTop (𝓝 y))
    {R : ℝ} (hR : ∀ j, ‖z j‖ ≤ R) :
    ∃ w : E, A w = y ∧ ‖w‖ ≤ R := by
  obtain ⟨w, k, hk, hw⟩ := exists_weakly_convergent_subseq hE z ⟨R, hR⟩
  have he (f : StrongDual ℝ F) : f (A w) = f y :=
    tendsto_nhds_unique (hw (f.comp A))
      ((f.continuous.tendsto y).comp (hlim.comp hk.tendsto_atTop))
  obtain ⟨f, _, hf⟩ := exists_dual_vector'' ℝ (A w - y)
  change f (A w - y) = ‖A w - y‖ at hf
  have heq : A w = y := sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hf, map_sub, he f, sub_self]))
  obtain ⟨g, hg, hgn⟩ := exists_dual_vector'' ℝ w
  refine ⟨w, heq, ?_⟩
  change g w = ‖w‖ at hgn
  rw [← hgn]
  exact le_of_tendsto' (hw g) fun j =>
    (Real.le_norm_self _).trans ((g.le_of_opNorm_le hg _).trans (by simpa only [one_mul] using
        hR (k j)))

private theorem limit_load_difference {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U₁ U₂ : ℕ → SobolevSpace Ω p} {u₁ u₂ : (Fin n → ℝ) → ℝ}
    (h₁ : Selects Ω hΩb p hp hpn b U₁ u₁) (h₂ : Selects Ω hΩb p hp hpn b U₂ u₂)
    (hz : ∀ j, U₁ j - U₂ j ∈ P.testSubmodule Ω p)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ j, ‖U₁ j - U₂ j‖ ^ (p - 1) ≤ B) :
    ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => u₁ x - u₂
          x) ∧
        ‖(w : SobolevSpace Ω p)‖ ^ (p - 1) ≤ B := by
  obtain ⟨A, hA⟩ := value_in_l1 Ω hΩb p
  obtain ⟨v₁, hv₁, hl₁⟩ := selects_value_in_l1 hΩb hp hpn h₁ A hA
  obtain ⟨v₂, hv₂, hl₂⟩ := selects_value_in_l1 hΩb hp hpn h₂ A hA
  let V := P.testSubmodule Ω p
  let z (j : ℕ) : V := ⟨U₁ j - U₂ j, hz j⟩
  let Av := A.comp V.subtypeL
  have hlim : Tendsto (fun j => Av (z j)) atTop (𝓝 (v₁ - v₂)) := by
    simpa only [Av, z, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sub]
      using hl₁.sub hl₂
  have hcl : IsClosed (V : Set (SobolevSpace Ω p)) := by
    cases P
    · exact zeroTraceSubspace_isClosed Ω p
    · exact isClosed_univ
  let : CompleteSpace V := hcl.completeSpace_coe
  let vN : NormedSpace ℝ V := Submodule.normedSpace (𝕜 := ℝ) V
  have href := @reflexive_of_isClosed_submodule (SobolevSpace Ω p) _ _ _
    (reflexive_w1p Ω p (one_lt_two.trans hp)) V hcl
  have hp₁ : 0 < p - 1 := sub_pos.2 (one_lt_two.trans hp)
  have hR (j : ℕ) : ‖z j‖ ≤ B ^ (p - 1)⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hB hp₁).2 (hbound j)
  obtain ⟨w, he, hw⟩ := @weak_limit_with_norm_bound V _ _ vN _ _ _ href Av z _ hlim _ hR
  refine ⟨w, (hA w.val).symm.trans ?_, ?_⟩
  · change Av w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => u₁ x - u₂ x)
    rw [he]
    exact (Lp.coeFn_sub v₁ v₂).trans (hv₁.sub hv₂)
  · exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hB hp₁).1 hw

private theorem fixed_datum_load_stability {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (Λ : ℝ), SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (σ : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p),
          let Prescribed : SobolevSpace Ω p → Prop :=
            match P, g with
            | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
            | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
          ∀ (L₁ L₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U₁ U₂ : SobolevSpace Ω p),
            SatisfiesEnergyEquation P Ω hΩb hΩL p b σ L₁ U₁ → Prescribed U₁ →
            SatisfiesEnergyEquation P Ω hΩb hΩL p b σ L₂ U₂ → Prescribed U₂ →
            ‖U₁ - U₂‖ ^ (p - 1) ≤ c * ‖L₁ - L₂‖ := by
  by_cases hν : 0 < ν
  · obtain ⟨c, hc, hstability⟩ := energylem.stability Ω hΩb hΩc hΩL p hp hpn ν hν
    refine ⟨c, hc, ?_⟩
    intro P b Λ hbstruct σ g Prescribed L₁ L₂ U₁ U₂ h₁ hp₁ h₂ hp₂
    have hgrowth : SatisfiesGrowth Ω p hp hpn ν (Λ + 1) hν (by
        linarith [hbstruct.2.2.1, hbstruct.2.2.2.1]) b := by
      filter_upwards [hbstruct.2.2.2.2] with x hx z z₁ z₂
      refine ⟨(hx z z₁ z₂).1.trans ?_, (hx z z₁ z₂).2⟩
      have hΛ : 0 ≤ Λ := zero_le_one.trans hbstruct.2.2.2.1
      have hz : 0 ≤ len z ^ (p - 1) := by
        rw [← norm_toLp_eq_len]
        exact Real.rpow_nonneg (norm_nonneg _) _
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_left zero_le_one) hz (by positivity)
    obtain ⟨hD, hN⟩ := hstability (Λ + 1)
      (by linarith [hbstruct.2.2.1, hbstruct.2.2.2.1]) b hbstruct.1 hgrowth
    obtain ⟨K₁, hK₁, he₁⟩ := h₁
    obtain ⟨K₂, hK₂, he₂⟩ := h₂
    obtain ⟨K, _, hK⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn σ
      (load_energy_of_pairing hK₁)
    have heq : K₂ = K₁ := (hK _ hK₂).trans (hK _ hK₁).symm
    subst K₂
    have he : (K₁ + L₁) - (K₁ + L₂) = L₁ - L₂ :=
      ContinuousLinearMap.ext fun φ => by
        change (K₁ φ + L₁ φ) - (K₁ φ + L₂ φ) = L₁ φ - L₂ φ
        exact add_sub_add_left_eq_sub _ _ _

    cases P with
    | dirichlet =>
      have h := hD (K₁ + L₁) (K₁ + L₂) U₁ U₂ (fun φ => (he₁ φ).2) (fun φ => (he₂ φ).2)
        (hp₁.trans hp₂.symm)
      rwa [he] at h
    | neumann =>
      have h := hN (K₁ + L₁) (K₁ + L₂) U₁ U₂ (fun φ => (he₁ φ).2) (fun φ => (he₂ φ).2) hp₁ hp₂
      rwa [he] at h
  · exact ⟨1, zero_lt_one, fun _ _ _ hb => (hν hb.2.1).elim⟩

/-- `prop:loads#load-stability`. For two loads with the same measure
and boundary prescription, comparing the common smoothed data bounds the energy norm of the
difference of the selections. The constant depends only on `Ω`, `p`, and `ν`. -/
theorem prop_loads.load_stability {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCenteredFieldWithRecessionRate Ω p hp hpn b →
        ∀ Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p),
          let Balanced : (↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → Prop :=
            match P, lam with
            | .dirichlet, _ => fun _ => True
            | .neumann, lam => fun ℒ => IsNeumannBalanced Ω hΩb p lam ℒ
          let IsApprox : (↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → (ℕ → SignedMeasure ↥(P.carrier Ω)) →
              (ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → (ℕ → SobolevSpace Ω p) → Prop :=
            match P, lam, g with
            | .dirichlet, lam, g => fun ℒ μs ℒs U => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
                IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam ℒ g μs ℒs gs U
            | .neumann, lam, _ => fun ℒ μs ℒs U =>
                IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam ℒ μs ℒs U
          let Prescribed : SobolevSpace Ω p → Prop :=
            match P, g with
            | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
            | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
          let datum (h : ℝ) (hh : 0 < h) :=
            (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => (smoothMeasureDiscretization Ω hΩb h hh).1 P lam (x : Fin n → ℝ))
          ∀ ℒ₁ ℒ₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, Balanced ℒ₁ → Balanced ℒ₂ →
            ∀ u₁ u₂ : (Fin n → ℝ) → ℝ,
              (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
                  (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
                  IsApprox ℒ₁ μs ℒs U → Selects Ω hΩb p hp hpn b U u₁) →
              (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
                  (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
                  IsApprox ℒ₂ μs ℒs U → Selects Ω hΩb p hp hpn b U u₂) →
              (∀ (h : ℝ) (hh : 0 < h) (U₁ U₂ : SobolevSpace Ω p),
                SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum h hh) ℒ₁ U₁ → Prescribed U₁ →
                SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum h hh) ℒ₂ U₂ → Prescribed U₂ →
                ‖U₁ - U₂‖ ^ (p - 1) ≤ c * ‖ℒ₁ - ℒ₂‖) ∧
              ∃ w : ↥(P.testSubmodule Ω p),
                (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                  (fun x => u₁ x - u₂ x) ∧
                ‖(w : SobolevSpace Ω p)‖ ^ (p - 1) ≤ c * ‖ℒ₁ - ℒ₂‖ := by
  obtain ⟨c, hc, hcomp⟩ := fixed_datum_load_stability Ω hΩb hΩc hΩL p hp hpn ν
  refine ⟨c, hc, ?_⟩
  intro P b hb Λ hbstruct lam g Balanced IsApprox Prescribed datum L₁ L₂ hb₁ hb₂ u₁ u₂ hu₁ hu₂
  have compare (h : ℝ) (hh : 0 < h) (U₁ U₂ : SobolevSpace Ω p)
      (h₁ : SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum h hh) L₁ U₁) (hp₁ : Prescribed U₁)
      (h₂ : SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum h hh) L₂ U₂) (hp₂ : Prescribed U₂) :
      ‖U₁ - U₂‖ ^ (p - 1) ≤ c * ‖L₁ - L₂‖ := by
    cases P <;> exact hcomp _ b Λ hbstruct (datum h hh) g L₁ L₂ U₁ U₂ h₁ hp₁ h₂ hp₂
  refine ⟨compare, ?_⟩
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have exist (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hbal : Balanced L) (j : ℕ) :
      ∃ U, SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum (h j) (hh j)) L U ∧ Prescribed U := by
    cases P with
    | dirichlet =>
      exact (prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .dirichlet b hb lam g L hbal).1 _ _
    | neumann =>
      exact (prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .neumann b hb lam g L hbal).1 _ _
  choose U₁ hU₁ using exist L₁ hb₁
  choose U₂ hU₂ using exist L₂ hb₂
  have hs (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hbal : Balanced L)
      (u : (Fin n → ℝ) → ℝ)
      (hu : ∀ μs Ls U, IsApprox L μs Ls U → Selects Ω hΩb p hp hpn b U u)
      (U : ℕ → SobolevSpace Ω p)
      (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum (h j) (hh j)) L (U j) ∧
        Prescribed (U j)) : Selects Ω hΩb p hp hpn b U u := by
    cases P <;> exact prop_loads.discrete_selection Ω hΩb hΩc hΩL p hp hpn _ b hb lam g L
      hbal u hu h hh ht U hU
  have hz (j : ℕ) : U₁ j - U₂ j ∈ P.testSubmodule Ω p := by
    cases P with
    | dirichlet => exact (Submodule.Quotient.eq _).1 ((hU₁ j).2.trans (hU₂ j).2.symm)
    | neumann => exact Submodule.mem_top
  let nV : NormedSpace ℝ ↥(P.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (P.testSubmodule Ω p)
  have hn := @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _ nV _ _
    (L₁ - L₂)
  exact limit_load_difference hΩb hp hpn P (hs L₁ hb₁ u₁ hu₁ U₁ hU₁) (hs L₂ hb₂ u₂ hu₂ U₂ hU₂)
    hz (mul_nonneg hc.le hn) (fun j => compare _ _ _ _ (hU₁ j).1 (hU₁ j).2 (hU₂ j).1 (hU₂ j).2)

end PLaplace.Paper

end
