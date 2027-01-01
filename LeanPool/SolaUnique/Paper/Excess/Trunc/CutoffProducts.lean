/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
public import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
public import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Cutoffs for bounded Sobolev compositions -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

/-- Quasi-everywhere equality is transitive on a fixed carrier. -/
theorem cutoff_qe_trans {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} {f g h : (Fin n → ℝ) → ℝ}
    (hfg : QuasiEverywhereOn p S (fun x => f x = g x))
    (hgh : QuasiEverywhereOn p S (fun x => g x = h x)) :
    QuasiEverywhereOn p S (fun x => f x = h x) := by
  unfold QuasiEverywhereOn at hfg hgh ⊢
  refine isPolar_mono ?_ (isPolar_union hp hfg hgh)
  rintro x ⟨hx, hne⟩
  by_cases he : f x = g x
  · exact Or.inr ⟨hx, fun he' => hne (he.trans he')⟩
  · exact Or.inl ⟨hx, he⟩

/-- Diffuse signed measures integrate quasi-everywhere equal functions identically. -/
theorem cutoff_qe_signed {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (m : SignedMeasure S)
    (hd : ∀ E : Set S, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.totalVariation E = 0)
    {f g : (Fin n → ℝ) → ℝ} (h : QuasiEverywhereOn p S (fun x => f x = g x)) :
    (∫ᵛ x, f (x : Fin n → ℝ) ∂<•m) = ∫ᵛ x, g (x : Fin n → ℝ) ∂<•m := by
  apply VectorMeasure.integral_congr_ae
  rw [← SignedMeasure.totalVariation_eq_variation]
  apply Capacity.ae_of_qe_of_diffuse hp S hS hd
  refine isPolar_mono ?_ h
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y.property, hy⟩

/-- A bounded Lipschitz composition times a smooth test gives an admissible bounded product jet. -/
theorem cutoff_product {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ))) (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (w : SobolevSpace Ω p)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiRepOn p P Ω hb hL w f)
    {F : ℝ → ℝ} {K : NNReal} (hF : LipschitzWith K F) {B : ℝ} (hB : ∀ t, |F t| ≤ B)
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ z : ↥(P.testSubmodule Ω p), ∃ g : (Fin n → ℝ) → ℝ,
      MemLp (z : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      IsQuasiRepOn p P Ω hb hL z g ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => g x = φ x * F (f x)) ∧
      (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => φ x * F (w.value x)) ∧
      (fun x => WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => φ x • (deriv F (w.value x) • WithLp.ofLp (w.grad x)) +
          F (w.value x) • (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  classical
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp₁ : 1 ≤ p := Fact.out
  have hp₀ : 1 < p := by linarith
  have hφs : ContDiff ℝ ∞ φ := by cases P <;> first | exact hφ.1 | exact hφ
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hDφc : Continuous Dφ := continuous_pi fun i =>
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hΩ : ∀ᵐ x ∂dx, x ∈ closure (Ω : Set (Fin n → ℝ)) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => subset_closure hx
  obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hφs.continuous.norm).bddAbove
  obtain ⟨D, hD⟩ := (hb.isCompact_closure.image hDφc.norm).bddAbove
  have hfB : ∀ᵐ x ∂dx, ‖φ x‖ ≤ C := hΩ.mono fun x hx => hC ⟨x, hx, rfl⟩
  have hDB : ∀ᵐ x ∂dx, ‖Dφ x‖ ≤ D := hΩ.mono fun x hx => hD ⟨x, hx, rfl⟩
  have hφm : MemSobolev Ω p hp₁ φ Dφ :=
    ⟨MemLp.of_bound hφs.continuous.aestronglyMeasurable C hfB,
      MemLp.of_bound hDφc.aestronglyMeasurable D hDB, hasWeakGradient_of_contDiff hφs⟩
  let Fw := fun x => F (w.value x)
  have hFmc : AEStronglyMeasurable Fw dx :=
    hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hFB : ∀ᵐ x ∂dx, ‖Fw x‖ ≤ B := Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hB (w.value x)
  have hFtop := memLp_top_of_bound hFmc B hFB
  have hjet := lipschitz_comp_jet hp₁ (memSobolev_of_sobolevSpace w) hF
    (MemLp.of_bound hFmc B hFB : MemLp Fw (ENNReal.ofReal p) dx)
  have hprod := bounded_mul_jet hp₁ hφm hjet
    (memLp_top_of_bound hφs.continuous.aestronglyMeasurable C hfB) hFtop
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev hp₁ hprod.1
  have hzt : MemLp z.value ⊤ dx := hprod.2.ae_eq hzv.symm
  have hz : z ∈ P.testSubmodule Ω p := by
    cases P with
    | dirichlet =>
      apply mem_zeroTraceSubspace_of_isCompact z hφ.2.1.isCompact hφ.2.2
      filter_upwards [hzv] with x hx hns
      rw [hx, image_eq_zero_of_notMem_tsupport hns, zero_mul]
    | neumann => exact Submodule.mem_top
  obtain ⟨g, _, _, hg, _⟩ := lem_qc.borel_version p hp hpn P Ω hb hc hL z hzt
  refine ⟨⟨z, hz⟩, g, hzt, hg, ?_, hzv, hzg⟩
  cases P with
  | dirichlet =>
    refine Capacity.qe_eq_of_ae_eq hp₀ Ω hg.1 ?_ (hg.2.1.trans ?_)
    · intro ε hε
      obtain ⟨O, hO, hcap, hcont⟩ := hf.1 ε hε
      exact ⟨O, hO, hcap, hφs.continuous.continuousOn.mul
        (hF.continuous.comp_continuousOn hcont)⟩
    · filter_upwards [hzv, hf.2.1] with x hz' hf'
      rw [hz', hf']
      rfl
  | neumann =>
    obtain ⟨v, hv, _⟩ := exists_sobolev_of_memSobolev hp₁ hjet
    obtain ⟨b, hbv, _⟩ := exists_sobolev_of_memSobolev hp₁ hφm
    obtain ⟨ft, hft, _⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL |>.1 v
    obtain ⟨bt, hbt, _⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL |>.1 b
    have hftq := ((lem_qc.identities p hp hpn).1 Ω hb hc hL w w f f hf hf).2.1
      K F hF |>.2 v hv ft hft
    have hbtq := ((lem_qc.closure_representative p hp hpn).1 Ω hb hc hL).2
      b φ hφs.continuous.continuousOn hbv.symm bt hbt
    have hzab : z.value =ᵐ[dx] (fun x => b.value x * v.value x) := by
      filter_upwards [hzv, hv, hbv] with x xz xv xb
      rw [xz, xv, xb]
    have hzq := ((lem_qc.identities p hp hpn).1 Ω hb hc hL b v bt ft hbt hft).2.2.1
      ((memLp_top_of_bound hφs.continuous.aestronglyMeasurable C hfB).ae_eq hbv.symm)
      (hFtop.ae_eq hv.symm) |>.2 z hzab g hg
    refine cutoff_qe_trans hp₀ hzq ?_
    unfold QuasiEverywhereOn at hbtq hftq ⊢
    refine isPolar_mono ?_ (isPolar_union hp₀ hbtq hftq)
    rintro x ⟨hx, hne⟩
    by_cases h : bt x = φ x
    · exact Or.inr ⟨hx, fun h' => hne (by simp only [h, h'])⟩
    · exact Or.inl ⟨hx, h⟩

end PLaplace.Paper

end
