/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.Trunc
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
import LeanPool.SolaUnique.Library.DMOP.Products.Bands
import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Tcor: Band Limit -/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff BoundedContinuousFunction ZeroAtInfty CompactlySupported

namespace PLaplace.Paper

-- The clamp agrees with the manuscript ramp at every positive height.
private noncomputable def signedRamp (σ N s : ℝ) : ℝ := σ * min 1 (max 0 ((σ * s - N) / N))

private theorem signedRamp_eq {σ N : ℝ} (hN : 0 < N) (s : ℝ) :
    signedRamp σ N s = σ * ramp N N hN (σ * s) := by
  simp only [signedRamp, ramp]
  rw [← zero_div N, max_div_div_right hN.le, max_comm 0, zero_div]

private theorem signedRamp_eq_zero {σ N s : ℝ} (hN : 0 < N) (hs : σ * s ≤ N) :
    signedRamp σ N s = 0 := by
  rw [signedRamp_eq hN, (ramp_spec N N hN).1 _ hs, mul_zero]

private theorem signedRamp_eq_high {σ N s : ℝ} (hN : 0 < N) (hs : 2 * N ≤ σ * s) :
    signedRamp σ N s = σ := by
  rw [signedRamp_eq hN, (ramp_spec N N hN).2.1 _ (by linarith), mul_one]

private theorem abs_signedRamp_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (N s : ℝ) :
    |signedRamp σ N s| ≤ 1 := by
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [signedRamp, abs_mul, ha, one_mul, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

private theorem signedRamp_lip (σ N : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (signedRamp σ N) := by
  have hlin : LipschitzWith ‖σ‖₊ (fun s : ℝ => σ * s - N) := by
    simpa [smul_eq_mul] using
      (lipschitzWith_smul (β := ℝ) σ).sub (LipschitzWith.const' N (K := 0))
  have hdiv : LipschitzWith (‖N⁻¹‖₊ * ‖σ‖₊) (fun s : ℝ => (σ * s - N) / N) := by
    simpa only [smul_eq_mul, Function.comp_def, div_eq_mul_inv, mul_comm (N⁻¹)] using
      (lipschitzWith_smul (β := ℝ) N⁻¹).comp hlin
  have hc := (LipschitzWith.const' (1 : ℝ) (K := 0)).min
    ((LipschitzWith.const' (0 : ℝ) (K := 0)).max hdiv)
  refine ⟨‖σ‖₊ * max 0 (max 0 (‖N⁻¹‖₊ * ‖σ‖₊)), ?_⟩
  unfold signedRamp
  exact (lipschitzWith_smul (β := ℝ) σ).comp hc

private theorem signedRamp_deriv {σ N s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (h₁ : σ * s ≠ N) (h₂ : σ * s ≠ 2 * N) :
    deriv (signedRamp σ N) s = if N < σ * s ∧ σ * s < 2 * N then N⁻¹ else 0 := by
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcont : Continuous fun t : ℝ => σ * t := continuous_const.mul continuous_id
  rcases lt_or_gt_of_ne h₁ with hl | hl
  · rw [ite_eq_right (fun he => (not_lt_of_gt hl) he.1)]
    apply HasDerivAt.deriv
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hl)] with t ht
    exact signedRamp_eq_zero hN ht.le
  · rcases lt_or_gt_of_ne h₂ with hh | hh
    · rw [ite_eq_left ⟨hl, hh⟩]
      apply HasDerivAt.deriv
      have hd := ((((hasDerivAt_id s).const_mul σ).sub_const N).div_const N).const_mul σ
      have hcoef : σ * (σ * 1 / N) = N⁻¹ := by
        rw [mul_one, mul_div_assoc', hsq, one_div]
      rw [hcoef] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hl),
        hcont.continuousAt.eventually (gt_mem_nhds hh)] with t ht₁ ht₂
      rw [signedRamp, max_eq_right (div_nonneg (by linarith) hN.le),
        min_eq_right ((div_le_one hN).2 (by linarith))]
      rfl
    · rw [ite_eq_right (fun he => (not_lt_of_gt hh) he.2)]
      apply HasDerivAt.deriv
      refine (hasDerivAt_const s σ).congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hh)] with t ht
      exact signedRamp_eq_high hN ht.le

private theorem tendsto_signedRamp_zero (σ s : ℝ) :
    Tendsto (fun N => signedRamp σ N s) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (σ * s))] with N hN
  have hpos : 0 < N := (le_max_left _ _).trans_lt hN
  exact (signedRamp_eq_zero hpos ((le_max_right _ _).trans hN.le)).symm

private theorem carrier_measurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

private theorem subset_problem_carrier {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
  cases P
  · exact subset_rfl
  · exact subset_closure

private theorem carrier_subset_closure {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
  cases P
  · exact subset_closure
  · exact subset_rfl

private theorem smooth_test_restriction {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (ψ : C₀(↥(P.carrier Ω), ℝ)) (hψ : ψ ∈ smoothTestSubmodule P Ω hΩb) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x : P.carrier Ω, ψ x = φ x := by
  refine Submodule.span_induction (p := fun ψ _ =>
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x : P.carrier Ω, ψ x = φ x) ?_ ?_ ?_ ?_ hψ
  · rintro ψ ⟨φ, hφ, h⟩
    refine ⟨φ, ?_, h⟩
    cases P
    · exact hφ.1
    · exact hφ
  · exact ⟨0, contDiff_const, fun _ => rfl⟩
  · rintro ψ χ _ _ ⟨φ, hφ, he⟩ ⟨θ, hθ, ht⟩
    exact ⟨φ + θ, hφ.add hθ, fun x => by change ψ x + χ x = φ x + θ x; rw [he, ht]⟩
  · rintro c ψ _ ⟨φ, hφ, he⟩
    exact ⟨c • φ, hφ.const_smul c, fun x => by change c • ψ x = c • φ x; rw [he]⟩

private theorem smooth_bounded_jet {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ C) ∧
      (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖fun i => fderiv ℝ φ x (Pi.single i 1)‖ ≤ C) ∧
      MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hd : Continuous (fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A, hA⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B, hB⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hd.continuousOn
  have ha x hx := (hA x hx).trans (le_max_left A B)
  have hb x hx := (hB x hx).trans (le_max_right A B)
  have htop : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hφ.continuous.aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx using ha x
          (subset_closure hx))
  have hdtop : MemLp (fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hd.aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx using hb x
          (subset_closure hx))
  exact ⟨_, ha, hb, htop, htop.mono_exponent le_top, hdtop.mono_exponent le_top,
    hasWeakGradient_of_contDiff hφ⟩

private theorem signedRamp_trunc {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (s : ℝ) :
    signedRamp σ N (trunc (2 * N) (by positivity) s) = signedRamp σ N s := by
  rcases le_or_gt s (-(2 * N)) with hl | hl
  · rw [trunc, min_eq_left (by linarith : s ≤ 2 * N), max_eq_left hl]
    rcases hσ with rfl | rfl
    · rw [signedRamp_eq_zero hN (by linarith), signedRamp_eq_zero hN (by linarith)]
    · rw [signedRamp_eq_high hN (by linarith), signedRamp_eq_high hN (by linarith)]
  · rcases le_or_gt s (2 * N) with hh | hh
    · rw [trunc, min_eq_left hh, max_eq_right hl.le]
    · rw [trunc, min_eq_right hh.le, max_eq_right (by linarith : -(2 * N) ≤ 2 * N)]
      rcases hσ with rfl | rfl
      · rw [signedRamp_eq_high hN (by linarith), signedRamp_eq_high hN (by linarith)]
      · rw [signedRamp_eq_zero hN (by linarith), signedRamp_eq_zero hN (by linarith)]

private noncomputable def bandEnergy {n : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (σ N : ℝ) :
    (Fin n → ℝ) → ℝ :=
  {x | N < σ * u x ∧ σ * u x < 2 * N}.indicator (fun x => dot (a x (G x)) (G x))

private theorem band_absolutely_integrable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (_hN : 0 < N) (W : SobolevSpace Ω p)
    (hG : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < 2 * N then G x else 0)
    (hI : Integrable (fun x => dot (a x (WithLp.ofLp (W.grad x))) (WithLp.ofLp (W.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (bandEnergy a u G σ N) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let S := {x | N < σ * hum.mk u x ∧ σ * hum.mk u x < 2 * N}
  have hm : Measurable (fun x => σ * hum.mk u x) := measurable_const.mul hum.measurable_mk
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  refine (hI.indicator hS).congr ?_
  filter_upwards [hG, hum.ae_eq_mk] with x hx he
  by_cases hb : N < σ * u x ∧ σ * u x < 2 * N
  · have hs : x ∈ S := by simpa [S, ← he] using hb
    have hu : |u x| < 2 * N := by
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith [hb.1, hb.2]
    rw [bandEnergy, indicator_of_mem hs, indicator_of_mem (show x ∈ {y | N < σ * u y ∧ σ * u y <
        2 * N} from hb), hx, ite_eq_left hu]
  · have hs : x ∉ S := by simpa [S, ← he] using hb
    rw [bandEnergy, indicator_of_notMem hs,
      indicator_of_notMem (show x ∉ {y | N < σ * u y ∧ σ * u y < 2 * N} from hb)]

private theorem band_test {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (W : ↥(P.testSubmodule Ω p)) {φ : (Fin n → ℝ) → ℝ} {Dφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Dφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ v : ↥(P.testSubmodule Ω p),
      (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => signedRamp σ N ((W : SobolevSpace Ω p).value x) * φ x) ∧
      (fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => signedRamp σ N ((W : SobolevSpace Ω p).value x) • Dφ x +
          φ x • (deriv (signedRamp σ N) ((W : SobolevSpace Ω p).value x) •
            WithLp.ofLp ((W : SobolevSpace Ω p).grad x)) := by
  obtain ⟨K, hL⟩ := signedRamp_lip σ N
  have hb := abs_signedRamp_le hσ N
  obtain ⟨z, hzv, hzg⟩ := DMOP.DE1_comp_mul_jet hΩb hL hb hφ hφb (W : SobolevSpace Ω p)
  cases P with
  | dirichlet =>
    obtain ⟨v, hv, hvv⟩ := DMOP.DE1_comp_mul_mem_zero hΩb hp hL
      (signedRamp_eq_zero hN (by simpa using hN.le)) hb hφ hφb W W.property
    exact ⟨⟨v, hv⟩, hvv, (sobolev_ofLp_grad_ae_eq (hvv.trans hzv.symm)).trans hzg⟩
  | neumann =>
    exact ⟨⟨z, Submodule.mem_top⟩, hzv, hzg⟩

private theorem product_test_rep {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (W v : SobolevSpace Ω p) {Wt φ : (Fin n → ℝ) → ℝ} {Dφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hWt : IsQuasiRepOn p P Ω hΩb hΩL W Wt)
    (hφ : MemSobolev Ω p Fact.out φ Dφ) (hφc : Continuous φ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {h : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K h) {B : ℝ}
    (hb : ∀ t, ‖h t‖ ≤ B)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => h (W.value x) * φ x) :
    ∃ vt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL v vt ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => vt x = h (Wt x) * φ x) := by
  have hq2 := (lem_qc (n := n) p hp hpn).2.1 Ω hΩb hΩc hΩL
  obtain ⟨vt, hvt, _⟩ := hq2.1 v
  cases P with
  | dirichlet =>
    have hvD : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL v vt := by
      refine ⟨?_, hvt.2.1, fun w f hw hf => isPolar_mono ?_ (hvt.2.2 w f hw hf)⟩
      · intro ε hε
        obtain ⟨O, hO, hCap, hc⟩ := hvt.1 ε hε
        exact ⟨O, hO, hCap, hc.mono (sdiff_subset_sdiff_left subset_closure)⟩
      · exact fun _ hx => ⟨subset_closure hx.1, hx.2⟩
    refine ⟨vt, hvD, Capacity.qe_eq_of_ae_eq (by linarith) Ω hvD.1
      (DMOP.DF2_isQuasiContinuousOn_comp_mul hWt.1 hL.continuous
        (DMOP.DF3_isQuasiContinuousOn_of_continuousOn hφc.continuousOn)) ?_⟩
    filter_upwards [hvD.2.1, hv, hWt.2.1] with x hx h1 h2
    rw [hx, h1, h2]
  | neumann =>
    have hq4 := (lem_qc (n := n) p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL
    obtain ⟨η, hη, _⟩ := exists_sobolev_of_memSobolev_fact hφ
    obtain ⟨ηt, hηt, _⟩ := hq2.1 η
    have hηtφ := hq2.2 η φ hφc.continuousOn hη.symm ηt hηt
    obtain ⟨⟨A, hA⟩, hAq⟩ := (hq4 W η Wt ηt hWt hηt).2.1 K h hL
    obtain ⟨At, hAt, _⟩ := hq2.1 A
    have hAe := hAq A hA At hAt
    have hAb : MemLp A.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable
          W.value))
        B (Eventually.of_forall fun x => hb (W.value x))).ae_eq hA.symm
    have hvA : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => A.value x * η.value x := by
      filter_upwards [hv, hA, hη] with x hx hy hz
      rw [hx, hy, hz]
    have hProd := ((hq4 A η At ηt hAt hηt).2.2.1 hAb (hφb.ae_eq hη.symm)).2 v hvA vt hvt
    refine ⟨vt, hvt, ?_⟩
    unfold QuasiEverywhereOn at hProd hAe hηtφ ⊢
    refine isPolar_mono ?_ (isPolar_union (by linarith) hProd (isPolar_union (by linarith) hAe
        hηtφ))
    rintro x ⟨hx, hne⟩
    by_cases h1 : At x = h (Wt x)
    · by_cases h2 : ηt x = φ x
      · exact Or.inl ⟨hx, fun he => hne (he.trans (by rw [h1, h2]))⟩
      · exact Or.inr (Or.inr ⟨hx, h2⟩)
    · exact Or.inr (Or.inl ⟨hx, h1⟩)

private noncomputable def bandCut (σ N s : ℝ) : ℝ :=
  if |s| < 2 * N then signedRamp σ N s else 0

private theorem measurable_bandCut (σ N : ℝ) : Measurable (bandCut σ N) := by
  obtain ⟨_, h⟩ := signedRamp_lip σ N
  exact h.continuous.measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const

private theorem abs_bandCut_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (N s : ℝ) :
    |bandCut σ N s| ≤ 1 := by
  unfold bandCut
  split_ifs
  · exact abs_signedRamp_le hσ N s
  · norm_num

private theorem tendsto_bandCut_zero (σ s : ℝ) :
    Tendsto (fun N => bandCut σ N s) atTop (𝓝 0) := by
  refine (tendsto_signedRamp_zero σ s).congr' ?_
  filter_upwards [eventually_gt_atTop |s|] with N hN
  simp only [bandCut, ite_eq_left (show |s| < 2 * N by linarith [abs_nonneg s])]

private theorem integral_split_ramp {X : Type*} [MeasurableSpace X] (m μd : SignedMeasure X)
    {ut φ : X → ℝ} (hut : Measurable ut) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (hsub : m.restrict {x | |ut x| < 2 * N} = μd.restrict {x | |ut x| < 2 * N}) :
    ∫ᵛ x, signedRamp σ N (ut x) * φ x ∂<•m =
      (∫ᵛ x, φ x ∂<•(σ • m.restrict {x | 2 * N ≤ σ * ut x})) +
        ∫ᵛ x, bandCut σ N (ut x) * φ x ∂<•μd := by
  let A := {x | |ut x| < 2 * N}
  let H := {x | 2 * N ≤ σ * ut x}
  let g := fun x => signedRamp σ N (ut x) * φ x
  have hA : MeasurableSet A := measurableSet_lt (continuous_abs.measurable.comp hut)
      measurable_const
  have hH : MeasurableSet H := measurableSet_le measurable_const (measurable_const.mul hut)
  obtain ⟨_, hL⟩ := signedRamp_lip σ N
  have hgi : m.Integrable g := Radon.R2_integrable_of_bound m
    ((hL.continuous.measurable.comp hut).mul hφ) C (fun x => by
      dsimp only [g]
      rw [abs_mul, ← one_mul C]
      exact mul_le_mul (abs_signedRamp_le hσ N _) (by simpa [Real.norm_eq_abs] using hC x)
        (abs_nonneg _) zero_le_one)
  have hφi : m.Integrable φ := Radon.R2_integrable_of_bound m hφ C
    (fun x => by simpa [Real.norm_eq_abs] using hC x)
  have he : g = fun x => H.indicator (fun y => σ * φ y) x + A.indicator g x := by
    funext x
    by_cases h : |ut x| < 2 * N
    · have hnot : x ∉ H := by
        intro hh
        obtain ⟨h₁, h₂⟩ := abs_lt.1 h
        change 2 * N ≤ σ * ut x at hh
        rcases hσ with rfl | rfl <;> linarith
      rw [indicator_of_notMem hnot, indicator_of_mem (show x ∈ A from h), zero_add]
    · rw [indicator_of_notMem (show x ∉ A from h), add_zero]
      by_cases hh : x ∈ H
      · rw [indicator_of_mem hh]
        exact congrArg (· * φ x) (signedRamp_eq_high hN hh)
      · have hlo : σ * ut x ≤ N := by
          change ¬ 2 * N ≤ σ * ut x at hh
          rcases le_abs.1 (le_of_not_gt h) with ha | ha <;>
            rcases hσ with rfl | rfl <;> linarith
        rw [indicator_of_notMem hh]
        dsimp only [g]
        rw [signedRamp_eq_zero hN hlo, zero_mul]
  have hφσi : m.Integrable (fun x => σ * φ x) :=
    (show Integrable φ m.variation from hφi).const_mul σ
  have hsplit :
      ∫ᵛ x, g x ∂<•m =
        (∫ᵛ x, σ * φ x ∂<•(m.restrict H)) + ∫ᵛ x, g x ∂<•(m.restrict A) := by
    rw [← VectorMeasure.integral_indicator hH, ← VectorMeasure.integral_indicator hA,
      ← VectorMeasure.integral_add (hφσi.integrableOn.integrable_indicator hH)
        (hgi.integrableOn.integrable_indicator hA)]
    exact congrArg (fun f : X → ℝ => ∫ᵛ x, f x ∂<•m) he
  have hσint :
      ∫ᵛ x, σ * φ x ∂<•(m.restrict H) = ∫ᵛ x, φ x ∂<•(σ • m.restrict H) := by
    rw [VectorMeasure.integral_smul_vectorMeasure]
    exact VectorMeasure.integral_fun_smul _ _ σ _
  rw [hsplit, hsub, ← VectorMeasure.integral_indicator hA, hσint]
  congr 1
  apply congrArg (fun f : X → ℝ => ∫ᵛ x, f x ∂<•μd)
  funext x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, bandCut, ite_eq_left (show |ut x| < 2 * N from hx)]
  · rw [indicator_of_notMem hx, bandCut, ite_eq_right (show ¬ |ut x| < 2 * N from hx), zero_mul]

private theorem tendsto_integral_bandCut {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u f : X → ℝ} (hum : AEMeasurable u m) (hf : Integrable f m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun N => ∫ x, bandCut σ N (u x) * f x ∂m) atTop (𝓝 0) := by
  have h : Tendsto (fun N => ∫ x, bandCut σ N (u x) * f x ∂m) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (μ := m) (F := fun N x => bandCut σ N (u x) * f x) (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖)
    (Eventually.of_forall fun N =>
      ((measurable_bandCut σ N).comp_aemeasurable hum).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
    (Eventually.of_forall fun N => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (bandCut σ N (u x))]
      calc |bandCut σ N (u x)| * ‖f x‖ ≤ 1 * ‖f x‖ :=
            mul_le_mul_of_nonneg_right (abs_bandCut_le hσ N (u x)) (norm_nonneg (f x))
        _ = _ := one_mul _)
    hf.norm
    (Eventually.of_forall fun x => by
      simpa only [zero_mul] using (tendsto_bandCut_zero σ (u x)).mul_const (f x))
  rwa [integral_zero] at h

private theorem tendsto_vintegral_bandCut {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    {u f : X → ℝ} (hu : Measurable u) (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun N => ∫ᵛ x, bandCut σ N (u x) * f x ∂<•s) atTop (𝓝 0) := by
  have : IsFiniteMeasure s.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h : Tendsto (fun N => ∫ᵛ x, bandCut σ N (u x) * f x ∂<•s) atTop
      (𝓝 (∫ᵛ _ : X, (0 : ℝ) ∂<•s)) :=
    VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun N =>
      (((measurable_bandCut σ N).comp hu).mul hf).aestronglyMeasurable)
    (Eventually.of_forall fun N => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (bandCut σ N (u x))]
      calc |bandCut σ N (u x)| * ‖f x‖ ≤ 1 * ‖f x‖ :=
            mul_le_mul_of_nonneg_right (abs_bandCut_le hσ N (u x)) (norm_nonneg (f x))
        _ = _ := one_mul _)
    (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)).norm
    (Eventually.of_forall fun x => by
      simpa only [zero_mul] using (tendsto_bandCut_zero σ (u x)).mul_const (f x))
  rwa [VectorMeasure.integral_zero] at h

private theorem band_pairing {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {p : ℝ} [Fact (1 ≤ p)] {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    {u φ : (Fin n → ℝ) → ℝ} {G Dφ : (Fin n → ℝ) → (Fin n → ℝ)}
    {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (W v : SobolevSpace Ω p)
    (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc (2 * N) (by positivity) (u x))
    (hG : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < 2 * N then G x else 0)
    (hv : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => signedRamp σ N (W.value x) • Dφ x +
        φ x • (deriv (signedRamp σ N) (W.value x) • WithLp.ofLp (W.grad x))) :
    (fun x => dot (a x (WithLp.ofLp (W.grad x))) (WithLp.ofLp (v.grad x))) =ᵐ[
      volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => φ x * (N⁻¹ * bandEnergy a u G σ N x) +
        bandCut σ N (u x) * dot (a x (G x)) (Dφ x) := by
  have hj := memSobolev_of_sobolevSpace W
  have hLoc : MemSobolevLoc Ω p (Fact.out : 1 ≤ p) W.value (fun x => WithLp.ofLp (W.grad x)) :=
    ⟨fun _ _ hV => P2_memLp_restrict hj.1 hV, fun _ _ hV => P2_memLp_restrict hj.2.1 hV, hj.2.2⟩
  have hzero := grad_zero_on_null_preimage (Fact.out : 1 ≤ p) hLoc
    (Z := {σ * N}) (measure_singleton (σ * N))
  filter_upwards [hW, hG, hv, hzero, ha0] with x hWx hGx hvx hzx ha0x
  let S := {y | N < σ * u y ∧ σ * u y < 2 * N}
  have hband (hx : x ∈ S) : |u x| < 2 * N := by
    obtain ⟨hl, hh⟩ := hx
    rw [abs_lt]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  by_cases hx : |u x| < 2 * N
  · have hWu : W.value x = u x := hWx.trans (T6_trunc_eq_self _ _ hx.le)
    have hGu : WithLp.ofLp (W.grad x) = G x := by rwa [ite_eq_left hx] at hGx
    have hh : σ * u x ≠ 2 * N := by
      obtain ⟨hl, hh⟩ := abs_lt.1 hx
      rcases hσ with rfl | rfl <;> intro he <;> linarith
    have hder : deriv (signedRamp σ N) (u x) • G x =
        (if x ∈ S then N⁻¹ else 0) • G x := by
      by_cases hl : σ * u x = N
      · have hz : G x = 0 := by
          rw [← hGu]
          apply hzx
          rw [hWu, mem_singleton_iff]
          rcases hσ with rfl | rfl <;> linarith
        simp [hz]
      · rw [signedRamp_deriv hσ hN hl hh]
        rfl
    rw [hvx, hWu, hGu, hder, bandCut, ite_eq_left hx, bandEnergy]
    by_cases h : x ∈ S
    · rw [ite_eq_left h, indicator_of_mem h, smul_smul, DMOP.DF3_dot_add_smul]
      ring
    · rw [ite_eq_right h, indicator_of_notMem h, smul_smul, DMOP.DF3_dot_add_smul]
      ring
  · have hnot : x ∉ S := fun h => hx (hband h)
    rw [hGx, ite_eq_right hx, ha0x, bandCut, ite_eq_right hx, bandEnergy, indicator_of_notMem hnot]
    simp [dot]

open Classical in
private theorem band_narrow {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (D : ℝ → (Fin n → ℝ) → ℝ) (m : FiniteMeasure ↥(P.carrier Ω))
    (hDi : ∀ N, Integrable (D N) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hD0 : ∀ N, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ D N x)
    (hSmooth : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ →
      Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * D N x) atTop
        (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(m : Measure ↥(P.carrier Ω))))) :
    ∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
      Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), D N x *
        (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0)) atTop
        (𝓝 (∫ x, φ x ∂(m : Measure ↥(P.carrier Ω)))) := by
  let X := ↥(P.carrier Ω)
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  let ρX := ρ.comap (Subtype.val : X → (Fin n → ℝ))
  have hP := carrier_measurable P Ω
  have hr : ρ.restrict (P.carrier Ω) = ρ := by
    exact (Measure.restrict_restrict hP).trans
      (congrArg (volume.restrict) (inter_eq_right.mpr (subset_problem_carrier P Ω)))
  have hMap : ρX.map Subtype.val = ρ := by
    change (ρ.comap (Subtype.val : X → (Fin n → ℝ))).map Subtype.val = ρ
    rw [map_comap_subtype_coe hP, hr]
  have hDiX (N : ℝ) : Integrable (fun x : X => D N x) ρX := by
    apply (integrableOn_iff_comap_subtypeVal hP).1
    change Integrable (D N) (ρ.restrict (P.carrier Ω))
    rw [hr]
    exact hDi N
  have hD0X (N : ℝ) : ∀ᵐ x : X ∂ρX, 0 ≤ D N x := by
    have he : ∀ᵐ y ∂ρX.map Subtype.val, 0 ≤ D N y := by
      rw [hMap]
      exact hD0 N
    exact (Measure.tendsto_ae_map (f := (Subtype.val : X → (Fin n → ℝ)))
      measurable_subtype_coe.aemeasurable).eventually he
  have hSub (φ : (Fin n → ℝ) → ℝ) (N : ℝ) :
      ∫ x : X, φ x * D N x ∂ρX = ∫ x, φ x * D N x ∂ρ := by
    rw [integral_subtype_comap hP (fun x => φ x * D N x), hr]
  have hMass : Tendsto (fun N => ∫ x : X, D N x ∂ρX) atTop
      (𝓝 ((m : Measure X).real Set.univ)) := by
    have he (N : ℝ) : ∫ x : X, D N x ∂ρX = ∫ x, D N x ∂ρ := by
      simpa only [one_mul] using hSub (fun _ => 1) N
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one, he] using
      hSmooth (fun _ => 1) contDiff_const
  have : LocallyCompactSpace X := locallyCompactSpace_problemCarrier P Ω
  have hApprox (φ : C_c(X, ℝ)) (δ : ℝ) (hδ : 0 < δ) :
      ∃ ψ : X →ᵇ ℝ, (∀ x, |φ x - ψ x| ≤ δ) ∧
        Tendsto (fun N => ∫ x : X, ψ x * D N x ∂ρX) atTop
          (𝓝 (∫ x, ψ x ∂(m : Measure X))) := by
    let φ₀ : C₀(X, ℝ) := ⟨φ.toContinuousMap, zero_at_infty φ⟩
    obtain ⟨ψ, hψ, hdist⟩ := (dense_smooth_testSpace P Ω hΩb).exists_dist_lt φ₀ hδ
    obtain ⟨f, hf, he⟩ := smooth_test_restriction P Ω hΩb ψ hψ
    refine ⟨ψ.toBCF, ?_, ?_⟩
    · intro x
      rw [← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := φ₀.toBCF) (g := ψ.toBCF) x).trans
        (by rw [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]; exact hdist.le)
    · have hψf (x : X) : ψ.toBCF x = f x := he x
      simp only [hψf, hSub]
      exact hSmooth f hf
  have hNarrow := DMOP.DF3_narrow ρX (fun N (x : X) => D N x) hD0X hDiX m hApprox hMass
  intro φ
  refine (hNarrow φ).congr fun N => ?_
  let f : (Fin n → ℝ) → ℝ := fun x => if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0
  have hf (x : X) : f x = φ x := by simp [f]
  have he := hSub f N
  simp only [hf] at he
  rw [he]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

-- At height `k`, these are the truncation and the bounded testing identity from (T).
private structure BandTruncation {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u ut : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (k : ℝ) (hk : 0 < k)
    (m : SignedMeasure ↥(P.carrier Ω)) where
  v : ↥(P.testSubmodule Ω p)
  value_eq : (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
    fun x => trunc k hk (u x)
  grad_eq : (fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =ᵐ[
    volume.restrict (Ω : Set (Fin n → ℝ))] fun x => if |u x| < k then G x else 0
  quasi_rep : IsQuasiRepOn p P Ω hΩb hΩL (v : SobolevSpace Ω p) (fun x => trunc k hk (ut x))
  diffuse : ∀ E, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.totalVariation E = 0
  test : ∀ w : ↥(P.testSubmodule Ω p),
    MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
    ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL (w : SobolevSpace Ω p) wt →
      Integrable (fun x => dot (a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•m

private theorem finite_band {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u ut : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    {m : SignedMeasure ↥(P.carrier Ω)}
    (T : BandTruncation P Ω hΩb hΩL p a u ut G (2 * N) (by positivity) m)
    (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (bandEnergy a u G σ N) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hk : 0 < 2 * N := by positivity
  have hWb : MemLp (T.v : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (memLp_top_of_bound ((continuous_trunc (2 * N) hk).comp_aestronglyMeasurable
      hum.aestronglyMeasurable) (2 * N) (Eventually.of_forall fun x => ?_)).ae_eq T.value_eq.symm
    simpa only [Real.norm_eq_abs] using abs_trunc_le_height (2 * N) hk (u x)
  have hI : Integrable (fun x => dot (a x (WithLp.ofLp ((T.v : SobolevSpace Ω p).grad x)))
      (WithLp.ofLp ((T.v : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (T.test T.v hWb (fun x => trunc (2 * N) hk (ut x)) T.quasi_rep).1
  exact band_absolutely_integrable (Ω := Ω) (p := p) (a := a) (u := u) (G := G)
    hum hσ hN (T.v : SobolevSpace Ω p) T.grad_eq hI

private theorem smooth_band_identity {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u ut : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (m μd : SignedMeasure ↥(P.carrier Ω)) {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ)))) (hutm : Measurable ut)
    (T : BandTruncation P Ω hΩb hΩL p a u ut G (2 * N) (by positivity) m)
    (hSub : m.restrict {x | |ut (x : Fin n → ℝ)| < 2 * N} =
      μd.restrict {x | |ut (x : Fin n → ℝ)| < 2 * N})
    {φ : (Fin n → ℝ) → ℝ} {Dφ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : Continuous φ)
    (hφjet : MemSobolev Ω p Fact.out φ Dφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) {C : ℝ}
    (hCΩ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ C)
    (hCX : ∀ x : P.carrier Ω, ‖φ x‖ ≤ C)
    (hInt : Integrable (fun x => dot (a x (G x)) (Dφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hDi : Integrable (fun x => N⁻¹ * bandEnergy a u G σ N x)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∫ x in (Ω : Set (Fin n → ℝ)), φ x * (N⁻¹ * bandEnergy a u G σ N x)) =
      (∫ᵛ x : ↥(P.carrier Ω), φ x ∂<•(σ • m.restrict {x | 2 * N ≤ σ * ut x})) +
      (∫ᵛ x : ↥(P.carrier Ω), bandCut σ N (ut x) * φ x ∂<•μd) -
      ∫ x in (Ω : Set (Fin n → ℝ)), bandCut σ N (u x) * dot (a x (G x)) (Dφ x) := by
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  let D := fun x => N⁻¹ * bandEnergy a u G σ N x
  let L := fun x => dot (a x (G x)) (Dφ x)
  let W := T.v
  obtain ⟨v, hv, hvg⟩ := band_test P Ω hΩb p (by linarith) hσ hN W hφjet hφb
  obtain ⟨K, hLip⟩ := signedRamp_lip σ N
  have hb (t : ℝ) : ‖signedRamp σ N t‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using abs_signedRamp_le hσ N t
  have hvb : MemLp (v : SobolevSpace Ω p).value ⊤ ρ :=
    ((memLp_top_of_bound (hLip.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W : SobolevSpace Ω p).value)) 1
      (Eventually.of_forall fun x => hb ((W : SobolevSpace Ω p).value x))).mul hφb).ae_eq hv.symm
  obtain ⟨vt, hvt, hqe⟩ :=
    product_test_rep P Ω hΩb hΩc hΩL p hp hpn W v T.quasi_rep
      hφjet hφ hφb hLip hb hv
  obtain ⟨_, heq⟩ := T.test v hvb vt hvt
  have hRep : (fun x : X => vt x) =ᵐ[m.variation]
      fun x => signedRamp σ N (ut x) * φ x := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    refine Capacity.ae_of_qe_of_diffuse (by linarith) _ (carrier_measurable P Ω) T.diffuse
        (isPolar_mono ?_ hqe)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, fun he => hx (by simpa only [signedRamp_trunc hσ hN] using he)⟩
  have hIB : Integrable (fun x => φ x * D x) ρ :=
    hDi.bdd_mul hφ.aestronglyMeasurable hCΩ
  have hIL : Integrable (fun x => bandCut σ N (u x) * L x) ρ :=
    hInt.bdd_mul ((measurable_bandCut σ N).comp_aemeasurable hum).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using abs_bandCut_le hσ N (u x))
  have hId : (∫ x, φ x * D x ∂ρ) + (∫ x, bandCut σ N (u x) * L x ∂ρ) =
      (∫ᵛ x : X, φ x ∂<•(σ • m.restrict {x | 2 * N ≤ σ * ut x})) +
        ∫ᵛ x : X, bandCut σ N (ut x) * φ x ∂<•μd := by
    have hp := band_pairing (a := a) (u := u) (φ := φ) (G := G) (Dφ := Dφ)
      Ω ha0 hσ hN (W : SobolevSpace Ω p) (v : SobolevSpace Ω p) T.value_eq T.grad_eq hvg
    rw [← integral_add hIB hIL, ← integral_congr_ae hp, heq, VectorMeasure.integral_congr_ae hRep]
    apply integral_split_ramp _ _ (hutm.comp measurable_subtype_coe)
      (hφ.measurable.comp measurable_subtype_coe) hCX hσ hN
    exact hSub
  exact eq_sub_of_add_eq hId

private theorem smooth_band_limit {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u ut : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℝ → SignedMeasure ↥(P.carrier Ω)) (μd : SignedMeasure ↥(P.carrier Ω))
    (μc : FiniteMeasure ↥(P.carrier Ω)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ)))) (hutm : Measurable ut)
    (hFlux : Integrable (fun x => a x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hData : ∀ (k : ℝ) (hk : 0 < k), Nonempty (BandTruncation P Ω hΩb hΩL p a u ut G k hk (m k)))
    (hSub : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} = μd.restrict {x | |ut (x : Fin n → ℝ)| < k})
    (hβlim : ∀ ψ : ↥(P.carrier Ω) →ᵇ ℝ,
      Tendsto (fun N : ℝ => ∫ᵛ x, ψ x ∂<•(σ • (m (2 * N)).restrict {x | 2 * N ≤ σ * ut x}))
        atTop (𝓝 (∫ x, ψ x ∂(μc : Measure ↥(P.carrier Ω)))))
    (hDi : ∀ N : ℝ, Integrable (fun x => N⁻¹ * bandEnergy a u G σ N x)
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun N : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * (N⁻¹ * bandEnergy a u G σ N x))
      atTop (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(μc : Measure ↥(P.carrier Ω)))) := by
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  let Dφ := fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)
  let L := fun x => dot (a x (G x)) (Dφ x)
  obtain ⟨C, hC, hDC, hφb, hφjet⟩ := smooth_bounded_jet Ω hΩb p hφ
  have hCΩ : ∀ᵐ x ∂ρ, ‖φ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx using hC x (subset_closure hx)
  have hCX (x : X) : ‖φ x‖ ≤ C := hC x (carrier_subset_closure P Ω x.property)
  let ψ : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => φ x, hφ.continuous.comp continuous_subtype_val⟩ (C + C) (fun x y =>
      (dist_triangle (φ x) (0 : ℝ) (φ y)).trans (add_le_add
        (by simpa only [dist_zero_right] using hCX x)
        (by simpa only [dist_zero_left] using hCX y)))
  have hInt : Integrable L ρ := by
    unfold L dot
    refine integrable_finsetSum _ fun i _ => ?_
    refine ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hFlux).mul_bdd (c := C)
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (norm_le_pi_norm (Dφ x) i).trans (hDC x (subset_closure hx))
  have hA := tendsto_vintegral_bandCut μd (hutm.comp measurable_subtype_coe)
    (hφ.continuous.measurable.comp measurable_subtype_coe) hCX hσ
  have hL := tendsto_integral_bandCut hum hInt hσ
  have hLim := ((hβlim ψ).add hA).sub hL
  simp only [add_zero, sub_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hk : 0 < 2 * N := by positivity
  obtain ⟨T⟩ := hData (2 * N) hk
  exact (smooth_band_identity P Ω hΩb hΩc hΩL p hp hpn (m (2 * N)) μd hσ hN
    ha0 hum hutm T (hSub _ hk) hφ.continuous hφjet hφb hCΩ hCX hInt (hDi N)).symm

open Classical in
/-- `Tcor#band-limit`: under (T),
the finite-height band densities give nonnegative finite measures, and for each sign their
integrals against every bounded continuous test converge to the corresponding concentrated part. -/
theorem Tcor.band_limit {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (u : (Fin n → ℝ) → ℝ)
    (hT : HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    (ut : (Fin n → ℝ) → ℝ) (hutm : Measurable ut)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (μ : SignedMeasure ↥(P.carrier Ω))
    (hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm) :
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let b := fun (N : ℝ) =>
        {y | N < σ * u y ∧ σ * u y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y))
      (∀ N : ℝ, 0 < N →
        Integrable (b N) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ b N x) ∧
      ∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        (∀ N : ℝ, 0 < N → Integrable (fun x => b N x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
          (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
        Tendsto (fun N : ℝ => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), b N x *
            (if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0))
          atTop (𝓝 (∫ y, φ y ∂((if σ = 1 then μp else μm : FiniteMeasure ↥(P.carrier Ω)) :
            Measure ↥(P.carrier Ω)))) := by
  intro σ hσ
  let X := ↥(P.carrier Ω)
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  let μc := if σ = 1 then μp else μm
  let b := bandEnergy a u G σ
  let D := fun (N : ℝ) x => N⁻¹ * b N x
  obtain ⟨hu, M₀, hT⟩ := hT
  obtain ⟨⟨m, hm⟩, hmProps, _⟩ :=
    eq_T_eq P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT
  obtain ⟨_, H, _, _, hH, hHflux, _, mstar, _, _, hstar, _⟩ :=
    lem_trunc P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT m hm
  obtain ⟨hSub, _⟩ := hstar ut hutm hut
  have hexcess := no_excessp P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0
    u hu M₀ hT m hm ut hutm hut G hG mstar hSub μ hμ
  have hdiff := hexcess.1 μd μp μm hdec
  have hB := hexcess.2.2.1 μd μp μm hdec
  have hβlim (ψ : X →ᵇ ℝ) :
      Tendsto (fun N : ℝ => ∫ᵛ x, ψ x ∂<•(σ • (m (2 * N)).restrict {x | 2 * N ≤ σ * ut x}))
        atTop (𝓝 (∫ x, ψ x ∂(μc : Measure X))) := by
    have h2 : Tendsto (fun N : ℝ => 2 * N) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num)
    rcases hσ with rfl | rfl
    · simpa only [Function.comp_def, one_mul, one_smul, μc, ite_eq_left rfl] using (hB.1 ψ).comp h2
    · have hset (N : ℝ) : {x : X | 2 * N ≤ (-1 : ℝ) * ut x} = {x : X | ut x ≤ -(2 * N)} := by
        ext x
        simp only [mem_ofPred_eq, neg_mul, one_mul, le_neg]
      have hμc : μc = μm := ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)
      rw [hμc]
      refine ((hB.2 ψ).comp h2).congr fun N => ?_
      dsimp only [Function.comp_def]
      have hneg : (-1 : ℝ) • (m (2 * N)).restrict {x : X | 2 * N ≤ (-1 : ℝ) * ut x} =
          -((m (2 * N)).restrict {x : X | ut x ≤ -(2 * N)}) := by
        rw [hset]
        exact neg_one_smul ℝ ((m (2 * N)).restrict {x : X | ut x ≤ -(2 * N)})
      rw [hneg]
  have hGH : G =ᵐ[ρ] H := by
    have hh (j : ℕ) : ∀ᵐ x ∂ρ, |u x| < (j : ℝ) + 1 → G x = H x := by
      have hj : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨W, hW, _⟩ := hT ((j : ℝ) + 1) hj
      filter_upwards [(hG _ hj W hW).symm.trans (hH _ hj W hW)] with x he hx
      simpa only [ite_eq_left hx] using he
    filter_upwards [ae_all_iff.2 hh] with x hx
    obtain ⟨j, hj⟩ := exists_nat_gt |u x|
    exact hx j (by linarith)
  have hn : (1 : ℝ) < n := by linarith
  have hq : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) :=
    (lt_div_iff₀ (sub_pos.2 hn)).2 (by linarith)
  have hFlux : Integrable (fun x => a x (G x)) ρ := by
    have hI : MemLp (fun x => a x (H x)) 1 ρ := by
      simpa only [ENNReal.ofReal_one] using hHflux 1 le_rfl hq
    exact (memLp_one_iff_integrable.1 hI).congr (hGH.symm.mono fun x hx => congrArg (a x) hx)
  have hcoerc := (eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a ha hgrowth ha0).1
  have hData (k : ℝ) (hk : 0 < k) : Nonempty (BandTruncation P Ω hΩb hΩL p a u ut G k hk (m k))
      := by
    obtain ⟨W, hW, _⟩ := hT k hk
    obtain ⟨_, _, _, _, hmdiff, htest⟩ := hmProps m hm k hk
    exact ⟨⟨W, hW, hG k hk W hW, hut k hk W hW, hmdiff, fun v hv vt hvt =>
      let ht := htest W hW v hv vt hvt
      ⟨ht.1, ht.2.2⟩⟩⟩
  have hSub' (k : ℝ) (hk : 0 < k) :
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} = μd.restrict {x | |ut (x : Fin n → ℝ)| < k}
          := by
    rw [hdiff]
    exact hSub k hk
  have hB0 (N : ℝ) : ∀ᵐ x ∂ρ, 0 ≤ b N x := by
    filter_upwards [hcoerc] with x hx
    unfold b bandEnergy
    by_cases h : x ∈ {y | N < σ * u y ∧ σ * u y < 2 * N}
    · rw [indicator_of_mem h]
      exact (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx _)
    · rw [indicator_of_notMem h]
  have hBint (N : ℝ) (hN : 0 < N) : Integrable (b N) ρ := by
    obtain ⟨T⟩ := hData (2 * N) (by positivity)
    exact finite_band hσ hN T hu.aemeasurable
  have hBzero (N : ℝ) (hN : N ≤ 0) : b N = 0 := by
    funext x
    unfold b bandEnergy
    rw [indicator_of_notMem]
    · rfl
    · rintro ⟨hl, hh⟩
      linarith
  have hD0 (N : ℝ) : ∀ᵐ x ∂ρ, 0 ≤ D N x := by
    by_cases hN : 0 < N
    · exact (hB0 N).mono fun _ hb => mul_nonneg (inv_nonneg.2 hN.le) hb
    · simp [D, hBzero N (le_of_not_gt hN)]
  have hDi (N : ℝ) : Integrable (D N) ρ := by
    by_cases hN : 0 < N
    · exact (hBint N hN).const_mul _
    · simp [D, hBzero N (le_of_not_gt hN)]
  have hSmooth := smooth_band_limit P Ω hΩb hΩc hΩL p hp hpn a u ut G m μd μc hσ
    ha0 hu.aemeasurable hutm hFlux hData hSub' hβlim hDi
  change (∀ N : ℝ, 0 < N → Integrable (b N) ρ ∧ ∀ᵐ x ∂ρ, 0 ≤ b N x) ∧ _
  refine ⟨fun N hN => ⟨hBint N hN, hB0 N⟩, fun φ => ⟨?_, ?_⟩⟩
  · intro N hN
    let f : (Fin n → ℝ) → ℝ := fun x => if hx : x ∈ P.carrier Ω then φ ⟨x, hx⟩ else 0
    have he : f = Function.extend (Subtype.val : X → (Fin n → ℝ)) φ (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ P.carrier Ω
      · change (if h : x ∈ P.carrier Ω then φ ⟨x, h⟩ else 0) = _
        rw [dite_eq_left hx]
        exact (Subtype.val_injective.extend_apply φ (fun _ => 0) ⟨x, hx⟩).symm
      · rw [Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.property)]
        simp [f, hx]
    have hf : Measurable f := by
      rw [he]
      exact (MeasurableEmbedding.subtype_coe (carrier_measurable P Ω)).measurable_extend
        φ.continuous.measurable measurable_const
    refine (hBint N hN).mul_bdd hf.aestronglyMeasurable (c := ‖φ‖) (Eventually.of_forall fun x
        => ?_)
    by_cases hx : x ∈ P.carrier Ω
    · simpa only [f, dite_eq_left hx] using φ.norm_coe_le_norm ⟨x, hx⟩
    · simp [hx]
  · have hNarrow := band_narrow P Ω hΩb D μc hDi hD0 hSmooth φ
    refine hNarrow.congr fun N => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

end PLaplace.Paper

end
