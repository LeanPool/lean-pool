/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Product.Global
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation

/-! # Defsol: Compact Test -/

public section

open Filter MeasureTheory Set Topology

namespace PLaplace.Paper

private theorem eq_zero_off_cutoffs {f : ℝ → ℝ} (hf : Continuous f) {k : ℝ}
    (hs : tsupport f ⊆ Icc (-k) k) {t : ℝ} (ht : ¬ |t| < k) : f t = 0 := by
  have hopen : IsOpen (Function.support f) :=
    isClosed_singleton.isOpen_compl.preimage hf
  have hsub : Function.support f ⊆ Ioo (-k) k := by
    rw [← interior_Icc]
    exact hopen.subset_interior_iff.mpr (subset_closure.trans hs)
  by_contra ht₀
  exact ht (abs_lt.mpr (hsub ht₀))

private theorem truncation_grad_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) {k : ℝ} (hk : 0 < k) (v : SobolevSpace Ω p)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then G x else 0 := by
  have huLoc : MemSobolevLoc Ω 1 le_rfl u G :=
    ⟨fun _ _ hVΩ => P2_memLp_restrict hu.1 hVΩ,
      fun _ _ hVΩ => P2_memLp_restrict hu.2.1 hVΩ, hu.2.2⟩
  have hvLoc := memSobolevLoc_of_sobolevSpace Fact.out v
  have hvTrunc : MemSobolevLoc Ω p Fact.out (fun x => trunc k hk (u x))
      (fun x => WithLp.ofLp (v.grad x)) :=
    ⟨fun V hV hVΩ => (hvLoc.1 V hV hVΩ).ae_eq
        (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hv),
      hvLoc.2.1, hasWeakGradient_congr_ae hvLoc.2.2 hv (EventuallyEq.refl _ _)⟩
  exact weakGradient_ae_eq_of_memLpLoc hvTrunc (trunc_locJet le_rfl k hk huLoc)

/-- `defsol#compact-test`. The compact-value product is
a bounded Sobolev test, and its gradient vanishes off the strict value strip. The flux pairing
is integrable for every Sobolev element representing the product, including the tests in `V`
to which (R4) applies. -/
theorem defsol.compact_test {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    (htrunc : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (f : ℝ → ℝ) (hf : ∃ K, LipschitzWith K f) (η : SobolevSpace Ω p)
    (hη : MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (k : ℝ) (hk : 0 < k) (hs : tsupport f ⊆ Icc (-k) k) :
    (fun x => f (u x) * η.value x) = (fun x => f (trunc k hk (u x)) * η.value x) ∧
    (∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (u x) * η.value x) ∧
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∀ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (u x) * η.value x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k ≤ |u x| → WithLp.ofLp (w.grad x) = 0) ∧
      Integrable (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := by linarith
  have hs₁ : 1 < sStar n p hp hpn :=
    (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  obtain ⟨K, hLip⟩ := hf
  have hzero : ∀ t : ℝ, ¬ |t| < k → f t = 0 := fun _ =>
    eq_zero_off_cutoffs hLip.continuous hs
  have hright (t : ℝ) (ht : k ≤ t) : f t = f k := by
    rw [hzero t (not_lt.mpr (ht.trans (le_abs_self t))), hzero k (by simp [abs_of_pos hk])]
  have hleft (t : ℝ) (ht : t ≤ -k) : f t = f (-k) := by
    rw [hzero t (not_lt.mpr (by linarith [neg_le_abs t])), hzero (-k) (by simp [abs_of_pos hk])]
  have hcomp := comp_trunc_eq_of_constOutside hk hright hleft
  refine ⟨funext (fun x => by rw [hcomp]), ?_⟩
  obtain ⟨v, hv⟩ := htrunc k hk
  have hvg := truncation_grad_ae (hu 1 le_rfl hs₁) hk v hv
  have hbound := abs_le_of_lipschitz_constOutside hLip hk hright hleft
  have hfBounded : MemLp (f ∘ ⇑v.value) ⊤ μ :=
    memLp_top_of_bound (hLip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (|f 0| + K * k)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound (v.value x))
  have hfSob := lipschitz_comp_jet Fact.out (memSobolev_of_sobolevSpace v) hLip
    (hfBounded.mono_exponent le_top)
  obtain ⟨hprod, hprodBounded⟩ :=
    bounded_mul_jet Fact.out hfSob (memSobolev_of_sobolevSpace η) hfBounded hη
  obtain ⟨w₀, hw₀, hw₀g⟩ := exists_sobolev_of_memSobolev_fact hprod
  have hw₀val : w₀.value =ᵐ[μ] fun x => f (u x) * η.value x := by
    filter_upwards [hw₀, hv] with x hx hvx
    simpa only [Function.comp_apply, hvx, hcomp] using hx
  refine ⟨⟨w₀, hw₀val, hprodBounded.ae_eq hw₀.symm⟩, ?_⟩
  intro w hw
  have hwg := (sobolev_ofLp_grad_ae_eq (hw.trans hw₀val.symm)).trans hw₀g
  have hwzero : ∀ᵐ x ∂μ, k ≤ |u x| → WithLp.ofLp (w.grad x) = 0 := by
    filter_upwards [hwg, hv, hvg] with x hwgx hvx hvgx hx
    simp only [hwgx, Function.comp_apply, hvx, hcomp, hzero _ (not_lt.mpr hx),
      hvgx, ite_eq_right (not_lt.mpr hx), zero_smul, smul_zero, add_zero]
  refine ⟨hwzero, ?_⟩
  have hflux := memLp_flux hp₁ ha.1 ha.2
    (memLp_const (1 : ℝ) : MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1))) μ)
    (hgrowth.mono fun _ hx z => (hx z 0 0).1) (Lp.memLp v.grad)
  have hfluxCoord : MemLp (fun x => a x (WithLp.ofLp (v.grad x)))
      (ENNReal.ofReal (p / (p - 1))) μ :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hflux
  let : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  refine (integrable_dot hfluxCoord (memSobolev_of_sobolevSpace w).2.1).congr ?_
  filter_upwards [hvg, hwzero] with x hvx hwx
  by_cases hx : |u x| < k
  · rw [hvx, ite_eq_left hx]
  · simp [hwx (not_lt.mp hx), dot]

end PLaplace.Paper

end
