/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import LeanPool.SolaUnique.Library.Common.Sobolev.ConjugateExponent

/-!
# The closed weak-gradient graph

Uniqueness of weak gradients and completeness of `W^{1,r}(Ω)` and `W^{1,r}_0(Ω)`.

* `weakGradient_ae_eq`: two locally integrable fields with the same test integrals
  `∫_Ω Gᵢ φ = ∫_Ω Hᵢ φ` against every `φ ∈ C^∞_c(Ω)` agree a.e. in `Ω` (fundamental lemma of
  the calculus of variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* `W1_isClosed_sobolevSubmodule`: the weak-gradient graph is closed in
  `Lʳ(Ω) × Lʳ(Ω; ℝⁿ)` with the `r`-product norm. For `w = (u, G)` in the product the
  integrability clauses of `HasWeakGradient` hold automatically (Hölder against the test
  functions, which lie in every `Lᵖ`), so the graph is the intersection over coordinates `i` and
  tests `φ` of the sets `{∫_Ω u ∂ᵢφ = -∫_Ω Gᵢ φ}`, each the equalizer of two continuous maps
  (`ContinuousLinearMap.lpPairing` against the conjugate exponent).
* `completeSpace_w1p`, `completeSpace_w1pZero`: closed subspaces of the complete spaces
  `WithLp r (Lʳ × Lʳ)` and `W^{1,r}(Ω)`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Hölder: an `Lᴾ` function paired through a continuous bilinear form with a function in the
conjugate space gives an integrable function. -/
theorem W1_integrable_bilin {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ENNReal} [Fact (1 ≤ P)]
    (B : E →L[ℝ] ℝ →L[ℝ] ℝ) {g : α → ℝ} (hg : MemLp g P.conjExponent μ) (f : Lp E P μ) :
    Integrable (fun x => B (f x) (g x)) μ :=
  memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (Lp.memLp f) hg)

/-- Hölder: pairing with a fixed function in the conjugate space is continuous on `Lᴾ`. -/
theorem W1_continuous_integral_bilin {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ENNReal} [Fact (1 ≤ P)]
    (B : E →L[ℝ] ℝ →L[ℝ] ℝ) {g : α → ℝ} (hg : MemLp g P.conjExponent μ) :
    Continuous (fun f : Lp E P μ => ∫ x, B (f x) (g x) ∂μ) := by
  have : Fact (1 ≤ P.conjExponent) := ⟨one_le_conjExponent P⟩
  have h : (fun f : Lp E P μ => ∫ x, B (f x) (g x) ∂μ) =
      fun f => B.lpPairing μ P P.conjExponent f (hg.toLp g) := by
    funext f
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [h]
  exact (B.lpPairing μ P P.conjExponent).continuous.clm_apply continuous_const

/-- A locally integrable function on `U` times a continuous function with compact support in `U`
is integrable on `U`. -/
theorem W1_integrableOn_mul {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ U) : IntegrableOn (fun x => f x * g x) U volume := by
  have hK : IntegrableOn (fun x => f x * g x) (tsupport g) volume :=
    (hf.integrableOn_compact_subset hgs hgc).mul_continuousOn hg.continuousOn hgc
  refine (hK.integrable_of_forall_notMem_eq_zero fun x hx => ?_).integrableOn
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- A partial derivative of a smooth compactly supported function lies in every `Lᴾ`. -/
theorem W1_memLp_partial {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasureOnCompacts μ]
    {P : ENNReal} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin n) : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) P μ :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)

/-- The weak-gradient graph is closed in `Lʳ(Ω) × Lʳ(Ω; ℝⁿ)`: it is the intersection of the
zero sets of the continuous test pairings. -/
theorem W1_isClosed_sobolevSubmodule {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] :
    IsClosed (sobolevSubmodule Ω r : Set (WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))) := by
  have hset : (sobolevSubmodule Ω r : Set (WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))) =
      ⋂ (i : Fin n), ⋂ (φ : (Fin n → ℝ) → ℝ),
        ⋂ (_ : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ))),
        {w | ∫ x in (Ω : Set (Fin n → ℝ)), (WithLp.ofLp w).1 x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), (WithLp.ofLp w).2 x i * φ x} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    change HasWeakGradient Ω _ _ ↔ _
    constructor
    · intro h i φ hφ
      exact (h i φ hφ.1 hφ.2.1 hφ.2.2).2.2
    · intro h i φ hφ hc hs
      exact ⟨W1_integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) (W1_memLp_partial hφ hc i)
          (WithLp.ofLp w).1,
        W1_integrable_bilin ((ContinuousLinearMap.mul ℝ ℝ).comp (EuclideanSpace.proj i))
          (hφ.continuous.memLp_of_hasCompactSupport hc) (WithLp.ofLp w).2,
        h i φ ⟨hφ, hc, hs⟩⟩
  rw [hset]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_eq ?_ ?_
  · exact (W1_continuous_integral_bilin (ContinuousLinearMap.mul ℝ ℝ)
      (W1_memLp_partial hφ.1 hφ.2.1 i)).comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _))
  · exact ((W1_continuous_integral_bilin
      ((ContinuousLinearMap.mul ℝ ℝ).comp (EuclideanSpace.proj i))
      (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _))).neg

/-- Two locally integrable weak gradients of the same function on an open set agree a.e. there.
Core form: the premise `hTest` is the equality of the
two gradient test integrals, which the two weak-gradient identities with a common value give. -/
theorem weakGradient_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) (Ω : Set (Fin n → ℝ)) volume)
    (hH : ∀ i, LocallyIntegrableOn (fun x => H x i) (Ω : Set (Fin n → ℝ)) volume)
    (hTest : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      (∫ x in (Ω : Set (Fin n → ℝ)), G x i * φ x) =
        ∫ x in (Ω : Set (Fin n → ℝ)), H x i * φ x) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hΩ : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hi : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G x i = H x i := by
    intro i
    have hD : LocallyIntegrableOn (fun x => G x i - H x i) (Ω : Set (Fin n → ℝ)) volume :=
      (hG i).sub (hH i)
    have h0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hD (fun g hg hgc hgs => by
      have hIG := W1_integrableOn_mul (hG i) hg.continuous hgc hgs
      have hIH := W1_integrableOn_mul (hH i) hg.continuous hgc hgs
      calc ∫ x, g x • (G x i - H x i) =
            ∫ x in (Ω : Set (Fin n → ℝ)), (G x i * g x - H x i * g x) := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
            · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              simp only [smul_eq_mul]
              ring
            · intro x hx
              simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h))]
        _ = 0 := by rw [integral_sub hIG hIH, hTest i g hg hgc hgs, sub_self])
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [h0] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  filter_upwards [ae_all_iff.2 hi] with x hx
  funext i
  exact hx i

/-- `W^{1,r}(Ω)` is complete. -/
instance completeSpace_w1p {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] : CompleteSpace (SobolevSpace Ω r) := by
  have := W1_isClosed_sobolevSubmodule Ω r
  exact IsClosed.completeSpace_coe

/-- `W^{1,r}_0(Ω)` is complete in the inherited norm. -/
instance completeSpace_w1pZero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] : CompleteSpace (zeroTraceSubspace Ω r) := by
  exact IsClosed.completeSpace_coe (s := (zeroTraceSubspace Ω r : Set (SobolevSpace Ω r)))

end PLaplace

end
