/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.BiorthogonalAdmissible
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Threshold
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# M2 from M2b and the kernel identity

`rbmGapHitting_of_biorthogonal`: NQR Thm 2.1 (`RbmGapHitting`, non-strict thresholds, hitting
kernel) follows from NQR Thm 5.1 (`RbmGapBiorthogonal`, strict thresholds, biorthogonal kernel)
and the pointwise kernel identity `RbmKernelIdentity` (the M2 assembly of the PK4 memo §3.3:
(i) the corrected (5.8) with `∂^{n_i}` (NQR-6), (ii) Prop 5.7 for `η ≠ X₀(1)`, (iii)–(iv) the
Hermite forms proved in `TasepLimit.Hermite`, (v) Fubini). `RbmKernelIdentity` is the statement
left to the assembly packet; this file proves everything else:

* the RBM positions are a.e. measurable functions of the environment;
* `P(X ≥ a) = lim_N P(X > a − 1/(N+1))` (continuity from above of `μ`);
* the biorthogonal determinant is left-continuous in `a` (`TasepLimit.Threshold`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape

universe u

/-- The kernel identity of the M2 assembly: for ordered data, NQR's biorthogonal kernel (5.1)
equals the hitting kernel (2.2) at every pair of points with rows `≥ 1`. -/
@[expose] def RbmKernelIdentity : Prop :=
  ∀ (X0 : ℕ → ℝ), (∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) → ∀ {t : ℝ}, 0 < t →
    ∀ p q : ℕ × ℝ, 1 ≤ p.1 → 1 ≤ q.1 →
      rbmBiorthogonalKernelAt X0 t p q = rbmHitKernelAt X0 t p q

theorem measurable_rbmPosition (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Measurable fun w : ℤ → C(ℝ, ℝ) => rbmPosition w X0 ht n := by
  unfold rbmPosition
  refine Measurable.iInf fun i => measurable_const.sub ?_
  unfold rbmLastPassage
  exact (PathLaws.DL.measurable_lastPassage_profiles _).comp
    (Measurable.of_eval fun j => measurable_pi_apply _)

theorem aemeasurable_rbmPosition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    AEMeasurable (fun ω => rbmPosition (fun j => W j ω) X0 ht n) μ :=
  (measurable_rbmPosition X0 ht n).comp_aemeasurable
    (AEMeasurable.of_eval fun j => (hW j).aemeasurable_and_zero_provider.1)

/-- Under M2b, the non-strict gap probabilities are the biorthogonal determinants. -/
theorem rbm_gap_le_of_biorthogonal (h2b : RbmGapBiorthogonal.{u}) {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (n : Fin m → ℕ) (hn : StrictMono n) (hn1 : ∀ i, 1 ≤ n i) (a : Fin m → ℝ) :
    μ.real {ω | ∀ i, a i ≤ rbmPosition (fun j => W j ω) X0 ht.le (n i)} =
      Fredholm.detOneSub (⟨rbmBiorthogonalKernel X0 t n,
        isAdmissible_rbmBiorthogonalKernel X0 ht n a⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a)) := by
  set X : Fin m → Ω → ℝ := fun i ω => rbmPosition (fun j => W j ω) X0 ht.le (n i)
  let S : ℕ → Set Ω := fun N => {ω | ∀ i, rbmThresholdSeq a N i < X i ω}
  have hS (N : ℕ) : μ.real (S N) = Fredholm.detOneSub (⟨rbmBiorthogonalKernel X0 t n,
      isAdmissible_rbmBiorthogonalKernel X0 ht n (rbmThresholdSeq a N)⟩ :
        Fredholm.Kernel ℝ (rbmGapMeasure (rbmThresholdSeq a N))) := by
    obtain ⟨h, hdet⟩ := h2b μ W hW hind X0 hX0 ht n hn hn1 (rbmThresholdSeq a N)
    exact hdet
  have hnull (N : ℕ) : NullMeasurableSet (S N) μ := by
    have : S N = ⋂ i, X i ⁻¹' Ioi (rbmThresholdSeq a N i) := by
      ext ω
      simp only [S, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
    rw [this]
    exact NullMeasurableSet.iInter fun i =>
      (aemeasurable_rbmPosition μ W hW X0 ht.le (n i)).nullMeasurable measurableSet_Ioi
  have hanti : Antitone S := by
    intro N M hNM ω hω i
    refine lt_of_le_of_lt ?_ (hω i)
    unfold rbmThresholdSeq
    have : 1 / ((M : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNM)
    linarith
  have hinter : (⋂ N, S N) = {ω | ∀ i, a i ≤ X i ω} := by
    ext ω
    simp only [S, mem_iInter, mem_ofPred_eq, rbmThresholdSeq]
    constructor
    · intro h i
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have := h N i
      linarith
    · intro h N i
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith [h i]
  have hlim := tendsto_measure_iInter_atTop hnull hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at hlim
  have hreal : Tendsto (fun N => μ.real (S N)) atTop
      (𝓝 (μ.real {ω | ∀ i, a i ≤ X i ω})) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
  simp only [hS] at hreal
  exact tendsto_nhds_unique hreal (tendsto_detOneSub_rbmBiorthogonal_threshold X0 ht n a)

/-- **M2 from M2b**: NQR Thm 2.1 follows from Thm 5.1 and the kernel identity. -/
theorem rbmGapHitting_of_biorthogonal (h2b : RbmGapBiorthogonal.{u})
    (hK : RbmKernelIdentity) : RbmGapHitting.{u} := by
  intro Ω _ μ _ W hW hind X0 hX0 t ht m n hn hn1 a
  have heq : rbmHitKernel X0 t n = rbmBiorthogonalKernel X0 t n := by
    funext u v
    exact (hK X0 hX0 ht (n u.1, u.2) (n v.1, v.2) (hn1 u.1) (hn1 v.1)).symm
  rw [heq]
  exact ⟨isAdmissible_rbmBiorthogonalKernel X0 ht n a,
    rbm_gap_le_of_biorthogonal h2b μ W hW hind X0 hX0 ht n hn hn1 a⟩

end KPZIdentification.RBM.TasepLimit

end
