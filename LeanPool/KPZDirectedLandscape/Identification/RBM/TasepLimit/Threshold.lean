/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.OnDomain
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.BiorthogonalAdmissible
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import LeanPool.KPZDirectedLandscape.Fredholm.Limit.Dominated
import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal

/-!
# Left-continuity of the biorthogonal determinant in the thresholds

`det(I − bar(χ)_b K bar(χ)_b)` for `b = a − 1/(N+1)` converges to `det(I − bar(χ)_a K bar(χ)_a)` as
`N → ∞`
(`tendsto_detOneSub_rbmBiorthogonal_threshold`). All determinants are written on the fixed space
`rbmGapMeasure a` with the kernel cut off outside `{z ≤ b}`; the common envelope of
`exists_rbmBiorthogonal_envelope` dominates them, and the cut-off kernels converge off the null
boundary `{z = a}`. This turns NQR's strict thresholds (Thm 5.1) into non-strict ones (Thm 2.1).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape

/-- The thresholds `a − 1/(N + 1)`. -/
@[expose] noncomputable def rbmThresholdSeq {m : ℕ} (a : Fin m → ℝ) (N : ℕ) : Fin m → ℝ :=
  fun i => a i - 1 / ((N : ℝ) + 1)

theorem rbmThresholdSeq_le {m : ℕ} (a : Fin m → ℝ) (N : ℕ) (i : Fin m) :
    rbmThresholdSeq a N i ≤ a i := by
  unfold rbmThresholdSeq
  have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

theorem rbmGapMeasure_eq_restrict {m : ℕ} {a b : Fin m → ℝ} (hba : ∀ i, b i ≤ a i) :
    rbmGapMeasure b = (rbmGapMeasure a).restrict {z | z.2 ≤ b z.1} := by
  unfold rbmGapMeasure
  rw [Measure.restrict_restrict (measurableSet_rbmGapDomain b)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨h, h.trans (hba z.1)⟩, fun h => h.1⟩

theorem minor_tlCutKernel_eq_indicator {X : Type*} (D : Set X) (K : X → X → ℝ) {k : ℕ}
    (z : Fin k → X) :
    Fredholm.minor (tlCutKernel D K) z = (univ.pi fun _ => D).indicator (Fredholm.minor K) z := by
  classical
  by_cases hz : z ∈ univ.pi fun _ => D
  · rw [indicator_of_mem hz]
    have hz' : ∀ i, z i ∈ D := fun i => hz i (mem_univ i)
    unfold Fredholm.minor
    congr 1
    ext i j
    simp only [Matrix.of_apply, tlCutKernel_of_mem K (hz' i) (hz' j)]
  · rw [indicator_of_notMem hz]
    obtain ⟨i, hi⟩ : ∃ i, z i ∉ D := by
      by_contra h
      exact hz fun i _ => not_not.mp (fun hi => h ⟨i, hi⟩)
    unfold Fredholm.minor
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.of_apply, tlCutKernel, hi, false_and, ite_false]

theorem integral_minor_tlCutKernel_eq_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {D : Set X} (hD : MeasurableSet D) (K : X → X → ℝ) (k : ℕ) :
    (∫ z, Fredholm.minor (tlCutKernel D K) z ∂Fredholm.tupleMeasure μ k) =
      ∫ z, Fredholm.minor K z ∂Fredholm.tupleMeasure (μ.restrict D) k := by
  simp_rw [minor_tlCutKernel_eq_indicator]
  rw [integral_indicator (MeasurableSet.univ_pi fun _ => hD)]
  unfold Fredholm.tupleMeasure
  rw [Measure.restrict_pi_pi]

theorem rbmGapMeasure_boundary_null {m : ℕ} (a : Fin m → ℝ) :
    rbmGapMeasure a {p | p.2 = a p.1} = 0 := by
  have hmeas : MeasurableSet {p : Fin m × ℝ | p.2 = a p.1} :=
    measurableSet_eq_fun measurable_snd ((Measurable.of_discrete : Measurable a).comp
      measurable_fst)
  refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans ?_)
  rw [Measure.prod_apply hmeas]
  have hslice (i : Fin m) : (volume : Measure ℝ) (Prod.mk i ⁻¹' {p | p.2 = a p.1}) = 0 := by
    have : Prod.mk i ⁻¹' {p : Fin m × ℝ | p.2 = a p.1} = {a i} := by
      ext u
      simp
    rw [this, Real.volume_singleton]
  simp only [hslice, MeasureTheory.lintegral_zero, le_refl]

theorem ae_lt_rbmGapMeasure {m : ℕ} (a : Fin m → ℝ) :
    ∀ᵐ p ∂rbmGapMeasure a, p.2 < a p.1 := by
  have h1 : ∀ᵐ p ∂rbmGapMeasure a, p ∈ {z : Fin m × ℝ | z.2 ≤ a z.1} :=
    ae_restrict_mem (measurableSet_rbmGapDomain a)
  have h2 := measure_eq_zero_iff_ae_notMem.mp (rbmGapMeasure_boundary_null a)
  filter_upwards [h1, h2] with p hp hp2
  exact lt_of_le_of_ne hp hp2

/-- Left-continuity in the thresholds of the biorthogonal Fredholm determinant. -/
theorem tendsto_detOneSub_rbmBiorthogonal_threshold (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {m : ℕ}
    (n : Fin m → ℕ) (a : Fin m → ℝ) :
    Tendsto (fun N : ℕ => Fredholm.detOneSub (⟨rbmBiorthogonalKernel X0 t n,
        isAdmissible_rbmBiorthogonalKernel X0 ht n (rbmThresholdSeq a N)⟩ :
          Fredholm.Kernel ℝ (rbmGapMeasure (rbmThresholdSeq a N)))) atTop
      (𝓝 (Fredholm.detOneSub (⟨rbmBiorthogonalKernel X0 t n,
        isAdmissible_rbmBiorthogonalKernel X0 ht n a⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a)))) := by
  classical
  obtain ⟨d, A, B, hmeas, hA, hB, hAB, hbd⟩ := exists_rbmBiorthogonal_envelope X0 ht n
  set K := rbmBiorthogonalKernel X0 t n
  set ν := rbmGapMeasure a
  set K' := Fredholm.conjugate d K
  let D : ℕ → Set (Fin m × ℝ) := fun N => {z | z.2 ≤ rbmThresholdSeq a N z.1}
  have hD (N : ℕ) : MeasurableSet (D N) := measurableSet_rbmGapDomain _
  have hcut (N : ℕ) (p q : Fin m × ℝ) : ‖tlCutKernel (D N) K' p q‖ ≤ A p * B q := by
    by_cases h : p ∈ D N ∧ q ∈ D N
    · rw [tlCutKernel_of_mem _ h.1 h.2]
      exact hbd p q
    · simp only [tlCutKernel, h, ite_false, norm_zero]
      exact mul_nonneg (hA p) (hB q)
  let Kf : ℕ → Fredholm.Kernel ℝ ν := fun N =>
    ⟨tlCutKernel (D N) K', Fredholm.isAdmissible_of_bound
      (stronglyMeasurable_tlCutKernel (hD N) hmeas) hA hB (hAB a) (hcut N)⟩
  let K₀ : Fredholm.Kernel ℝ ν :=
    ⟨K', (Fredholm.isAdmissible_conjugate_iff d K).2 (isAdmissible_rbmBiorthogonalKernel X0 ht n a)⟩
  have hdet := Fredholm.tendsto_detOneSub_of_bound (K := Kf) (K₀ := K₀)
    (s := {p | p.2 < a p.1}) hA hB (hAB a) (Eventually.of_forall fun N => hcut N)
    (ae_lt_rbmGapMeasure a) (fun p hp q hq => by
      have hev : ∀ᶠ N : ℕ in atTop, p ∈ D N ∧ q ∈ D N := by
        obtain ⟨Np, hNp⟩ := exists_nat_one_div_lt (sub_pos.mpr (show p.2 < a p.1 from hp))
        obtain ⟨Nq, hNq⟩ := exists_nat_one_div_lt (sub_pos.mpr (show q.2 < a q.1 from hq))
        filter_upwards [eventually_ge_atTop (max Np Nq)] with N hN
        have hmono (M : ℕ) (hM : M ≤ N) : 1 / ((N : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hM)
        refine ⟨?_, ?_⟩
        · change p.2 ≤ a p.1 - 1 / ((N : ℝ) + 1)
          linarith [hmono Np (le_of_max_le_left hN)]
        · change q.2 ≤ a q.1 - 1 / ((N : ℝ) + 1)
          linarith [hmono Nq (le_of_max_le_right hN)]
      exact tendsto_const_nhds.congr' (hev.mono fun N hN => by
        change K' p q = tlCutKernel (D N) K' p q
        rw [tlCutKernel_of_mem _ hN.1 hN.2]))
  have hleft (N : ℕ) : Fredholm.detOneSub (Kf N) = Fredholm.detOneSub (⟨K,
      isAdmissible_rbmBiorthogonalKernel X0 ht n (rbmThresholdSeq a N)⟩ :
        Fredholm.Kernel ℝ (rbmGapMeasure (rbmThresholdSeq a N))) := by
    unfold Fredholm.detOneSub Fredholm.term
    refine tsum_congr fun k => ?_
    congr 1
    change (∫ z, Fredholm.minor (tlCutKernel (D N) K') z ∂Fredholm.tupleMeasure ν k) = _
    rw [integral_minor_tlCutKernel_eq_restrict (hD N),
      ← rbmGapMeasure_eq_restrict (rbmThresholdSeq_le a N)]
    simp only [K', Fredholm.minor_conjugate]
  have hright : Fredholm.detOneSub K₀ = Fredholm.detOneSub (⟨K,
      isAdmissible_rbmBiorthogonalKernel X0 ht n a⟩ : Fredholm.Kernel ℝ ν) :=
    Fredholm.detOneSub_conjugate d ⟨K, isAdmissible_rbmBiorthogonalKernel X0 ht n a⟩
  rw [hright] at hdet
  simpa only [hleft] using hdet

end KPZIdentification.RBM.TasepLimit

end
