/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.BiorthogonalAdmissible
public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.CellTransport
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.KernelLimit
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Threshold
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import LeanPool.KPZDirectedLandscape.Fredholm.Limit.Dominated
import LeanPool.KPZDirectedLandscape.TASEP.Gap.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# M2b from M2a: NQR Theorem 5.1 as the low-density limit of the TASEP formula

The lattice Fredholm determinants of the host's `bfps_gap`, at time `κt`, from the low-density data
and at thresholds `κt + √κ a`, converge to the determinant of NQR's biorthogonal kernel
(`tendsto_detOneSub_biorthogonalKernel`): the cells of the allowed sites are cut out of the fixed
space `{z ≤ a + 1}`, where `exists_ubKernel_envelope` dominates the series. With M2a
(`TasepGapTendstoRbm`, an input here) this gives M2b (`rbmGapBiorthogonal_of_tasepGapTendstoRbm`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit

universe u

/-- The low-density data in units of `√κ`. -/
theorem tendsto_tasepLowDensityConfig (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i)
    (N : ℕ) {k : ℕ → ℕ} (hk : Tendsto (fun κ => Real.sqrt (k κ)) atTop atTop) (i : Fin N) :
    Tendsto (fun κ => ((tasepLowDensityConfig X0 hX0 N (k κ)).val i : ℝ) / Real.sqrt (k κ)) atTop
      (𝓝 (X0 (i + 1))) := by
  have h1 : Tendsto (fun κ => X0 (i + 1) - (1 + i) / Real.sqrt (k κ)) atTop (𝓝 (X0 (i + 1))) := by
    simpa using (tendsto_const_nhds (x := X0 (i + 1))).sub (hk.const_div_atTop (1 + (i : ℝ)))
  have hval (κ : ℕ) : ((tasepLowDensityConfig X0 hX0 N (k κ)).val i : ℝ) =
      (⌊Real.sqrt (k κ) * X0 (i + 1)⌋ : ℝ) - i := by
    simp [tasepLowDensityConfig]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hk.eventually_gt_atTop 0] with κ hκ
    rw [hval, le_div_iff₀ hκ, sub_mul, div_mul_cancel₀ _ hκ.ne']
    linarith [Int.lt_floor_add_one (Real.sqrt (k κ) * X0 (i + 1))]
  · filter_upwards [hk.eventually_gt_atTop 0] with κ hκ
    rw [hval, div_le_iff₀ hκ]
    linarith [Int.floor_le (Real.sqrt (k κ) * X0 (i + 1)), (Nat.cast_nonneg i.val : (0 : ℝ) ≤ _)]

private theorem stronglyMeasurable_conjugate_ubKernel {N m : ℕ} (t : ℝ) {r : ℝ} (hr : 0 < r)
    (y : TASEP.Config N) (labels : Fin m → Fin N) :
    StronglyMeasurable (Function.uncurry
      (Fredholm.conjugate (ubConj t hr labels) (ubKernel t r y labels))) := by
  have hcell := measurable_ubCell (m := m) r t
  have hK : Measurable fun z : (Fin m × ℝ) × (Fin m × ℝ) => ubKernel t r y labels z.1 z.2 := by
    have hg : Measurable fun w : (Fin m × ℤ) × (Fin m × ℤ) =>
        r * TASEP.biorthogonalKernel (r ^ 2 * t) y (labels w.1.1, w.1.2) (labels w.2.1, w.2.2) :=
      Measurable.of_discrete
    exact hg.comp ((hcell.comp measurable_fst).prodMk (hcell.comp measurable_snd))
  have hd : Measurable fun p : Fin m × ℝ => ((ubConj t hr labels p : ℝˣ) : ℝ) := by
    have hg : Measurable fun w : Fin m × ℤ => (2 : ℝ) ^ w.2 * r ^ (labels w.1).val :=
      Measurable.of_discrete
    have he : Measurable fun p : Fin m × ℝ => Real.exp (-ubWeight labels p.1 * p.2) :=
      Real.continuous_exp.measurable.comp (((Measurable.of_discrete :
        Measurable fun i : Fin m => -ubWeight labels i).comp measurable_fst).mul measurable_snd)
    exact (hg.comp hcell).mul he
  exact (((hd.comp measurable_fst).mul hK).mul (hd.comp measurable_snd).inv).stronglyMeasurable

/-- **Convergence of the Fredholm determinants.** The lattice determinants of `bfps_gap` for data
with `y_i/r → X₀(i + 1)` converge to the determinant of NQR's biorthogonal kernel. -/
theorem tendsto_detOneSub_biorthogonalKernel {N m : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (labels : Fin m → Fin N) (a : Fin m → ℝ)
    (hadm : ∀ κ, Fredholm.IsAdmissible (TASEP.gapMeasure (ubLevel (r κ) t a))
      fun u v : Fin m × ℤ =>
        TASEP.biorthogonalKernel (r κ ^ 2 * t) (y κ) (labels u.1, u.2) (labels v.1, v.2)) :
    Tendsto (fun κ => Fredholm.detOneSub (⟨_, hadm κ⟩ :
        Fredholm.Kernel ℝ (TASEP.gapMeasure (ubLevel (r κ) t a)))) atTop
      (𝓝 (Fredholm.detOneSub (⟨_, isAdmissible_rbmBiorthogonalKernel X0 ht
        (fun i => (labels i).val + 1) a⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a)))) := by
  have hr0 (κ : ℕ) : 0 < r κ := by linarith [hr1 κ]
  obtain ⟨A, B, hA, hB, hBm, hBi, hbd⟩ := exists_ubKernel_envelope X0 ht hr hr1 hr0 y hy labels
  set n : Fin m → ℕ := fun i => (labels i).val + 1
  set ν := rbmGapMeasure fun i => a i + 1
  let D : ℕ → Set (Fin m × ℝ) := fun κ => ubDomain (r κ) t a
  let D₀ : Set (Fin m × ℝ) := {p | p.2 ≤ a p.1}
  have hD (κ : ℕ) : MeasurableSet (D κ) := measurableSet_ubDomain _ _ _
  have hD₀ : MeasurableSet D₀ := measurableSet_rbmGapDomain a
  let Kκ : ℕ → Fin m × ℝ → Fin m × ℝ → ℝ := fun κ =>
    Fredholm.conjugate (ubConj t (hr0 κ) labels) (ubKernel t (r κ) (y κ) labels)
  let Kl : Fin m × ℝ → Fin m × ℝ → ℝ :=
    Fredholm.conjugate (ubLimitConj labels) (rbmBiorthogonalKernel X0 t n)
  have hAB : Integrable (fun p => A * B p) ν :=
    integrable_rbmGapMeasure_of_sections _ (hBm.const_mul A) fun i => (hBi i _).const_mul A
  have hcut {E : Set (Fin m × ℝ)} {K : Fin m × ℝ → Fin m × ℝ → ℝ}
      (hK : ∀ p q, ‖K p q‖ ≤ A * B q) (p q : Fin m × ℝ) : ‖tlCutKernel E K p q‖ ≤ A * B q := by
    by_cases h : p ∈ E ∧ q ∈ E
    · rw [tlCutKernel_of_mem _ h.1 h.2]
      exact hK p q
    · simp only [tlCutKernel, h, ite_false, norm_zero]
      exact mul_nonneg hA (hB q)
  have hlimK (p q : Fin m × ℝ) : Tendsto (fun κ => Kκ κ p q) atTop (𝓝 (Kl p q)) :=
    tendsto_conjugate_ubKernel X0 ht hr hr1 hr0 y hy labels p q
  have hKlm : StronglyMeasurable (Function.uncurry Kl) :=
    stronglyMeasurable_of_tendsto atTop
      (fun κ => stronglyMeasurable_conjugate_ubKernel t (hr0 κ) (y κ) labels)
      (tendsto_pi_nhds.mpr fun z => hlimK z.1 z.2)
  have hKlb (p q : Fin m × ℝ) : ‖Kl p q‖ ≤ A * B q :=
    le_of_tendsto (hlimK p q).norm (hbd.mono fun κ hκ => hκ p q)
  have hadm₀ : Fredholm.IsAdmissible ν (tlCutKernel D₀ Kl) :=
    Fredholm.isAdmissible_of_bound (stronglyMeasurable_tlCutKernel hD₀ hKlm) (fun _ => hA) hB hAB
      (hcut hKlb)
  let K₀ : Fredholm.Kernel ℝ ν := ⟨_, hadm₀⟩
  classical
  let Kf : ℕ → Fredholm.Kernel ℝ ν := fun κ =>
    if h : Fredholm.IsAdmissible ν (tlCutKernel (D κ) (Kκ κ)) then ⟨_, h⟩ else K₀
  have hev : ∀ᶠ κ in atTop, Fredholm.IsAdmissible ν (tlCutKernel (D κ) (Kκ κ)) :=
    hbd.mono fun κ hκ => Fredholm.isAdmissible_of_bound (stronglyMeasurable_tlCutKernel (hD κ)
      (stronglyMeasurable_conjugate_ubKernel t (hr0 κ) (y κ) labels)) (fun _ => hA) hB hAB (hcut hκ)
  have hKf : ∀ᶠ κ in atTop, (Kf κ).val = tlCutKernel (D κ) (Kκ κ) :=
    hev.mono fun κ hκ => by simp only [Kf, dite_eq_left hκ]
  have hmem (p : Fin m × ℝ) (hp : p.2 ≠ a p.1) : ∀ᶠ κ in atTop, (p ∈ D κ ↔ p ∈ D₀) := by
    rcases lt_or_gt_of_ne hp with h | h
    · refine Eventually.of_forall fun κ => iff_of_true ?_ h.le
      change (ubSite (r κ) t p.2 : ℝ) ≤ r κ ^ 2 * t + r κ * a p.1
      exact (Int.floor_le _).trans (by nlinarith [hr0 κ])
    · filter_upwards [(tendsto_ubSite hr t p.2).eventually_const_lt h] with κ hκ
      refine iff_of_false (fun hc => ?_) (not_le.mpr h)
      change (ubSite (r κ) t p.2 : ℝ) ≤ r κ ^ 2 * t + r κ * a p.1 at hc
      rw [lt_div_iff₀ (hr0 κ)] at hκ
      linarith
  have hnull : ∀ᵐ p ∂ν, p.2 ≠ a p.1 := by
    have hset : ∀ᵐ p ∂(Measure.count.prod volume : Measure (Fin m × ℝ)), p.2 ≠ a p.1 := by
      have hm : MeasurableSet {p : Fin m × ℝ | p.2 ≠ a p.1} :=
        (measurableSet_eq_fun measurable_snd
          ((Measurable.of_discrete : Measurable a).comp measurable_fst)).compl
      rw [Measure.ae_prod_iff_ae_ae hm]
      exact Eventually.of_forall fun i => Measure.ae_ne volume (a i)
    exact ae_restrict_of_ae hset
  have hdet := Fredholm.tendsto_detOneSub_of_bound (K := Kf) (K₀ := K₀)
    (s := {p | p.2 ≠ a p.1}) (fun _ => hA) hB hAB
    ((hbd.and hKf).mono fun κ hκ p q => by rw [hκ.2]; exact hcut hκ.1 p q) hnull
    (fun p hp q hq => by
      by_cases hpq : p ∈ D₀ ∧ q ∈ D₀
      · have h : K₀.val p q = Kl p q := tlCutKernel_of_mem _ hpq.1 hpq.2
        rw [h]
        refine (hlimK p q).congr' ?_
        filter_upwards [hKf, hmem p hp, hmem q hq] with κ h1 h2 h3
        rw [h1, tlCutKernel_of_mem _ (h2.mpr hpq.1) (h3.mpr hpq.2)]
      · have h : K₀.val p q = 0 := by
          change tlCutKernel D₀ Kl p q = 0
          simp only [tlCutKernel, hpq, ite_false]
        rw [h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hKf, hmem p hp, hmem q hq] with κ h1 h2 h3
        have h4 : ¬ (p ∈ D κ ∧ q ∈ D κ) := by rwa [h2, h3]
        rw [h1]
        simp only [tlCutKernel, h4, ite_false])
  have hright : Fredholm.detOneSub K₀ = Fredholm.detOneSub (⟨_,
      isAdmissible_rbmBiorthogonalKernel X0 ht n a⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a)) := by
    have hres : rbmGapMeasure a = ν.restrict D₀ :=
      rbmGapMeasure_eq_restrict fun i => by linarith
    unfold Fredholm.detOneSub Fredholm.term
    refine tsum_congr fun k => ?_
    congr 1
    change (∫ z, Fredholm.minor (tlCutKernel D₀ Kl) z ∂Fredholm.tupleMeasure ν k) = _
    rw [integral_minor_tlCutKernel_eq_restrict hD₀, ← hres]
    simp only [Kl, Fredholm.minor_conjugate]
  rw [hright] at hdet
  refine hdet.congr' (hev.mono fun κ hκ => ?_)
  obtain ⟨h, hcells⟩ := detOneSub_gapMeasure_eq_cells (hr1 κ) t a (hadm κ)
  refine Eq.trans ?_ hcells
  have hval : Kf κ = ⟨_, hκ⟩ := by simp only [Kf, dite_eq_left hκ]
  rw [hval, detOneSub_tlCutKernel_eq_restrict (hD κ) hκ
    ((Fredholm.isAdmissible_conjugate_iff _ _).2 h)]
  exact Fredholm.detOneSub_conjugate _
    (⟨_, h⟩ : Fredholm.Kernel ℝ ((rbmGapMeasure fun i => a i + 1).restrict (ubDomain (r κ) t a)))

/-- **M2b from M2a.** NQR Theorem 5.1, conditional only on the convergence of the TASEP gap
probabilities to those of RBM. -/
theorem rbmGapBiorthogonal_of_tasepGapTendstoRbm (hM2a : TasepGapTendstoRbm.{u}) :
    RbmGapBiorthogonal.{u} := by
  intro Ω _ μ _ W hW hind X0 hX0 t ht m n hn hn1 a
  refine ⟨isAdmissible_rbmBiorthogonalKernel X0 ht n a, ?_⟩
  obtain ⟨N, labels, rfl⟩ : ∃ (N : ℕ) (labels : Fin m → Fin N), n = fun i => (labels i).val + 1 :=
    ⟨∑ i, n i, fun i => ⟨n i - 1, by
      have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hn1 i
      omega⟩, funext fun i => by have := hn1 i; simp only; omega⟩
  have hmono : StrictMono labels := fun i j hij => Fin.lt_def.mpr (by
    have := hn hij
    simp only at this
    omega)
  have hlim := (hM2a μ W hW hind X0 hX0 ht labels hmono a).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun κ : ℕ => Real.sqrt ((κ + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hr1 (κ : ℕ) : 1 ≤ Real.sqrt ((κ + 1 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by push_cast; linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)])
  have hsq (κ : ℕ) : Real.sqrt ((κ + 1 : ℕ) : ℝ) ^ 2 = ((κ + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hgap (κ : ℕ) := TASEP.bfps_gap_nonneg
    ⟨Real.sqrt ((κ + 1 : ℕ) : ℝ) ^ 2 * t, by positivity⟩
    (tasepLowDensityConfig X0 hX0 N (κ + 1)) ⟨labels, hmono.injective⟩
    (ubLevel (Real.sqrt ((κ + 1 : ℕ) : ℝ)) t a)
  have hdet := tendsto_detOneSub_biorthogonalKernel X0 ht hr hr1
    (fun κ => tasepLowDensityConfig X0 hX0 N (κ + 1))
    (tendsto_tasepLowDensityConfig X0 hX0 N hr) labels a (fun κ => (hgap κ).choose)
  refine tendsto_nhds_unique hlim (hdet.congr fun κ => ?_)
  refine (hgap κ).choose_spec.symm.trans ?_
  simp only [Function.comp_apply, ubLevel, hsq, Function.Embedding.coeFn_mk]

end KPZIdentification.RBM.UniformBound

end
