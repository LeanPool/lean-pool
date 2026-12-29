/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.EpiLimit
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.VolterraTerm
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# M3: convergence of the rescaled RBM kernels to NQR's fixed point kernel

`nqrRbmKernelConvergence_holds` proves `NqrRbmKernelConvergence` (NQR Prop. 3.2 at kernel level).
The envelope on `{u ≤ −a}` is `C · e^{u'}` after conjugation by `e^{i u}` on the `i`-th line.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel
open KPZFixedPoint (positiveAtZero)

variable {m : ℕ}

/-- The conjugation `e^{i u}`. -/
private noncomputable def klConj (p : Fin m × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp ((p.1 : ℕ) * p.2)) (Real.exp_pos _).ne'

/-- The rates used for all rows and sites at once. -/
private theorem exists_klRate (t : Ioi (0 : ℝ)) (x : Fin m → ℝ) (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    ∃ c : ℝ, (m : ℝ) + 1 ≤ c ∧ (∀ i, 0 < t.val * c + (x i + p.1)) ∧
      ∀ j, ∀ q ∈ p :: L, 0 < t.val * c + (-x j - q.1) := by
  have hev (b : ℝ) : ∀ᶠ c : ℝ in atTop, 0 < t.val * c + b := by
    filter_upwards [eventually_gt_atTop (-b / t.val)] with c hc
    have := (div_lt_iff₀ t.property).mp hc
    linarith
  have h1 : ∀ᶠ c : ℝ in atTop, ∀ i, 0 < t.val * c + (x i + p.1) :=
    eventually_all.mpr fun i => hev _
  have h2 : ∀ᶠ c : ℝ in atTop, ∀ j, ∀ q ∈ p :: L, 0 < t.val * c + (-x j - q.1) :=
    eventually_all.mpr fun j =>
      (eventually_all_finite (List.finite_toSet (p :: L))).mpr fun q _ => hev _
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := ((h1.and h2).and (eventually_ge_atTop ((m : ℝ) + 1))).exists
  exact ⟨c, hc3, hc1, hc2⟩

private theorem kl_exp_le {k u b : ℝ} (hk : 0 ≤ k) (hu : u ≤ b) :
    Real.exp (k * u) ≤ Real.exp (k * b) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hk)

/-- The conjugated hitting term on the domain. -/
private theorem kl_hit_envelope {i j c C H u u' a a' : ℝ} (hi : 0 ≤ i) (hc : j + 1 ≤ c)
    (hc0 : 0 ≤ c) (hC : 0 ≤ C) (hu : u ≤ a) (hu' : u' ≤ a')
    (hH : |H| ≤ C * Real.exp (c * u) * Real.exp (c * u')) :
    Real.exp (i * u) * |H| * (Real.exp (j * u'))⁻¹ ≤
      C * Real.exp ((i + c) * a) * Real.exp ((c - j - 1) * a') * Real.exp u' := by
  have h1 := kl_exp_le (add_nonneg hi hc0) hu
  have h2 := kl_exp_le (show 0 ≤ c - j - 1 by linarith) hu'
  rw [← Real.exp_neg]
  calc _ ≤ Real.exp (i * u) * (C * Real.exp (c * u) * Real.exp (c * u')) *
        Real.exp (-(j * u')) := by gcongr
    _ = C * Real.exp ((i + c) * u) * Real.exp ((c - j - 1) * u') * Real.exp u' := by
        rw [show (i + c) * u = i * u + c * u by ring,
          show c * u' = (c - j - 1) * u' + u' + j * u' by ring]
        simp only [Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ _ := by gcongr

/-- The conjugated Volterra term on the domain. -/
private theorem kl_volterra_envelope {i j C V u u' a' : ℝ} (hi : 0 ≤ i) (hij : j + 1 ≤ i)
    (hC : 0 ≤ C) (hu' : u' ≤ a') (hV : |V| ≤ C * Real.exp (-i * |u - u'|)) :
    Real.exp (i * u) * |V| * (Real.exp (j * u'))⁻¹ ≤
      C * Real.exp ((i - j - 1) * a') * Real.exp u' := by
  have h2 := kl_exp_le (show 0 ≤ i - j - 1 by linarith) hu'
  rw [← Real.exp_neg]
  calc _ ≤ Real.exp (i * u) * (C * Real.exp (-i * |u - u'|)) * Real.exp (-(j * u')) := by gcongr
    _ = C * Real.exp (i * u + -i * |u - u'| + -(j * u')) := by
        simp only [Real.exp_add]
        ring
    _ ≤ C * Real.exp ((i - j - 1) * u' + u') := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        have := mul_le_mul_of_nonneg_left (le_abs_self (u - u')) hi
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        gcongr

/-- **M3** (NQR Prop. 3.2 at kernel level): for every one-sided finite wedge, the rescaled RBM
kernels for NQR's approximate narrow wedges converge to the KPZ fixed point kernel, with one
integrable rank-one envelope on `{u ≤ −a}`. -/
theorem nqrRbmKernelConvergence_holds : NqrRbmKernelConvergence := by
  intro m h hh t x hx a
  have ht : 0 < t.val := t.property
  obtain ⟨S, hS⟩ := exists_klSiteList_eq h
  set p₀ : ℝ × ℝ := klSite h (nqrRightmostSite h) with hp₀
  set L : List (ℝ × ℝ) := S.map (klSite h)
  have hL : (klSiteList h).map (klSite h) = p₀ :: L := by rw [hS, List.map_cons]
  have hp0 : p₀.1 = -nqrRightmostSite h := rfl
  have hs0 : nqrRightmostSite h ≤ 0 := hh ⟨_, h.sites.max'_mem h.nonempty⟩
  have hpair := pairwise_klSites h
  rw [hL] at hpair
  obtain ⟨c, hcm, hc₁, hc₂⟩ := exists_klRate t x p₀ L
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : 0 < c := by linarith
  have hB (j : Fin m) := klBlocks_wedge h hh t x j
  simp only [hL] at hB
  have hn (i : Fin m) : Tendsto (fun ε => klDelta ε ^ 2 *
      (nqrWedgeRows h t x ε i - t.val / klDelta ε ^ 3)) positiveAtZero
      (𝓝 (-2 * (x i + p₀.1))) := by
    have := tendsto_klWedgeRows h hh t x i
    rwa [sub_eq_add_neg (x i), ← hp0] at this
  have hn' (j : Fin m) : Tendsto (fun ε => klDelta ε ^ 2 *
      (nqrWedgeRows h t x ε j - t.val / klDelta ε ^ 3)) positiveAtZero
      (𝓝 (2 * (-x j - p₀.1))) := by
    have := hn j
    rwa [show -2 * (x j + p₀.1) = 2 * (-x j - p₀.1) by ring] at this
  have hO (i : Fin m) := tendsto_klWedgeRows_origin h hh t x i
  -- the bound for a pair of rows
  have hbound (i j : Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero, ∀ u ≤ -a i, ∀ u' ≤ -a j,
      Real.exp ((i : ℕ) * u) * |nqrRbmScaledKernel h t x ε (i, u) (j, u')| *
        (Real.exp ((j : ℕ) * u'))⁻¹ ≤ C * Real.exp u' := by
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hjm : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    obtain ⟨C, hC, hH⟩ := eventually_abs_klHitTerm_le (A := -a j) ht tendsto_klDelta hc hpair
      (hB j) (hn i) (hO i) (hn' j) (hO j) (hc₁ i) (hc₂ j)
    obtain ⟨E, hE, hV⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ ε in positiveAtZero, ∀ u, ∀ u' ≤ -a j,
        Real.exp ((i : ℕ) * u) * |klVolterra h t x ε (i, u) (j, u')| *
          (Real.exp ((j : ℕ) * u'))⁻¹ ≤ E * Real.exp u' := by
      by_cases hij : x j < x i
      · obtain ⟨E, hE, hV⟩ := eventually_klVolterra_le h hh t x i j hi0 hij
        have hji : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by
          exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp (hx.lt_iff_lt.mp hij))
        exact ⟨E * Real.exp (((i : ℕ) - (j : ℕ) - 1) * -a j), by positivity,
          hV.mono fun ε hε u u' hu' => kl_volterra_envelope hi0 hji hE hu' (hε u u')⟩
      · refine ⟨0, le_rfl, Eventually.of_forall fun ε u u' _ => ?_⟩
        rw [klVolterra_eq_zero h t x ε hij, abs_zero, mul_zero, zero_mul, zero_mul]
    refine ⟨C * Real.exp (((i : ℕ) + c) * -a i) * Real.exp ((c - (j : ℕ) - 1) * -a j) + E,
      by positivity, ?_⟩
    filter_upwards [hH, hV] with ε h1 h2 u hu u' hu'
    have h3 := kl_hit_envelope hi0 (show ((j : ℕ) : ℝ) + 1 ≤ c by linarith) hc.le hC hu hu'
      (h1 u u' hu')
    have h4 := h2 u u' hu'
    rw [nqrRbmScaledKernel_eq_terms, add_mul]
    refine le_trans ?_ (add_le_add h3 h4)
    rw [← add_mul, ← mul_add]
    gcongr
    exact abs_sub _ _
  choose C hC hCev using hbound
  set M : ℝ := ∑ i, ∑ j, C i j with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  have hCM (i j : Fin m) : C i j ≤ M :=
    (Finset.single_le_sum (f := C i) (fun j _ => hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))
  refine ⟨klConj, fun _ => M, fun q => Real.exp q.2, univ, fun _ => hM0,
    fun _ => (Real.exp_pos _).le, ?_, ?_, Eventually.of_forall fun _ => mem_univ _, ?_⟩
  · change Integrable _ (rbmGapMeasure fun i => -a i)
    exact integrable_rbmGapMeasure_of_sections _ (by fun_prop)
      fun i => (integrableOn_exp_Iic _).const_mul M
  · have hall : ∀ᶠ ε in positiveAtZero, ∀ i j, ∀ u ≤ -a i, ∀ u' ≤ -a j,
        Real.exp ((i : ℕ) * u) * |nqrRbmScaledKernel h t x ε (i, u) (j, u')| *
          (Real.exp ((j : ℕ) * u'))⁻¹ ≤ C i j * Real.exp u' :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hCev i j
    filter_upwards [hall] with ε hε
    constructor
    · have hd : Measurable fun p : Fin m × ℝ => Real.exp ((p.1 : ℕ) * p.2) :=
        (((Measurable.of_discrete : Measurable fun i : Fin m => ((i : ℕ) : ℝ)).comp
          measurable_fst).mul measurable_snd).exp
      exact (((hd.comp measurable_fst).mul (measurable_nqrRbmScaledKernel h t x ε)).mul
        (hd.comp measurable_snd).inv).stronglyMeasurable
    · rintro ⟨i, u⟩ hu ⟨j, u'⟩ hu'
      have h1 := hε i j u hu u' hu'
      have h2 : ‖Fredholm.conjugate klConj (nqrRbmScaledKernel h t x ε) (i, u) (j, u')‖ =
          Real.exp ((i : ℕ) * u) * |nqrRbmScaledKernel h t x ε (i, u) (j, u')| *
            (Real.exp ((j : ℕ) * u'))⁻¹ := by
        simp only [Fredholm.conjugate, klConj, Units.val_mk0, norm_mul, norm_inv,
          Real.norm_eq_abs, Real.abs_exp]
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_right (hCM i j) (Real.exp_pos _).le)
  · rintro ⟨i, u⟩ _ ⟨j, u'⟩ _
    have hH := tendsto_klHitTerm t tendsto_klDelta hc hpair (hB j) (hn i) (hO i) (hn' j) (hO j)
      (hc₁ i) (hc₂ j) u u'
    rw [← integral_nqrAiryOp_mul_epi h hh t (x i) u (-x j) u' hL (by rw [hp0]; linarith)] at hH
    unfold nqrLimitKernel
    simp only [nqrRbmScaledKernel_eq_terms]
    refine hH.sub ?_
    by_cases hij : x j < x i
    · rw [dite_eq_left hij]
      exact tendsto_klVolterra h hh t x (p := (i, u)) (q := (j, u')) hij
    · rw [dite_eq_right hij]
      simp only [klVolterra_eq_zero h t x _ (p := (i, u)) (q := (j, u')) hij]
      exact tendsto_const_nhds

end KPZIdentification.RBM.KernelLimit

end
