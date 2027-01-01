/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Stepb1

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability

/-! # Localprop: Stepb3 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PLaplace.Paper

private theorem abs_cutoff_bound (N : ℝ) (hN : 0 < N) (t : ℝ) :
    |evenCutoffN N hN t| ≤ 1 := by
  have hb (s : ℝ) : 0 ≤ ramp N N hN s ∧ ramp N N hN s ≤ 1 :=
    ⟨by unfold ramp; positivity, min_le_left _ _⟩
  have hl := (ramp_spec N N hN).1
  unfold evenCutoffN evenCutoff
  rcases le_total t 0 with ht | ht
  · rw [hl _ (ht.trans hN.le), sub_zero, abs_of_nonneg (sub_nonneg.mpr (hb _).2)]
    exact sub_le_self _ (hb _).1
  · rw [hl _ (by linarith : -t ≤ N), sub_zero, abs_of_nonneg (sub_nonneg.mpr (hb _).2)]
    exact sub_le_self _ (hb _).1

private theorem slope_bound (N : ℝ) (hN : 0 < N) (s : ℝ)
    (hs : |s| ≠ N) (hs' : |s| ≠ 2 * N) :
    |deriv (evenCutoffN N hN) s| ≤
      if N < |s| ∧ |s| < 2 * N then 1 / N else 0 := by
  unfold evenCutoffN
  have h := evenCutoff_spec N N hN hN
  by_cases hl : |s| < N
  · have hd : HasDerivAt (evenCutoff N N hN hN) 0 s := by
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hl)] with t ht
      exact h.2.1 t ht.le
    rw [hd.deriv, abs_zero, ite_eq_right (fun ha => (not_lt_of_ge hl.le) ha.1)]
  by_cases hr : 2 * N < |s|
  · have hd : HasDerivAt (evenCutoff N N hN hN) 0 s := by
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hr)] with t ht
      exact h.2.2.1 t (by linarith)
    rw [hd.deriv, abs_zero, ite_eq_right (fun ha => (not_lt_of_ge hr.le) ha.2)]
  have ha : N < |s| ∧ |s| < 2 * N :=
    ⟨lt_of_le_of_ne (le_of_not_gt hl) hs.symm, lt_of_le_of_ne (le_of_not_gt hr) hs'⟩
  rw [ite_eq_left ha]
  rcases le_total 0 s with hσ | hσ
  · rw [abs_of_nonneg hσ] at ha
    rw [(h.2.2.2.1 _ ha.1 (by linarith [ha.2])).deriv, abs_neg,
      abs_of_nonneg (one_div_nonneg.mpr hN.le)]
  · rw [abs_of_nonpos hσ] at ha
    rw [(h.2.2.2.2 _ ha.1 (by linarith [ha.2])).deriv,
      abs_of_nonneg (one_div_nonneg.mpr hN.le)]

private theorem flux_power_bound {n : ℕ} {p q Λ : ℝ} (hp : 1 < p) (hq : q = p / (p - 1))
    (hΛ : 0 ≤ Λ) {a b S T : Fin n → ℝ}
    (ha : len a ≤ Λ * len S ^ (p - 1)) (hb : len b ≤ Λ * len T ^ (p - 1)) :
    len (a - b) ^ q ≤ (2 * Λ) ^ q * (len S ^ p + len T ^ p) := by
  have he : (p - 1) * q = p := by rw [hq]; field_simp
  have hqn : 0 ≤ q := by rw [hq]; positivity
  have hmax : len (a - b) ≤ 2 * Λ * max (len S) (len T) ^ (p - 1) := by
    have hS := Real.rpow_le_rpow (len_nonneg S) (le_max_left (len S) (len T)) (sub_nonneg.mpr hp.le)
    have hT := Real.rpow_le_rpow (len_nonneg T) (le_max_right (len S) (len T)) (sub_nonneg.mpr
        hp.le)
    have htri := len_sub_le a 0 b
    rw [sub_zero, zero_sub, len_neg] at htri
    linarith [mul_le_mul_of_nonneg_left hS hΛ, mul_le_mul_of_nonneg_left hT hΛ]
  calc
    _ ≤ (2 * Λ * max (len S) (len T) ^ (p - 1)) ^ q :=
      Real.rpow_le_rpow (len_nonneg _) hmax hqn
    _ = (2 * Λ) ^ q * max (len S) (len T) ^ p := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ((len_nonneg S).trans (le_max_left _
          _)) _),
        ← Real.rpow_mul ((len_nonneg S).trans (le_max_left _ _)), he]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      rcases le_total (len S) (len T) with hs | hs
      · rw [max_eq_right hs]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (len_nonneg _) _)
      · rw [max_eq_left hs]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (len_nonneg _) _)

private theorem band_term_holder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q N Aη CK : ℝ} (hpq : p.HolderConjugate q) (hN : 0 < N) (hAη : 0 ≤ Aη)
    {f g term : X → ℝ} (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (htm : AEStronglyMeasurable term μ)
    (hfE : Integrable (fun x => f x ^ q) μ ∧ (∫ x, f x ^ q ∂μ) ≤ CK * N)
    (hgE : Integrable (fun x => g x ^ p) μ)
    (hbterm : ∀ᵐ x ∂μ, |term x| ≤ (Aη * (1 / N)) * (f x * g x)) :
    Integrable term μ ∧
      |∫ x, term x ∂μ| ≤ Aη * CK ^ (1 / q) * (((1 / N) * ∫ x, g x ^ p ∂μ) ^ (1 / p)) := by
  have := hpq.symm.ennrealOfReal
  have hN' : 0 ≤ 1 / N := one_div_nonneg.mpr hN.le
  have hf : MemLp f (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hfm (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg, Real.norm_of_nonneg (hfn _)]
      using hfE.1
  have hg : MemLp g (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hgm (ENNReal.ofReal_pos.2 hpq.pos).ne'
      ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, Real.norm_of_nonneg (hgn _)] using hgE
  have hprod : Integrable (fun x => (Aη * (1 / N)) * (f x * g x)) μ :=
    (hf.integrable_mul hg).const_mul _
  have ht : Integrable term μ := hprod.mono' htm (by simpa only [Real.norm_eq_abs] using hbterm)
  refine ⟨ht, ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm (ae_of_all _ hfn) (ae_of_all _ hgn)
    (hf.smul_measure (c := ENNReal.ofReal (1 / N)) ENNReal.ofReal_ne_top)
    (hg.smul_measure (c := ENNReal.ofReal (1 / N)) ENNReal.ofReal_ne_top)
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hN', smul_eq_mul] at hh
  have hCKb : (1 / N) * (∫ x, f x ^ q ∂μ) ≤ CK := by
    have hbound := mul_le_mul_of_nonneg_left hfE.2 hN'
    rw [show (1 / N) * (CK * N) = CK by field_simp] at hbound
    exact hbound
  have hf0 : 0 ≤ ∫ x, f x ^ q ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hfn x) _
  have hg0 : 0 ≤ ∫ x, g x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hgn x) _
  calc
    _ ≤ ∫ x, |term x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (Aη * (1 / N)) * (f x * g x) ∂μ := integral_mono_ae ht.abs hprod hbterm
    _ = Aη * ((1 / N) * ∫ x, f x * g x ∂μ) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg hN' hf0) hCKb (one_div_nonneg.mpr hpq.symm.nonneg))
        (Real.rpow_nonneg (mul_nonneg hN' hg0) _))) hAη |>.trans_eq (by ring)

private theorem band_boundary_term_bound {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) (hpn : p < n)
    {v : Fin 2 → (Fin n → ℝ) → ℝ} {H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)}
    (i : Fin 2) (hv1 : MemSobolevLoc Q 1 le_rfl (v i) (H i))
    {K : Set (Fin n → ℝ)} (hKQ : K ⊆ Q)
    {k : ℝ} (hk : 0 < k) {η : (Fin n → ℝ) → ℝ} {Cη : ℝ}
    (hCη : ∀ x, |η x| ≤ |Cη|) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (N : Ici (1 : ℝ)) :
    let w := fun x => v 0 x - v 1 x
    let χ := fun (N : Ici (1 : ℝ)) => evenCutoffN N (zero_lt_one.trans_le N.property)
    let fN := fun (N : Ici (1 : ℝ)) x =>
      if |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N then len (F x) else 0
    let gN := fun (i : Fin 2) (N : Ici (1 : ℝ)) x =>
      if (N : ℝ) < |v i x| ∧ |v i x| < 2 * N then len (H i x) else 0
    let term := fun (N : Ici (1 : ℝ)) x =>
      η x * trunc k hk (w x) * deriv (χ N) (v i x) * χ N (v (1 - i) x) * dot (F x) (H i x)
    ∀ᵐ x ∂volume.restrict K, |term N x| ≤ (|Cη| * k * (1 / (N : ℝ))) * (fN N x * gN i N x) := by
  intro w χ fN gN term
  let μ := volume.restrict K
  let Aη := |Cη| * k
  have hAη : 0 ≤ Aη := mul_nonneg (abs_nonneg _) hk.le
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hKQ le_rfl
  have hfn (N : Ici (1 : ℝ)) (x) : 0 ≤ fN N x := by
    dsimp [fN]
    split_ifs <;> simp [len_nonneg]
  have hgn (i : Fin 2) (N : Ici (1 : ℝ)) (x) : 0 ≤ gN i N x := by
    dsimp [gN]
    split_ifs <;> simp [len_nonneg]
  have hχ0 (N : Ici (1 : ℝ)) (s : ℝ) (hs : 2 * N ≤ |s|) : χ N s = 0 :=
    (evenCutoff_spec N N (zero_lt_one.trans_le N.property) (zero_lt_one.trans_le N.property)).2.2.1
        s
      (by linarith)
  have hz := (lem_chain Q p hp hpn).1 (v i) (H i) hv1
    {(N : ℝ), -(N : ℝ), 2 * (N : ℝ), -(2 * (N : ℝ))}
    ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _ |>.measure_zero volume)
  have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
  filter_upwards [ae_mono hμ hz] with x hx
  by_cases he : |v i x| = (N : ℝ) ∨ |v i x| = 2 * N
  · have hG : H i x = 0 := hx (by
      rcases le_total 0 (v i x) with hh | hh
      · rw [abs_of_nonneg hh] at he
        rcases he with he | he <;> simp [he]
      · rw [abs_of_nonpos hh] at he
        rcases he with he | he
        · simp [show v i x = -(N : ℝ) by linarith]
        · simp [show v i x = -(2 * (N : ℝ)) by linarith])
    simp only [term, hG, show dot (F x) 0 = 0 by simp [dot], mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hAη (one_div_nonneg.mpr hN.le)) (mul_nonneg (hfn N x) (hgn i
        N x))
  have hder := slope_bound N hN (v i x) (fun hh => he (Or.inl hh)) (fun hh => he (Or.inr hh))
  by_cases hg : (N : ℝ) < |v i x| ∧ |v i x| < 2 * N
  · rw [ite_eq_left hg] at hder
    by_cases ho : |v (1 - i) x| < 2 * N
    · have hb : |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N := by
        fin_cases i
        · exact ⟨hg.2, ho⟩
        · exact ⟨ho, hg.2⟩
      simp only [term, fN, gN, ite_eq_left hb, ite_eq_left hg, abs_mul]
      have hηx : |η x| ≤ |Cη| := hCη x
      have hχx := abs_cutoff_bound N hN (v (1 - i) x)
      have ht := abs_trunc_le_height k hk (w x)
      have hle :
          |η x| * |trunc k hk (w x)| * |deriv (χ N) (v i x)| * |χ N (v (1 - i) x)| *
            |dot (F x) (H i x)| ≤
          |Cη| * k * (1 / (N : ℝ)) * 1 * (len (F x) * len (H i x)) := by
        refine mul_le_mul ?_ (abs_dot_le _ _) (abs_nonneg _) (by positivity)
        refine mul_le_mul ?_ hχx (abs_nonneg _) (by positivity)
        refine mul_le_mul ?_ hder (abs_nonneg _) (by positivity)
        exact mul_le_mul hηx ht (abs_nonneg _) (abs_nonneg _)
      simpa only [mul_one, Aη] using hle
    · have hzero := hχ0 N _ (le_of_not_gt ho)
      simp only [term, hzero, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hAη (one_div_nonneg.mpr hN.le)) (mul_nonneg (hfn N x) (hgn
          i N x))
  · rw [ite_eq_right hg] at hder
    have hh := abs_eq_zero.mp (le_antisymm hder (abs_nonneg _))
    have hh' : deriv (χ N) (v i x) = 0 := hh
    simp [term, hh', gN, hg]

/-- `localprop#stepb3`: the joint truncated flux energy is `O(N)`;
each differentiated cutoff produces an integrable term whose integral tends to zero by
Hölder's inequality and the corresponding single-band estimate. -/
theorem localprop.stepb3 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hpos : ∀ i j, (mSeq i j).neg = 0)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v : Fin 2 → (Fin n → ℝ) → ℝ) (H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (H i))
    (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ)
    (hη : ∃ C : ℝ≥0, LipschitzWith C η) (hηc : HasCompactSupport η) (hηQ : tsupport η ⊆ Q) :
    let K := tsupport η
    let B := fun (i : Fin 2) (N : Ici (1 : ℝ)) => K ∩ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N}
    (∀ i : Fin 2, (∀ N, IntegrableOn (fun x => len (H i x) ^ p) (B i N)) ∧
      Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in B i N, len (H i x) ^ p) atTop (𝓝 0)) →
    let F := fun x => b x (H 0 x) - b x (H 1 x)
    let w := fun x => v 0 x - v 1 x
    let χ := fun (N : Ici (1 : ℝ)) => evenCutoffN N (zero_lt_one.trans_le N.property)
    let Bjoint := fun (N : Ici (1 : ℝ)) =>
      K ∩ {x | |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N}
    (∃ CK : ℝ, 0 ≤ CK ∧ ∀ N : Ici (1 : ℝ),
      IntegrableOn (fun x => len (F x) ^ conjExponent n p hp hpn) (Bjoint N) ∧
      (∫ x in Bjoint N, len (F x) ^ conjExponent n p hp hpn) ≤ CK * (N : ℝ)) ∧
    ∀ i : Fin 2,
      let term := fun (N : Ici (1 : ℝ)) x =>
        η x * trunc k hk (w x) * deriv (χ N) (v i x) * χ N (v (1 - i) x) * dot (F x) (H i x)
      (∀ N, IntegrableOn (term N) (Q : Set (Fin n → ℝ))) ∧
      Tendsto (fun N => ∫ x in (Q : Set (Fin n → ℝ)), term N x) atTop (𝓝 0) := by
  classical
  intro K B hbands F w χ Bjoint
  let q := conjExponent n p hp hpn
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have := hpq.symm.ennrealOfReal
  let μ := volume.restrict K
  let fN := fun (N : Ici (1 : ℝ)) x => if |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N then len (F x) else 0
  let gN := fun (i : Fin 2) (N : Ici (1 : ℝ)) x =>
    if (N : ℝ) < |v i x| ∧ |v i x| < 2 * N then len (H i x) else 0
  have hv1 i := ((hv i).choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hvm (i : Fin 2) : AEStronglyMeasurable (v i) μ :=
    (memLp_of_isCompact (hv1 i).1 hηc hηQ).aestronglyMeasurable
  have hHm (i : Fin 2) : AEStronglyMeasurable (H i) μ :=
    (memLp_of_isCompact (hv1 i).2.1 hηc hηQ).aestronglyMeasurable
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hηQ le_rfl
  obtain ⟨ν, Λ, hb⟩ := hL.1
  have hFm : AEStronglyMeasurable F μ := by
    exact ((aestronglyMeasurable_caratheodory_comp hb.1
      (locallyIntegrableOn_of_memLpLoc (hv1 0).2.1).aestronglyMeasurable).mono_measure hμ).sub
      ((aestronglyMeasurable_caratheodory_comp hb.1
      (locallyIntegrableOn_of_memLpLoc (hv1 1).2.1).aestronglyMeasurable).mono_measure hμ)
  have hBf (N : Ici (1 : ℝ)) : NullMeasurableSet {x | |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N} μ :=
    (nullMeasurableSet_lt (continuous_abs.comp_aestronglyMeasurable (hvm 0)).aemeasurable
    aemeasurable_const).inter (nullMeasurableSet_lt
    (continuous_abs.comp_aestronglyMeasurable (hvm 1)).aemeasurable aemeasurable_const)
  have hBg (i : Fin 2) (N : Ici (1 : ℝ)) : NullMeasurableSet
    {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N} μ := (nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.comp_aestronglyMeasurable (hvm i)).aemeasurable).inter (nullMeasurableSet_lt
    (continuous_abs.comp_aestronglyMeasurable (hvm i)).aemeasurable aemeasurable_const)
  have hfn (N : Ici (1 : ℝ)) (x) : 0 ≤ fN N x := by
    dsimp [fN]
    split_ifs
    · exact len_nonneg _
    · exact le_rfl
  have hgn (i : Fin 2) (N : Ici (1 : ℝ)) (x) : 0 ≤ gN i N x := by
    dsimp [gN]
    split_ifs
    · exact len_nonneg _
    · exact le_rfl
  have hfm (N : Ici (1 : ℝ)) : AEStronglyMeasurable (fN N) μ := by
    refine ((continuous_len.comp_aestronglyMeasurable hFm).indicator₀ (hBf N)).congr
      (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ {x | |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N}
    · rw [indicator_of_mem h]; exact (ite_eq_left h).symm
    · rw [indicator_of_notMem h]; exact (ite_eq_right h).symm
  have hgm (i : Fin 2) (N : Ici (1 : ℝ)) : AEStronglyMeasurable (gN i N) μ := by
    refine ((continuous_len.comp_aestronglyMeasurable (hHm i)).indicator₀ (hBg i N)).congr
      (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N}
    · rw [indicator_of_mem h]; exact (ite_eq_left h).symm
    · rw [indicator_of_notMem h]; exact (ite_eq_right h).symm
  let J := fun (i : Fin 2) (N : Ici (1 : ℝ)) x => if |v i x| < 2 * N then H i x else 0
  have htrunc (i : Fin 2) := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos m hm
    i (v i) (H i) (hv i)).2.1 K hηc hηQ
  obtain ⟨C₀, _, hT₀⟩ := htrunc 0
  obtain ⟨C₁, _, hT₁⟩ := htrunc 1
  have hT (N : Ici (1 : ℝ)) :
      (Integrable (fun x => len (J 0 N x) ^ p) μ ∧ ∫ x, len (J 0 N x) ^ p ∂μ ≤ C₀ * (2 * N)) ∧
      (Integrable (fun x => len (J 1 N x) ^ p) μ ∧ ∫ x, len (J 1 N x) ^ p ∂μ ≤ C₁ * (2 * N)) := by
    have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    exact ⟨hT₀ _ (by positivity) _ (trunc_locJet le_rfl _ (by positivity) (hv1 0)),
      hT₁ _ (by positivity) _ (trunc_locJet le_rfl _ (by positivity) (hv1 1))⟩
  let c := (2 * Λ) ^ q
  let CK := c * (2 * (|C₀| + |C₁|))
  have hc : 0 ≤ c := Real.rpow_nonneg (by linarith [hb.2.2.2.1]) _
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  have hfE (N : Ici (1 : ℝ)) :
      Integrable (fun x => fN N x ^ q) μ ∧ ∫ x, fN N x ^ q ∂μ ≤ CK * (N : ℝ) := by
    have hdom : ∀ᵐ x ∂μ, fN N x ^ q ≤ c * (len (J 0 N x) ^ p + len (J 1 N x) ^ p) := by
      filter_upwards [ae_mono hμ hb.2.2.2.2] with x hx
      by_cases hw : |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N
      · simp only [fN, F, J, ite_eq_left hw, ite_eq_left hw.1, ite_eq_left hw.2]
        exact flux_power_bound (by linarith) rfl (by linarith [hb.2.2.2.1])
          (hx (H 0 x) 0 0).1 (hx (H 1 x) 0 0).1
      · simp only [fN, ite_eq_right hw, Real.zero_rpow hpq.symm.pos.ne']
        exact mul_nonneg hc (add_nonneg (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg
            (len_nonneg _) _))
    have hg := (((hT N).1.1).add ((hT N).2.1)).const_mul c
    have hf := hg.mono' ((hfm N).aemeasurable.pow_const q).aestronglyMeasurable (by
      filter_upwards [hdom] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfn N x) _)]
      exact hx)
    refine ⟨hf, (integral_mono_ae hf hg hdom).trans ?_⟩
    rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add (hT N).1.1 (hT N).2.1]
    change c * _ ≤ c * (2 * (|C₀| + |C₁|)) * (N : ℝ)
    have hN : 0 ≤ 2 * (N : ℝ) := by have := show 1 ≤ (N : ℝ) from N.property; linarith
    rw [mul_assoc, show 2 * (|C₀| + |C₁|) * (N : ℝ) =
      |C₀| * (2 * (N : ℝ)) + |C₁| * (2 * (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((hT N).1.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN))
      ((hT N).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN))) hc
  have hband (N : Ici (1 : ℝ)) : IntegrableOn (fun x => len (F x) ^ q) (Bjoint N) ∧
      ∫ x in Bjoint N, len (F x) ^ q = ∫ x, fN N x ^ q ∂μ := by
    let S := {x | |v 0 x| < 2 * N ∧ |v 1 x| < 2 * N}
    have he : (fun x => fN N x ^ q) = S.indicator (fun x => len (F x) ^ q) := by
      funext x
      by_cases h : x ∈ S
      · rw [indicator_of_mem h]; exact congrArg (· ^ q) (ite_eq_left h)
      · rw [indicator_of_notMem h]
        change (if x ∈ S then len (F x) else 0) ^ q = 0
        rw [ite_eq_right h, Real.zero_rpow hpq.symm.pos.ne']
    refine ⟨?_, ?_⟩
    · have hI : Integrable _ (μ.restrict S) :=
        (integrable_indicator_iff₀ (hBf N)).1 (he ▸ (hfE N).1)
      change Integrable _ (volume.restrict (K ∩ S))
      rw [inter_comm, ← Measure.restrict_restrict₀ (hBf N)]
      exact hI
    · rw [he, integral_indicator₀ (hBf N), Measure.restrict_restrict₀ (hBf N)]
      exact congrArg (fun S : Set (Fin n → ℝ) => ∫ x in S, len (F x) ^ q) (inter_comm _ _)
  refine ⟨⟨CK, hCK, fun N => ⟨(hband N).1, (hband N).2.trans_le (hfE N).2⟩⟩, ?_⟩
  intro i term
  have hgE (N : Ici (1 : ℝ)) : Integrable (fun x => gN i N x ^ p) μ ∧
      ∫ x, gN i N x ^ p ∂μ = ∫ x in B i N, len (H i x) ^ p := by
    let S := {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N}
    have he : (fun x => gN i N x ^ p) = S.indicator (fun x => len (H i x) ^ p) := by
      funext x
      by_cases h : x ∈ S
      · rw [indicator_of_mem h]; exact congrArg (· ^ p) (ite_eq_left h)
      · rw [indicator_of_notMem h]
        change (if x ∈ S then len (H i x) else 0) ^ p = 0
        rw [ite_eq_right h, Real.zero_rpow hpq.pos.ne']
    rw [he, integral_indicator₀ (hBg i N)]
    have hrestr : μ.restrict S = volume.restrict (B i N) := by
      rw [Measure.restrict_restrict₀ (hBg i N)]
      exact congrArg (volume.restrict) (inter_comm _ _)
    refine ⟨(integrable_indicator_iff₀ (hBg i N)).2 ?_, by rw [hrestr]⟩
    change Integrable _ (μ.restrict S)
    rw [hrestr]
    exact (hbands i).1 N
  obtain ⟨Cη, hCη⟩ := hη.choose_spec.continuous.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  let Aη := |Cη| * k
  have hAη : 0 ≤ Aη := mul_nonneg (abs_nonneg _) hk.le
  have hbterm (N : Ici (1 : ℝ)) : ∀ᵐ x ∂μ,
      |term N x| ≤ (Aη * (1 / (N : ℝ))) * (fN N x * gN i N x) :=
    band_boundary_term_bound hp hpn i (hv1 i) hηQ hk
      (fun x => (hCη (mem_range_self x)).trans (le_abs_self _)) F N
  have hterm (N : Ici (1 : ℝ)) : Integrable (term N) μ ∧
      |∫ x, term N x ∂μ| ≤ Aη * CK ^ (1 / q) *
        (((1 / (N : ℝ)) * ∫ x in B i N, len (H i x) ^ p) ^ (1 / p)) := by
    have htm : AEStronglyMeasurable (term N) μ := by
      have hηm := hη.choose_spec.continuous.aestronglyMeasurable (μ := μ)
      have hwm := (hvm 0).sub (hvm 1)
      have htm := (continuous_trunc k hk).comp_aestronglyMeasurable hwm
      have hχm := (show Continuous (χ N) by unfold χ evenCutoffN evenCutoff ramp; fun_prop)
      have hdm := ((measurable_deriv (f := χ N)).comp_aemeasurable (hvm i).aemeasurable
        ).aestronglyMeasurable
      have hdot := continuous_dot.comp_aestronglyMeasurable (hFm.prodMk (hHm i))
      exact (((hηm.mul htm).mul hdm).mul (hχm.comp_aestronglyMeasurable (hvm (1 - i)))).mul hdot
    have h := band_term_holder hpq (zero_lt_one.trans_le N.property) hAη (hfn N) (hgn i N)
      (hfm N) (hgm i N) htm (hfE N) (hgE N).1 (hbterm N)
    rwa [(hgE N).2] at h
  have hvan (N : Ici (1 : ℝ)) (x) (hx : x ∉ K) : term N x = 0 := by
    simp [term, image_eq_zero_of_notMem_tsupport hx]
  have hcongr (N : Ici (1 : ℝ)) : ∫ x in (Q : Set (Fin n → ℝ)), term N x = ∫ x, term N x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hηQ
      (fun x hx => hvan N x hx.2)
  refine ⟨fun N => (show IntegrableOn (term N) K volume from (hterm N).1).of_forall_sdiff_eq_zero
    Q.isOpen.measurableSet (fun x hx => hvan N x hx.2), ?_⟩
  have hpow : Tendsto (fun N : Ici (1 : ℝ) =>
      ((1 / (N : ℝ)) * ∫ x in B i N, len (H i x) ^ p) ^ (1 / p)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (one_div_pos.mpr hpq.pos).ne'] using
      (hbands i).2.rpow_const (Or.inr (one_div_nonneg.mpr hpq.nonneg))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hpow.const_mul (Aη * CK ^ (1 / q)))
    (fun N => abs_nonneg _) (fun N => ?_)
  rw [hcongr]
  exact (hterm N).2

end PLaplace.Paper

end
