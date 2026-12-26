/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic

/-!
The analytic part of the Cohen–Hörmander sign-table lifting step.
The hypotheses concern endpoint values and the derivative.  Realization of a root
or of a desired interior sign is a conclusion, never a premise.

For unbounded cells polynomial properness supplies the actual infinite-end limit.
No extended-real endpoint is substituted into polynomial evaluation.
-/

@[expose] public section

open Set Filter Polynomial

namespace C149.QEIntervalGeometry

variable {f : ℝ → ℝ} {a b y : ℝ}

theorem sign_eq_of_rootFree {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hnz : ∀ x ∈ S, f x ≠ 0)
    {x z : ℝ} (hx : x ∈ S) (hz : z ∈ S) :
    SignType.sign (f x) = SignType.sign (f z) := by
  have hcross {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S)
      (hu0 : f u < 0) (hv0 : 0 < f v) : False := by
    obtain ⟨w, hw, hfw⟩ := hS.intermediate_value hu hv hf ⟨hu0.le, hv0.le⟩
    exact hnz w hw hfw
  rcases lt_trichotomy (f x) 0 with hxn | hxz | hxp
  · rcases lt_trichotomy (f z) 0 with hzn | hzz | hzp
    · simp [sign_neg hxn, sign_neg hzn]
    · exact (hnz z hz hzz).elim
    · exact (hcross hx hz hxn hzp).elim
  · exact (hnz x hx hxz).elim
  · rcases lt_trichotomy (f z) 0 with hzn | hzz | hzp
    · exact (hcross hz hx hzn hxp).elim
    · exact (hnz z hz hzz).elim
    · simp [sign_pos hxp, sign_pos hzp]

theorem polynomial_sign_eq_of_rootFree (p : ℝ[X]) {S : Set ℝ}
    (hS : IsPreconnected S) (hnz : ∀ x ∈ S, p ≠ 0 → p.eval x ≠ 0)
    {x z : ℝ} (hx : x ∈ S) (hz : z ∈ S) :
    SignType.sign (p.eval x) = SignType.sign (p.eval z) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact sign_eq_of_rootFree hS (Polynomial.continuous p).continuousOn
      (fun x hx => hnz x hx hp) hx hz

theorem sign_eq_sign_sub_of_strictMonoOn_zero {S : Set ℝ}
    (hm : StrictMonoOn f S) {x c : ℝ} (hx : x ∈ S) (hc : c ∈ S)
    (hfc : f c = 0) : SignType.sign (f x) = SignType.sign (x - c) := by
  rcases lt_trichotomy x c with h | rfl | h
  · have hf : f x < 0 := by simpa only [hfc] using hm hx hc h
    rw [sign_neg hf, sign_neg (sub_neg.mpr h)]
  · simp [hfc]
  · have hf : 0 < f x := by simpa only [hfc] using hm hc hx h
    rw [sign_pos hf, sign_pos (sub_pos.mpr h)]

theorem sign_eq_neg_sign_sub_of_strictAntiOn_zero {S : Set ℝ}
    (hm : StrictAntiOn f S) {x c : ℝ} (hx : x ∈ S) (hc : c ∈ S)
    (hfc : f c = 0) : SignType.sign (f x) = -SignType.sign (x - c) := by
  rcases lt_trichotomy x c with h | rfl | h
  · have hf : 0 < f x := by simpa only [hfc] using hm hx hc h
    rw [sign_pos hf, sign_neg (sub_neg.mpr h)]
    rfl
  · simp [hfc]
  · have hf : f x < 0 := by simpa only [hfc] using hm hc hx h
    rw [sign_neg hf, sign_pos (sub_pos.mpr h)]

theorem eq_of_zero_of_strictMonoOn {S : Set ℝ}
    (hm : StrictMonoOn f S) {x c : ℝ} (hx : x ∈ S) (hc : c ∈ S)
    (hfx : f x = 0) (hfc : f c = 0) : x = c :=
  hm.injOn hx hc (hfx.trans hfc.symm)

theorem eq_of_zero_of_strictAntiOn {S : Set ℝ}
    (hm : StrictAntiOn f S) {x c : ℝ} (hx : x ∈ S) (hc : c ∈ S)
    (hfx : f x = 0) (hfc : f c = 0) : x = c :=
  hm.injOn hx hc (hfx.trans hfc.symm)

theorem exists_Ioo_eq_iff_of_strictMono
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, f x = y) ↔ f a < y ∧ y < f b := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Ioo_of_strictMonoOn hab hm)
  simpa only [mem_image, mem_Ioo] using (Iff.of_eq h)

theorem exists_Ioo_eq_iff_of_strictAnti
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, f x = y) ↔ f b < y ∧ y < f a := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Ioo_of_strictAntiOn hab hm)
  simpa only [mem_image, mem_Ioo] using (Iff.of_eq h)

theorem exists_Ioo_neg_iff_of_strictMono
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, f x < 0) ↔ f a < 0 := by
  constructor
  · rintro ⟨x, hx, hneg⟩
    exact (hm ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1).trans hneg
  · intro hneg
    have habf := hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    obtain ⟨z, haz, hzb⟩ := exists_between (lt_min hneg habf)
    obtain ⟨x, hx, hfx⟩ := (exists_Ioo_eq_iff_of_strictMono hab.le hf hm).2
      ⟨haz, hzb.trans_le (min_le_right _ _)⟩
    exact ⟨x, hx, hfx.symm ▸ hzb.trans_le (min_le_left _ _)⟩

theorem exists_Ioo_pos_iff_of_strictMono
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, 0 < f x) ↔ 0 < f b := by
  constructor
  · rintro ⟨x, hx, hpos⟩
    exact hpos.trans (hm ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2)
  · intro hpos
    have habf := hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    obtain ⟨z, haz, hzb⟩ := exists_between (max_lt hpos habf)
    obtain ⟨x, hx, hfx⟩ := (exists_Ioo_eq_iff_of_strictMono hab.le hf hm).2
      ⟨(le_max_right _ _).trans_lt haz, hzb⟩
    exact ⟨x, hx, hfx.symm ▸ (le_max_left _ _).trans_lt haz⟩

theorem exists_Ioo_neg_iff_of_strictAnti
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, f x < 0) ↔ f b < 0 := by
  have h := exists_Ioo_pos_iff_of_strictMono hab hf.neg hm.neg
  simpa using h

theorem exists_Ioo_pos_iff_of_strictAnti
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) :
    (∃ x ∈ Ioo a b, 0 < f x) ↔ 0 < f a := by
  have h := exists_Ioo_neg_iff_of_strictMono hab hf.neg hm.neg
  simpa using h

theorem exists_Ioi_eq_iff_of_strictMono
    (hf : ContinuousOn f (Ici a)) (hm : StrictMonoOn f (Ici a))
    (htail : Tendsto f atTop atTop) :
    (∃ x ∈ Ioi a, f x = y) ↔ f a < y := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Ioi_of_strictMonoOn hm htail)
  simpa only [mem_image, mem_Ioi] using (Iff.of_eq h)

theorem exists_Ioi_eq_iff_of_strictAnti
    (hf : ContinuousOn f (Ici a)) (hm : StrictAntiOn f (Ici a))
    (htail : Tendsto f atTop atBot) :
    (∃ x ∈ Ioi a, f x = y) ↔ y < f a := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Ioi_of_strictAntiOn hm htail)
  simpa only [mem_image, mem_Iio] using (Iff.of_eq h)

theorem exists_Iio_eq_iff_of_strictMono
    (hf : ContinuousOn f (Iic b)) (hm : StrictMonoOn f (Iic b))
    (htail : Tendsto f atBot atBot) :
    (∃ x ∈ Iio b, f x = y) ↔ y < f b := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Iio_of_strictMonoOn hm htail)
  simpa only [mem_image, mem_Iio] using (Iff.of_eq h)

theorem exists_Iio_eq_iff_of_strictAnti
    (hf : ContinuousOn f (Iic b)) (hm : StrictAntiOn f (Iic b))
    (htail : Tendsto f atBot atTop) :
    (∃ x ∈ Iio b, f x = y) ↔ f b < y := by
  have h := congrArg (fun s : Set ℝ => y ∈ s)
    (hf.image_Iio_of_strictAntiOn hm htail)
  simpa only [mem_image, mem_Ioi] using (Iff.of_eq h)

/-! The next two elementary properness lemmas choose the correct real tail.
They use an actual absolute-value limit and an eventual finite bound. -/

theorem tendsto_atTop_of_abs_tendsto_and_bddBelow
    {l : Filter ℝ} (ha : Tendsto (fun x => |f x|) l atTop)
    (hbound : ∃ c, ∀ᶠ x in l, c ≤ f x) : Tendsto f l atTop := by
  rcases hbound with ⟨c, hc⟩
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [ha.eventually_ge_atTop (max z (-c) + 1), hc] with x hx hcx
  rcases le_total 0 (f x) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hx
    have := le_max_left z (-c)
    linarith
  · rw [abs_of_nonpos hneg] at hx
    have := le_max_right z (-c)
    linarith

theorem tendsto_atBot_of_abs_tendsto_and_bddAbove
    {l : Filter ℝ} (ha : Tendsto (fun x => |f x|) l atTop)
    (hbound : ∃ c, ∀ᶠ x in l, f x ≤ c) : Tendsto f l atBot := by
  rcases hbound with ⟨c, hc⟩
  refine tendsto_atBot.2 fun z => ?_
  filter_upwards [ha.eventually_ge_atTop (max (-z) c + 1), hc] with x hx hcx
  rcases le_total 0 (f x) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hx
    have := le_max_right (-z) c
    linarith
  · rw [abs_of_nonpos hneg] at hx
    have := le_max_left (-z) c
    linarith

variable (p : ℝ[X])

theorem polynomial_tendsto_atTop_of_monotoneOn_Ici
    (hdeg : 0 < p.degree) (hm : MonotoneOn p.eval (Ici a)) :
    Tendsto p.eval atTop atTop := by
  apply tendsto_atTop_of_abs_tendsto_and_bddBelow (p.abs_tendsto_atTop hdeg)
  refine ⟨p.eval a, ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  exact hm (show a ∈ Ici a from le_refl a) hx hx

theorem polynomial_tendsto_atBot_of_antitoneOn_Ici
    (hdeg : 0 < p.degree) (hm : AntitoneOn p.eval (Ici a)) :
    Tendsto p.eval atTop atBot := by
  apply tendsto_atBot_of_abs_tendsto_and_bddAbove (p.abs_tendsto_atTop hdeg)
  refine ⟨p.eval a, ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  exact hm (show a ∈ Ici a from le_refl a) hx hx

theorem polynomial_tendsto_atBot_of_monotoneOn_Iic
    (hdeg : 0 < p.degree) (hm : MonotoneOn p.eval (Iic b)) :
    Tendsto p.eval atBot atBot := by
  apply tendsto_atBot_of_abs_tendsto_and_bddAbove (p.abs_tendsto_atBot hdeg)
  refine ⟨p.eval b, ?_⟩
  filter_upwards [eventually_le_atBot b] with x hx
  exact hm hx (show b ∈ Iic b from le_refl b) hx

theorem polynomial_tendsto_atTop_of_antitoneOn_Iic
    (hdeg : 0 < p.degree) (hm : AntitoneOn p.eval (Iic b)) :
    Tendsto p.eval atBot atTop := by
  apply tendsto_atTop_of_abs_tendsto_and_bddBelow (p.abs_tendsto_atBot hdeg)
  refine ⟨p.eval b, ?_⟩
  filter_upwards [eventually_le_atBot b] with x hx
  exact hm hx (show b ∈ Iic b from le_refl b) hx

theorem strictMonoOn_eval_of_derivative_pos {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ x ∈ interior D, 0 < p.derivative.eval x) :
    StrictMonoOn p.eval D := by
  apply strictMonoOn_of_deriv_pos hD (Polynomial.continuous p).continuousOn
  simpa only [p.deriv] using hd

theorem strictAntiOn_eval_of_derivative_neg {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ x ∈ interior D, p.derivative.eval x < 0) :
    StrictAntiOn p.eval D := by
  apply strictAntiOn_of_deriv_neg hD (Polynomial.continuous p).continuousOn
  simpa only [p.deriv] using hd

theorem exists_Ioo_eq_iff_of_derivative_pos
    (hab : a ≤ b) (hd : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) :
    (∃ x ∈ Ioo a b, p.eval x = y) ↔ p.eval a < y ∧ y < p.eval b := by
  apply exists_Ioo_eq_iff_of_strictMono hab (Polynomial.continuous p).continuousOn
  apply strictMonoOn_eval_of_derivative_pos p (convex_Icc a b)
  simpa only [interior_Icc] using hd

theorem exists_Ioo_eq_iff_of_derivative_neg
    (hab : a ≤ b) (hd : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) :
    (∃ x ∈ Ioo a b, p.eval x = y) ↔ p.eval b < y ∧ y < p.eval a := by
  apply exists_Ioo_eq_iff_of_strictAnti hab (Polynomial.continuous p).continuousOn
  apply strictAntiOn_eval_of_derivative_neg p (convex_Icc a b)
  simpa only [interior_Icc] using hd

theorem exists_Ioo_sign_iff_of_derivative_pos
    (hab : a < b) (hd : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x)
    (s : SignType) :
    (∃ x ∈ Ioo a b, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => p.eval a < 0 ∧ 0 < p.eval b
      | .neg => p.eval a < 0
      | .pos => 0 < p.eval b := by
  have hm : StrictMonoOn p.eval (Icc a b) :=
    strictMonoOn_eval_of_derivative_pos p (convex_Icc a b) (by simpa using hd)
  cases s with
  | zero => simpa using exists_Ioo_eq_iff_of_derivative_pos p (y := 0) hab.le hd
  | neg => simpa [sign_eq_neg_one_iff] using
      exists_Ioo_neg_iff_of_strictMono hab (Polynomial.continuous p).continuousOn hm
  | pos => simpa [sign_eq_one_iff] using
      exists_Ioo_pos_iff_of_strictMono hab (Polynomial.continuous p).continuousOn hm

theorem exists_Ioo_sign_iff_of_derivative_neg
    (hab : a < b) (hd : ∀ x ∈ Ioo a b, p.derivative.eval x < 0)
    (s : SignType) :
    (∃ x ∈ Ioo a b, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => p.eval b < 0 ∧ 0 < p.eval a
      | .neg => p.eval b < 0
      | .pos => 0 < p.eval a := by
  have hm : StrictAntiOn p.eval (Icc a b) :=
    strictAntiOn_eval_of_derivative_neg p (convex_Icc a b) (by simpa using hd)
  cases s with
  | zero => simpa using exists_Ioo_eq_iff_of_derivative_neg p (y := 0) hab.le hd
  | neg => simpa [sign_eq_neg_one_iff] using
      exists_Ioo_neg_iff_of_strictAnti hab (Polynomial.continuous p).continuousOn hm
  | pos => simpa [sign_eq_one_iff] using
      exists_Ioo_pos_iff_of_strictAnti hab (Polynomial.continuous p).continuousOn hm

theorem degree_pos_of_derivative_eval_ne_zero {x : ℝ}
    (hd : p.derivative.eval x ≠ 0) : 0 < p.degree := by
  by_contra h
  have hc : p = C (p.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt h)
  exact hd (by rw [hc, derivative_C, eval_zero])

theorem exists_Ioi_eq_iff_of_derivative_pos
    (hd : ∀ x ∈ Ioi a, 0 < p.derivative.eval x) :
    (∃ x ∈ Ioi a, p.eval x = y) ↔ p.eval a < y := by
  have hm : StrictMonoOn p.eval (Ici a) :=
    strictMonoOn_eval_of_derivative_pos p (convex_Ici a) (by simpa using hd)
  have hdeg := degree_pos_of_derivative_eval_ne_zero p
    (hd (a + 1) (by simp)).ne'
  exact exists_Ioi_eq_iff_of_strictMono (Polynomial.continuous p).continuousOn hm
    (polynomial_tendsto_atTop_of_monotoneOn_Ici p hdeg hm.monotoneOn)

theorem exists_Ioi_eq_iff_of_derivative_neg
    (hd : ∀ x ∈ Ioi a, p.derivative.eval x < 0) :
    (∃ x ∈ Ioi a, p.eval x = y) ↔ y < p.eval a := by
  have hm : StrictAntiOn p.eval (Ici a) :=
    strictAntiOn_eval_of_derivative_neg p (convex_Ici a) (by simpa using hd)
  have hdeg := degree_pos_of_derivative_eval_ne_zero p
    (hd (a + 1) (by simp)).ne
  exact exists_Ioi_eq_iff_of_strictAnti (Polynomial.continuous p).continuousOn hm
    (polynomial_tendsto_atBot_of_antitoneOn_Ici p hdeg hm.antitoneOn)

theorem exists_Iio_eq_iff_of_derivative_pos
    (hd : ∀ x ∈ Iio b, 0 < p.derivative.eval x) :
    (∃ x ∈ Iio b, p.eval x = y) ↔ y < p.eval b := by
  have hm : StrictMonoOn p.eval (Iic b) :=
    strictMonoOn_eval_of_derivative_pos p (convex_Iic b) (by simpa using hd)
  have hdeg := degree_pos_of_derivative_eval_ne_zero p
    (hd (b - 1) (by simp)).ne'
  exact exists_Iio_eq_iff_of_strictMono (Polynomial.continuous p).continuousOn hm
    (polynomial_tendsto_atBot_of_monotoneOn_Iic p hdeg hm.monotoneOn)

theorem exists_Iio_eq_iff_of_derivative_neg
    (hd : ∀ x ∈ Iio b, p.derivative.eval x < 0) :
    (∃ x ∈ Iio b, p.eval x = y) ↔ p.eval b < y := by
  have hm : StrictAntiOn p.eval (Iic b) :=
    strictAntiOn_eval_of_derivative_neg p (convex_Iic b) (by simpa using hd)
  have hdeg := degree_pos_of_derivative_eval_ne_zero p
    (hd (b - 1) (by simp)).ne
  exact exists_Iio_eq_iff_of_strictAnti (Polynomial.continuous p).continuousOn hm
    (polynomial_tendsto_atTop_of_antitoneOn_Iic p hdeg hm.antitoneOn)

theorem surjective_eval_of_derivative_pos
    (hd : ∀ x, 0 < p.derivative.eval x) : Function.Surjective p.eval := by
  have hm : StrictMono p.eval := strictMono_of_hasDerivAt_pos p.hasDerivAt hd
  have hdeg := degree_pos_of_derivative_eval_ne_zero p (hd 0).ne'
  exact (Polynomial.continuous p).surjective
    (polynomial_tendsto_atTop_of_monotoneOn_Ici p (a := 0) hdeg (hm.monotone.monotoneOn _))
    (polynomial_tendsto_atBot_of_monotoneOn_Iic p (b := 0) hdeg (hm.monotone.monotoneOn _))

theorem surjective_eval_of_derivative_neg
    (hd : ∀ x, p.derivative.eval x < 0) : Function.Surjective p.eval := by
  have hm : StrictAnti p.eval := strictAnti_of_hasDerivAt_neg p.hasDerivAt hd
  have hdeg := degree_pos_of_derivative_eval_ne_zero p (hd 0).ne
  exact (Polynomial.continuous p).surjective'
    (polynomial_tendsto_atTop_of_antitoneOn_Iic p (b := 0) hdeg (hm.antitone.antitoneOn _))
    (polynomial_tendsto_atBot_of_antitoneOn_Ici p (a := 0) hdeg (hm.antitone.antitoneOn _))

theorem eval_eq_coeff_zero_of_derivative_eq_zero (hd : p.derivative = 0) (x : ℝ) :
    p.eval x = p.coeff 0 := by
  conv_lhs => rw [eq_C_of_derivative_eq_zero hd]
  simp

theorem exists_mem_eq_iff_of_derivative_eq_zero
    (hd : p.derivative = 0) {S : Set ℝ} (hS : S.Nonempty) :
    (∃ x ∈ S, p.eval x = y) ↔ p.coeff 0 = y := by
  simp only [eval_eq_coeff_zero_of_derivative_eq_zero p hd]
  exact ⟨fun h => h.choose_spec.2, fun h => ⟨hS.choose, hS.choose_spec, h⟩⟩

end C149.QEIntervalGeometry
