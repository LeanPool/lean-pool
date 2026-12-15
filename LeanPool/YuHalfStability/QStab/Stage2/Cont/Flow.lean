/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Scalar
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cube

/-!
# Section 10.2 and Section 10.6: the noise flow, crossing lemma, and equality-case derivative bound

Contracts for `(M)` Section 10.2 (`refs/M/qstability_below_one_v6.txt`, l. 3414–3455) and the
one-sided derivative step of `(M)` Section 10.6 (l. 3808–3818; `(C)` l. 588–590), formulated
directly in the correlation parameter `ρ ∈ (0, 1)`:
* **Lemma 10.6** (l. 3420–3438):
  - `abs_T_lt_one`: for balanced Boolean `f` and `0 < ρ < 1`, `|T_ρ f(x)| < 1` for every `x`.
  - `mul_dT_eq_numOp`: `ρ · ∂_ρ T_ρ f = N(T_ρ f)`.
  - `hasDerivAt_T`, `hasDerivAt_E_D_T`, `hasDerivAt_deficit`: derivatives in `ρ` of `T_ρ f(x)`,
    `E D(T_ρ f)`, and the deficit `δ(ρ) = E D(T_ρ f) - D(ρ)`, with
    `δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ`.
* **Lemma 10.7** (`crossing_lemma`, l. 3440–3453): if `0 < ρ_1 < ρ_0 < 1`, `δ(ρ_0) ≥ 0`, and
  `δ(ρ_1) < 0`, there is `ρ ∈ (ρ_1, ρ_0]` with `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`.
* **Section 10.6 equality derivative step** (`eq_case_energy_le`, l. 3808–3818): if `δ ≥ 0` on
  `[ρ_a, ρ_b]` and `δ(ρ_1) = 0` at `ρ_1 ∈ [ρ_a, ρ_b)`, then `E(T_{ρ_1} f) ≤ K(ρ_1)`.
-/

@[expose] public section

namespace QStab.Cont

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relation between the `ρ`-derivative `dT` and the number operator `numOp` (`(M)` (10.2), l.
3296):
`ρ · (∂_ρ T_ρ f)(x) = N(T_ρ f)(x)`. -/
theorem mul_dT_eq_numOp (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ρ * dT ρ f x = numOp (T ρ f) x := by
  unfold dT numOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T]
  by_cases h0 : S.card = 0
  · simp [h0]
  · have h1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hpow : ρ * ρ ^ (S.card - 1) = ρ ^ S.card := by
      conv_rhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    calc ρ * (↑S.card * ρ ^ (S.card - 1) * fc f S * chi S x)
        = ↑S.card * (ρ * ρ ^ (S.card - 1)) * fc f S * chi S x := by ring
      _ = ↑S.card * (ρ ^ S.card * fc f S) * chi S x := by rw [hpow]; ring

/-- `ρ ↦ T_ρ f(x)` is a polynomial in `ρ` with derivative `dT ρ f x` (`(M)` Lemma 10.6 bullet 2, l.
3425). -/
theorem hasDerivAt_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    HasDerivAt (fun r => T r f x) (dT ρ f x) ρ := by
  have heq : (fun r => T r f x) = fun r => ∑ S : Finset ι, r ^ S.card * fc f S * chi S x := by
    funext r
    exact T_eq_sum_fc r f x
  rw [heq]
  unfold dT
  have hd : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      HasDerivAt (fun r : ℝ => r ^ S.card * fc f S * chi S x)
        ((S.card : ℝ) * ρ ^ (S.card - 1) * fc f S * chi S x) ρ := by
    intro S _
    exact ((hasDerivAt_pow S.card ρ).mul_const (fc f S)).mul_const (chi S x)
  rw [← Finset.sum_fn]
  exact HasDerivAt.sum hd

/-- `(d/dρ) E D(T_ρ f) = -E(T_ρ f) / ρ` for balanced Boolean `f` and `ρ ∈ (0, 1)`
(`(M)` Lemma 10.6 bullet 3, l. 3427).

Proof plan: differentiate term-by-term over the finite cube using `hasDerivAt_D (abs_T_lt_one ...)`
and `hasDerivAt_T`, then rewrite `E[φ(T_ρ f) dT_ρ f] = E[φ(T_ρ f) N(T_ρ f)] / ρ = E(T_ρ f) / ρ`
via `mul_dT_eq_numOp` and `energy_eq_E_phi_numOp`. -/
theorem hasDerivAt_E_D_T {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => E (fun x => Spec.D (T r f x))) (-energy (T ρ f) / ρ) ρ := by
  have hρne : ρ ≠ 0 := hρ.1.ne'
  have hd_pt : ∀ x ∈ (Finset.univ : Finset (ι → Bool)),
      HasDerivAt (fun r => Spec.D (T r f x)) (-phi (T ρ f x) * dT ρ f x) ρ := by
    intro x _
    exact HasDerivAt.comp (h₂ := Spec.D) ρ
      (hasDerivAt_D (abs_T_lt_one hB hbal hρ x)) (hasDerivAt_T ρ f x)
  have hd_sum : HasDerivAt (fun r => (∑ x : ι → Bool, Spec.D (T r f x)) / 2 ^ Fintype.card ι)
      ((∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x) / 2 ^ Fintype.card ι) ρ := by
    have h1 := (HasDerivAt.sum hd_pt).div_const ((2 : ℝ) ^ Fintype.card ι)
    simpa only [Finset.sum_apply] using h1
  have hval : (∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x) / 2 ^ Fintype.card ι =
      -energy (T ρ f) / ρ := by
    rw [energy_eq_E_phi_numOp]
    unfold E
    have h2 : ∑ x : ι → Bool, phi (T ρ f x) * numOp (T ρ f) x =
        ρ * ∑ x : ι → Bool, phi (T ρ f x) * dT ρ f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_dT_eq_numOp ρ f x]
      ring
    have h3 : ∑ x : ι → Bool, -phi (T ρ f x) * dT ρ f x =
        -(∑ x : ι → Bool, phi (T ρ f x) * dT ρ f x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2, h3]
    field_simp [hρne]
  rw [← hval]
  exact hd_sum

/-- Derivative of the deficit `δ(ρ) = E D(T_ρ f) - D(ρ)` for `ρ ∈ (0, 1)`:
`δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ` (`(M)` Lemma 10.6, l. 3427–3431, 3452). -/
theorem hasDerivAt_deficit {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => E (fun x => Spec.D (T r f x)) - Spec.D r)
      (-(energy (T ρ f) - K ρ) / ρ) ρ := by
  have h1 := hasDerivAt_E_D_T hB hbal hρ
  have h2 := hasDerivAt_D (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
  have hρne : ρ ≠ 0 := hρ.1.ne'
  have heq : -(energy (T ρ f) - K ρ) / ρ = -energy (T ρ f) / ρ - -phi ρ := by
    unfold K
    field_simp
    ring
  rw [heq]
  exact h1.sub h2

private lemma continuous_D : Continuous Spec.D := by
  unfold Spec.D
  exact Real.continuous_sqrt.comp
    (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))

private lemma continuous_T (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    Continuous (fun r => T r f x) := by
  have heq : (fun r => T r f x) = fun r => ∑ S : Finset ι, r ^ S.card * fc f S * chi S x :=
    funext fun r => T_eq_sum_fc r f x
  rw [heq]
  exact continuous_finsetSum Finset.univ fun S _ =>
    ((continuous_id.pow S.card).mul continuous_const).mul continuous_const

/-- Continuity of `ρ ↦ E D(T_ρ f)` on `ℝ`. -/
theorem continuous_E_D_T (f : (ι → Bool) → ℝ) :
    Continuous (fun r => E (fun x => Spec.D (T r f x))) := by
  unfold E
  exact (continuous_finsetSum Finset.univ fun x _ =>
    continuous_D.comp (continuous_T f x)).div_const _

/-- `(M)` Lemma 10.7 (Crossing lemma, l. 3440–3453): if `0 < ρ_1 < ρ_0 < 1` and `f` is balanced
Boolean
with `E D(T_{ρ_0} f) ≥ D(ρ_0)` and `E D(T_{ρ_1} f) < D(ρ_1)`, then there exists `ρ ∈ (ρ_1, ρ_0]`
such that `E D(T_ρ f) = D(ρ)` and `E(T_ρ f) ≤ K(ρ)`.

Proof plan: let `δ(r) = E D(T_r f) - D(r)` and `ρ = sInf {r ∈ [ρ_1, ρ_0] | 0 ≤ δ(r)}`. By continuity
of `δ` (`continuous_E_D_T`) and `δ(ρ_1) < 0 ≤ δ(ρ_0)`, we have `ρ ∈ (ρ_1, ρ_0]`, `δ(ρ) = 0`, and
`δ(r) < 0` for `r ∈ [ρ_1, ρ)`. Thus the left difference quotients `(δ(r) - δ(ρ)) / (r - ρ)` are
positive on `[ρ_1, ρ)`, so `δ'(ρ) = -(E(T_ρ f) - K(ρ)) / ρ ≥ 0` by `hasDerivAt_deficit`. -/
theorem crossing_lemma {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ1 ρ0 : ℝ} (hρ1 : 0 < ρ1) (h10 : ρ1 < ρ0) (hρ0 : ρ0 < 1)
    (hge : Spec.D ρ0 ≤ E (fun x => Spec.D (T ρ0 f x)))
    (hlt : E (fun x => Spec.D (T ρ1 f x)) < Spec.D ρ1) :
    ∃ ρ ∈ Ioc ρ1 ρ0, E (fun x => Spec.D (T ρ f x)) = Spec.D ρ ∧ energy (T ρ f) ≤ K ρ := by
  let δ : ℝ → ℝ := fun r => E (fun x => Spec.D (T r f x)) - Spec.D r
  let S : Set ℝ := Icc ρ1 ρ0 ∩ {r | 0 ≤ δ r}
  have hcont_δ : Continuous δ := (continuous_E_D_T f).sub continuous_D
  have hclosed_S : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont_δ)
  have hne_S : S.Nonempty := ⟨ρ0, ⟨h10.le, le_rfl⟩, sub_nonneg.mpr hge⟩
  have hbdd_S : BddBelow S := bddBelow_Icc.mono Set.inter_subset_left
  set ρ := sInf S
  have hρ_mem : ρ ∈ S := hclosed_S.csInf_mem hne_S hbdd_S
  have hρ_Icc : ρ ∈ Icc ρ1 ρ0 := hρ_mem.1
  have hδρ_nonneg : 0 ≤ δ ρ := hρ_mem.2
  have hδ1_neg : δ ρ1 < 0 := sub_neg.mpr hlt
  have hρ_gt : ρ1 < ρ := by
    rcases eq_or_lt_of_le hρ_Icc.1 with h_eq | h_lt
    · exfalso
      rw [← h_eq] at hδρ_nonneg
      linarith
    · exact h_lt
  have hδ_neg_left : ∀ r ∈ Ioo ρ1 ρ, δ r < 0 := by
    intro r hr
    have hr_not_S : r ∉ S := fun hrs => by linarith [csInf_le hbdd_S hrs, hr.2]
    have hr_Icc : r ∈ Icc ρ1 ρ0 := ⟨hr.1.le, hr.2.le.trans hρ_Icc.2⟩
    by_contra! h_nn
    exact hr_not_S ⟨hr_Icc, h_nn⟩
  have hδρ_le : δ ρ ≤ 0 := by
    have htend : Filter.Tendsto δ (nhdsWithin ρ (Iio ρ)) (nhds (δ ρ)) :=
      hcont_δ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in nhdsWithin ρ (Iio ρ), δ r ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hρ_gt] with r hr
      exact (hδ_neg_left r hr).le
    exact le_of_tendsto htend hev
  have hδρ_zero : δ ρ = 0 := le_antisymm hδρ_le hδρ_nonneg
  have hρ_Ioo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ1.trans hρ_gt, hρ_Icc.2.trans_lt hρ0⟩
  have hd : HasDerivAt δ (-(energy (T ρ f) - K ρ) / ρ) ρ :=
    hasDerivAt_deficit hB hbal hρ_Ioo
  have hslope_tend : Filter.Tendsto (slope δ ρ) (nhdsWithin ρ (Iio ρ))
      (nhds (-(energy (T ρ f) - K ρ) / ρ)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hslope_ev : ∀ᶠ r in nhdsWithin ρ (Iio ρ), 0 ≤ slope δ ρ r := by
    filter_upwards [Ioo_mem_nhdsLT hρ_gt] with r hr
    rw [slope_def_field]
    have hnum : δ r - δ ρ ≤ 0 := by linarith [hδ_neg_left r hr]
    have hden : r - ρ ≤ 0 := by linarith [hr.2]
    exact div_nonneg_of_nonpos hnum hden
  have hderiv_nn : 0 ≤ -(energy (T ρ f) - K ρ) / ρ :=
    ge_of_tendsto hslope_tend hslope_ev
  have hρ_pos : 0 < ρ := hρ_Ioo.1
  have henergy : energy (T ρ f) ≤ K ρ := by
    have := mul_nonneg hderiv_nn hρ_pos.le
    rw [div_mul_cancel₀ _ hρ_pos.ne'] at this
    linarith
  exact ⟨ρ, ⟨hρ_gt, hρ_Icc.2⟩, sub_eq_zero.mp hδρ_zero, henergy⟩

/-- `(M)` Section 10.6 equality-case derivative step (l. 3808–3818; `(C)` l. 589–590):
if `0 < ρ_a`, `ρ_b < 1`, `E D(T_r f) ≥ D(r)` for all `r ∈ [ρ_a, ρ_b]`, and equality holds at
`ρ_1 ∈ [ρ_a, ρ_b)`, then `E(T_{ρ_1} f) ≤ K(ρ_1)`.

Proof plan: for `r ∈ (ρ_1, ρ_b]`, the right difference quotient `(δ(r) - δ(ρ_1)) / (r - ρ_1)` of
`δ(r) = E D(T_r f) - D(r)` is nonnegative. Passing to the limit `r → ρ_1+` via `hasDerivAt_deficit`
gives `-(E(T_{ρ_1} f) - K(ρ_1)) / ρ_1 ≥ 0`, hence `E(T_{ρ_1} f) ≤ K(ρ_1)`. -/
theorem eq_case_energy_le {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρa ρb ρ1 : ℝ} (hρa : 0 < ρa) (hρb : ρb < 1) (hρ1 : ρ1 ∈ Ico ρa ρb)
    (hineq : ∀ r ∈ Icc ρa ρb, Spec.D r ≤ E (fun x => Spec.D (T r f x)))
    (heq : E (fun x => Spec.D (T ρ1 f x)) = Spec.D ρ1) :
    energy (T ρ1 f) ≤ K ρ1 := by
  let δ : ℝ → ℝ := fun r => E (fun x => Spec.D (T r f x)) - Spec.D r
  have hρ1_Ioo : ρ1 ∈ Ioo (0 : ℝ) 1 := ⟨hρa.trans_le hρ1.1, hρ1.2.trans hρb⟩
  have hd : HasDerivAt δ (-(energy (T ρ1 f) - K ρ1) / ρ1) ρ1 :=
    hasDerivAt_deficit hB hbal hρ1_Ioo
  have hslope_tend : Filter.Tendsto (slope δ ρ1) (nhdsWithin ρ1 (Ioi ρ1))
      (nhds (-(energy (T ρ1 f) - K ρ1) / ρ1)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hδ1_zero : δ ρ1 = 0 := sub_eq_zero.mpr heq
  have hslope_ev : ∀ᶠ r in nhdsWithin ρ1 (Ioi ρ1), 0 ≤ slope δ ρ1 r := by
    filter_upwards [Ioo_mem_nhdsGT hρ1.2] with r hr
    rw [slope_def_field]
    have hr_Icc : r ∈ Icc ρa ρb := ⟨hρ1.1.trans hr.1.le, hr.2.le⟩
    have hnum : 0 ≤ δ r - δ ρ1 := by
      have : 0 ≤ δ r := sub_nonneg.mpr (hineq r hr_Icc)
      linarith
    have hden : 0 ≤ r - ρ1 := by linarith [hr.1]
    exact div_nonneg hnum hden
  have hderiv_nn : 0 ≤ -(energy (T ρ1 f) - K ρ1) / ρ1 :=
    ge_of_tendsto hslope_tend hslope_ev
  have hρ1_pos : 0 < ρ1 := hρ1_Ioo.1
  have := mul_nonneg hderiv_nn hρ1_pos.le
  rw [div_mul_cancel₀ _ hρ1_pos.ne'] at this
  linarith

end QStab.Cont
