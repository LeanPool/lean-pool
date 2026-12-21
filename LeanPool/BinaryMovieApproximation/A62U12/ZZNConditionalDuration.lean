/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZMEmissionJoin

/-! The certified observable is a mark-conditioned duration, not a whole
stationary movie. For every mark its conditional density integrates to one,
pools identically to Exp(1), and its ordinary plus length-weighted L1 loss
admits dyadic tolerance selection. -/

@[expose] public section
noncomputable section
namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical MeasureTheory Set Real
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- Age density conditional on a given mark, normalized by that mark’s mass. -/
def density (p : M → ℝ) (r : ℝ → M → ℝ) (m : M) (t : ℝ) :=
  age t * r t m / p m
theorem conditional_mass {B J D g a} (G : Guarantees (M := M) B J D g a) (m : M) (hp :
    0 < target g m) :
    (∫ t : ℝ in Ioi 0,density (target g) (finalRow B J D g) m t)=1 := by
  unfold density; rw [integral_div,←div_self hp.ne']; congr 1; exact G.marginal_eq m
theorem conditional_pool {B J D g a} (G : Guarantees (M := M) B J D g a) (hp : ∀ m,
    0 < target g m) (t : ℝ) :
    (∑ m,target g m*density (target g) (finalRow B J D g) m t)=age t := by
  have eq m : target g m*density (target g) (finalRow B J D g) m t=age t*finalRow B J D g t m := by
    unfold density; field_simp [(hp m).ne']
  simp only [eq,←Finset.mul_sum,(G.normalized t).2,mul_one]
/-- Weighted integral of the discrepancy between two conditional duration densities. -/
def durationLoss (p : M → ℝ) (f g : ℝ → M → ℝ) (m : M) :=
  ∫ t : ℝ in Ioi 0, (1 + t) * |density p f m t - density p g m t|
theorem conditional_error {B J D g a} (G : Guarantees (M := M) B J D g a) (ha : 0 < a) (hp : ∀ m,
    a ≤ target g m) (m : M) :
    durationLoss (target g) (finalRow B J D g) g m ≤ markAccuracyConstant D*d J*(1+2/a)/a := by
  have pm := ha.trans_le (hp m)
  have eq t : (1+t)*|density (target g) (finalRow B J D g) m t-density (target g) g m t|=
      (wt t*|finalRow B J D g t m-g t m|)/target g m := by
    rw [density,density,←sub_div,←mul_sub,abs_div,abs_mul,abs_of_nonneg pm.le,
      abs_of_nonneg (show 0≤age t from (exp_pos _).le)]
    unfold age wt; ring
  unfold durationLoss; simp_rw [eq]; rw [integral_div]
  have c : 0≤markAccuracyConstant D := by unfold markAccuracyConstant; positivity
  exact div_le_div₀ (mul_nonneg (mul_nonneg c (d_pos _).le)
    (by positivity)) (G.integrated m) ha (hp m)
private theorem choose_depth {C e : ℝ} (he : 0 < e) (hC : e ≤ C) :
    ∃ J : ℕ, C*d J≤e ∧ (2:ℝ)^J≤2*C/e := by
  obtain ⟨k,lk,hk⟩ := exists_nat_pow_near (x:=C/e) (y:=(2:ℝ)) ((one_le_div he).mpr hC) (by norm_num)
  refine ⟨k+1,?_,?_⟩
  · unfold d; simp only [one_div,inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr; have h := (div_lt_iff₀ he).mp hk; linarith only [h]
  · rw [pow_succ]; calc
      _ ≤ (C/e)*2 := mul_le_mul_of_nonneg_right lk (by norm_num)
      _ = _ := by ring
/-- The same depth delivers a positive retained score, exact corrected
marginals and the one-visit conditional tolerance uniformly in the seam
parameter. C depends only on the fixed design, never on depth or tolerance. -/
theorem duration_tolerance (D : Finset ℝ) (g : ℝ → M → ℝ) (hg : ∀ t, Prob (g t))
    (mg : ∀ m, Measurable (fun t => g t m)) (cg : ∀ m, Cells D (fun r => g r m)) {a ε C : ℝ}
    (ha : 0 < a) (low : ∀ m, a ≤ target g m) (he : 0 < ε) (he1 : ε ≤ 1) (hC : ε ≤ C)
    (h1 : 2 * markAccuracyConstant D / a ≤ C)
    (h2 : markAccuracyConstant D * (1 + 2 / a) / a ≤ C) :
    ∃ J : ℕ,
      (2 : ℝ) ^ J ≤ 2 * C / ε ∧
        ∀ B,
          2 ^ (4 * J) ≤ B →
            Guarantees B J D g a ∧ ∀ m, durationLoss (target g) (finalRow B J D g) g m ≤ ε := by
  obtain ⟨J, b, s⟩ := choose_depth he hC
  refine ⟨J, s, ?_⟩
  intro B hB
  have h := (mul_le_mul_of_nonneg_right h1 (d_pos J).le).trans (b.trans he1)
  have fine : markAccuracyConstant D * d J ≤ a / 2 := by
    have r : (2 * markAccuracyConstant D * d J) / a ≤ 1 := by convert h using 1; ring
    have u := (div_le_iff₀ ha).mp r; linarith
  have G := marked_emission B J hB D g hg mg cg ha low fine
  refine ⟨G, fun m => (conditional_error G ha low m).trans ?_⟩
  have r := (mul_le_mul_of_nonneg_right h2 (d_pos J).le).trans b
  convert r using 1; ring
end A62U12.Mark
