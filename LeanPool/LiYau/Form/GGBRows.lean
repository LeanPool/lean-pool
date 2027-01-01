/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicC
public import LeanPool.LiYau.ThmCiv

/-! # Gaussian gradient bounds imply bounded heat rows and weak Bakry–Émery -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m

omit [μ.IsOpenPosMeasure] in
theorem ggb_short_bound (hC : 0 < C) (Q : h.HasGGB d p R C)
    {t : ℝ} (ht : 0 < t) (j : t ≤ R ^ 2) (y : X) :
    ∃ B, ∀ x, p t y x ≤ B := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let M := C / (√t * (μ (ball y (√t))).toReal) * exp (C*t)
  have a : 0 ≤ M := by unfold M; positivity
  let L := fun r => M * exp (-r)
  have b (r : ℝ) : 0 ≤ L r := mul_nonneg a (exp_pos _).le
  let H := fun r => -(M * exp (-r))
  have e (r : ℝ) : HasDerivAt H (L r) r := by
    apply (((hasDerivAt_id' r).neg.exp.const_mul M).neg).congr_deriv; simp [L]
  have c : Continuous (p t y) :=
    (K.spatial t ht).comp (continuous_const.prodMk continuous_id)
  have v := (Q t ht j y).2
  rw [show (fun w => p t w y) = p t y from funext fun w => K.symm _ ht w y] at v
  have g : ∀ᵐ x ∂μ.restrict univ, h.localGamma d (p t y) x ≤ (L (dist y x))^2 := by
    rw [Measure.restrict_univ]
    filter_upwards [v] with x hx
    have q : √(h.localGamma d (p t y) x) ≤ L (dist y x) := by
      refine hx.trans ?_
      unfold L M
      rw [mul_assoc, ← exp_add,dist_comm y x]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      rw [neg_le,le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (dist x y - C*t),sq_nonneg (C*t)]
    have z := pow_le_pow_left₀ (sqrt_nonneg _) q 2
    rwa [sq_sqrt (h.localGamma_nonneg d _ _)] at z
  refine ⟨p t y y + M,fun x => ?_⟩
  have z := radial_lipschitz (f := p t y) y b e (fun w k hk =>
    h.intrinsic_slope d m (q := fun w => (L (dist y w))^2) isOpen_univ
      c.continuousOn (LocalDomain.of_global (K.row_rep h ht y))
      (by unfold L; fun_prop) g (mem_univ w) (by rw [sqrt_sq (b _)]; exact hk)) x
  simp only [H,neg_zero,exp_zero,mul_one] at z
  linarith [mul_nonneg a (exp_pos (-dist y x)).le]

theorem rowBound_ggb (hR : 0 < R) (hC : 0 < C) (Q : h.HasGGB d p R C) :
    RowBound p := by
  intro t ht x
  let u := min (t/2) (R^2)
  have a : 0 < u := lt_min (half_pos ht) (sq_pos_of_pos hR)
  have i := sub_pos.mpr ((min_le_left (t/2) (R^2)).trans_lt (half_lt_self ht))
  obtain ⟨M,j⟩ := K.ggb_short_bound h d m hC Q a (min_le_right _ _) x
  have b := (K.pos _ a x x).le.trans (j x)
  refine ⟨M,fun z => ?_⟩
  have e := K.row_inner a i x z
  rw [add_sub_cancel] at e
  obtain ⟨l,w⟩ := integral_pair_L2 (K.row_ae i z) (K.row_ae a x)
  rw [← e,← w]
  apply le_trans (integral_mono l ((K.integrable i z).mul_const M)
    (fun y => mul_le_mul_of_nonneg_left (j y) (K.pos _ i z y).le))
  rw [integral_mul_const]
  exact mul_le_of_le_one_left b (K.mass_le_one i z)

theorem ggb_to_wbe (hc : 1 ≤ c) (hC : 0 < C) :
    ∃ B ≥ 0, ∀ R > 0, (∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
      μ (ball x (2*r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
      h.HasGGB d p R C → h.HasWBE d p R B := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  by_cases a : ∃ R > 0, h.HasGGB d p R C
  · obtain ⟨r,hr,l⟩ := a
    let G := K.intrinsicT h d m (K.rowBound_ggb h d m hr hC l)
    obtain ⟨B,hB,q⟩ := G.iv_to_wBE_unif geo_step hc hC
    refine ⟨B,hB,?_⟩
    intro R hR Dbl Q t ht j g i M b k
    rw [← K.intrinsicHeat_pos_eq h d m ht]
    apply q R hR Dbl _ t ht j g i M b k
    intro s hs w
    apply G.GGB_Gk hs
    have e := fun y => (Q s hs w y).2
    rw [← K.intrinsicHeat_pos_eq h d m hs] at e
    exact e
  exact ⟨0,le_rfl,fun r hr _ l => (a ⟨r,hr,l⟩).elim⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
