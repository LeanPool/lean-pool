/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import LeanPool.Hilbert16.Proof.WeightRegularity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The fixed-sampling coordinate limit of the preouter sum
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2–3.3,
lines 320–348. The words, their increments, and m are fixed throughout this limit.
-/

@[expose] public section

namespace Hilbert16.FoldingBudget
open Set
open scoped BigOperators

/-- Sending L to infinity removes the clean weight factor from the finite prefix sum.

Source: §3.2–3.3, lines 320–348; coord/PROOF_ROUTE.md Section 3 items 2–3.
Proof:
1. Intersect open legal neighborhoods of the base and the three source words. This
   is an open neighborhood U of I. Their evaluations are analytic and have positive
   values and derivatives on U. Each source weight and the base weight are therefore
   C¹ on U (analyticity also supplies second derivatives); the base weight is positive.
2. For each registered prefix let q_i be the sum of increment times source weight,
   divided by the base weight. This finite sum is C¹ on U. On the compact interval I,
   q_i and q_i' are bounded. There are finitely many registered prefixes, so choose
   common finite bounds A,B for their absolute values and derivatives.
3. Apply weight_coordinate at the fixed m to the base. For positive L the logarithmic
   derivative chi'/chi is P_L/w on U, where P_L converges uniformly to 1 and P_L'
   converges uniformly to 0 on I. Thus the exponent in S is exactly P_L*q_i on U.
   Its derivative is P_L'*q_i+P_L*q_i'. These identities hold on a neighborhood,
   so they also identify the ambient derivative at either endpoint of I.
4. The preceding bounds give uniform convergence of each exponent and its derivative
   to q_i and q_i'. Eventually |P_L|≤2, so the exponents lie in a fixed bounded range.
   The mean value theorem for exp gives uniform convergence of their exponentials.
   For derivatives use (exp(p))'=exp(p)*p' and split the difference into
   exp(P_L*q_i)*((P_L*q_i)'-q_i')+(exp(P_L*q_i)-exp(q_i))*q_i'.
   Both terms tend uniformly to zero by the bounds from steps 2–3. Sum over the
   finite registration range using absolute values of the fixed outer coefficients.
This includes m=0, N=0, zero increments, arbitrary signs of the outer coefficients,
and singleton intervals. No convergence uniform in m is asserted or needed.
-/
theorem preouter_coordinate_limit (d : Data) (N m : ℕ) (lower upper : ℝ)
    (hlower : 0 < lower) (hI : lower ≤ upper)
    (hbase : d.base.LegalOn (Icc lower upper))
    (hsource : ∀ r, (d.source r).LegalOn (Icc lower upper)) :
    let I := Icc lower upper
    let R := fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.exp
        ((((steps d N).take (registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum /
            WeightCoordinate.weight m d.base.eval x)
    let S := fun (L : ℝ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.exp (deriv (coordinate d m L) x / coordinate d m L x *
        (((steps d N).take (registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum)
    TendstoUniformlyOn S R Filter.atTop I ∧
      TendstoUniformlyOn (fun L ↦ deriv (S L)) (deriv R) Filter.atTop I := by
  classical
  dsimp only
  let I := Icc lower upper
  let a : ℝ → ℝ := fun x ↦
    Real.rpow (d.base.eval x) ((m : ℝ) + 1) / ((m : ℝ) + 1)
  let p : ℕ → ℝ → ℝ := fun i x ↦
    (((steps d N).take (registration N i)).map
      (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum
  let q : ℕ → ℝ → ℝ := fun i x ↦ p i x / WeightCoordinate.weight m d.base.eval x
  -- With t = 1/L, the clean factor is 1/(1+t*a). This extends the sum to t=0.
  let F : ℝ → ℝ → ℝ := fun t x ↦ ∑ i ∈ Finset.range (2 * N + 2),
    d.outer i * Real.exp (q i x / (1 + t * a x))
  let D : ℝ → ℝ → ℝ := fun t x ↦ ∑ i ∈ Finset.range (2 * N + 2),
    d.outer i * (Real.exp (q i x / (1 + t * a x)) *
      ((deriv (q i) x * (1 + t * a x) - q i x * (t * deriv a x)) /
        (1 + t * a x) ^ 2))
  obtain ⟨U, hU, hIU, _, _, hB, hpos⟩ :=
    (WeightCoordinate.weight_coordinate m).2.1 d.base I hbase
  have hclean := ((WeightCoordinate.weight_coordinate m).2.2 d.base.eval U lower upper
    hU hIU hlower hI hB (fun x hx ↦ (hpos x hx).1)
      (fun x hx ↦ (hpos x hx).2)).1
  have hwreg (W : PositiveWord) (hW : W.LegalOn I) (x : ℝ) (hx : x ∈ I) :
      ContDiffAt ℝ 1 (WeightCoordinate.weight m W.eval) x ∧
        WeightCoordinate.weight m W.eval x ≠ 0 := by
    have h := WeightCoordinate.weight_regular_at m W x
      (hW.mono (singleton_subset_iff.mpr hx))
    exact ⟨h.1, h.2.ne'⟩
  have hareg (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ 1 a x := by
    have ha : ContDiffAt ℝ 1 d.base.eval x :=
      (hB x (hIU hx)).contDiffAt (hU.mem_nhds (hIU hx))
    exact (ha.rpow_const_of_ne (hpos x (hIU hx)).1.ne').div_const _
  have hapos (x : ℝ) (hx : x ∈ I) : 0 < a x :=
    div_pos (Real.rpow_pos_of_pos (hpos x (hIU hx)).1 _) (by positivity)
  have hqreg (i : ℕ) (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ 1 (q i) x := by
    have hp : ContDiffAt ℝ 1 (p i) x := by
      dsimp only [p]
      generalize (steps d N).take (registration N i) = ss
      induction ss with
      | nil => simpa using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) x)
      | cons s ss ih =>
        simpa only [List.map_cons, List.sum_cons] using
          (contDiffAt_const.mul (hwreg (d.source s.1) (hsource s.1) x hx).1).add ih
    exact hp.div (hwreg d.base hbase x hx).1 (hwreg d.base hbase x hx).2
  have hden (t x : ℝ) (ht : 0 ≤ t) (hx : x ∈ I) : 1 + t * a x ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hapos x hx).le)).ne'
  have hderiv (t x : ℝ) (ht : 0 ≤ t) (hx : x ∈ I) :
      HasDerivAt (F t) (D t x) x := by
    dsimp only [F, D]
    apply HasDerivAt.fun_sum
    intro i hi
    simpa only [Pi.div_apply, Pi.add_apply, zero_add] using
      ((((hqreg i x hx).differentiableAt (by norm_num)).hasDerivAt.div
      ((hasDerivAt_const x 1).add
        (((hareg x hx).differentiableAt (by norm_num)).hasDerivAt.const_mul t))
      (hden t x ht hx)).exp.const_mul (d.outer i))
  have hcontF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc 0 1 ×ˢ I) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro i hi
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (((hqreg i z.2 hz.2).continuousAt.comp
      continuousAt_snd).div (continuousAt_const.add
        (continuousAt_fst.mul ((hareg z.2 hz.2).continuousAt.comp continuousAt_snd)))
      (hden z.1 z.2 hz.1.1 hz.2)))
  have hcontD : ContinuousOn (fun z : ℝ × ℝ ↦ D z.1 z.2) (Icc 0 1 ×ˢ I) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro i hi
    have hq := (hqreg i z.2 hz.2).continuousAt.comp continuousAt_snd
    have hqd := ((hqreg i z.2 hz.2).derivWithin (m := 0) (by norm_num)).continuousAt.comp
      continuousAt_snd
    have ha := (hareg z.2 hz.2).continuousAt.comp continuousAt_snd
    have had := ((hareg z.2 hz.2).derivWithin (m := 0) (by norm_num)).continuousAt.comp
      continuousAt_snd
    have hd : ContinuousAt (fun z : ℝ × ℝ ↦ 1 + z.1 * a z.2) z :=
      continuousAt_const.add (continuousAt_fst.mul ha)
    exact continuousAt_const.mul ((Real.continuous_exp.continuousAt.comp
      (hq.div hd (hden z.1 z.2 hz.1.1 hz.2))).mul
      (((hqd.mul hd).sub (hq.mul (continuousAt_fst.mul had))).div (hd.pow 2)
        (pow_ne_zero _ (hden z.1 z.2 hz.1.1 hz.2))))
  have hinv : Filter.Tendsto (fun L : ℝ ↦ L⁻¹) Filter.atTop (nhdsWithin 0 (Icc 0 1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hL⟩
  -- Joint continuity on the compact rectangle gives uniform convergence in x.
  have hFlim := ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    hcontF).tendstoUniformlyOn (F := F) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  have hDlim := ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    hcontD).tendstoUniformlyOn (F := D) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  have hFlim' : TendstoUniformlyOn (fun L : ℝ ↦ F L⁻¹) (F 0) Filter.atTop I :=
    fun s hs ↦ hinv.eventually (hFlim s hs)
  have hDlim' : TendstoUniformlyOn (fun L : ℝ ↦ D L⁻¹) (D 0) Filter.atTop I :=
    fun s hs ↦ hinv.eventually (hDlim s hs)
  let S := fun (L : ℝ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
    d.outer i * Real.exp (deriv (coordinate d m L) x / coordinate d m L x * p i x)
  -- Equality holds on an open neighborhood, preserving ambient endpoint derivatives.
  have heq (L : ℝ) (hL : 0 < L) : EqOn (F L⁻¹) (S L) U := by
    intro x hx
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    change q i x / (1 + L⁻¹ * a x) =
      deriv (WeightCoordinate.composed m L d.base.eval) x /
        WeightCoordinate.composed m L d.base.eval x * p i x
    rw [(hclean L hL).1.quotient x hx]
    dsimp only [q, a, WeightCoordinate.factor, WeightCoordinate.radicand]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hzero : F 0 = fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.exp (p i x / WeightCoordinate.weight m d.base.eval x) := by
    funext x
    simp [F, q]
  constructor
  · apply (hFlim'.congr ?_).congr_right (fun x hx ↦ congrFun hzero x)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    exact (heq L hL).mono hIU
  · have hd0 : EqOn (D 0) (deriv (F 0)) I :=
      fun x hx ↦ (hderiv 0 x le_rfl hx).deriv.symm
    apply (hDlim'.congr ?_).congr_right ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
      intro x hx
      exact (hderiv L⁻¹ x (inv_nonneg.mpr hL.le) hx).deriv.symm.trans
        (Filter.EventuallyEq.deriv_eq ((heq L hL).eventuallyEq_of_mem (hU.mem_nhds (hIU hx))))
    · intro x hx
      rw [hd0 hx, hzero]

end Hilbert16.FoldingBudget
