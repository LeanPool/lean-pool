/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.DependentFrame
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.UniversalCeiling
public import LeanPool.C182DirectionalRank.C182FiniteTagTrace.PhysicalTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact original C182 Theorem 1(i), the actual arbitrary-finite dependent
rank alternative on one physical joint void excess. Separate crossover and
phase-specific manuscript results are not part of this theorem. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace CStarAlgebra ComplexOrder
namespace C182FiniteTag
open C182TriadOp C182Infinite
open C182Joint (Config)

private theorem tangent_logDefect_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hp : ∀ x ∈ spectrum ℝ B, 0 < x)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (v : H) (hu : ‖v‖ = 1)
    (hv : (⟪v, B v⟫_ℂ).re ≤ t) :
    t - 1 - Real.log t ≤ (⟪v,logDefect B v⟫_ℂ).re := by
  let psi (x : ℝ) := x - 1 - Real.log x
  let c := t⁻¹ - 1
  let k := psi t + c*t
  let g (x : ℝ) := k + (-c)*x
  have hlog : ContinuousOn Real.log (spectrum ℝ B) :=
    fun x hx => (Real.continuousAt_log (hp x hx).ne').continuousWithinAt
  have hpsi : ContinuousOn psi (spectrum ℝ B) :=
    ((continuous_id.sub continuous_const).continuousOn.sub hlog)
  have hg : ContinuousOn g (spectrum ℝ B) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hct : c*t = 1-t := by
    dsimp [c]
    rw [sub_mul, inv_mul_cancel₀ ht.ne', one_mul]
  have hminor (x : ℝ) (hx : x ∈ spectrum ℝ B) : g x ≤ psi x := by
    have hx0 : 0 < x := hp x hx
    have hd : psi x-g x = x/t-1-Real.log (x/t) := by
      dsimp only [g,k,psi]
      rw [hct, Real.log_div hx0.ne' ht.ne', div_eq_mul_inv]
      dsimp [c]
      ring
    linarith only [hd, Real.log_le_sub_one_of_pos (div_pos hx0 ht)]
  have hor : cfc g B ≤ logDefect B :=
    (cfc_le_iff g psi B hg hpsi hB).mpr hminor
  have hA : cfc g B = k • (1 : H →L[ℂ] H) + (-c) • B := by
    unfold g
    rw [cfc_const_add k (fun x : ℝ => (-c)*x) B
      (continuous_const.mul continuous_id).continuousOn hB,
      cfc_const_mul_id (-c) B hB, Algebra.algebraMap_eq_smul_one]
  have hq : (⟪v,(cfc g B) v⟫_ℂ).re =
      k*‖v‖^2+(-c)*(⟪v,B v⟫_ℂ).re := by
    rw [hA]
    change (⟪v, (k : ℂ) • v + ((-c : ℝ) : ℂ) • B v⟫_ℂ).re = _
    have hself : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself]
  have hnon := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hor)).re_inner_nonneg_right v
  change 0 ≤ (⟪v,logDefect B v-(cfc g B) v⟫_ℂ).re at hnon
  rw [inner_sub_right, Complex.sub_re, hq, hu, one_pow, mul_one] at hnon
  have hs : 0 ≤ c := sub_nonneg.mpr ((one_le_inv₀ ht).mpr ht1)
  have hh := mul_le_mul_of_nonneg_left hv hs
  change psi t ≤ _
  dsimp [k] at hnon
  linarith only [hnon, hh]

/-- Convert an actual low-Rayleigh frame to a trace bound by the retained
CFC tangent minorant and Parseval/Bessel, without needing min--max or an
eigenbasis. The input trace is the genuine summable CFC diagonal. -/
private theorem actual_frame_cfc_log_trace
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis I ℂ H) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hp : ∀ x ∈ spectrum ℝ B, 0 < x)
    {N : ℕ} (v : Fin N → H) (hv : Orthonormal ℂ v)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (ray : ∀ n, (⟪v n, B (v n)⟫_ℂ).re ≤ t) (F : ℝ)
    (diagTrace : Summable (fun j => (⟪e j, logDefect B (e j)⟫_ℂ).re) ∧
      (∑' j, (⟪e j, logDefect B (e j)⟫_ℂ).re) = F) :
    (N:ℝ)*(t-1-Real.log t)≤F := by
  classical
  let L := logWeight B
  have hL : L.adjoint=L := by
    simpa only [L, ContinuousLinearMap.star_eq_adjoint] using
      (logWeight_selfAdjoint B).star_eq
  have diag (z : H) : (⟪z,logDefect B z⟫_ℂ).re = ‖L z‖^2 := by
    rw [←logWeight_square_eq_cfc B hB hp]
    change (⟪z,L.adjoint (L z)⟫_ℂ).re = ‖L z‖^2
    rw [adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (L z)).symm
  simp only [diag] at diagTrace
  let C (n : Fin N) (j : I) := ‖⟪e j,L (v n)⟫_ℂ‖^2
  have split (n : Fin N) : HasSum (C n) (‖L (v n)‖^2) := summable_parseval e (L (v n))
  have coeff (n : Fin N) (j : I) : ‖⟪e j,L (v n)⟫_ℂ‖ = ‖⟪v n,L (e j)⟫_ℂ‖ := by
    calc
      _ = ‖⟪L (v n),e j⟫_ℂ‖ := norm_inner_symm (𝕜:=ℂ) _ _
      _ = ‖⟪v n,L.adjoint (e j)⟫_ℂ‖ := by rw [adjoint_inner_right]
      _ = _ := by rw [hL]
  have hb (j : I) : (∑ n : Fin N, C n j)≤‖L (e j)‖^2 := by
    simp_rw [C,coeff]
    exact hv.sum_inner_products_le (s:=Finset.univ) (L (e j))
  have hs : Summable (fun j : I => ∑ n : Fin N, C n j) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      hb diagTrace.1
  calc
    _ = ∑ _n : Fin N, (t-1-Real.log t) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ∑ n : Fin N, ‖L (v n)‖^2 := by
      apply Finset.sum_le_sum
      intro n _
      rw [←diag]
      exact tangent_logDefect_bound B hB hp ht ht1 (v n) (hv.norm_eq_one n) (ray n)
    _ = ∑ n : Fin N, ∑' j : I, C n j := by
      apply Finset.sum_congr rfl
      intro n _
      exact (split n).tsum_eq.symm
    _ = ∑' j : I, ∑ n : Fin N, C n j :=
      (Summable.tsum_finsetSum (fun n _ => (split n).summable)).symm
    _ ≤ ∑' j : I, ‖L (e j)‖^2 := hs.tsum_le_tsum hb diagTrace.1
    _ = _ := diagTrace.2

/-- Exact full-probe dependent-visible implication of original Thm. 1.
A witnessed actual affine line with dependent tags yields the matching
R^(d+1) lower and upper orders for the same measured log void excess. -/
theorem actual_round_dependent_measured_rate_Thm1_i
    {D m k : ℕ} (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (nonempty : ∀ i, (Ω i).Nonempty)
    (null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (dep : ∃ x ν : Site (D + 2), ‖ν‖ = 1 ∧
      ¬ LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x ν => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        c*R^(D+3) ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C*R^(D+3) := by
  classical
  dsimp only
  let S : Finset (Fin m) := Finset.univ
  let A : Set (Site (D+2)) := Metric.ball 0 a
  let hA : volume A≠⊤ := (measure_ball_lt_top (μ:=volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  have meas : ∀ i, MeasurableSet (Ω i) := fun i => (op i).measurableSet
  have sep : Pairwise fun i j => Disjoint (Ω i) (Ω j) := by
    intro i j hij
    obtain ⟨δ,hδ,hs⟩ := separation hij
    exact disjoint_left.mpr fun x hx hy => hδ.not_ge (by simpa only [dist_self] using hs x hx x hy)
  have hd : 0<D+2 := by omega
  obtain ⟨x,ν,hν,hdep⟩ := dep
  obtain ⟨c,γ,hc,hγ,hTrial⟩ :=
    actual_round_dependent_visible_low_rayleigh_frame a ha u unit S Ω op bound sep x ν hν hdep
  obtain ⟨C,_,hUpper⟩ :=
    actual_round_universal_excess_upper_Thm1_i a ha u unit Ω op bound nonempty null_boundary
        separation
  refine ⟨c*(γ/2),max C 1,by positivity,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hTrial, hUpper, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (2 / γ)] with R hFrame up R1 Rγ
  have rpos : 0<R := zero_lt_one.trans_le R1
  have γR : (2:ℝ)≤γ*R := by
    have h := (div_le_iff₀ hγ).mp Rγ
    simpa only [mul_comm] using h
  obtain ⟨N,v,hN,hv,ray⟩ := hFrame
  obtain ⟨P₀,_,hMasks₀,_,hUp⟩ := up
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let B := actualNormalizedB u unit S Ω A bound hA R
  have hX : ‖X‖<1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab rpos u unit
  have hK : 0≤K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖<1 := by
    change ‖X.adjoint.comp X‖<1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have isB : IsStrictlyPositive B := (actualTagBlocks S Ω).normalizedGram_strict K hK hKn
  have Bpos : ∀ x ∈ spectrum ℝ B, 0<x := fun _ hx => isB.spectrum_pos hx
  let t := Real.exp (-(γ*R))
  have ht : 0<t := Real.exp_pos _
  have ht1 : t≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le rpos.le))
  obtain ⟨I,e,_⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=H2 (probeMeasure S Ω))
  obtain ⟨P,hP,hMasks,hTrace⟩ :=
    actual_common_masked_logDefect_trace hd u unit S Ω A meas bound sep hA ma ab R rpos e
  have htlin : (γ/2)*R≤t-1-Real.log t := by
    rw [show Real.log t = -(γ*R) from Real.log_exp _]
    nlinarith only [ht.le,γR]
  have hLow : (c*(γ/2))*R^(D+3)≤commonMaskedExcess P := by
    calc
      _ = (c*R^(D+2))*((γ/2)*R) := by
        rw [show D+3=(D+2)+1 by omega,pow_succ]
        ring
      _ ≤ (N:ℝ)*((γ/2)*R) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ (N:ℝ)*(t-1-Real.log t) := mul_le_mul_of_nonneg_left htlin (Nat.cast_nonneg _)
      _ ≤ commonMaskedExcess P :=
        actual_frame_cfc_log_trace e B isB.isSelfAdjoint Bpos v hv ht ht1 ray _ (hTrace e)
  have same (U : Finset (Fin m)) (hU : U⊆S) : commonMaskedHole P U = commonMaskedHole P₀ U :=
    (hMasks U hU).2.trans (hMasks₀ U hU).2.symm
  have singleProd : (∏ i ∈ S, commonMaskedHole P {i}) =
      ∏ i ∈ S, commonMaskedHole P₀ {i} := by
    apply Finset.prod_congr rfl
    intro i hi
    exact same {i} (Finset.singleton_subset_iff.mpr hi)
  have sameF : commonMaskedExcess P = commonMaskedExcess P₀ := by
    rw [commonMaskedExcess,commonMaskedExcess,same S Subset.rfl,singleProd]
  refine ⟨P,hP,hMasks,hLow,?_⟩
  rw [sameF]
  exact hUp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg rpos.le _))

end C182FiniteTag
