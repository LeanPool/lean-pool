/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LaguerreWindow
public import LeanPool.C182DirectionalRank.U22V.LaguerreTranslation

/-! Exact coefficient contraction for the accepted weighted modulation matrix.
We realize its rows as physical Hilbert-space matrix elements, apply Bessel,
and retain the sharper finite translation budget needed for the Fourier crop. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre Complex MeasureTheory Set
open scoped ComplexConjugate
private abbrev μ' : Measure ℝ := volume.restrict (Ioi 0)
private abbrev H' := Lp ℂ 2 μ'
private def W (t : ℝ) : ℂ := (Real.exp (-t/2):ℂ)
private def M (s t : ℝ) : ℂ := Complex.exp (-I*s*t)
private theorem w2 (t : ℝ) : ‖W t‖^2 = Real.exp (-t) := by
  rw [W,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,←Real.exp_add]; congr 1; ring
private theorem wprod (t : ℝ) : conj (W t)*W t=Complex.exp (-(t:ℂ)) := by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,w2,Complex.ofReal_exp,
      Complex.ofReal_neg]
private theorem mnorm (s t : ℝ) : ‖M s t‖=1 := by simp [M,Complex.norm_exp,mul_re,mul_im]
private theorem bmem (j : ℕ) : MemLp (fun t => W t * ordinary j t) 2 μ' := by
  have h := (matrix_integrable 0 j j).norm
  apply (memLp_two_iff_integrable_sq_norm ?_).2
  · apply h.congr
    filter_upwards with t
    simp only [ofReal_zero,mul_zero,add_zero,neg_mul,one_mul,norm_mul,mul_pow,w2,
      Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]; ring
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ (ordinary_measurable _)
    unfold W; fun_prop
private def mode (j : ℕ) : H' := (bmem j).toLp _
private theorem ortho : Orthonormal ℂ mode := by
  apply orthonormal_iff_ite.mpr
  intro l j
  rw [L2.inner_def,←hermitian_orthogonality l j]
  apply integral_congr_ae
  filter_upwards [(bmem l).coeFn_toLp,(bmem j).coeFn_toLp] with t hl hj
  change inner ℂ ((bmem l).toLp _ t) ((bmem j).toLp _ t) = _
  rw [hl,hj,RCLike.inner_apply']
  change conj (W t * ordinary l t)*(W t*ordinary j t) = _
  rw [map_mul,←wprod]; ring
private def modPacket {n : ℕ} (s : ℝ) (c : Fin (n + 1) → ℂ) (t : ℝ) :=
  W t * (M s t * packet c t)
private theorem normPacket {n : ℕ} (s : ℝ) (c : Fin (n + 1) → ℂ) (t : ℝ) :
    ‖modPacket s c t‖^2 = packetMass c t := by simp [modPacket,packetMass,mul_pow,w2,mnorm]
private theorem pmem {n : ℕ} (s : ℝ) (c : Fin (n + 1) → ℂ) : MemLp (modPacket s c) 2 μ' := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · simp only [normPacket]; exact packetMass_integrable c
  · apply Measurable.aestronglyMeasurable
    unfold modPacket
    exact (by unfold W; fun_prop : Measurable W).mul
        ((by unfold M; fun_prop : Measurable (M s)).mul (packet_measurable c))

theorem projectionBudget {n : ℕ} (s : ℝ) (c : Fin (n + 1) → ℂ) (J : Finset ℕ) :
    ∑ j ∈ J, ‖packetCoeff s c j‖^2 ≤ ∑ i, ‖c i‖^2 := by
  let v : H' := (pmem s c).toLp _
  have he (j : ℕ) : inner ℂ (mode j) v = packetCoeff s c j := by
    rw [L2.inner_def,packetCoeff_eq_integral]
    apply integral_congr_ae
    filter_upwards [(bmem j).coeFn_toLp,(pmem s c).coeFn_toLp] with t hb hv
    change inner ℂ ((bmem j).toLp _ t) ((pmem s c).toLp _ t) = _
    rw [hb,hv,RCLike.inner_apply']
    change conj (W t*ordinary j t) * modPacket s c t = _
    have phase : Complex.exp (-((1:ℂ)+I*s)*t) = Complex.exp (-(t:ℂ))*M s t := by
      rw [M,←Complex.exp_add]; congr 1; ring
    rw [map_mul,modPacket,phase,←wprod]; ring
  have hn : ‖v‖^2 = ∑ i, ‖c i‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
        ←integral_re (L2.integrable_inner (𝕜:=ℂ) v v),←packetMass_total]
    apply integral_congr_ae
    filter_upwards [(pmem s c).coeFn_toLp] with t ht
    change (inner ℂ ((pmem s c).toLp _ t) ((pmem s c).toLp _ t)).re = _
    rw [ht]; exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm.trans (normPacket s c t)
  simpa only [he,hn] using ortho.sum_inner_products_le (s:=J) v

theorem translatedProjectionBudget {n : ℕ} (s Y : ℝ) (c : Fin (n + 1) → ℂ) (J : Finset ℕ) :
    ∑ j ∈ J, ‖packetCoeff s (translated Y c) j‖^2 ≤
      (((n:ℝ)+1)*(Real.exp |Y| * 2^n))^2 * (∑ i, ‖c i‖^2) :=
  (projectionBudget s (translated Y c) J).trans (translated_norm_sq Y c)

end U22P
