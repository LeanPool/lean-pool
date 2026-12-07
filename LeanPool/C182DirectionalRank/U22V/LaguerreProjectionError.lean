/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerreModulationSynthesis
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Actual weighted L² error of the half-line approximation. The finite
Laguerre projection is compared to the original modulated input. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex Filter
open scoped Topology BigOperators ComplexConjugate
namespace U22V.Laguerre

private abbrev halfLine : Measure ℝ := volume.restrict (Ioi 0)
private abbrev H := Lp ℂ 2 halfLine

private def halfWeight (t : ℝ) : ℂ := (Real.exp (-t/2) : ℂ)

private theorem halfWeight_sq (t : ℝ) : ‖halfWeight t‖^2 = Real.exp (-t) := by
  rw [halfWeight, Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le, sq, ←Real.exp_add]
  congr 1; ring

private theorem complex_half_sq (t : ℝ) :
    conj (halfWeight t) * halfWeight t = Complex.exp (-(t:ℂ)) := by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,halfWeight_sq,
    Complex.ofReal_exp,Complex.ofReal_neg]

private theorem basis_mem (j : ℕ) :
    MemLp (fun t : ℝ => halfWeight t * ordinary j t) 2 halfLine := by
  have h := (matrix_integrable 0 j j).norm
  apply (memLp_two_iff_integrable_sq_norm ?_).2
  · apply h.congr
    filter_upwards with t
    simp only [Complex.ofReal_zero,mul_zero,add_zero,neg_mul,one_mul,norm_mul,mul_pow,halfWeight_sq,
      Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    ring
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ (ordinary_measurable _)
    unfold halfWeight
    fun_prop

private def basis (j : ℕ) : H := (basis_mem j).toLp _

private theorem basis_ae (j : ℕ) :
    ⇑(basis j) =ᵐ[halfLine] fun t => halfWeight t * ordinary j t :=
  (basis_mem j).coeFn_toLp

private theorem basis_orthonormal : Orthonormal ℂ basis := by
  apply orthonormal_iff_ite.mpr
  intro l j
  rw [L2.inner_def, ←hermitian_orthogonality l j]
  apply integral_congr_ae
  filter_upwards [basis_ae l,basis_ae j] with t hl hj
  rw [hl,hj,RCLike.inner_apply']
  change conj (halfWeight t * ordinary l t) * (halfWeight t * ordinary j t) = _
  rw [map_mul,←complex_half_sq]
  ring

/-- The Laguerre projection through degree N of the modulated packet. -/
def projected {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (N+1), packetCoeff σ c l * ordinary l t

private theorem coeff_norm_summable {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) :
    Summable (fun l : ℕ => ‖packetCoeff σ c l‖) := by
  let K := 1+|σ|
  have hK : 1+|σ|≤K := le_rfl
  have hp : 0<K := by dsimp [K]; positivity
  have hd : 0<radiusStep K := by unfold radiusStep; positivity
  let q := (1+radiusStep K)⁻¹
  have hq : 0<q := by unfold q; positivity
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by linarith : 1<1+radiusStep K)
  have hg := ((hasSum_geometric_of_lt_one hq.le hq1).summable.mul_left
    (4*K*(radiusStep K)⁻¹^n)).mul_right (∑ j, ‖c j‖)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (packetCoeff_le hK c) hg

private theorem norm_sq_integral (f : H) :
    ‖f‖^2 = ∫ t, ‖f t‖^2 ∂halfLine := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
      ←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  simp only [← InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]

/-- Parseval equality for the projection residual of this particular
modulated packet. It follows from actual synthesis and orthogonality. -/
theorem projection_error_eq_tail {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) (N : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) *
      ‖Complex.exp (-I*(σ:ℂ)*t) * packet c t - projected σ c N t‖^2) =
      ∑' k : ℕ, ‖packetCoeff σ c (N+1+k)‖^2 := by
  let a := fun k : ℕ => packetCoeff σ c (N+1+k)
  let e := fun k : ℕ => basis (N+1+k)
  let F := fun k : ℕ => a k • e k
  let g := ∑' k, F k
  have hEq : Function.Injective (fun k : ℕ => N + 1 + k) := by
    intro x y h
    change N + 1 + x = N + 1 + y at h
    omega
  have hO : Orthonormal ℂ e := basis_orthonormal.comp _ hEq
  have hsA : Summable (fun k : ℕ => ‖a k‖) := by
    have hs := (summable_nat_add_iff (N+1)).2 (coeff_norm_summable σ c)
    simpa [a,Nat.add_comm] using hs
  have hsF : Summable (fun k => ‖F k‖) := by simpa [F,norm_smul,hO.norm_eq_one] using hsA
  have hFsq := (packet_square_tail (K:=1+|σ|) (σ:=σ) le_rfl n N c).1
  have hnorm : ‖g‖^2 = ∑' k, ‖a k‖^2 := by
    have hs := (hsF.of_norm.hasSum.tendsto_sum_nat).norm.pow 2
    have ht (m : ℕ) : ‖∑ k ∈ Finset.range m, F k‖^2 = ∑ k ∈ Finset.range m, ‖a k‖^2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ), hO.inner_sum a a]
      change (∑ k ∈ Finset.range m, conj (a k) * a k).re = _
      simp [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
    simpa only [ht] using (tendsto_nhds_unique (hs.congr' (Eventually.of_forall ht))
        hFsq.hasSum.tendsto_sum_nat)
  have haeF : ∀ᵐ t ∂halfLine, ∀ k : ℕ, F k t = halfWeight t * (a k * ordinary (N+1+k) t) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [Lp.coeFn_smul (a k) (e k),basis_ae (N+1+k)] with t h1 h2
    change (a k • e k) t = _
    rw [h1]
    change a k * basis (N+1+k) t = _
    rw [h2]; ring
  have hae : ∀ᵐ t ∂halfLine, g t = halfWeight t *
      (Complex.exp (-I*(σ:ℂ)*t)*packet c t - projected σ c N t) := by
    filter_upwards [haeF,Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr
        hsF)] with t hF hpts
    let p := fun k : ℕ => packetCoeff σ c k * ordinary k t
    have h := hasSum_modulated_packet σ t c
    have hs : Summable (fun k : ℕ => p (N+1+k)) := by
      simpa [p,Nat.add_comm] using (summable_nat_add_iff (N+1)).2 h.summable
    have hsplit : projected σ c N t + (∑' k, p (N+1+k)) =
        Complex.exp (-I*(σ:ℂ)*t) * packet c t := by
      simpa [projected,p,Nat.add_comm] using (h.summable.sum_add_tsum_nat_add (N+1)).trans h.tsum_eq
    have herr : (∑' k, p (N+1+k)) = Complex.exp (-I*(σ:ℂ)*t) * packet c t - projected σ c N t := by
      rw [←hsplit]; abel
    rw [←herr]
    apply hpts.unique
    simpa only [hF] using (hs.hasSum.mul_left (halfWeight t))
  calc
    _ = ∫ t, ‖g t‖^2 ∂halfLine := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      rw [ht,norm_mul,mul_pow,halfWeight_sq]
    _ = ‖g‖^2 := (norm_sq_integral g).symm
    _ = _ := hnorm

/-- Squared weighted L² error of projection, with an explicit geometric
budget uniform on the full coefficient space through degree n. -/
theorem projection_error_bound {σ K : ℝ} (hK : 1 + |σ| ≤ K) (n N : ℕ) (c : Fin (n + 1) → ℂ) :
    let d := radiusStep K
    let q := (1+d)⁻¹
    (∫ t : ℝ in Ioi 0, Real.exp (-t) *
      ‖Complex.exp (-I*(σ:ℂ)*t) * packet c t - projected σ c N t‖^2) ≤
      (4*K*d⁻¹^n*q^(N+1))^2 * ((n:ℝ)+1) * (∑ j, ‖c j‖^2) / (1-q^2) := by
  dsimp only
  rw [projection_error_eq_tail]
  exact (packet_square_tail hK n N c).2

end U22V.Laguerre
