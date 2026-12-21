/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Heat
public import LeanPool.LiYau.Form.KernelRows

/-! # The Mehler kernel represents the full Gaussian Dirichlet heat semigroup -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff
namespace LiYau.OU
noncomputable section

theorem row_mem {t : ℝ} (h : 0 < t) (x : ℝ) : MemLp (kernel t x) 2 γ := by
  obtain ⟨C,_,w⟩ := uniform h |x|
  apply MemLp.of_bound (kernel_cont t x).aestronglyMeasurable C
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < kernel t x y from exp_pos _)]
  exact (w x le_rfl y).1

/-- The positive-time Mehler kernel row as an element of Gaussian L². -/
def row {t : ℝ} (h : 0 < t) (x : ℝ) := (row_mem h x).toLp _

theorem pair {t : ℝ} (h : 0 < t) (x : ℝ) (u : H) :
    inner ℝ u (row h x) = P t u x :=
  VectorForm.pairing (row_mem h x).coeFn_toLp

theorem extend {u : ℕ → H} {f : H} (l : Tendsto u atTop (𝓝 f))
    {t : ℝ} (h : 0 < t) (b : ∀ n, ⇑(dir.heat t (u n)) =ᵐ[γ] P t (u n)) :
    ⇑(dir.heat t f) =ᵐ[γ] P t f := by
  have E : Tendsto (fun n => dir.heat t (u n)) atTop (𝓝 (dir.heat t f)) :=
    ((dir.heatMap t).continuous.tendsto f).comp l
  obtain ⟨s,j,r⟩ := (tendstoInMeasure_of_tendsto_Lp E).exists_seq_tendsto_ae
  filter_upwards [r,ae_all_iff.mpr b] with x hx bx
  apply tendsto_nhds_unique hx
  have T := (l.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=row h x))).comp j.tendsto_atTop
  rw [← pair h x f]
  exact T.congr' (Eventually.of_forall fun n => (pair h x _).trans (bx _).symm)

theorem P_congr (t : ℝ) {f g : ℝ → ℝ} (e : f =ᵐ[γ] g) : P t f = P t g :=
  funext fun _ => integral_congr_ae (e.mono fun _ h => congrArg (_ * ·) h)

theorem represents (t : ℝ) (h : 0 < t) (f : H) : ⇑(dir.heat t f) =ᵐ[γ] P t f := by
  obtain ⟨u,m,l⟩ := mem_closure_iff_seq_limit.mp (VectorForm.dense γ V f)
  apply extend l h
  intro n
  obtain ⟨a,e⟩ := m n
  rw [← e]
  obtain ⟨w,W,T⟩ := VectorForm.seq a
  apply extend ((D.j.continuous.tendsto a).comp T) h
  intro i
  obtain ⟨g,c,k,r⟩ := W i
  have Q : ⇑(D.j (w i)) =ᵐ[γ] g := r none
  exact (heat_core (contMDiff_iff_contDiff.mp c) k Q h).trans (P_congr t Q).symm.eventuallyEq

theorem row_heat {s t : ℝ} (j : 0 < s) (h : 0 < t) (x : ℝ) :
    ⇑(dir.heat t (row j x)) =ᵐ[γ] kernel (s+t) x := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((row_mem (add_pos j h) x).locallyIntegrable (by norm_num))
  intro f c k
  have M := c.continuous.memLp_of_hasCompactSupport (μ:=γ) (p:=2) k
  have E := heat_core c k M.coeFn_toLp h
  simp only [smul_eq_mul]
  rw [← VectorForm.pairing M.coeFn_toLp, dir.heat_symm h.le,real_inner_comm,pair j,
    P_congr s E,semigroup h j c.continuous.measurable x
      (c.continuous.integrable_of_hasCompactSupport k)]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem ck (s : ℝ) (j : 0 < s) (t : ℝ) (h : 0 < t) (x y : ℝ) :
    kernel (s+t) x y = ∫ z, kernel s x z * kernel t z y ∂γ := by
  have E := (row_heat j h x).symm.trans (represents t h (row j x))
  unfold row at E
  rw [P_congr t (row_mem j x).coeFn_toLp] at E
  have C : Continuous (P t (kernel s x)) := continuous_iff_continuousAt.mpr fun w =>
    (differentiate h w ((row_mem j x).integrable (by norm_num))).2.continuousAt
  have A := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le E
  have B := closure_minimal Subset.rfl (isClosed_eq (kernel_cont (s+t) x) C)
    (Measure.dense_of_ae A y)
  change kernel (s+t) x y = P t (kernel s x) y at B
  rw [B]
  apply integral_congr_ae
  filter_upwards with z
  rw [symmetric t z y h,mul_comm]

theorem mehler : dir.Kernel kernel :=
  ⟨fun _ _ _ _ => exp_pos _,fun t h x y => symmetric t x y h,
    fun t _ => by unfold kernel logK;fun_prop,ck,represents⟩
end
end LiYau.OU
