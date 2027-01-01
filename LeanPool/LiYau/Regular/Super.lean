/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeasurableLevel
public import LeanPool.LiYau.Form.Lattice
public import LeanPool.LiYau.Form.Rademacher
public import LeanPool.LiYau.Form.BoundedLift
public import LeanPool.LiYau.L2TimeIntegral
public import LeanPool.LiYau.Form.HeatSmooth

/-! # Local supersolutions and bounded representatives of affine transforms -/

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
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}


/-- The nonnegative bounded weak supersolution condition on U. -/
def Super (U : Set X) (f : X → ℝ) (M : ℝ) : Prop :=
  D.LocalDomain univ f ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ B, ∀ x, |f x| ≤ B) ∧
  ∀ (v : X → ℝ), D.LocalDomain univ v → (∃ B, ∀ x, |v x| ≤ B) →
    HasCompactSupport v → (∀ x, 0 ≤ v x) → (∀ x ∉ U, v x = 0) →
    Integrable (fun x => h.localBilin d f v x + M*v x) μ ∧
      0 ≤ ∫ x, h.localBilin d f v x + M*v x ∂μ

theorem bilin_const (w : X → ℝ) (b : ℝ) :
    ∀ᵐ x ∂μ, h.localBilin d w (fun _ => b) x = 0 := by
  filter_upwards [h.localBilin_cs d w (fun _ => b),h.localGamma_constant d b] with x hx hy
  rw [hy,sqrt_zero,mul_zero] at hx
  exact abs_nonpos_iff.mp hx

theorem bilin_zero (w : X → ℝ) (hv : D.LocalDomain univ v) :
    ∀ᵐ x ∂μ, v x = 0 → h.localBilin d w v x = 0 := by
  have i := h.local_level_zero d hv
  rw [Measure.restrict_univ] at i
  filter_upwards [h.localBilin_cs d w v,i] with x hx hy hz
  rw [hy hz,sqrt_zero,mul_zero] at hx
  exact abs_nonpos_iff.mp hx

theorem bilin_affine (hw : D.LocalDomain univ w) (hf : D.LocalDomain univ f) (α β : ℝ) :
    ∀ᵐ x ∂μ, h.localBilin d w (fun y => α*f y + β) x = α*h.localBilin d w f x := by
  filter_upwards [h.localBilin_linear d hw hf (h.local_const univ β) α 1,
    bilin_const h d w β] with x hx hy
  simpa [hy] using hx

omit [CompleteSpace F] [SecondCountableTopology X] [BorelSpace X] [μ.Regular] [SigmaFinite μ] in
include h in
theorem affine (hf : D.LocalDomain univ f) (α β : ℝ) :
    D.LocalDomain univ (fun y => α*f y + β) := by
  simpa using hf.linear (h.local_const univ β) α 1

theorem super_of_operator {u z : Lp ℝ 2 μ} (l : D.HasOperator u z)
    (k : μ U < ⊤) (i : MeasurableSet U) (p : 0 ≤ N)
    (b : ∀ᵐ x ∂μ, x ∈ U → α * u x + β ∈ Icc 0 N ∧ -M ≤ α * z x) :
    ∃ f, Super h d U f M ∧ ∀ᵐ x ∂μ, x ∈ U → f x = α*u x + β := by
  obtain ⟨a,rfl,e⟩ := l
  let g := fun x => α*D.j a x + β
  let f := fun x => max (N - max (N - g x) 0) 0
  have ha : D.LocalDomain univ (D.j a) := .of_global EventuallyEq.rfl
  have hg := affine h ha α β
  have t {v : X → ℝ} (hv : D.LocalDomain univ v) :
      D.LocalDomain univ (fun x => max (N - v x) 0) :=
    h.local_max (by simpa [sub_eq_neg_add] using affine h hv (-1) N) (h.local_const _ _)
  have hf : D.LocalDomain univ f := t (t hg)
  have q : ∀ᵐ x ∂μ, x ∈ U → f x = g x := by
    filter_upwards [b] with x hx hu
    have H : g x ∈ Icc 0 N := (hx hu).1
    unfold f
    rw [max_eq_left (sub_nonneg.mpr H.2),sub_sub_cancel,max_eq_left H.1]
  refine ⟨f,⟨hf,?_,fun _ => le_max_right _ _,⟨N,?_⟩,?_⟩,q⟩
  · have := (Lp.stronglyMeasurable (D.j a)).measurable
    unfold f g
    fun_prop
  · intro x
    rw [abs_of_nonneg (show 0 ≤ f x from le_max_right _ _)]
    exact max_le (sub_le_self _ (le_max_right _ _)) p
  intro v hv bv kv nv sv
  obtain ⟨w,ew⟩ := h.bounded_support_lift hv bv kv
  obtain ⟨j,r⟩ := h.localBilin_mass d (u:=a) EventuallyEq.rfl ew
  have V : Integrable v μ := by
    have H : IntegrableOn v U μ := (finite_L2_set (D.j w) k).congr (ae_restrict_of_ae ew)
    simpa [show U.indicator v = v by ext x; by_cases hx : x ∈ U <;> simp [hx,sv x]]
      using H.integrable_indicator i
  have E : (fun x => α*h.localBilin d (D.j a) v x + M*v x) =ᵐ[μ]
      fun x => h.localBilin d f v x + M*v x := by
    filter_upwards [h.localBilin_values d hv hf hg,q,bilin_affine h d hv ha α β,
      bilin_zero h d f hv,bilin_zero h d (D.j a) hv] with x hx hy hz hm hn
    by_cases hu : x ∈ U
    · rw [h.localBilin_symm d f,h.localBilin_symm d (D.j a),hx (hy hu),hz]
    rw [hm (sv x hu),hn (sv x hu),mul_zero]
  refine ⟨((j.const_mul α).add (V.const_mul M)).congr E,?_⟩
  rw [← integral_congr_ae E,integral_add (j.const_mul α) (V.const_mul M),
    integral_const_mul,r,e,L2.inner_def,← integral_const_mul]
  have J : Integrable (fun x => D.j w x * z x) μ := (Lp.memLp (D.j w)).integrable_mul (Lp.memLp z)
  simp only [RCLike.inner_apply,conj_trivial]
  rw [← integral_add (J.const_mul α) (V.const_mul M)]
  apply integral_nonneg_of_ae
  filter_upwards [ew,b] with x hx hy
  simp only [hx,Pi.zero_apply]
  by_cases hu : x ∈ U
  · nlinarith [mul_nonneg (show 0 ≤ α*z x + M by linarith [(hy hu).2]) (nv x)]
  simp [sv x hu]

end Regularity
end
end LiYau.FormData.IsDirichlet
