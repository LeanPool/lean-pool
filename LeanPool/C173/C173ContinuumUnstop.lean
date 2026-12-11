/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedWeightLimit
public import LeanPool.C173.C173QuarticEnvelope

/-! # C173 Continuum Unstop -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped Topology NNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The coordinate action on a supplied state path, before division by 8T. -/
def actionUntilCoord (K : ι → ι → ℝ) (T u ρ : ℝ) (X : ℝ → ι → ℝ) (i : ι) : ℝ :=
  let x (s : ℝ) := X s i
  (-u * (x 0 ^ 4 + x ρ ^ 4) +
    (-4 * u) * (∫ s in 0..ρ, x s ^ 3 * quarticForce K 0 0 (X s) i) +
    (12 * u * T) * (∫ s in 0..ρ, x s ^ 2) -
    (2 * u ^ 2) * (∫ s in 0..ρ, x s ^ 6))

theorem nativeActionUntilCoord_eq_actionUntilCoord
    (path : GibbsQuarticPath P K 0 0 T) (u ρ : ℝ) (w : Ω) (i : ι) :
    nativeActionUntilCoord path u ρ w i =
      actionUntilCoord K T u ρ (fun s ↦ path.state s w) i := rfl

/-- The exact continuum likelihood on the unstopped observation window. -/
def nativeWeightUntil (path : GibbsQuarticPath P K 0 0 T) (u ρ : ℝ) (w : Ω) : ℝ :=
  (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp ((∑ i, nativeActionUntilCoord path u ρ w i) / (8 * T))

theorem nativeStoppedWeight_eq_weightUntil (path : GibbsQuarticPath P K 0 0 T) (u R τ : ℝ) (w : Ω) :
    nativeStoppedWeight path u R τ w = nativeWeightUntil path u (radiusStop path R τ w) w := rfl

/-- A larger radius than the norm on the whole window returns the full horizon. -/
theorem radiusStop_eq_end_of_forall_lt (path : GibbsQuarticPath P K 0 0 T)
    {R τ : ℝ} (w : Ω) (h : ∀ s ∈ Icc 0 τ, ‖path.state s w‖ < R) :
    radiusStop path R τ w = τ := by
  have he : Icc 0 τ ∩ {s | R ≤ ‖path.state s w‖} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun s hs ↦ (not_le_of_gt (h s hs.1)) hs.2
  simp only [radiusStop, he, insert_empty_eq, csInf_singleton]

/-- A sequence of growing radii eventually gives the same physical window
on every continuous path, with simultaneous equality for all functions of it. -/
theorem radiusStop_eventually_eq_end (path : GibbsQuarticPath P K 0 0 T)
    {τ : ℝ} (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ)) :
    ∀ᶠ R : ℕ in atTop, radiusStop path (R : ℝ) τ w = τ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc.norm
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N] with R hR
  apply radiusStop_eq_end_of_forall_lt path
  exact fun s hs ↦ (hC ⟨s, hs, rfl⟩).trans_lt (hN.trans_le (by exact_mod_cast hR))

/-- On the literal harmonic reference, the continuum likelihood truncated
at increasing radii eventually equals the full physical density almost surely. -/
theorem ae_nativeStoppedWeight_eventually_eq (path : GibbsQuarticPath P K 0 0 T)
    (u : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ w ∂P, ∀ᶠ R : ℕ in atTop, nativeStoppedWeight path u R τ w = nativeWeightUntil path u
      τ w := by
  filter_upwards [path.pathwise τ hτ] with w hw
  have hshift : ContinuousOn (path.shifted w) (Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ) := hshift.add hw.1
  filter_upwards [radiusStop_eventually_eq_end path w hc] with R hR
  rw [nativeStoppedWeight_eq_weightUntil, hR]

/-- The continuum exponent obeys the printed bound at every elapsed time
on a continuous harmonic path. The matrix force is given by its actual
positive-trap and nonnegative graph-spring representation. -/
theorem nativeActionUntil_le (path : GibbsQuarticPath P K 0 0 T)
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j)
    {α κ u ρ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hK : ∀ x i, quarticForce K 0 0 x i = α * x i + κ * RootDensity.spring adj x i)
    (hρ : 0 ≤ ρ) (w : Ω) (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 ρ)) :
    (∑ i, nativeActionUntilCoord path u ρ w i) / (8 * T) ≤
      (9 * (Fintype.card ι : ℝ) * T * u / (8 * α)) * ρ := by
  let x (s : ℝ) := path.state s w
  let F (s : ℝ) (i : ι) := quarticForce K 0 0 (x s) i
  let E (i : ι) := -u * ((x 0 i) ^ 4 + (x ρ i) ^ 4)
  let b (i : ι) (s : ℝ) :=
    (-4 * u) * ((x s i) ^ 3 * F s i) + (12 * u * T) * (x s i) ^ 2 - (2 * u ^ 2) * (x s i) ^ 6
  have hx (i : ι) : ContinuousOn (fun s ↦ x s i) (Icc 0 ρ) := (continuous_apply
    i).comp_continuousOn hc
  have hF (i : ι) : ContinuousOn (fun s ↦ F s i) (Icc 0 ρ) :=
    ((continuous_apply i).comp (continuous_quarticForce K 0 0)).comp_continuousOn hc
  have hb (i : ι) : ContinuousOn (b i) (Icc 0 ρ) :=
    ((continuousOn_const.mul (((hx i).pow 3).mul (hF i))).add
      (continuousOn_const.mul ((hx i).pow 2))).sub (continuousOn_const.mul ((hx i).pow 6))
  have hG (i : ι) : IntervalIntegrable (fun s ↦ (x s i) ^ 3 * F s i) volume 0 ρ :=
    (((hx i).pow 3).mul (hF i)).intervalIntegrable_of_Icc hρ
  have hX (i : ι) (k : ℕ) : IntervalIntegrable (fun s ↦ (x s i) ^ k) volume 0 ρ :=
    ((hx i).pow k).intervalIntegrable_of_Icc hρ
  have hcoord (i : ι) : nativeActionUntilCoord path u ρ w i = E i + ∫ s in 0..ρ, b i s := by
    rw [nativeActionUntilCoord_eq_actionUntilCoord]
    unfold actionUntilCoord b
    rw [intervalIntegral.integral_sub
      (((hG i).const_mul (-4 * u)).add ((hX i 2).const_mul (12 * u * T)))
      ((hX i 6).const_mul (2 * u ^ 2)),
      intervalIntegral.integral_add ((hG i).const_mul (-4 * u)) ((hX i 2).const_mul (12 * u * T))]
    simp only [intervalIntegral.integral_const_mul]
    simp only [E, x, F]
    ring
  have hl (s : ℝ) : (∑ i, b i s) ≤ 8 * T * (9 * (Fintype.card ι : ℝ) * T * u / (8 * α)) := by
    have h := RootDensity.quartic_bulk_le hsym hpos hα hκ hu hT (x s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b, F] at *
    rw [hK]
    field_simp [hT.ne']
    ring
  have hInt : IntervalIntegrable (fun s ↦ ∑ i, b i s) volume 0 ρ :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ hb i).intervalIntegrable_of_Icc hρ
  have hi := intervalIntegral.integral_mono_on hρ hInt
    (intervalIntegrable_const (c := 8 * T * (9 * (Fintype.card ι : ℝ) * T * u / (8 * α))))
    (fun s _ ↦ hl s)
  have hEn : (∑ i, E i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (by positivity)
  apply (div_le_iff₀ (show 0 < 8 * T by positivity)).2
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum
    (fun i _ ↦ (hb i).intervalIntegrable_of_Icc hρ)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  linarith only [hEn, hi, mul_comm (8 * T) ((9 * (Fintype.card ι : ℝ) * T * u / (8 * α)) * ρ)]

/-- The fixed continuum envelope is independent of the stopping radius. -/
theorem nativeStoppedWeight_envelope (path : GibbsQuarticPath P K 0 0 T)
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j)
    {α κ u τ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hK : ∀ x i, quarticForce K 0 0 x i = α * x i + κ * RootDensity.spring adj x i)
    (hτ : 0 ≤ τ) (w : Ω) (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ)) (R : ℝ) :
    ‖nativeStoppedWeight path u R τ w‖ ≤
      (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp ((9 * (Fintype.card ι : ℝ) * T * u / (8 * α)) * τ) := by
  have hρ := radiusStop_mem_Icc path hτ (R := R) w
  have hbd := nativeActionUntil_le path hsym hpos hα hκ hu hT hK hρ.1 w
    (hc.mono (Icc_subset_Icc_right hρ.2))
  have hn (v : ι → ℝ) : 0 ≤ gibbsNormalizer v 0 K T := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hc₀ : 0 ≤ gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T :=
    div_nonneg (hn _) (hn _)
  rw [nativeStoppedWeight_eq_weightUntil, nativeWeightUntil, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hc₀ (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbd.trans ?_)) hc₀
  exact mul_le_mul_of_nonneg_left hρ.2 (by positivity)

end
end C173
