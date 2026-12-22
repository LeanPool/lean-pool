/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Rectangles.Prob

/-! # Path information and segment data on the rectangle tree -/

@[expose] public section

namespace Halving
namespace Rectangles

open Finset

theorem sum_range_three_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (3 * n), f k = ∑ l ∈ range n, (f (3 * l) + f (3 * l + 1) + f (3 * l + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ f (3 * n + 1 + 1),
      sum_range_succ f (3 * n + 1), sum_range_succ f (3 * n), ih, sum_range_succ _ n]
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by ring]
    ring

theorem sum_range_three_mul_ite (g : ℕ → ℝ) (n j : ℕ) (hj : j < 3) :
    ∑ k ∈ range (3 * n), (if k % 3 = j then g k else 0) = ∑ l ∈ range n, g (3 * l + j) := by
  rw [sum_range_three_mul]
  apply sum_congr rfl
  intro l _
  have h0 : (3 * l) % 3 = 0 := by omega
  have h1 : (3 * l + 1) % 3 = 1 := by omega
  have h2 : (3 * l + 2) % 3 = 2 := by omega
  interval_cases j <;> simp [h0, h1, h2]

namespace Filt

variable {Ω : Type*} [Fintype Ω] {K : Type*} [DecidableEq K] (F : Filt Ω K)

theorem nodeSum_le_of_children (k : ℕ) (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hwm : ∀ ω ω', F.obs (k + 1) ω = F.obs (k + 1) ω' → w ω = w ω') (ω : Ω) (B : ℝ)
    (hB : ∀ R : Finset Ω, (∀ ω' ∈ R, F.obs k ω' = F.obs k ω) → Set.InjOn (F.obs (k + 1)) R →
      ∑ ω' ∈ R, w ω' ≤ B) :
    F.nodeSum k w ω ≤ B := by
  obtain ⟨R, hRs, hRinj, hle⟩ := sum_div_atomMass_le_reps F.nonneg (F.obs (k + 1))
    (univ.filter (fun ω' => F.obs k ω' = F.obs k ω)) w hw0 hwm
  exact le_trans hle (hB R (fun ω' hω' => (mem_filter.1 (hRs hω')).2) hRinj)

end Filt

/--
The seg model data used by `Rectangles`, carrying `ang`, `ang_zero`, `ang_succ`, `hist_ang`,
`step_ang`.
-/
structure SegModel (Ω : Type*) [Fintype Ω] (K A : Type*) extends Filt Ω K where
  /-- The ang component of `SegModel`, of type `ℕ → Ω → A`. -/
  ang : ℕ → Ω → A
  ang_zero : ∀ ω ω', ang 0 ω = ang 0 ω'
  ang_succ : ∀ l ω ω', ang (l + 1) ω = ang (l + 1) ω' → ang l ω = ang l ω'
  hist_ang : ∀ l ω ω', obs (3 * l) ω = obs (3 * l) ω' → ang l ω = ang l ω'
  step_ang : ∀ l ω ω', obs (3 * l + 1) ω = obs (3 * l + 1) ω' → ang (l + 1) ω = ang (l + 1) ω'
  ang_step : ∀ l ω ω', obs (3 * l) ω = obs (3 * l) ω' → ang (l + 1) ω = ang (l + 1) ω' →
    obs (3 * l + 1) ω = obs (3 * l + 1) ω'
namespace SegModel

variable {Ω : Type*} [Fintype Ω] {K A : Type*} [DecidableEq K]
variable (M : SegModel Ω K A)

/-- The ang f data in the seg model construction. -/
def angF : Filt Ω A where
  μ := M.μ
  nonneg := M.nonneg
  total := M.total
  obs := M.ang
  obs_zero := M.ang_zero
  obs_succ := M.ang_succ

/-- The tl given by `M.toFilt.info (3 * l) ω`. -/
noncomputable def tl (l : ℕ) (ω : Ω) : ℝ := M.toFilt.info (3 * l) ω
/-- The vl given by `M.toFilt.info (3 * l + 1) ω`. -/
noncomputable def vl (l : ℕ) (ω : Ω) : ℝ := M.toFilt.info (3 * l + 1) ω
/-- The zl given by `M.toFilt.info (3 * l + 2) ω`. -/
noncomputable def zl (l : ℕ) (ω : Ω) : ℝ := M.toFilt.info (3 * l + 2) ω
/-- The sum over `l ∈ range n` of `M.tl l ω`. -/
noncomputable def t (n : ℕ) (ω : Ω) : ℝ := ∑ l ∈ range n, M.tl l ω
/-- The sum over `l ∈ range n` of `M.vl l ω`. -/
noncomputable def v (n : ℕ) (ω : Ω) : ℝ := ∑ l ∈ range n, M.vl l ω
/-- The sum over `l ∈ range n` of `M.zl l ω`. -/
noncomputable def z (n : ℕ) (ω : Ω) : ℝ := ∑ l ∈ range n, M.zl l ω
/-- The ell given by `-Real.logb 2 (M.toFilt.am (3 * n) ω)`. -/
noncomputable def ell (n : ℕ) (ω : Ω) : ℝ := -Real.logb 2 (M.toFilt.am (3 * n) ω)

theorem ell_eq (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) : M.ell n ω = M.t n ω + M.v n ω + M.z n ω := by
  unfold ell t v z tl vl zl
  rw [← M.toFilt.sum_info (3 * n) hω, sum_range_three_mul, sum_add_distrib, sum_add_distrib]

section

variable [DecidableEq A]

/-- The al given by `M.angF.info l ω`. -/
noncomputable def al (l : ℕ) (ω : Ω) : ℝ := M.angF.info l ω
/-- The sum over `l ∈ range n` of `M.al l ω`. -/
noncomputable def aSum (n : ℕ) (ω : Ω) : ℝ := ∑ l ∈ range n, M.al l ω

omit [DecidableEq K] in
theorem aSum_eq (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) :
    M.aSum n ω = -Real.logb 2 (M.angF.am n ω) := M.angF.sum_info n hω

theorem am_le_angAm (n : ℕ) (ω : Ω) : M.toFilt.am (3 * n) ω ≤ M.angF.am n ω :=
  atomMass_le_of_coarser M.nonneg (fun ω ω' h => M.hist_ang n ω ω' h) ω

theorem aSum_le_ell (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) : M.aSum n ω ≤ M.ell n ω := by
  rw [M.aSum_eq n hω, ell]
  have h1 := M.toFilt.am_pos (3 * n) hω
  have h2 := M.am_le_angAm n ω
  have := (Real.logb_le_logb (b := 2) (by norm_num) h1 (lt_of_lt_of_le h1 h2)).2 h2
  linarith

theorem eq5_10_ptw (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) :
    ∑ l ∈ range n, (M.al l ω - M.tl l ω) ≤ M.v n ω + M.z n ω := by
  have h1 := M.aSum_le_ell n hω
  rw [M.ell_eq n hω] at h1
  rw [sum_sub_distrib]
  unfold aSum t at *
  linarith

theorem nodeSum_angCond_le_one (l : ℕ) (ω : Ω) :
    M.toFilt.nodeSum (3 * l) (M.angF.cond l) ω ≤ 1 := by
  apply M.toFilt.nodeSum_le_of_children (3 * l) (M.angF.cond l)
    (fun ω => div_nonneg (M.angF.am_nonneg _ _) (M.angF.am_nonneg _ _))
    (fun ω₁ ω₂ h => M.angF.cond_meas l ω₁ ω₂ (M.step_ang l ω₁ ω₂ h)) ω 1
  intro R hR hinj
  have hden : ∀ ω' ∈ R, M.angF.am l ω' = M.angF.am l ω := fun ω' hω' =>
    M.angF.am_congr l (M.hist_ang l ω' ω (hR ω' hω'))
  have hinj' : Set.InjOn (M.ang (l + 1)) R := by
    intro ω₁ h₁ ω₂ h₂ heq
    exact hinj h₁ h₂ (M.ang_step l ω₁ ω₂ ((hR ω₁ h₁).trans (hR ω₂ h₂).symm) heq)
  calc ∑ ω' ∈ R, M.angF.cond l ω'
      = (∑ ω' ∈ R, massOf M.μ (M.ang (l + 1)) (M.ang (l + 1) ω')) / M.angF.am l ω := by
        rw [sum_div]
        apply sum_congr rfl
        intro ω' hω'
        rw [Filt.cond, hden ω' hω']
        rfl
    _ = (∑ a ∈ R.image (M.ang (l + 1)), massOf M.μ (M.ang (l + 1)) a) / M.angF.am l ω := by
        rw [sum_image hinj']
    _ ≤ 1 := by
        apply div_le_one_of_le₀ _ (M.angF.am_nonneg l ω)
        exact sum_massOf_image_le M.nonneg (fun ω₁ ω₂ h => M.ang_succ l ω₁ ω₂ h) R ω
          (fun ω' hω' => M.hist_ang l ω' ω (hR ω' hω'))

theorem logb_angCond_div (l : ℕ) {ω : Ω} (hω : 0 < M.μ ω) :
    Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l) ω) = M.tl l ω - M.al l ω := by
  rw [Real.logb_div (M.angF.cond_pos l hω).ne' (M.toFilt.cond_pos _ hω).ne', tl, al,
    Filt.info, Filt.info]
  ring

theorem eq5_10_pos (n : ℕ) (hμ : ∀ ω, 0 < M.μ ω) :
    ∑ ω, M.μ ω * ∑ l ∈ range n, max (M.al l ω - M.tl l ω) 0
      ≤ ∑ ω, M.μ ω * (M.v n ω + M.z n ω) + n / Real.log 2 := by
  have hsplit : ∀ x : ℝ, max x 0 = x + max (-x) 0 := by
    intro x
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hptw : ∀ ω, ∑ l ∈ range n, max (M.al l ω - M.tl l ω) 0
      ≤ (M.v n ω + M.z n ω) + ∑ l ∈ range n,
        max (Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l) ω)) 0 := by
    intro ω
    rw [sum_congr rfl (fun l _ => hsplit (M.al l ω - M.tl l ω)), sum_add_distrib]
    have h1 := M.eq5_10_ptw n (hμ ω)
    have h2 : ∑ l ∈ range n, max (-(M.al l ω - M.tl l ω)) 0
        = ∑ l ∈ range n, max (Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l) ω)) 0 := by
      apply sum_congr rfl; intro l _
      rw [M.logb_angCond_div l (hμ ω)]; congr 1; ring
    linarith
  calc ∑ ω, M.μ ω * ∑ l ∈ range n, max (M.al l ω - M.tl l ω) 0
      ≤ ∑ ω, M.μ ω * ((M.v n ω + M.z n ω) + ∑ l ∈ range n,
          max (Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l) ω)) 0) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hptw ω) (M.nonneg ω)
    _ = ∑ ω, M.μ ω * (M.v n ω + M.z n ω) + ∑ l ∈ range n, ∑ ω, M.μ ω *
          max (Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l) ω)) 0 := by
        rw [sum_comm (s := range n)]
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro ω _
        rw [mul_add, mul_sum]
    _ ≤ ∑ ω, M.μ ω * (M.v n ω + M.z n ω) + ∑ l ∈ range n, 1 / Real.log 2 := by
        gcongr with l hl
        exact M.toFilt.step_posPart_expect (3 * l) (M.angF.cond l) hμ
          (fun ω => M.angF.cond_pos l (hμ ω)) (fun ω => M.nodeSum_angCond_le_one l ω)
    _ = ∑ ω, M.μ ω * (M.v n ω + M.z n ω) + n / Real.log 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

end

/-- The numerical seg weights used in the seg model estimate. -/
noncomputable def segWeights (j : ℕ) (wl : ℕ → Ω → ℝ) (hw0 : ∀ l ω, 0 ≤ wl l ω)
    (hwm : ∀ l ω ω', M.obs (3 * l + j + 1) ω = M.obs (3 * l + j + 1) ω' → wl l ω = wl l ω')
    (hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + j) (wl l) ω ≤ 1) : M.toFilt.Weights :=
  M.toFilt.mixWeights (fun k => k % 3 = j) (fun k => wl (k / 3))
    (fun k _ ω => hw0 (k / 3) ω)
    (fun k hk ω ω' h => hwm (k / 3) ω ω' (by rwa [show 3 * (k / 3) + j + 1 = k + 1 by omega]))
    (fun k hk ω => by
      have := hwn (k / 3) ω
      rwa [show 3 * (k / 3) + j = k by omega] at this)

theorem sum_logb_segWeights (j : ℕ) (hj : j < 3) (wl : ℕ → Ω → ℝ) (hw0 : ∀ l ω, 0 ≤ wl l ω)
    (hwm : ∀ l ω ω', M.obs (3 * l + j + 1) ω = M.obs (3 * l + j + 1) ω' → wl l ω = wl l ω')
    (hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + j) (wl l) ω ≤ 1) (n : ℕ)
    {ω : Ω} (hω : 0 < M.μ ω) :
    ∑ k ∈ range (3 * n),
        Real.logb 2 ((M.segWeights j wl hw0 hwm hwn).w k ω / M.toFilt.cond k ω)
      = ∑ l ∈ range n, Real.logb 2 (wl l ω / M.toFilt.cond (3 * l + j) ω) := by
  have hterm : ∀ k, Real.logb 2 ((M.segWeights j wl hw0 hwm hwn).w k ω / M.toFilt.cond k ω)
      = if k % 3 = j then Real.logb 2 (wl (k / 3) ω / M.toFilt.cond k ω) else 0 := by
    intro k
    change Real.logb 2 ((if k % 3 = j then wl (k / 3) else M.toFilt.cond k) ω /
      M.toFilt.cond k ω) = _
    split_ifs with h
    · rfl
    · rw [div_self (M.toFilt.cond_pos k hω).ne', Real.logb_one]
  rw [sum_congr rfl (fun k _ => hterm k),
    sum_range_three_mul_ite (fun k => Real.logb 2 (wl (k / 3) ω / M.toFilt.cond k ω)) n j hj]
  apply sum_congr rfl; intro l _
  rw [show (3 * l + j) / 3 = l by omega]

theorem segWeights_pos (j : ℕ) (wl : ℕ → Ω → ℝ) (hw0 : ∀ l ω, 0 ≤ wl l ω)
    (hwm : ∀ l ω ω', M.obs (3 * l + j + 1) ω = M.obs (3 * l + j + 1) ω' → wl l ω = wl l ω')
    (hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + j) (wl l) ω ≤ 1)
    (hpos : ∀ l ω, 0 < M.μ ω → 0 < wl l ω) :
    ∀ k ω, 0 < M.μ ω → 0 < (M.segWeights j wl hw0 hwm hwn).w k ω := by
  intro k ω hω
  change 0 < (if k % 3 = j then wl (k / 3) else M.toFilt.cond k) ω
  split_ifs
  · exact hpos _ ω hω
  · exact M.toFilt.cond_pos k hω

theorem seg_tail (j : ℕ) (hj : j < 3) (wl : ℕ → Ω → ℝ) (hw0 : ∀ l ω, 0 ≤ wl l ω)
    (hwm : ∀ l ω ω', M.obs (3 * l + j + 1) ω = M.obs (3 * l + j + 1) ω' → wl l ω = wl l ω')
    (hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + j) (wl l) ω ≤ 1)
    (hpos : ∀ l ω, 0 < M.μ ω → 0 < wl l ω) (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => s < ∑ l ∈ range n,
        Real.logb 2 (wl l ω / M.toFilt.cond (3 * l + j) ω)), M.μ ω ≤ (2 : ℝ) ^ (-s) := by
  refine le_trans (sum_filter_le_of_imp M.nonneg _ (fun ω => s < ∑ k ∈ range (3 * n),
      Real.logb 2 ((M.segWeights j wl hw0 hwm hwn).w k ω / M.toFilt.cond k ω)) ?_)
    (M.toFilt.lr_tail_log _ (M.segWeights_pos j wl hw0 hwm hwn hpos) (3 * n) s)
  intro ω hω h
  rwa [M.sum_logb_segWeights j hj wl hw0 hwm hwn n hω]

theorem seg_expect (j : ℕ) (hj : j < 3) (wl : ℕ → Ω → ℝ) (hw0 : ∀ l ω, 0 ≤ wl l ω)
    (hwm : ∀ l ω ω', M.obs (3 * l + j + 1) ω = M.obs (3 * l + j + 1) ω' → wl l ω = wl l ω')
    (hwn : ∀ l ω, M.toFilt.nodeSum (3 * l + j) (wl l) ω ≤ 1)
    (hμ : ∀ ω, 0 < M.μ ω) (hpos : ∀ l ω, 0 < wl l ω) (n : ℕ) :
    ∑ ω, M.μ ω * ∑ l ∈ range n, Real.logb 2 (wl l ω / M.toFilt.cond (3 * l + j) ω) ≤ 0 := by
  have h := M.toFilt.lr_expect_log (M.segWeights j wl hw0 hwm hwn) hμ
    (fun k ω => M.segWeights_pos j wl hw0 hwm hwn (fun l ω _ => hpos l ω) k ω (hμ ω)) (3 * n)
  rwa [sum_congr rfl (fun ω _ => by rw [M.sum_logb_segWeights j hj wl hw0 hwm hwn n (hμ ω)])] at h

section

variable [DecidableEq A]

omit [DecidableEq K] in
theorem angCond_meas (l : ℕ) (ω ω' : Ω)
    (h : M.obs (3 * l + 0 + 1) ω = M.obs (3 * l + 0 + 1) ω') :
    M.angF.cond l ω = M.angF.cond l ω' :=
  M.angF.cond_meas l ω ω' (M.step_ang l ω ω' h)

theorem lemma5_4_t_tail (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => M.aSum n ω + s < M.t n ω), M.μ ω ≤ (2 : ℝ) ^ (-s) := by
  refine le_trans (sum_filter_le_of_imp M.nonneg _ _ ?_)
    (M.seg_tail 0 (by norm_num) (fun l => M.angF.cond l)
      (fun l ω => div_nonneg (M.angF.am_nonneg _ _) (M.angF.am_nonneg _ _))
      M.angCond_meas (fun l ω => M.nodeSum_angCond_le_one l ω)
      (fun l ω hω => M.angF.cond_pos l hω) n s)
  intro ω hω h
  have : ∑ l ∈ range n, Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l + 0) ω)
      = M.t n ω - M.aSum n ω := by
    rw [t, aSum, ← sum_sub_distrib]
    exact sum_congr rfl (fun l _ => M.logb_angCond_div l hω)
  rw [this]; linarith

theorem lemma5_4_t_expect (hμ : ∀ ω, 0 < M.μ ω) (n : ℕ) :
    ∑ ω, M.μ ω * M.t n ω ≤ ∑ ω, M.μ ω * M.aSum n ω := by
  have h := M.seg_expect 0 (by norm_num) (fun l => M.angF.cond l)
      (fun l ω => div_nonneg (M.angF.am_nonneg _ _) (M.angF.am_nonneg _ _))
      M.angCond_meas (fun l ω => M.nodeSum_angCond_le_one l ω) hμ
      (fun l ω => M.angF.cond_pos l (hμ ω)) n
  have : ∀ ω, ∑ l ∈ range n, Real.logb 2 (M.angF.cond l ω / M.toFilt.cond (3 * l + 0) ω)
      = M.t n ω - M.aSum n ω := by
    intro ω
    rw [t, aSum, ← sum_sub_distrib]
    exact sum_congr rfl (fun l _ => M.logb_angCond_div l (hμ ω))
  simp only [this, mul_sub, sum_sub_distrib] at h
  linarith

end

/-- The rdata data used by `SegModel`, carrying `rr`, `meas`, `pos`, `init`, `ang_eq5_1`. -/
structure RData (q Cq Cv C8 : ℝ) where
  /-- The rr component of `RData`, of type `ℕ → Ω → ℝ`. -/
  rr : ℕ → Ω → ℝ
  meas : ∀ k ω ω', M.obs k ω = M.obs k ω' → rr k ω = rr k ω'
  pos : ∀ k ω, 0 < rr k ω
  init : ∀ ω, rr 0 ω ≤ 1
  ang_eq5_1 : ∀ l ω (R : Finset Ω), (∀ ω' ∈ R, M.obs (3 * l) ω' = M.obs (3 * l) ω) →
    Set.InjOn (M.obs (3 * l + 1)) R → ∑ ω' ∈ R, rr (3 * l + 1) ω' ^ q ≤ Cq * rr (3 * l) ω ^ q
  vert_eq5_4 : ∀ l ω (R : Finset Ω), (∀ ω' ∈ R, M.obs (3 * l + 1) ω' = M.obs (3 * l + 1) ω) →
    Set.InjOn (M.obs (3 * l + 1 + 1)) R → ∑ ω' ∈ R, rr (3 * l + 1 + 1) ω' ≤ Cv * rr (3 * l + 1) ω
  space_eq5_3 : ∀ l ω, rr (3 * l + 2 + 1) ω ≤ C8 * rr (3 * l + 2) ω

variable {M}
variable {q Cq Cv C8 : ℝ}

namespace RData

variable (R : M.RData q Cq Cv C8)

/-- The w a given by `R.rr (3 * l + 1) ω ^ q / (Cq * R.rr (3 * l) ω ^ q)`. -/
noncomputable def wA (l : ℕ) (ω : Ω) : ℝ := R.rr (3 * l + 1) ω ^ q / (Cq * R.rr (3 * l) ω ^ q)
/-- The w v given by `R.rr (3 * l + 1 + 1) ω / (Cv * R.rr (3 * l + 1) ω)`. -/
noncomputable def wV (l : ℕ) (ω : Ω) : ℝ := R.rr (3 * l + 1 + 1) ω / (Cv * R.rr (3 * l + 1) ω)

variable (hCq : 0 < Cq) (hCv : 0 < Cv)
include hCq in
omit [DecidableEq K] in
theorem wA_pos (l : ℕ) (ω : Ω) : 0 < R.wA l ω :=
  div_pos (Real.rpow_pos_of_pos (R.pos _ ω) q)
    (mul_pos hCq (Real.rpow_pos_of_pos (R.pos _ ω) q))
include hCv in
omit [DecidableEq K] in
theorem wV_pos (l : ℕ) (ω : Ω) : 0 < R.wV l ω :=
  div_pos (R.pos _ ω) (mul_pos hCv (R.pos _ ω))

omit [DecidableEq K] in
theorem wA_meas (l : ℕ) (ω ω' : Ω) (h : M.obs (3 * l + 0 + 1) ω = M.obs (3 * l + 0 + 1) ω') :
    R.wA l ω = R.wA l ω' := by
  unfold wA
  rw [R.meas _ ω ω' h, R.meas _ ω ω' (M.obs_succ _ ω ω' h)]

omit [DecidableEq K] in
theorem wV_meas (l : ℕ) (ω ω' : Ω) (h : M.obs (3 * l + 1 + 1) ω = M.obs (3 * l + 1 + 1) ω') :
    R.wV l ω = R.wV l ω' := by
  unfold wV
  rw [R.meas _ ω ω' h, R.meas _ ω ω' (M.obs_succ _ ω ω' h)]

include hCq in
theorem wA_node (l : ℕ) (ω : Ω) : M.toFilt.nodeSum (3 * l + 0) (R.wA l) ω ≤ 1 := by
  apply M.toFilt.nodeSum_le_of_children (3 * l + 0) (R.wA l) (fun ω => (R.wA_pos hCq l ω).le)
    (R.wA_meas l) ω 1
  intro S hS hinj
  have hden : ∀ ω' ∈ S, R.rr (3 * l) ω' = R.rr (3 * l) ω := fun ω' hω' => R.meas _ _ _ (hS ω' hω')
  have hpos : 0 < Cq * R.rr (3 * l) ω ^ q := mul_pos hCq (Real.rpow_pos_of_pos (R.pos _ ω) q)
  calc ∑ ω' ∈ S, R.wA l ω' = (∑ ω' ∈ S, R.rr (3 * l + 1) ω' ^ q) / (Cq * R.rr (3 * l) ω ^ q) := by
        rw [sum_div]; apply sum_congr rfl; intro ω' hω'; rw [wA, hden ω' hω']
    _ ≤ 1 := div_le_one_of_le₀ (R.ang_eq5_1 l ω S hS hinj) hpos.le

include hCv in
theorem wV_node (l : ℕ) (ω : Ω) : M.toFilt.nodeSum (3 * l + 1) (R.wV l) ω ≤ 1 := by
  apply M.toFilt.nodeSum_le_of_children (3 * l + 1) (R.wV l) (fun ω => (R.wV_pos hCv l ω).le)
    (R.wV_meas l) ω 1
  intro S hS hinj
  have hden : ∀ ω' ∈ S, R.rr (3 * l + 1) ω' = R.rr (3 * l + 1) ω := fun ω' hω' =>
    R.meas _ _ _ (hS ω' hω')
  have hpos : 0 < Cv * R.rr (3 * l + 1) ω := mul_pos hCv (R.pos _ ω)
  calc ∑ ω' ∈ S, R.wV l ω' = (∑ ω' ∈ S, R.rr (3 * l + 1 + 1) ω') / (Cv * R.rr (3 * l + 1) ω) := by
        rw [sum_div]; apply sum_congr rfl; intro ω' hω'; rw [wV, hden ω' hω']
    _ ≤ 1 := div_le_one_of_le₀ (R.vert_eq5_4 l ω S hS hinj) hpos.le

/-- The sum over `l ∈ range n` of `Real.logb 2 (R.wA l ω / M.toFilt.cond (3 * l + 0) ω)`. -/
noncomputable def YA (n : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range n, Real.logb 2 (R.wA l ω / M.toFilt.cond (3 * l + 0) ω)
/-- The sum over `l ∈ range n` of `Real.logb 2 (R.wV l ω / M.toFilt.cond (3 * l + 1) ω)`. -/
noncomputable def YV (n : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range n, Real.logb 2 (R.wV l ω / M.toFilt.cond (3 * l + 1) ω)

include hCq hCv in
theorem eq5_8_ptw (hq : 0 < q) (hC8 : 0 < C8) (n : ℕ) {ω : Ω} (hω : 0 < M.μ ω) :
    (1 / q) * M.t n ω + M.v n ω ≤ -Real.logb 2 (R.rr (3 * n) ω)
      + n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8)
      + (1 / q) * R.YA n ω + R.YV n ω := by
  set x : ℕ → ℝ := fun k => Real.logb 2 (R.rr k ω) with hx
  have hlogpow : ∀ k, Real.logb 2 (R.rr k ω ^ q) = q * x k := fun k =>
    Real.logb_rpow_eq_mul_logb_of_pos (R.pos k ω)
  have hA : R.YA n ω = q * ∑ l ∈ range n, x (3 * l + 1) - n * Real.logb 2 Cq
      - q * ∑ l ∈ range n, x (3 * l) + M.t n ω := by
    have : ∀ l ∈ range n, Real.logb 2 (R.wA l ω / M.toFilt.cond (3 * l + 0) ω)
        = (q * x (3 * l + 1) - q * x (3 * l) + M.toFilt.info (3 * l) ω) - Real.logb 2 Cq := by
      intro l _
      simp only [add_zero]
      have h1 := R.wA_pos hCq l ω
      have h2 := M.toFilt.cond_pos (3 * l) hω
      have h3 := Real.rpow_pos_of_pos (R.pos (3 * l) ω) q
      rw [Real.logb_div h1.ne' h2.ne', wA, Real.logb_div (Real.rpow_pos_of_pos (R.pos _ ω) q).ne'
        (mul_pos hCq h3).ne', Real.logb_mul hCq.ne' h3.ne', hlogpow, hlogpow, Filt.info]
      ring
    unfold YA t tl
    rw [sum_congr rfl this]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    ring
  have hV : R.YV n ω = ∑ l ∈ range n, x (3 * l + 1 + 1) - n * Real.logb 2 Cv
      - ∑ l ∈ range n, x (3 * l + 1) + M.v n ω := by
    have : ∀ l ∈ range n, Real.logb 2 (R.wV l ω / M.toFilt.cond (3 * l + 1) ω)
        = (x (3 * l + 1 + 1) - x (3 * l + 1) + M.toFilt.info (3 * l + 1) ω) - Real.logb 2 Cv := by
      intro l _
      have h1 := R.wV_pos hCv l ω
      have h2 := M.toFilt.cond_pos (3 * l + 1) hω
      rw [Real.logb_div h1.ne' h2.ne', wV, Real.logb_div (R.pos _ ω).ne'
        (mul_pos hCv (R.pos _ ω)).ne', Real.logb_mul hCv.ne' (R.pos _ ω).ne', Filt.info]
      ring
    unfold YV v vl
    rw [sum_congr rfl this]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have hS : ∑ l ∈ range n, x (3 * l + 2 + 1) ≤ n * Real.logb 2 C8 + ∑ l ∈ range n, x (3 * l +
      2) := by
    have : ∀ l ∈ range n, x (3 * l + 2 + 1) ≤ Real.logb 2 C8 + x (3 * l + 2) := by
      intro l _
      simp only [hx]
      rw [← Real.logb_mul hC8.ne' (R.pos _ ω).ne']
      exact (Real.logb_le_logb (b := 2) (by norm_num) (R.pos _ ω)
        (mul_pos hC8 (R.pos _ ω))).2 (R.space_eq5_3 l ω)
    calc _ ≤ ∑ l ∈ range n, (Real.logb 2 C8 + x (3 * l + 2)) := sum_le_sum this
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hT : ∑ l ∈ range n, x (3 * l) - ∑ l ∈ range n, x (3 * l + 2 + 1) = x 0 - x (3 * n) := by
    rw [← sum_sub_distrib]
    have := sum_range_sub' (fun l => x (3 * l)) n
    simp only [mul_zero] at this
    rw [← this]
    apply sum_congr rfl; intro l _
    rw [show 3 * (l + 1) = 3 * l + 2 + 1 by ring]
  have hx0 : x 0 ≤ 0 := Real.logb_nonpos (b := 2) (by norm_num) (R.pos 0 ω).le (R.init ω)
  have h32 : ∀ l, 3 * l + 1 + 1 = 3 * l + 2 := fun l => by ring
  simp only [h32] at hV
  have hqinv : 0 < 1 / q := by positivity
  have key : (1 / q) * M.t n ω = (1 / q) * R.YA n ω + (1 / q) * (n * Real.logb 2 Cq)
      + ∑ l ∈ range n, x (3 * l) - ∑ l ∈ range n, x (3 * l + 1) := by
    rw [hA]; field_simp; ring
  rw [key]
  have : Real.logb 2 Cq / q = (1 / q) * Real.logb 2 Cq := by ring
  rw [this]
  nlinarith [hV, hS, hT, hx0]

include hCq hCv in
theorem eq5_8_tail (hq : 0 < q) (hC8 : 0 < C8) (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => -Real.logb 2 (R.rr (3 * n) ω)
        + n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s
        < (1 / q) * M.t n ω + M.v n ω), M.μ ω ≤ 2 * (2 : ℝ) ^ (-s) := by
  have hA := M.seg_tail 0 (by norm_num) R.wA (fun l ω => (R.wA_pos hCq l ω).le) R.wA_meas
    (R.wA_node hCq) (fun l ω _ => R.wA_pos hCq l ω) n s
  have hV := M.seg_tail 1 (by norm_num) R.wV (fun l ω => (R.wV_pos hCv l ω).le) R.wV_meas
    (R.wV_node hCv) (fun l ω _ => R.wV_pos hCv l ω) n s
  refine le_trans (sum_filter_le_of_imp M.nonneg _
    (fun ω => s < R.YA n ω ∨ s < R.YV n ω) ?_) ?_
  · intro ω hω h
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have := R.eq5_8_ptw hCq hCv hq hC8 n hω
    have hqinv : 0 ≤ 1 / q := by positivity
    have : (1 / q) * R.YA n ω ≤ (1 / q) * s := mul_le_mul_of_nonneg_left hcon.1 hqinv
    linarith [hcon.2]
  · refine le_trans (sum_filter_le_add M.nonneg _ (fun ω => s < R.YA n ω)
      (fun ω => s < R.YV n ω) (fun ω h => h)) ?_
    have hA' : ∑ ω ∈ univ.filter (fun ω => s < R.YA n ω), M.μ ω ≤ (2 : ℝ) ^ (-s) := hA
    have hV' : ∑ ω ∈ univ.filter (fun ω => s < R.YV n ω), M.μ ω ≤ (2 : ℝ) ^ (-s) := hV
    linarith

include hCq hCv in
theorem eq5_8_expect (hq : 0 < q) (hC8 : 0 < C8) (hμ : ∀ ω, 0 < M.μ ω) (n : ℕ) :
    ∑ ω, M.μ ω * ((1 / q) * M.t n ω + M.v n ω)
      ≤ ∑ ω, M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω))
        + n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) := by
  have hA := M.seg_expect 0 (by norm_num) R.wA (fun l ω => (R.wA_pos hCq l ω).le) R.wA_meas
    (R.wA_node hCq) hμ (fun l ω => R.wA_pos hCq l ω) n
  have hV := M.seg_expect 1 (by norm_num) R.wV (fun l ω => (R.wV_pos hCv l ω).le) R.wV_meas
    (R.wV_node hCv) hμ (fun l ω => R.wV_pos hCv l ω) n
  have hqinv : 0 ≤ 1 / q := by positivity
  set c := n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8)
  have hA' : ∑ ω, M.μ ω * R.YA n ω ≤ 0 := hA
  have hV' : ∑ ω, M.μ ω * R.YV n ω ≤ 0 := hV
  calc ∑ ω, M.μ ω * ((1 / q) * M.t n ω + M.v n ω)
      ≤ ∑ ω, (M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω)) + M.μ ω * c
          + (1 / q) * (M.μ ω * R.YA n ω) + M.μ ω * R.YV n ω) := by
        apply sum_le_sum; intro ω _
        calc M.μ ω * ((1 / q) * M.t n ω + M.v n ω)
            ≤ M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω) + c + (1 / q) * R.YA n ω + R.YV n ω) :=
              mul_le_mul_of_nonneg_left (R.eq5_8_ptw hCq hCv hq hC8 n (hμ ω)) (M.nonneg ω)
          _ = _ := by ring
    _ = ∑ ω, M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω)) + c
          + (1 / q) * ∑ ω, M.μ ω * R.YA n ω + ∑ ω, M.μ ω * R.YV n ω := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, M.total, ← mul_sum]
        ring
    _ ≤ ∑ ω, M.μ ω * (-Real.logb 2 (R.rr (3 * n) ω)) + c := by
        have : (1 / q) * ∑ ω, M.μ ω * R.YA n ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hqinv hA'
        linarith

end RData

end SegModel

end Rectangles
end Halving
