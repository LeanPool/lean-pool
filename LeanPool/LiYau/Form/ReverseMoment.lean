/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutMoment
public import LeanPool.LiYau.Form.FarLower
public import LeanPool.LiYau.Form.FarUpper

/-! # Removing the cutoff and recovering short-time equality -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open Real
variable {M κ N J r : ℝ} {χ g : X → ℝ} {z : X}

theorem reverse_moment (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bt : b < t) (tc : t < c)
    (k : 0 < κ) (n : 0 < N) (j : 0 < J)
    (lo : ∀ s ∈ Icc a b, ∀ x : X,
      J * exp (-κ * dist x z ^ 2) ≤ ∫ y in ball z 1, p (c-s) y x ∂μ)
    (up : ∀ s ∈ Icc a b, ∀ᵐ y ∂μ, p (t-s) z y + 2 * √(h.localGamma d (p (t-s) z) y) ≤
      N * exp (-(κ+1)*dist y z ^ 2)) :
    (∫ y, p (t-b) z y * v b y ∂μ) ≤ ∫ y, p (t-a) z y * v a y ∂μ := by
  obtain ⟨M,hm,G⟩ := K.spatial_cuts h d m hA hΛ hδ L z
  obtain ⟨R,H⟩ := eventually_atTop.1 (G.and (eventually_gt_atTop 0))
  let ρ (r : ℝ) := max r R
  have P : Tendsto ρ atTop atTop := tendsto_atTop_mono (fun x => le_max_left x R) tendsto_id
  choose χ g Q using fun r => (H (ρ r) (le_max_right _ _)).1
  let I (u : ℝ) (r : ℝ) := ∫ y, χ r y * p (t-u) z y * v u y ∂μ
  have D₀ (s : ℝ) (hs : s ∈ S) (st : s < t) :
      Tendsto (I s) atTop (𝓝 (∫ y, p (t-s) z y * v s y ∂μ)) := by
    have i := (K.slice_moment h d m hA hΛ hδ L q hs hc st tc z).1
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖p (t-s) z y * v s y‖)
      (Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_) i.norm ?_
    · exact (((Q r).cont.measurable.aestronglyMeasurable.mul
        (K.mem (sub_pos.mpr st) z).aestronglyMeasurable).mul (q.1 _ hs).1.aestronglyMeasurable)
    · apply Eventually.of_forall
      intro y
      rw [mul_assoc,norm_mul,Real.norm_eq_abs,abs_of_nonneg ((Q r).range y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((Q r).range y).2
    · apply Eventually.of_forall
      intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [P.eventually (eventually_gt_atTop (dist y z))] with r hr
      rw [(Q r).one y (mem_ball.mpr hr),one_mul]
  have Z : Tendsto (fun r => M*N*2/J * exp (-(ρ r ^ 2)) *
      (∫ y in ball z 1, v c y ∂μ) * (b-a)) atTop (𝓝 0) := by
    have E := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp P))
    simpa [Function.comp_def] using (((E.const_mul (M*N*2/J)).mul_const
      (∫ y in ball z 1, v c y ∂μ)).mul_const (b-a))
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto ((D₀ b hb bt).sub (D₀ a ha (ab.trans bt))) Z
    (Eventually.of_forall fun r => K.cut_moment h d m hA hΛ hδ L q ha hb hc ab bt tc
      k n j lo up (H (ρ r) (le_max_right _ _)).2 hm (Q r)))

theorem propagate_short (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (q : D.PatchWindow v S)
    {l U : ℝ} (hl : 0 < l) (hU : 0 < U) :
    ∃ T : ℝ, 0 < T ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b-a < T →
      l ≤ c-b → c-a ≤ U →
      propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) =ᵐ[μ]
        fun y => ENNReal.ofReal (v b y) := by
  obtain ⟨κ,J,k,j,H⟩ := K.far_lower h d m hA hΛ hδ L z hl hU
  obtain ⟨T,ht,E⟩ := K.far_upper h d m hA hΛ hδ L z k
  refine ⟨T,ht,?_⟩
  intro a ha b hb c hc ab g i u
  obtain ⟨t,bt,tc⟩ := exists_between (lt_min (show b < a+T by linarith) (show b < c by linarith))
  obtain ⟨N,n,B⟩ := E _ (sub_pos.mpr bt)
  obtain ⟨r,s⟩ := lt_min_iff.mp tc
  exact K.propagate_eq_of_moment h d m hA hΛ hδ L q ha hb hc ab bt s z
    (K.reverse_moment h d m hA hΛ hδ L q ha hb hc ab bt s k n j
      (fun x hx => H _ ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      (fun x hx => B _ ⟨by linarith [hx.2],by linarith [hx.1]⟩))
end Kernel
end
end LiYau.FormData.IsDirichlet
