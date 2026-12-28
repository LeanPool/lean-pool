/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdA
public import LeanPool.MandelbrotLocalConnectivity.BuA

/-! # The exterior coordinate of a hole, continued into the hole

`chart : PBw.Chart`, the statement 8.7 of `notes-review/PartB-blueprint.md` (MLC/BuA.lean). With
`g (z) = 1 / (z (φ(1/z) - a))`, holomorphic without zeros in the unit disk,
`m(s, w) = g(0) w / g(s/w)` is a holomorphic motion of `{0} ∪ {|w| ≥ 1}` that fixes `0`; at the
time `1/ρ` it is `w ↦ φ(ρ w) - a` up to a factor. By the theorems of Słodkowski and Bers-Royden it
extends
to a quasiconformal map of the plane; `Rd.loc_lin` makes the inverse linear near `a`. -/

public section

open Set Filter Topology Metric Complex
open MLC.Rd (Qc)

noncomputable section
namespace MLC.Pt

lemma qc_mul {a : ℂ} (ha : a ≠ 0) : Qc (Homeomorph.mulLeft₀ a ha) := Str.geometric_mul ha

/-- the motion -/
lemma ext_motion {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) (hi : InjOn (fun z => z * g z) (ball 0 1)) :
    Slod.IsMot ({0} ∪ {w : ℂ | 1 ≤ ‖w‖}) fun s w => g 0 * w / g (s / w) :=
  by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hm :
    ∀ s ∈ ball (0 : ℂ) 1, ∀ w ∈ ({0} ∪ {w : ℂ | 1 ≤ ‖w‖} : Set ℂ), s / w ∈ ball (0 : ℂ) 1 :=
    fun s hs w hw => by
    rcases hw with rfl | hw
    · simp
    · rw [mem_ball_zero_iff] at hs ⊢
      have hw : 1 ≤ ‖w‖ := hw
      rw [norm_div, div_lt_one (by linarith)]; linarith
  refine ⟨fun w _ => ?_, fun w hw => ?_, fun s hs w hw v hv e => ?_⟩
  · simp only [zero_div]; exact mul_div_cancel_left₀ w (h0 0 z0)
  · exact
      (differentiableOn_const _).div (hg.comp (by fun_prop) fun s hs => hm s hs w hw)
        fun s hs => h0 _ (hm s hs w hw)
  · have n1 := h0 _ (hm s hs w hw)
    have n2 := h0 _ (hm s hs v hv)
    have e1 : w * g (s / v) = v * g (s / w) :=
      by
      have e' : g 0 * w / g (s / w) = g 0 * v / g (s / v) := e
      rw [div_eq_div_iff n1 n2] at e'
      exact mul_left_cancel₀ (h0 0 z0) (by linear_combination e')
    by_cases hw0 : w = 0
    · have e3 : v * g (s / w) = 0 := by rw [← e1, hw0, zero_mul]
      rw [hw0]; exact ((mul_eq_zero.1 e3).resolve_right n1).symm
    by_cases hv0 : v = 0
    · have e3 : w * g (s / v) = 0 := by rw [e1, hv0, zero_mul]
      exact absurd e3 (mul_ne_zero hw0 n2)
    by_cases hs0 : s = 0
    · rw [hs0, zero_div, zero_div] at e1; exact mul_right_cancel₀ (h0 0 z0) e1
    have e2 : s / w = s / v :=
      hi (hm s hs w hw) (hm s hs v hv)
        (by
          change s / w * g (s / w) = s / v * g (s / v)
          field_simp; linear_combination -e1)
    field_simp at e2
    exact e2.symm

/-- the exterior map in the coordinate `1/z` -/
lemma ext_inv {φ : ℂ → ℂ} {a : ℂ} (hd : DifferentiableOn ℂ φ (closedBall 0 1)ᶜ)
    (hi : InjOn φ (closedBall 0 1)ᶜ) (ht : Tendsto φ (cocompact ℂ) (cocompact ℂ))
    (ha : a ∉ φ '' (closedBall 0 1)ᶜ) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) ∧
          InjOn (fun z => z * g z) (ball 0 1) ∧
            ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ * g w⁻¹ = (φ w - a)⁻¹ :=
  by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set ψ : ℂ → ℂ := fun z => if z = 0 then 0 else (φ z⁻¹ - a)⁻¹ with hψ
  have hin : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → z⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := fun z hz h =>
    by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 h)).2 (mem_ball_zero_iff.1 hz)
  have hne : ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, φ w - a ≠ 0 := fun w hw h =>
    ha ⟨w, hw, sub_eq_zero.1 h⟩
  have p0 : ψ 0 = 0 := ite_eq_left rfl
  have p1 : ∀ z, z ≠ 0 → ψ z = (φ z⁻¹ - a)⁻¹ := fun z hz => ite_eq_right hz
  have hO : IsOpen (closedBall (0 : ℂ) 1)ᶜ := isClosed_closedBall.isOpen_compl
  have d1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → DifferentiableAt ℂ ψ z := fun z hz h =>
    by
    have h1 : DifferentiableAt ℂ (fun z => (φ z⁻¹ - a)⁻¹) z :=
      by
      have h2 : DifferentiableAt ℂ φ z⁻¹ :=
        (hd _ (hin z hz h)).differentiableAt (hO.mem_nhds (hin z hz h))
      exact ((h2.comp z (differentiableAt_inv h)).sub_const a).inv (hne _ (hin z hz h))
    exact
      h1.congr_of_eventuallyEq
        (by filter_upwards [isOpen_ne.mem_nhds h] with x hx using p1 x hx)
  have c0 : ContinuousAt ψ 0 :=
    by
    rw [continuousAt_iff_punctured_nhds, p0]
    have h1 : Tendsto (fun z : ℂ => φ z⁻¹) (𝓝[≠] 0) (cocompact ℂ) :=
      by
      rw [← Metric.cobounded_eq_cocompact] at ht ⊢
      exact ht.comp tendsto_inv₀_nhdsNE_zero
    have h2 : Tendsto (fun z : ℂ => φ z⁻¹ - a) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
      by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact.comp h1
    refine (tendsto_inv₀_cobounded.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (p1 z hz).symm
  have dψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    by
    have h1 :=
      (differentiableOn_compl_singleton_and_continuousAt_iff (f := ψ)
            (isOpen_ball.mem_nhds z0)).1
        ⟨fun z hz => (d1 z hz.1 hz.2).differentiableWithinAt, c0⟩
    exact h1
  have iψ : InjOn ψ (ball 0 1) := fun z hz w hw e =>
    by
    by_cases h1 : z = 0 <;> by_cases h2 : w = 0
    · rw [h1, h2]
    · rw [h1, p0, p1 w h2] at e; exact absurd e.symm (inv_ne_zero (hne _ (hin w hw h2)))
    · rw [h2, p0, p1 z h1] at e; exact absurd e (inv_ne_zero (hne _ (hin z hz h1)))
    · rw [p1 z h1, p1 w h2] at e
      exact
        inv_injective
          (hi (hin z hz h1) (hin w hw h2) (sub_left_injective (inv_injective e)))
  have hg : ∀ z, z * dslope ψ 0 z = ψ z := fun z =>
    by
    have := sub_smul_dslope ψ 0 z
    rwa [sub_zero, p0, sub_zero, smul_eq_mul] at this
  refine
    ⟨dslope ψ 0, (differentiableOn_dslope (isOpen_ball.mem_nhds z0)).2 dψ, fun z hz h => ?_,
      fun z hz w hw e => iψ hz hw (by simpa only [hg] using e), fun w hw => ?_⟩
  · by_cases h1 : z = 0
    · rw [h1, dslope_same] at h
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball dψ iψ z0 h
    · have h2 := hg z
      rw [h, mul_zero] at h2
      exact h1 (iψ hz z0 (by rw [p0, ← h2]))
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hg, p1 _ (inv_ne_zero hw0), inv_inv]

/-- **8.7** -/
theorem chart : PBw.Chart := by
  intro φ a ρ hρ hd hi ht ha
  obtain ⟨g, g1, g2, g3, g4⟩ := ext_inv hd hi ht ha
  have r0 : 0 < ρ := by linarith
  have rc : (ρ : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have rn : ‖(ρ : ℂ)‖ = ρ := by rw [norm_real, Real.norm_of_nonneg r0.le]
  have hS := Near.schottky Uz.planeUnif
  have hs : ((ρ : ℂ)⁻¹) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, rn]
    exact inv_lt_one_of_one_lt₀ hρ
  obtain ⟨M, m1, m2, m3⟩ := Slod.slodkowski hS (ext_motion g1 g2 g3)
  obtain ⟨b, -, hb⟩ := BersR.isQCAnalytic hS m1 m2 hs
  set T : ℂ ≃ₜ ℂ := hb.1.1.homeomorph _
  have hT : Qc T := ⟨_, Str.geometric hb⟩
  have T1 : ∀ w ∈ ({0} ∪ {w : ℂ | 1 ≤ ‖w‖} : Set ℂ), T w = g 0 * w / g ((ρ : ℂ)⁻¹ / w) :=
    m3 _ hs
  have g00 : g 0 ≠ 0 := g2 0 (mem_ball_self one_pos)
  have T0 : T 0 = 0 := by rw [T1 0 (.inl rfl), mul_zero, zero_div]
  have k0 : g 0 / ρ ≠ 0 := div_ne_zero g00 rc
  set E : ℂ ≃ₜ ℂ :=
    ((Homeomorph.mulLeft₀ _ k0).trans T.symm).trans (Homeomorph.mulLeft₀ _ rc) with hE
  have E1 : ∀ z, E z = ρ * T.symm (g 0 / ρ * z) := fun z => rfl
  have qE : Qc E := ((qc_mul k0).trans hT.symm).trans (qc_mul rc)
  have E0 : E 0 = 0 := by rw [E1, mul_zero, T.symm_apply_eq.2 T0.symm, mul_zero]
  have E2 : ∀ w : ℂ, ρ ≤ ‖w‖ → E (φ w - a) = w := fun w hw =>
    by
    have w0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 : 1 < ‖w‖ := by linarith
    have h2 : φ w - a ≠ 0 := fun h =>
      ha
        ⟨w, by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact h1,
          sub_eq_zero.1 h⟩
    have h3 : T (w / ρ) = g 0 / ρ * (φ w - a) :=
      by
      rw [T1 _ (.inr (by change 1 ≤ ‖w / ρ‖; rw [norm_div, rn, le_div_iff₀ r0]; linarith)),
        show (ρ : ℂ)⁻¹ / (w / ρ) = w⁻¹ by field_simp]
      have h4 := g4 w h1
      have h5 : g w⁻¹ ≠ 0 :=
        g2 _ (by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h1)
      have h6 : w = g w⁻¹ * (φ w - a) :=
        by
        generalize g w⁻¹ = G at h4
        field_simp at h4
        linear_combination -h4
      rw [div_eq_iff h5]
      linear_combination (g 0 / ρ) * h6
    rw [E1, ← h3, T.symm_apply_apply, mul_div_cancel₀ _ rc]
  obtain ⟨S, s1, -, s3, l, l0, δ, d0, s4⟩ := Rd.loc_lin qE E0 r0
  obtain ⟨K, hK⟩ := qE.trans s1
  refine
    ⟨(Homeomorph.subRight a).trans (E.trans S), ⟨K, ?_⟩, fun w hw => ?_, δ, d0, l, l0,
      fun z hz => s4 (z - a) (by rwa [mem_ball, dist_eq_norm] at hz)⟩
  · have := TnE.geo_trans hK (-a)
    simp only [← sub_eq_add_neg] at this
    exact this
  · change S (E (φ w - a)) = w
    rw [E2 w hw, s3 w hw]

end MLC.Pt
