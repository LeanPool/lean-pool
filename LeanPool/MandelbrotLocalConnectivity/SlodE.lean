/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SlodD
public import LeanPool.MandelbrotLocalConnectivity.Transport124

/-! # Słodkowski's theorem in the forms used in the library

* `Slod.moving : Moving.Slodkowski` and `Slod.transport : Transport.Slodkowski`, from Schottky's
  theorem;
* `Slod.motionExt : Centers.MotionExt`, from Schottky's theorem and the Bers-Royden bound for
  motions of the plane, `Transport.MotionQc`. All clauses of
  `MotionExt` but the last, on the dilatation, are proved (`Slod.ext`); with
  `Transport.motionQc_of_ext` this shows that `MotionExt` and `MotionQc` are equivalent.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Slod
open MLC.Near (Schottky)

variable {A : Set ℂ} {m : ℂ → ℂ → ℂ}

/-- Słodkowski's theorem with the time maps as homeomorphisms -/
theorem exists_motion (hS : Schottky) (h : IsMot A m) :
    ∃ M : Transport.Motion, ∀ s ∈ ball (0 : ℂ) 1, ∀ a ∈ A, M.H s a = m s a :=
  by
  obtain ⟨M, hM, hMs, hMe⟩ := slodkowski hS h
  choose! n hn using hMs
  have hc := hM.continuousOn hS
  have hci := hM.continuousOn_inv hS hn
  have hslice :
    ∀ {F : ℂ → ℂ → ℂ},
      ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball 0 1 ×ˢ univ) →
        ∀ s ∈ ball (0 : ℂ) 1, Continuous (F s) :=
    fun hF s hs => by
    rw [← continuousOn_univ]
    exact hF.comp (f := fun z : ℂ => (s, z)) (by fun_prop) fun z _ => ⟨hs, trivial⟩
  classical
  let H : ℂ → ℂ ≃ₜ ℂ := fun s =>
    if hs : s ∈ ball (0 : ℂ) 1 then
      { toFun := M s
        invFun := n s
        left_inv := fun z => hM.inj s hs trivial trivial (hn s hs _)
        right_inv := hn s hs
        continuous_toFun := hslice hc s hs
        continuous_invFun := hslice hci s hs }
    else Homeomorph.refl ℂ
  have h1 : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, H s z = M s z := fun s hs z => by
    simp only [H, dite_eq_left hs]; rfl
  have h2 : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, (H s).symm z = n s z := fun s hs z => by
    simp only [H, dite_eq_left hs]; rfl
  refine
    ⟨⟨H, fun z => ?_, fun z => (hM.hol z trivial).congr fun s hs => h1 s hs z,
        hc.congr fun p hp => h1 _ hp.1 _, hci.congr fun p hp => h2 _ hp.1 _⟩,
      fun s hs a ha => (h1 s hs a).trans (hMe s hs a ha)⟩
  rw [h1 0 (mem_ball_self one_pos)]; exact hM.start z trivial

/-- **Słodkowski's theorem**, the statement of `MLC/Transport.lean` -/
theorem transport (hS : Schottky) : Transport.Slodkowski := fun _ _ h0 h1 h2 =>
  exists_motion hS ⟨h0, h1, h2⟩

/-- **Słodkowski's theorem**, the statement of `MLC/MovingC.lean` -/
theorem moving (hS : Schottky) : Moving.Slodkowski := Transport.slodkowski_mov (transport hS)

/-- the motion of `Centers.MotionExt`, with the parameter `μ = μ₀ + R s` -/
theorem ext (hS : Schottky) {A : Set ℂ} {μ₀ : ℂ} {R : ℝ} {F : ℂ → ℂ → ℂ} (hR : 0 < R)
    (h1 : ∀ a ∈ A, DifferentiableOn ℂ (fun μ => F μ a) (ball μ₀ R))
    (h2 : ∀ μ ∈ ball μ₀ R, InjOn (F μ) A) (h3 : ∀ a ∈ A, F μ₀ a = a) :
    ∃ M : Transport.Motion, ∀ a ∈ A, ∀ μ ∈ ball μ₀ R, M.H ((μ - μ₀) / R) a = F μ a :=
  by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hmem : ∀ s ∈ ball (0 : ℂ) 1, μ₀ + R * s ∈ ball μ₀ R := fun s hs =>
    by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hR.le];
    exact mul_lt_of_lt_one_right hR hs
  obtain ⟨M, hM⟩ :=
    exists_motion hS (A := A) (m := fun s a => F (μ₀ + R * s) a)
      ⟨fun a ha => by simpa using h3 a ha, fun a ha => (h1 a ha).comp (by fun_prop) hmem,
        fun s hs => h2 _ (hmem s hs)⟩
  refine ⟨M, fun a ha μ hμ => ?_⟩
  rw [mem_ball, dist_eq_norm] at hμ
  rw [hM _
      (by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le,
          div_lt_one hR];
        exact hμ)
      a ha,
    mul_div_cancel₀ _ hR', add_sub_cancel]

lemma rescale_cont (μ₀ : ℂ) (R : ℝ) :
    Continuous fun p : ℂ × ℂ => ((p.1 - μ₀) / (R : ℂ), p.2) :=
  by
  have h : Continuous fun p : ℂ × ℂ => (p.1 - μ₀) * (R : ℂ)⁻¹ :=
    (continuous_fst.sub continuous_const).mul continuous_const
  simp only [div_eq_mul_inv]
  exact h.prodMk continuous_snd

lemma rescale_maps {μ₀ : ℂ} {R : ℝ} (hR : 0 < R) :
    MapsTo (fun p : ℂ × ℂ => ((p.1 - μ₀) / (R : ℂ), p.2)) (ball μ₀ R ×ˢ univ)
      (ball 0 1 ×ˢ univ) :=
  fun p hp => by
  have := hp.1
  rw [mem_ball, dist_eq_norm] at this
  exact
    ⟨by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR];
      exact this, trivial⟩

lemma rescale_motion (M : Transport.Motion) {μ₀ : ℂ} {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℂ × ℂ => M.H ((p.1 - μ₀) / R) p.2) (ball μ₀ R ×ˢ univ) ∧
      ContinuousOn (fun p : ℂ × ℂ => (M.H ((p.1 - μ₀) / R)).symm p.2) (ball μ₀ R ×ˢ univ) :=
  by
  have h1 := M.cont.comp (rescale_cont μ₀ R).continuousOn (rescale_maps hR)
  have h2 := M.cont_symm.comp (rescale_cont μ₀ R).continuousOn (rescale_maps hR)
  exact ⟨h1, h2⟩

lemma rescale_qc (hQ : Transport.MotionQc) (M : Transport.Motion) {μ₀ μ : ℂ} {R : ℝ}
    (hR : 0 < R) (hμ : ‖μ - μ₀‖ ≤ R / 2) : Centers.Qc 3 (M.H ((μ - μ₀) / R)) :=
  by
  refine hQ M _ ?_
  rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; linarith

/--
`Centers.MotionExt` from Słodkowski's theorem and the Bers-Royden bound for motions of the plane
-/
theorem motionExt (hS : Schottky) (hQ : Transport.MotionQc) : Centers.MotionExt :=
  by
  intro A μ₀ R F hR h1 h2 h3
  obtain ⟨M, hM⟩ := ext hS hR h1 h2 h3
  have k3 : M.H ((μ₀ - μ₀) / R) = Homeomorph.refl ℂ := by
    rw [sub_self, zero_div]; exact Homeomorph.ext M.start
  exact
    ⟨fun μ => M.H ((μ - μ₀) / R), hM, k3, (rescale_motion M hR).1, (rescale_motion M hR).2,
      fun _ hμ => rescale_qc hQ M hR hμ⟩

end MLC.Slod
