/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbU

/-! # Tools for the pull-back argument (`Tun.PullBack`), XI: the index, once more

`exists_idx` is `Ctx.orient` (`MLC/PbT.lean`) with the additional statement that the index is
continuous on the points over the closed sector, as a structure `Idx`. `idx_L`: over `L` the point
`2 s` is in a cone at an odd multiple of `2πi`, and the index determines which.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- the index of the closed sector in the strip -/
structure Idx (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) (y' : ℂ) (Φ : ℂ → ℂ) (ε : ℝ) (k : ℂ → ℤ)
    (δ B : ℝ) : Prop where
  δ0 : 0 < δ
  δε : δ ≤ ε / 2
  B0 : 0 < B
  cont : ContinuousOn (fun s => (k s : ℂ)) (St ε ∩ Φ ⁻¹' closure (Sec (Rb c) y t t'))
  shift :
    ∀ s ∈ St ε, Φ s ∈ closure (Sec (Rb c) y t t') → ∀ m : ℤ, k (s + 2 * π * I * m) = k s + m
  wind :
    ∀ s ∈ St δ,
      Φ s ∈ closure (Sec (Rb c) y t t') →
        -(B * s.re) ≤ s.im - 2 * π * k s ∧ s.im - 2 * π * k s ≤ 2 * π + B * s.re
  two :
    ∀ s ∈ St δ,
      Φ s ∈ closure (Sec' (Rb c) n y y' t t') →
        k (2 * s) = 2 * k s ∨ k (2 * s) = 2 * k s + 1
  left :
    ∀ s ∈ St δ,
      ∀ θ u, 0 < u → Φ s = Rb c θ u → θ ∈ Icc t (t + (t' - t) / 2 ^ n) → k (2 * s) = 2 * k s
  right :
    ∀ s ∈ St δ,
      ∀ θ u,
        0 < u →
          Φ s = Rb c θ u → θ ∈ Icc (t' - (t' - t) / 2 ^ n) t' → k (2 * s) = 2 * k s + 1

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- **The index** `k` of the closed sector in the strip: the statement of `orient`, and `k` is
continuous -/
theorem exists_idx : ∃ (k : ℂ → ℤ) (δ B : ℝ), Idx c n y t t' y' Φ ε k δ B := by
  obtain ⟨Ω, L, C, δ₀, κ⟩ := X.exists_kap
  obtain ⟨B, hB, d, hd, hdδ, h1⟩ := X.kp_bound κ
  obtain ⟨w, hw, h2⟩ := X.pp_four κ
  obtain ⟨E, w', hw', g1, g2, g3⟩ := X.halves κ
  obtain ⟨d', hd', h3⟩ := X.pot (lt_min hw hw')
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hε := X.Z.pos
  have hδ₀ := κ.δε
  set δ := min d d' with hδ
  have hδ0 : 0 < δ := lt_min hd hd'
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (hdδ.trans hδ₀)
  set D := closure (Sec' (Rb c) n y y' t t') with hD
  have tp : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- the integers
  have hk : ∀ s, ∃ k : ℤ, s ∈ St ε → Φ s ∈ closure (Sec (Rb c) y t t') → kp Ω L Φ s =
      2 * π * I * k := fun s => by
    by_cases h : s ∈ St ε ∧ Φ s ∈ closure (Sec (Rb c) y t t')
    · obtain ⟨k, hk⟩ := int_of_exp (X.kp_exp κ.oe κ.le h.1 h.2); exact ⟨k, fun _ _ => hk⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose k hk using hk
  have inj : ∀ {a b : ℤ}, (2 * π * I * a : ℂ) = 2 * π * I * b → a = b := fun h => by
      exact_mod_cast mul_left_cancel₀ tp h
  have hS : ∀ s ∈ St δ, s ∈ St ε ∧ 2 * s ∈ St ε ∧ s ∈ St (ε / 2) := fun s hs => ⟨St_mono (by
      linarith) hs, two_St (St_mono hδε hs), St_mono hδε hs⟩
  have hD2 : ∀ s ∈ St δ, Φ s ∈ D → Φ s ∈ closure (Sec (Rb c) y t t') ∧ Φ (2 * s) ∈ closure (Sec
      (Rb c) y t t') := fun s hs h => by
    rw [← X.Z.dyn s (hS s hs).2.2]; exact X.clos_two h
  set A : Set ℂ := St ε ∩ Φ ⁻¹' D with hA
  have hcl : ∀ s ∈ St δ, s ∈ closure A → s ∈ A := fun s hs h => ⟨(hS s hs).1, by
    have h4 : ContinuousWithinAt Φ A s := (X.Z.cont s (hS s hs).1).mono inter_subset_left
    have h5 : Φ s ∈ closure D := h4.mem_closure h fun x (hx : x ∈ A) => hx.2
    rwa [hD, isClosed_closure.closure_eq] at h5⟩
  have hppc : ContinuousOn (pp (kp Ω L Φ)) (A ∩ St δ) := by
    have h4 := X.kp_cont κ.oc κ.lc
    exact (h4.comp (f := fun s => 2 * s) (by fun_prop) fun s (hs : s ∈ A ∩ St δ) => ⟨(hS s
        hs.2).2.1, (hD2 s hs.2 hs.1.2).2⟩).sub (continuousOn_const.mul (h4.mono fun s (hs : s ∈ A
        ∩ St δ) => ⟨hs.1.1, (hD2 s hs.2 hs.1.2).1⟩))
  have hppe : ∀ s ∈ A ∩ St δ, exp (pp (kp Ω L Φ) s) = 1 := fun s hs => by
    rw [pp, exp_sub, X.kp_exp κ.oe κ.le (hS s hs.2).2.1 (hD2 s hs.2 hs.1.2).2, two_mul, exp_add,
        X.kp_exp κ.oe κ.le hs.1.1 (hD2 s hs.2 hs.1.2).1]; norm_num
  -- the points that are not on the four rays are interior
  have hint : ∀ s ∈ A ∩ St δ, (∀ u, 0 < u → u < w → u < w' → Φ s ≠ Rb c t u ∧ Φ s ≠ Rb c t' u ∧ Φ
      s ≠ Rb c (t + (t' - t) / 2 ^ n) u ∧ Φ s ≠ Rb c (t' - (t' - t) / 2 ^ n) u) → A ∈ 𝓝 s :=
      fun s hs h => by
    have h4 : Φ s ∈ Sec' (Rb c) n y y' t t' := by
      refine (X.clos' hs.1.2).resolve_right fun h5 => ?_
      have h6 := h3 s (St_mono (min_le_right _ _) hs.2)
      obtain ⟨o1, o2⟩ := X.over_ne hs.1.1
      have key : ∀ {θ : ℝ} {u : ℝ}, 0 < u → Rb c θ u = Φ s → u < w ∧ u < w' := fun {θ u} hu e => by
        rw [← e, X.A.X.gr _ _ hu] at h6; exact lt_min_iff.1 h6
      rcases h5 with ((h5 | ⟨u, hu, e⟩) | h5 | ⟨u, hu, e⟩) | (h5 | ⟨u, hu, e⟩) | h5 | ⟨u, hu, e⟩
      · exact o1 h5
      · exact (h u hu (key hu e).1 (key hu e).2).1 e.symm
      · exact o1 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.1 e.symm
      · exact o2 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.2.1 e.symm
      · exact o2 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.2.2 e.symm
    filter_upwards [(Str.St_open ε).mem_nhds hs.1.1, (X.Z.cont.continuousAt ((Str.St_open
        ε).mem_nhds hs.1.1)).preimage_mem_nhds (X.sec'_open.mem_nhds h4)] with x hx hx'
    exact ⟨hx, subset_closure hx'⟩
  have tl : t ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨le_rfl, by linarith⟩
  have tl' : t + (t' - t) / 2 ^ n ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨by linarith, le_rfl⟩
  have tr : t' ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨by linarith, le_rfl⟩
  have tr' : t' - (t' - t) / 2 ^ n ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨le_rfl, by linarith⟩
  -- a point over the ray `t`
  obtain ⟨u₀, hu₀, h4⟩ := X.reach X.A.C.land X.hy hδ0
  obtain ⟨u, hu, hu1⟩ : ∃ u, 0 < u ∧ u < min u₀ (min w w') := exists_between (lt_min hu₀ (lt_min
      hw hw'))
  simp only [lt_min_iff] at hu1
  obtain ⟨s₀, hs₀, e₀⟩ := h4 u hu hu1.1
  -- the two values
  have H1 : ∀ s ∈ A ∩ St δ, pp (kp Ω L Φ) s ∈ ({0, 2 * π * I} : Set ℂ) := by
    refine clop (Str.St_convex δ).isPreconnected (Str.St_open δ) hcl hppc hppe (fun s hs h => hint
        s hs fun u hu hu1 hu2 => ?_) ⟨s₀, hs₀, fun _ => Or.inl ((h2 s₀ (hS s₀ hs₀).2.2 u hu
        hu1.2.1).1 (Or.inl e₀))⟩
    obtain ⟨f1, f2⟩ := h2 s (hS s hs.2).2.2 u hu hu1
    exact ⟨fun e => h (Or.inl (f1 (Or.inl e))), fun e => h (Or.inr (f2 (Or.inl e))),
        fun e => h (Or.inl (f1 (Or.inr e))), fun e => h (Or.inr (f2 (Or.inr e)))⟩
  have H2 : ∀ s ∈ A ∩ St δ, pp (kp Ω L Φ) s - E s ∈ ({0} : Set ℂ) := by
    refine clop (Str.St_convex δ).isPreconnected (Str.St_open δ) hcl (hppc.sub (g1.mono
        inter_subset_left)) (fun s hs => by rw [exp_sub, hppe s hs, g2 s hs.1.1 hs.1.2, div_one])
        (fun s hs h => hint s hs fun u hu hu1 hu2 => ?_)
      ⟨s₀, hs₀, fun h => by
        rw [(h2 s₀ (hS s₀ hs₀).2.2 u hu hu1.2.1).1 (Or.inl e₀), (g3 s₀ h.1 t u hu hu1.2.2 e₀).1
            tl]; simp⟩
    obtain ⟨f1, f2⟩ := h2 s (hS s hs.2).2.2 u hu hu1
    have f3 := fun θ => g3 s hs.1.1 θ u hu hu2
    refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
    · rw [f1 (Or.inl e), (f3 _ e).1 tl]; simp
    · rw [f2 (Or.inl e), (f3 _ e).2 tr]; simp
    · rw [f1 (Or.inr e), (f3 _ e).1 tl']; simp
    · rw [f2 (Or.inr e), (f3 _ e).2 tr']; simp
  -- from `pp` to `k`
  have hpk : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 2 * π * I * ((k (2 * s) - 2 * k s : ℤ) : ℂ)
      := fun s hs h => by
    rw [pp, hk s (hS s hs).1 (hD2 s hs h).1, hk _ (hS s hs).2.1 (hD2 s hs h).2]; push_cast; ring
  have hp0 : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 0 → k (2 * s) = 2 * k s := fun s hs h h5 => by
    rw [hpk s hs h] at h5
    have := inj (b := 0) (by rw [h5]; simp); omega
  have hp1 : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 2 * π * I → k (2 * s) = 2 * k s + 1 :=
      fun s hs h h5 => by
    rw [hpk s hs h] at h5
    have := inj (b := 1) (by rw [h5]; simp); omega
  refine ⟨k, δ, B, hδ0, hδε, hB, ?_, fun s hs h m => ?_, fun s hs h => ?_, fun s hs h => ?_,
      fun s hs θ u hu e hθ => ?_, fun s hs θ u hu e hθ => ?_⟩
  · refine ((X.kp_cont κ.oc κ.lc).div_const (2 * π * I)).congr fun s hs => ?_
    simp only; rw [hk s hs.1 hs.2, mul_div_cancel_left₀ _ tp]
  · have h5 := X.kp_shift (L := L) κ.op hs m
    rw [hk s hs h, hk _ (st_int hs m) (by rw [X.per hs]; exact h)] at h5
    exact inj (by rw [h5]; push_cast; ring)
  · obtain ⟨j, j1, j2⟩ := h1 s (St_mono (min_le_left _ _) hs) h
    rw [hk s (hS s hs).1 h] at j1
    rw [inj j1]; exact j2
  · rcases H1 s ⟨⟨(hS s hs).1, h⟩, hs⟩ with h5 | h5
    · exact Or.inl (hp0 s hs h h5)
    · exact Or.inr (hp1 s hs h h5)
  · have h5 : Φ s ∈ D := by rw [e]; exact X.left_clos hθ hu
    have h6 := h3 s (St_mono (min_le_right _ _) hs)
    rw [e, X.A.X.gr _ _ hu, lt_min_iff] at h6
    have h7 := H2 s ⟨⟨(hS s hs).1, h5⟩, hs⟩
    rw [(g3 s (hS s hs).1 θ u hu h6.2 e).1 hθ, sub_zero] at h7
    exact hp0 s hs h5 h7
  · have h5 : Φ s ∈ D := by rw [e]; exact X.right_clos hθ hu
    have h6 := h3 s (St_mono (min_le_right _ _) hs)
    rw [e, X.A.X.gr _ _ hu, lt_min_iff] at h6
    have h7 := H2 s ⟨⟨(hS s hs).1, h5⟩, hs⟩
    rw [(g3 s (hS s hs).1 θ u hu h6.2 e).2 hθ] at h7
    exact hp1 s hs h5 (sub_eq_zero.1 h7)

/-- **Over `L`**: `2 s` is in a cone at `2πi (2 k s + 1)`. -/
theorem idx_L {k : ℂ → ℤ} {δ B : ℝ} (J : Idx c n y t t' y' Φ ε k δ B)
    (hd : deriv (f c)^[n] y' ≠ 0) :
    ∃ C > 0,
      ∃ d > 0,
        d ≤ δ ∧
          ∀ s ∈ St d,
            Φ s ∈ Lc c n y' t t' →
              ‖2 * s - 2 * π * I * ((2 * k s + 1 : ℤ) : ℂ)‖ ≤ C * (2 * s).re :=
  by
  obtain ⟨C, hC, d₁, hd₁, h1⟩ := X.off_cone
  obtain ⟨d₂, hd₂, h2⟩ := X.L_off hd
  obtain ⟨d₃, hd₃, h3⟩ := X.Z.cone C _ (isClosed_closure.isOpen_compl.mem_nhds (y_lc X.A))
  have hδ := J.δ0; have hB := J.B0; have hδε := J.δε; have hε := X.Z.pos
  set d := min (min δ (d₁ / 2)) (min (min d₂ d₃) (1 / (B + C))) with hdd
  have hp := Real.pi_gt_three
  refine
    ⟨C, hC, d, by positivity, (min_le_left _ _).trans (min_le_left _ _), fun s hs hL => ?_⟩
  have hs0 := hs.1
  have i1 : s ∈ St δ := St_mono ((min_le_left _ _).trans (min_le_left _ _)) hs
  have i2 : 2 * s ∈ St d₁ :=
    two_St (St_mono ((min_le_left _ _).trans (min_le_right _ _)) hs)
  have i3 : s ∈ St d₂ :=
    St_mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hs
  have i4 : s.re < d₃ :=
    hs.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have i5 : s.re < 1 / (B + C) :=
    hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ (by positivity)] at i5
  have h4 := h2 s i3 hL
  rw [X.Z.dyn s (St_mono hδε i1)] at h4
  obtain ⟨m, hm⟩ := h1 _ i2 h4
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · exfalso
    have e : 2 * s - 2 * π * I * ((2 * j : ℤ) : ℂ) = 2 * (s + 2 * π * I * ((-j : ℤ) : ℂ)) :=
      by push_cast; ring
    have e1 : (s + 2 * π * I * ((-j : ℤ) : ℂ)).re = s.re := by simp
    rw [e, norm_mul] at hm
    have h5 :=
      h3 (s + 2 * π * I * ((-j : ℤ) : ℂ)) ⟨by rw [e1]; exact hs0, by rw [e1]; exact i4⟩
        (by rw [e1]; simp at hm ⊢; linarith)
    rw [X.per (St_mono (by linarith) i1)] at h5
    exact h5 (subset_closure hL)
  · have h5 := (Complex.abs_im_le_norm _).trans hm
    have e1 :
      (2 * s - 2 * π * I * ((2 * j + 1 : ℤ) : ℂ)).im = 2 * s.im - 2 * π * (2 * j + 1) := by
      simp
    have e2 : (2 * s).re = 2 * s.re := by simp
    rw [e1, e2, abs_le] at h5
    obtain ⟨w1, w2⟩ := J.wind s i1 (subset_closure (lc_sub X.A hL))
    have h6 : (k s : ℝ) < j + 1 := by nlinarith [h5.1, h5.2]
    have h7 : (j : ℝ) < k s + 1 := by nlinarith [h5.1, h5.2]
    have h6 : k s < j + 1 := by exact_mod_cast h6
    have h7 : j < k s + 1 := by exact_mod_cast h7
    obtain rfl : j = k s := by omega
    exact hm

end Ctx
end MLC.Pb
