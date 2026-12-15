/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Demo.Run
public import LeanPool.FigureEight.Shooting.FigureEight
import LeanPool.FigureEight.Shooting.Zero
import LeanPool.FigureEight.Symmetry.Extension
import LeanPool.FigureEight.Symmetry.Lobe
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The figure-eight stays within `1/100` of the demo curve

The figure-eight stays within `1/100` of the demo curve.
-/

@[expose] public section

open ComplexConjugate

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-! ### symmetries of the demo curve -/

lemma demoCurve_neg (θ : ℝ) : demoCurve (-θ) = -demoCurve θ := by
  apply Complex.ext
  · change demoX (-θ) = -demoX θ
    simp only [demoX, mul_neg, Real.sin_neg]; ring
  · change demoY (-θ) = -demoY θ
    simp only [demoY, mul_neg, Real.sin_neg]; ring

lemma sin_shift (n : ℕ) (θ : ℝ) : Real.sin (n * (θ + Real.pi)) = (-1) ^ n * Real.sin (n * θ) := by
  rw [mul_add, Real.sin_add_nat_mul_pi]

lemma demoCurve_shift (θ : ℝ) : demoCurve (θ + Real.pi) = -conj (demoCurve θ) := by
  have s1 : Real.sin (θ + Real.pi) = -Real.sin θ := Real.sin_add_pi θ
  have e : ∀ n : ℕ, Real.sin ((n : ℝ) * (θ + Real.pi)) = (-1) ^ n * Real.sin ((n : ℝ) * θ) :=
    fun n => sin_shift n θ
  have s5 := e 5; have s7 := e 7; have s11 := e 11; have s13 := e 13
  have s2 := e 2; have s4 := e 4; have s8 := e 8; have s10 := e 10; have s14 := e 14; have s16 :=
      e 16
  norm_num at s5 s7 s11 s13 s2 s4 s8 s10 s14 s16
  apply Complex.ext
  · change demoX (θ + Real.pi) = -demoX θ
    simp only [demoX]; rw [s1, s5, s7, s11, s13]; ring
  · simp only [Complex.neg_im, Complex.conj_im, neg_neg]
    change demoY (θ + Real.pi) = demoY θ
    simp only [demoY]; rw [s2, s4, s8, s10, s14, s16]

/-- reduction to a quarter period -/
lemma reduce_quarter {x : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hodd : ∀ t, x (-t) = -x t)
    (hhalf : ∀ t, x (t + T / 2) = -conj (x t))
    (hq : ∀ t ∈ Icc 0 (T / 4), ‖x t - demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100) :
    ∀ t, ‖x t - demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100 := by
  have hper : Function.Periodic (fun t => ‖x t - demoCurve (2 * Real.pi * t / T)‖) (T / 2) := by
    intro t
    dsimp only
    rw [hhalf, show 2 * Real.pi * (t + T / 2) / T = 2 * Real.pi * t / T + Real.pi by
      field_simp, demoCurve_shift,
      show -conj (x t) - -conj (demoCurve (2 * Real.pi * t / T)) =
        -conj (x t - demoCurve (2 * Real.pi * t / T)) by rw [map_sub]; ring,
      norm_neg, Complex.norm_conj]
  have hev : ∀ t, ‖x (-t) - demoCurve (2 * Real.pi * (-t) / T)‖ = ‖x t - demoCurve (2 * Real.pi * t
      / T)‖ := by
    intro t
    rw [hodd, show 2 * Real.pi * (-t) / T = -(2 * Real.pi * t / T) by ring, demoCurve_neg,
      show -x t - -demoCurve (2 * Real.pi * t / T) = -(x t - demoCurve (2 * Real.pi * t / T))
          by ring,
      norm_neg]
  intro t
  obtain ⟨r, hr, e⟩ := hper.exists_mem_Ico₀ (by positivity) t
  rw [e]
  rcases le_total r (T / 4) with h | h
  · exact hq r ⟨hr.1, h⟩
  · have h1 := hev (T / 2 - r)
    have h2 := hper.sub_eq r
    rw [show -(T / 2 - r) = r - T / 2 by ring, h2] at h1
    rw [h1]
    exact hq _ ⟨by linarith [hr.2], by linarith⟩

/-! ### the kernel certificate and its chain -/

/-- The demo-comparison certificate: every demo chunk succeeds. -/
structure DCert : Prop where
  chunks : ∀ k < 10, runD hd 40 (XS k) (DAS k) (DBS k) (DCS k) =
    some (XS (k + 1), DAS (k + 1), DBS (k + 1), DCS (k + 1))

theorem demo_chain (hdc : DCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ k ≤ 10, St.mem (αz z (tk k)) (XS k) ∧ CS.mem (φD hh (tk k) + αD) (DAS k) ∧
      CS.mem (1599 * αD - φD hh (tk k)) (DBS k) ∧ CS.mem (1601 * αD + φD hh (tk k)) (DCS k) ∧
      ∀ j < k, ∀ s ∈ Icc (tk j) (tk (j + 1)), GoodD hh (αz z) s := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk 0 = 0 := by simp [tk]
    have hφ : φD hh 0 = 0 := by simp [φD]
    rw [h0, hφ, αz0]
    refine ⟨X0_mem hz, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have := rotN_mem baseA_mem 1 oneCS_mem
      simp only [Nat.cast_one, one_mul, zero_add] at this
      simpa [DAS, A0] using this
    · have := rotN_mem baseA_mem 1599 oneCS_mem
      simp only [Nat.cast_ofNat, zero_add] at this
      simpa [DBS, B0] using this
    · have := rotN_mem baseA_mem 1601 oneCS_mem
      simp only [Nat.cast_ofNat, zero_add] at this
      simpa [DCS, C0] using this
  | succ k ih =>
    intro hk
    obtain ⟨hx, hA, hB, hC, hprev⟩ := ih (Nat.le_of_succ_le hk)
    have hk' : k < 10 := hk
    obtain ⟨hy, hA', hB', hC', hall⟩ :=
      runD_sound (αzD z) hh_pos hdOK 40 (tk_dom hk') (hdc.chunks k hk') hx hA hB hC
    rw [tk_succ] at hy hA' hB' hC' hall
    refine ⟨hy, hA', hB', hC', fun j hj s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hprev j h s hs
    · subst h; exact hall (by norm_num) s hs

theorem demo_good (hdc : DCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ s ∈ Icc 0 τ0, GoodD hh (αz z) s := by
  intro s hs
  obtain ⟨j, hj, hsj⟩ := cover hs
  exact (demo_chain hdc hz 10 le_rfl).2.2.2.2 j hj s hsj

lemma φD_eq (t : ℝ) : φD hh t = 2 * Real.pi * t / (12 * τ0) := by
  have := τ0_pos.ne'
  unfold φD αD hh; field_simp; ring

lemma rot_symm_zero : rot.symm 0 = 2 := by decide

theorem demo_quarter (hdc : DCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {ε : ℝ}
    (h : ArcData τ0 ε (yz z)) :
    ∀ t ∈ Icc 0 (3 * τ0), ‖Qf τ0 (yz z) t 0 - demoCurve (2 * Real.pi * t / (12 * τ0))‖ ≤ 1 / 100 :=
        by
  intro t ht
  have hg := demo_good hdc hz
  have hτ := τ0_pos
  rcases le_total t τ0 with h1 | h1
  · have hm := (hg t ⟨ht.1, h1⟩).1
    have e : Qf τ0 (yz z) t 0 = (αz z t).1 0 := by
      have := congrArg (fun p => p.1 0) (lift_Q_y h t ⟨ht.1, h1⟩)
      simpa [lift, yz] using this
    rw [e, ← φD_eq]; exact hm
  rcases le_total t (2 * τ0) with h2 | h2
  · have hs : 2 * τ0 - t ∈ Icc 0 τ0 := ⟨by linarith, by linarith⟩
    have hm := (hg _ hs).2.1
    have e : Qf τ0 (yz z) t 0 = conj ((αz z (2 * τ0 - t)).1 1) := by
      have := congrArg (fun p => p.1 0) (lift_Q_refl h _ hs)
      rw [show 2 * τ0 - (2 * τ0 - t) = t by ring] at this
      simpa [lift, yz, sw01] using this
    have ea : 2 * Real.pi * t / (12 * τ0) = 1600 * αD - φD hh (2 * τ0 - t) := by
      rw [φD_eq]; unfold αD; field_simp; ring
    rw [e, ea]; exact hm
  · have hs : t - 2 * τ0 ∈ Icc 0 τ0 := ⟨by linarith, by linarith [ht.2]⟩
    have hm := (hg _ hs).2.2
    have e : Qf τ0 (yz z) t 0 = -conj ((αz z (t - 2 * τ0)).1 2) := by
      have := congrArg (fun p => p.1 0) (lift_Q_add h (t - 2 * τ0))
      rw [show t - 2 * τ0 + 2 * τ0 = t by ring, lift_Q_y h _ hs] at this
      simpa [lift, yz, rot_symm_zero] using this
    have ea : 2 * Real.pi * t / (12 * τ0) = 1600 * αD + φD hh (t - 2 * τ0) := by
      rw [φD_eq]; unfold αD; field_simp; ring
    rw [e, ea]; exact hm

theorem fig8_demo_of_cert (hc : Cert) (hdc : DCert) :
    ∃ x T, IsFigureEight 3 x T ∧ ∀ t, ‖x t - demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100 := by
  obtain ⟨z, hz, hF⟩ := exists_zero hc
  obtain ⟨ε, hε, hsep⟩ := sep_nbhd hc hz
  have ha := arc hc hz hF hε hsep
  have hf := figure_eight_of_arc ha (lobe hc hz)
  refine ⟨_, _, hf, reduce_quarter hf.period_pos hf.odd hf.half_period ?_⟩
  intro t ht
  rw [show 12 * τ0 / 4 = 3 * τ0 by ring] at ht
  exact demo_quarter hdc hz ha t ht

end Fig8C
