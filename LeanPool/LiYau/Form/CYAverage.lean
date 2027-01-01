/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CYExcess

/-! # Averaged control at the center of each replacement ball -/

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
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel
variable {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v)
include l
variable (Y : h.HasCYBound d R C)
include Y

omit l Y hC P in
theorem cy_volume (hs : 0 < s) (j : s ≤ R) (o : X) :
    (μ (ball o (2*s))).toReal ≤ c^4 * μ.real (closedBall o (s/8)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  have b := G.volume_double hc Dbl hs j o
  have e := G.volume_double hc Dbl (half_pos hs) (by linarith) o
  have f := G.volume_double hc Dbl (show 0 < s/4 by positivity) (by linarith) o
  have g := G.volume_double hc Dbl (show 0 < s/8 by positivity) (by linarith) o
  rw [show 2*(s/2) = s by ring] at e
  rw [show 2*(s/4) = s/2 by ring] at f
  rw [show 2*(s/8) = s/4 by ring] at g
  have q : G.V o (s/8) ≤ μ.real (closedBall o (s/8)) :=
    ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono ball_subset_closedBall)
  refine b.trans ?_
  rw [show c^4 = c*(c*(c*c)) by ring,mul_assoc,mul_assoc,mul_assoc]
  have z := zero_le_one.trans hc
  exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left (f.trans
    (mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left q z)) z)) z)) z

omit K m l Y Dbl P in
theorem cyEnd_nonneg (hr : 0 < r) (p : 0 ≤ M) (q : 0 < N) :
    0 ≤ cyEnd (correctionCost hc hC) C M N r := by
  have := correctionCost_pos hc hC
  unfold cyEnd cyStart
  positivity

theorem cy_average (hr : 0 < r) (j : 3 * r ≤ R) (o : X) (p : 0 ≤ M) (q : 0 < N)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) (k : ∀ᵐ x ∂μ, |v x| ≤ N) (n : ℕ) :
    let H := correctionCost hc hC
    let s := cyScale r n
    (⨍ x in closedBall o (s/8), h.gradExcess d a (cyEnd H C M N r) x ∂μ) ≤
      H*s^2*N^2*c^4 := by
  let : ProperSpace X := h.intrinsic_proper d m
  let H := correctionCost hc hC
  let s := cyScale r n
  obtain ⟨hs,hj⟩ := cyScale_bounds hr n
  obtain ⟨w,_,_,e,b⟩ := K.cy_iterate h d m hc Dbl hC P l Y hr j o p q i k n
  have hH : 0 < H := correctionCost_pos hc hC
  have z := h.gradExcess_bound d (w:=w) (a:=a) (o:=o) (cyEnd_nonneg hc hC hr p q) hs
    (b.mono fun _ hx => hx.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_self r hs.le) (by positivity)) _))
  have g : 0 < μ.real (closedBall o (s/8)) := ENNReal.toReal_pos
    (measure_closedBall_pos μ o (by unfold s; positivity)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  dsimp only
  rw [setAverage_eq,smul_eq_mul,inv_mul_le_iff₀ g]
  refine (z.trans e).trans ((mul_le_mul_of_nonneg_left
    (K.cy_volume h d m hc Dbl hs (by linarith) o)
    (show 0 ≤ H*s^2*N^2 by positivity)).trans_eq ?_)
  unfold H s
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
