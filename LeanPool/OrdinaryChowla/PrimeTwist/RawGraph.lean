/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PolynomialEdge
public import LeanPool.OrdinaryChowla.PrimeTwist.ChartWindow

/-!
# Raw comparison graph at the terminal level

Central divisibility, polynomial comparisons and a horizontal chart
bound imply the hypotheses needed for rational clearance.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q : ℝ}

/-- Every horizontal chart residual stays uniformly bounded on the working interval. -/
def HorizontalControl (W : α → ℝ) (N A : ℕ) (K h Y x : ℝ) (v : ℕ → α → ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ ((A + 3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K

/-- Every prescribed comparison, before rational clearance. The same
coefficient adjustment works on all of them. -/
structure RawGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K h Y Q : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  support : ∀ ⦃i j p q⦄, (p, q) ∈ E i j → i ∈ V ∧ j ∈ V
  horizontal : ∀ i ∈ V, HorizontalControl W N A K h Y (X i) (v i)
  edge : ∀ ⦃i j p q⦄, (p, q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c D K (h * X i / q) (h / Q)) ∧
      ∀ s, 0 < s → s ≤ N →
        (M : ℤ) ^ s ∣ D s + (q : ℤ) ^ s * τ i s - (p : ℤ) ^ s * τ j s

omit [Fintype α] in
/-- Capping the horizontal coordinate anywhere on the comparison window. -/
theorem HorizontalControl.opposite {x t R : ℝ} {w : ℕ → α → ℝ}
    (hv : HorizontalControl W N A K h Y x w)
    (hA : 1 ≤ A) (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (hW : ∀ i, |W i| ≤ R) (ht : |t - h * x| ≤ 3 * h) :
    ∀ i, |vectorEval N w t i| ≤ K + 4 * R := by
  obtain ⟨hu, hpt⟩ := localTime_extended hY hx hh ht
  have hc : (4 : ℝ) ≤ ((A + 3 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ A + 3 by omega)
  have hb := hv _ (hu.trans hc)
  rw [hpt] at hb
  intro i
  let u := localTime h x Y t
  have hid : vectorEval N w t i =
      chartResidual W u (vectorEval N w t) i + u * W i :=
    (sub_add_cancel _ _).symm
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (hW i) (abs_nonneg _) (by norm_num)

variable {i j : ι} {p q : ℕ} {c : α → ℤ} {P : ℕ → ℤ}

/-- The edge horizontal constant tracks the exact logarithmic displacement. -/
theorem horizontal_edge (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : 0 < h)
    (he : (p, q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h / Q))
    (hi : HorizontalControl W N A K h Y (X i) (v i))
    (hj : HorizontalControl W N A K h Y (X j) (v j)) :
    ∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ 3 * K := by
  have hQ := hp.qpos
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  let Δ := delta Y X i j p q
  have hd := delta_small hp he
  have ht : |0 - Δ| ≤ ((A + 3 : ℕ) : ℝ) := by
    rw [zero_sub, abs_neg]
    exact hd.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A])
  have hs : chartPoint h (X j) Y (0 - Δ) =
      p * (chartPoint h (X i) Y 0 / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  have hu : chartPoint h (X i) Y 0 = h * X i := by simp [chartPoint]
  have hw : |chartPoint h (X i) Y 0 / q - h * X i / q| ≤ h / Q := by
    rw [hu, sub_self, abs_zero]
    positivity
  have hrel := hc.horizontal (chartPoint h (X i) Y 0 / q)
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hrel
  intro r
  have ha := hi 0 (by rw [abs_zero]; positivity) r
  have hb := hj _ ht r
  have hg := hc.esmall _ hw r
  have hr := congrFun hrel r
  simp only [chartResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    zero_mul, zero_sub, sub_zero] at ha hb hr
  rw [abs_le] at ha hb hg ⊢
  change -(3 * K) ≤ (c r : ℝ) - Δ * W r ∧ (c r : ℝ) - Δ * W r ≤ 3 * K
  constructor <;> linarith

/-- Combined error from the horizontal residuals and the bracket term. -/
def windowError (r : ℕ) (D K R : ℝ) :=
  K + 2 * (r : ℝ) ^ 2 * D * (4 * K + 4 * R) ^ 2

theorem central_window {R : ℝ} (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hh : 0 < h) (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R)
    (he : (p, q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h / Q))
    (hj : HorizontalControl W N A K h Y (X j) (v j))
    (hcv : ∀ t, |(c t : ℝ) - delta Y X i j p q * W t| ≤ 3 * K)
    {s : ℝ} (hs : |s - h * X i / q| ≤ h / Q) :
    |coeffEval N (z i) (q * s) - coeffEval N (z j) (p * s) - rightEval N P s| ≤
      windowError (Fintype.card α) D K R := by
  obtain ⟨e, g, he', hg, _, hz⟩ := hc.comparison hs
  let y := vectorEval N (v j) (p * s)
  have hy : ∀ t, |y t| ≤ K + 4 * R :=
    hj.opposite hA hY (hp.scale j).1 hh hW (opposite_window hp hh he hs)
  have hv : ∀ t, |(c t : ℝ)| ≤ 4 * K + 4 * R := by
    intro t
    have hm : |delta Y X i j p q * W t| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((delta_small hp he).trans (by norm_num))).trans
        (hW t)
    have ht := hcv t
    rw [abs_le] at hm ht ⊢
    constructor <;> linarith
  have h₁ := hB.eval (show 0 ≤ 4 * K + 4 * R by positivity) (x := e) (y := y)
    (fun t => (he' t).trans (by linarith)) (fun t => (hy t).trans (by linarith))
  have h₂ := hB.eval (show 0 ≤ 4 * K + 4 * R by positivity)
    (x := e + y) (y := fun r => (c r : ℝ))
    (fun t => (abs_add_le _ _).trans (by linarith [he' t, hy t])) hv
  rw [hz, windowError, abs_le]
  rw [abs_le] at hg h₁ h₂
  unfold y at h₁ h₂
  constructor <;> linarith

end Chowla.PrimeTwist.Spectrum
