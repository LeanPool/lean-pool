/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PolynomialHeight
public import LeanPool.OrdinaryChowla.PrimeTwist.DegreeTrim
public import LeanPool.OrdinaryChowla.CentralLift.Budget

/-!
# A local integral polynomial obstruction

An excluded vertex gives this conclusion directly. In the complementary
case the simultaneous form produced by the central argument is enough,
with its rational polynomial equal to zero.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla.Paths Chowla

variable {α ι : Type*} [Fintype α] {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {V : Finset ι} {N r b C : ℕ} {D K h d Y T U : ℝ}

/-- A bounded nonzero integral combination of coordinates is close to an integer polynomial
on one window. -/
def LocalForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (U : ℝ) : Prop :=
  ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
    ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
      |(∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U

theorem LocalForm.mono (hv : LocalForm N h X v T) (ht : T ≤ U) : LocalForm N h X v U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, fun t => (h₁ t).trans ht, A, fun s hs => (h₂ s hs).trans ht⟩

theorem LocalForm.recover {R : ι → ℕ → α → ℤ}
    (hv : LocalForm (2 * N) h X (fun i => Poly.normalVector N b (v i) (R i)) U)
    (hr : max 1 (Poly.interpolation (2 * N) * U) < h) :
    ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
      ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
        |(b : ℝ) * (∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, h₁, undo_normal h₂ hr⟩

theorem SmallForm.local {M : ℝ} (hv : SmallForm N h X v V M K)
    (hV : V.Nonempty) (hm : M ≤ U) (hk : K ≤ U) : LocalForm N h X v U := by
  obtain ⟨m, h₀, h₁, h₂⟩ := hv
  obtain ⟨i, hi⟩ := hV
  refine ⟨i, m, h₀, fun t => (h₁ t).trans hm, 0, fun s hs => ?_⟩
  have he : rightEval N 0 s = 0 := by simp [rightEval, coeffEval]
  rw [he, sub_zero]
  exact (h₂ i hi s hs).trans hk

theorem local_or_excludes {G : CentralLift.Charts ι α}
    (ha : G.height (G.limit K) ≤ U) (hb : G.accuracy (G.limit K) ≤ U)
    (hn : ¬ LocalForm G.d G.h G.X G.v U) : G.Excludes K := by
  intro i m hm h₁ A h₂
  exact hn ⟨i, m, hm, fun t => (h₁ t).trans ha, A, fun s hs => (h₂ s hs).trans hb⟩

universe u v

theorem local_form_bound (r N b : ℕ) :
    ∃ C : ℕ, ∀ {α : Type u} {ι : Type v} [Fintype α]
      (D K h d Y T : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι),
      2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T → 0 < d → d ≤ 1 → d⁻¹ ≤ T → 0 < Y →
      geometryConclusion r N b D K h d Y X v V → LocalForm N h X v (T ^ C) := by
  obtain ⟨C, hC⟩ := polynomial_height r N b
  refine ⟨C, ?_⟩
  intro α ι _ D K h d Y T X v V hT hD₀ hD hK₀ hK hd₀ hd hd' hy hv
  obtain ⟨_, h₁, h₂⟩ := hC D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  have hs : 0 < CentralLift.sideSize d := div_pos (side_pos arithmeticConst_pos hd₀) (by norm_num)
  have hV : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hv.1
  exact SmallForm.local hv.2 (card_pos.mp (Nat.cast_pos.mp hV)) h₁ h₂

end Chowla.PrimeTwist.Spectrum
