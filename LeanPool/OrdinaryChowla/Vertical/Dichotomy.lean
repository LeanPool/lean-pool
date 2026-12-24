/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Combination
public import LeanPool.OrdinaryChowla.Terminal.Center
public import LeanPool.OrdinaryChowla.Terminal.Line
public import LeanPool.OrdinaryChowla.LocalLift.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A rational central kernel or a one-dimensional vertical character -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open Module RationalFilteredNilmanifold

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem center_rank (v : Fin r → G.L) (hc : ∀ i (w : G.L), ⁅v i, w⁆ = 0)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w, y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v))
    (hl : LinearIndependent ℚ v) :
    finrank ℚ (LieAlgebra.center ℚ G.L) = r := by
  have he : (LieAlgebra.center ℚ G.L).toSubmodule = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · intro w hw
      exact hspan w (fun y => by rw [← lie_skew, show ⁅y, w⁆ = 0 from hw y, neg_zero])
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩ y
      rw [← lie_skew, hc, neg_zero]
  change finrank ℚ (LieAlgebra.center ℚ G.L).toSubmodule = r
  rw [he, finrank_span_eq_card hl, Fintype.card_fin]

theorem center_pos (hcomm : ¬(∀ x y : G.L, ⁅x, y⁆ = 0)) (v : Fin r → G.L)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w, y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) :
    0 < r := by
  by_contra! hr
  have h₀ : r = 0 := by omega
  subst r
  obtain ⟨x, hx⟩ := not_forall.mp hcomm
  obtain ⟨y, hy⟩ := not_forall.mp hx
  obtain ⟨z, hz, _, hc⟩ := LocalLift.central_in_kernel G.model.filtration
    (0 : G.L →ₗ⁅ℚ⁆ G.L) ⟨⁅x, y⁆, hy, rfl⟩
  have he := hspan z hc
  have hem : Set.range v = ∅ := Set.range_eq_empty v
  rw [hem, Submodule.span_empty] at he
  exact hz he

/-- Complexity allowance after extracting a vertical frequency. -/
def frequencyCost (p : ℝ) := modeCost p + p + p ^ 2

theorem many_central (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ¬(∀ x y : G.L, ⁅x, y⁆ = 0))
    (hq : (frequencyCost ((p + 4) ^ 14) + 4) ^ 4 ≤ q) :
    (∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v, w⁆ = 0) ∧
      (∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ q) ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G v t)) ∨
    (finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t)) := by
  classical
  let a := (p + 4) ^ 14
  let b := frequencyCost a
  have hpa : p ≤ a := by
    have hp' : 1 ≤ p + 4 := by linarith
    exact (show p ≤ p + 4 by linarith).trans (le_self_pow₀ hp' (by decide))
  have ha := hp.trans hpa
  have ha₀ := zero_le_one.trans ha
  have hmb : modeCost a ≤ b := (le_add_of_nonneg_right ha₀).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hab := (modeCost_ge ha₀).trans hmb
  have hb := ha.trans hab
  have hbq : b ≤ q := (show b ≤ b + 4 by linarith).trans
    ((le_self_pow₀ (by linarith : 1 ≤ b + 4) (by decide : 4 ≠ (0 : ℕ))).trans hq)
  have hGa := GeometryComplexityLE.mono G.model hG hpa
  obtain ⟨r, v, hr, hc, hv, hs, hl⟩ := Terminal.Center.basis G.model hp hG
  have hr₀ := center_pos (G:=G) hcomm v hs
  obtain ⟨k, hk, hm⟩ := many_modes hd hy (many_mono h hpa) ha hGa hr v hc hv hmb
  have hchoose (z : G.L) (hz : z ≠ 0) (hz' : ∀ w : G.L, ⁅z, w⁆ = 0)
      (hheight : ∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q)
      (hi : ∀ t : Nil G, Mode G v k t → Invariant G z t) :
      z ≠ 0 ∧ (∀ w : G.L, ⁅z, w⁆ = 0) ∧
        (∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q) ∧
        D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G z t) := by
    refine ⟨hz, hz', hheight, (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
    rintro u f _ ⟨t, ht, ht'⟩
    exact ⟨t, ht.mono hbq, hi t ht'⟩
  by_cases hr' : 2 ≤ r
  · let m i := Central.period G.model (v i)
    have hmb' (i : Fin r) : (m i : ℝ) ≤ exp b := by
      refine (Central.period_bound G.model (v i) hGa (hv i)).trans (exp_le_exp.mpr ?_)
      have h₁ : 0 ≤ modeCost a := ha₀.trans (modeCost_ge ha₀)
      have h₂ := mul_le_mul_of_nonneg_right hGa.1 ha₀
      exact add_le_add (le_add_of_nonneg_left h₁) (h₂.trans_eq (sq a).symm)
    obtain ⟨z, hz, hc', hh, c, he, hz'⟩ := Terminal.Center.line G.model.basis hb hr' v hc
      (fun i j => (hv i j).trans hab) hl k hk m
      (fun i => Central.period_pos G.model (v i)) hmb'
    exact Or.inl ⟨z, hchoose z hz hc' (fun i => (hh i).trans hq)
      (fun _ ht => ht.invariant_combination hc he hz')⟩
  let i : Fin r := ⟨0, hr₀⟩
  by_cases hk₀ : k i = 0
  · exact Or.inl ⟨v i, hchoose _ (hl.ne_zero i) (hc i)
      (fun j => (hv i j).trans (hab.trans hbq)) (fun _ ht => ht.invariant_of_zero hk₀)⟩
  refine Or.inr ⟨(center_rank (G:=G) v hc hs hl).trans (by omega),
    (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
  rintro u f _ ⟨t, ht, ht'⟩
  exact ⟨t, ht.mono hbq, ht'.vertical hc hk₀⟩

end Chowla.Vertical
