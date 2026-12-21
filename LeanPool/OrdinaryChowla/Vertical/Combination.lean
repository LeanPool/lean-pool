/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Modes
public import LeanPool.OrdinaryChowla.Vertical.Twist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The character on sums of central directions -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

open NilpotentLieBCHGroup Module

variable {s d r : ℕ} {G : Geometry s d} {v : Fin r → G.L}
  {k : Fin r → ℤ} {T : Nil G}

/-- The observable is invariant under translations along the real span of `z`. -/
def Invariant (G : Geometry s d) (z : G.L) (T : Nil G) : Prop :=
  ∀ a : G.model.RealGroup, a.coord ∈ (Submodule.span ℚ {z}).baseChange ℝ →
    ∀ x, T.observable (a • x) = T.observable x

theorem Mode.sum_character (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i, w⁆ = 0)
    (a : Fin r → ℝ) (S : Finset (Fin r)) (x : G.model.Space) :
    T.observable ((⟨∑ i ∈ S, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) • x) =
      character ((∑ i ∈ S, (k i : ℝ) * a i : ℝ) : Angle) * T.observable x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, AddCircle.coe_zero, character_zero, one_mul]
    exact congrArg _ (one_smul G.model.RealGroup x)
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have he : (⟨a i • Central.direction G.model (v i) +
                  ∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) =
        realBCHLine (Central.direction G.model (v i)) (a i) *
          (⟨∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) := by
      apply NilpotentLieBCHGroup.ext
      exact (lieBCH_eq_add_of_lie_eq_zero
        G.model.filtration.realification.lowerCentralSeries_eq_bot
        (a := a i • Central.direction G.model (v i))
        (b := ∑ j ∈ S, a j • Central.direction G.model (v j))
        (by rw [smul_lie, Central.direction_central _ _ (hv i), smul_zero])).symm
    rw [he, mul_smul, h i, ih, ← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_add,
      character_add, mul_assoc]

theorem Mode.invariant_combination (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i, w⁆ = 0)
    {z : G.L} {c : Fin r → ℤ}
    (hz : z = ∑ i, (c i : ℚ) • ((Central.period G.model (v i) : ℚ) • v i))
    (hc : (∑ i, c i * k i) = 0) : Invariant G z T := by
  intro g hg x
  rw [Submodule.baseChange_span, Set.image_singleton] at hg
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hg
  let a i := t * (c i : ℝ)
  have he : g =
      (⟨∑ i, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = ∑ i, a i • Central.direction G.model (v i)
    change t • rationalLieInclusion z = g.coord at ht
    rw [← ht, hz, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a i = t * (c i : ℝ) from rfl, mul_smul]
    simp only [Int.cast_smul_eq_zsmul, map_zsmul, Central.direction]
  have hzero : (∑ i, (k i : ℝ) * a i) = 0 := by
    have hcr : (∑ i, (c i : ℝ) * (k i : ℝ)) = 0 := by exact_mod_cast hc
    calc
      _ = t * (∑ i, (c i : ℝ) * (k i : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold a; ring
      _ = 0 := by rw [hcr, mul_zero]
  rw [he, h.sum_character hv, hzero, AddCircle.coe_zero, character_zero, one_mul]

theorem Mode.invariant_of_zero (h : Mode G v k T) {i : Fin r} (hk : k i = 0) :
    Invariant G (v i) T := by
  intro g hg x
  rw [Submodule.baseChange_span, Set.image_singleton] at hg
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hg
  have hm : (Central.period G.model (v i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos G.model (v i)).ne'
  have he : g = realBCHLine (Central.direction G.model (v i)) (t / Central.period G.model
    (v i)) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = (t / Central.period G.model (v i)) • Central.direction G.model (v i)
    rw [Central.direction_eq, smul_smul, div_mul_cancel₀ _ hm]
    exact ht.symm
  rw [he, h i, hk, zero_smul, character_zero, one_mul]

theorem Mode.vertical (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i, w⁆ = 0)
    {i : Fin r} (hk : k i ≠ 0) : Terminal.VerticalTest T := by
  let := G.model.metricSpace
  have he (t : Angle) (x : G.model.Space) :
      T.observable ((Central.action G.model (v i) (hv i)).act t x) =
        character (k i • t) * T.observable x := by
    induction t using QuotientAddGroup.induction_on with
    | H t =>
      exact (congrArg T.observable (Central.action_coe G.model (v i) (hv i) t x)).trans (h i t x)
  obtain ⟨z, hz, hcomm, hf⟩ := exists_twist G.model (v i) (hv i) hk T.observable he
  exact ⟨z, hz, hcomm, -1, by norm_num, hf⟩

end Chowla.Vertical
