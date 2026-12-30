/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumFiniteMetricReconstruction
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicTimeGrid
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Probability.Independence.InfinitePi

/-! # Continuum landscape law uniqueness -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4)) (continuous_apply (3 : Fin
    4))).isLocallyClosed.locallyCompactSpace

/-- Adjacent fields are measurable as functions of the continuous landscape,
using evaluation measurability as in DOV `L:landscape-S`. -/
theorem measurable_continuumAdjacentFields {N : ℕ} (t : Fin (N + 1) → ℝ)
    (ht : StrictMono t) (i : Fin N) :
    Measurable (fun g : C(X, ℝ) => continuumAdjacentFields g t ht i) := by
  -- Every spatial evaluation is a fixed evaluation of the original landscape.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact ContinuousMap.measurable_eval _

/-- DOV `L:landscape-S` and `T:landscape-r4`: the simultaneous attained
metric law, independent adjacent dyadic fields and their marginal laws determine
the law of a continuous strict-time landscape. -/
theorem continuumLandscapeLaw_unique (P Q : ProbabilityMeasure C(X, ℝ))
    (hP : ∀ᵐ g ∂P.toMeasure, ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru)))
    (hQ : ∀ᵐ g ∂Q.toMeasure, ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru)))
    (hindP : ∀ (k N : ℕ) (t : Fin (N + 1) → ℝ) (ht : StrictMono t),
      (∀ i : Fin N, t i.succ - t i.castSucc = ((2 : ℝ) ^ k)⁻¹) →
      (∃ i : Fin (N + 1), ∃ l : ℕ, ∃ a : ℤ, (2 : ℝ) ^ l * t i = a) →
      iIndepFun (fun i g => continuumAdjacentFields g t ht i) P.toMeasure)
    (hindQ : ∀ (k N : ℕ) (t : Fin (N + 1) → ℝ) (ht : StrictMono t),
      (∀ i : Fin N, t i.succ - t i.castSucc = ((2 : ℝ) ^ k)⁻¹) →
      (∃ i : Fin (N + 1), ∃ l : ℕ, ∃ a : ℤ, (2 : ℝ) ^ l * t i = a) →
      iIndepFun (fun i g => continuumAdjacentFields g t ht i) Q.toMeasure)
    (hmarg : ∀ (k N : ℕ) (t : Fin (N + 1) → ℝ) (ht : StrictMono t),
      (∀ i : Fin N, t i.succ - t i.castSucc = ((2 : ℝ) ^ k)⁻¹) →
      (∃ i : Fin (N + 1), ∃ l : ℕ, ∃ a : ℤ, (2 : ℝ) ^ l * t i = a) →
      ∀ i : Fin N, P.toMeasure.map (fun g => continuumAdjacentFields g t ht i) =
        Q.toMeasure.map (fun g => continuumAdjacentFields g t ht i)) : P = Q := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ dyadicTimePoints dense_dyadicTimePoints
  intro F
  -- Embed the finitely many time endpoints in one common dyadic grid.
  let z₀ : X := continuumMetricPoint 0 0 0 1 (by norm_num)
  let A : Finset X := insert z₀ (F.image Subtype.val)
  have hA : ∀ z ∈ A, z ∈ dyadicTimePoints := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · apply Set.mem_iUnion.mpr
      refine ⟨0, ?_⟩
      exact ⟨⟨0, by norm_num [z₀, continuumMetricPoint]⟩,
        ⟨1, by norm_num [z₀, continuumMetricPoint]⟩⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      exact u.property
  obtain ⟨k, N, t, ht, hmesh, hgrid⟩ := finite_dyadicTime_grid A hA
  have hanchor : ∃ i : Fin (N + 1), ∃ l : ℕ, ∃ a : ℤ, (2 : ℝ) ^ l * t i = a := by
    obtain ⟨i, j, hij, hi, hj⟩ := hgrid z₀ (Finset.mem_insert_self _ _)
    refine ⟨i, 0, 0, ?_⟩
    simpa [z₀, continuumMetricPoint] using hi
  have hex (u : F) : ∃ i j, i < j ∧ t i = u.val.val.val 2 ∧ t j = u.val.val.val 3 :=
    hgrid _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩))
  let i : F → Fin (N + 1) := fun u => Classical.choose (hex u)
  let j : F → Fin (N + 1) := fun u => Classical.choose (Classical.choose_spec (hex u))
  have hij (u : F) : i u < j u := (Classical.choose_spec (Classical.choose_spec (hex u))).1
  have hi (u : F) : t (i u) = u.val.val.val 2 := (Classical.choose_spec (Classical.choose_spec (hex
    u))).2.1
  have hj (u : F) : t (j u) = u.val.val.val 3 := (Classical.choose_spec (Classical.choose_spec (hex
    u))).2.2
  let R : (Fin N → C(ℝ × ℝ, ℝ)) → F → ℝ := fun f u =>
    continuumFiniteReconstruction (u.val.val.val 0) (u.val.val.val 1)
      (continuumGridBlockFields (i u) (j u) (hij u) f)
  have hR : Measurable R := Measurable.of_eval fun u =>
    measurable_continuumGridBlockReconstruction (i u) (j u) (hij u) _ _
  have hfields : Measurable (fun g : C(X, ℝ) => continuumAdjacentFields g t ht) :=
    Measurable.of_eval (measurable_continuumAdjacentFields t ht)
  -- Independence identifies the joint law with the product of the marginal laws.
  have hlaw : P.toMeasure.map (fun g => continuumAdjacentFields g t ht) =
      Q.toMeasure.map (fun g => continuumAdjacentFields g t ht) := by
    rw [(hindP k N t ht hmesh hanchor).map_fun_eq_pi_map
      (fun a => (measurable_continuumAdjacentFields t ht a).aemeasurable),
      (hindQ k N t ht hmesh hanchor).map_fun_eq_pi_map
      (fun a => (measurable_continuumAdjacentFields t ht a).aemeasurable)]
    congr 1
    funext a
    exact hmarg k N t ht hmesh hanchor a
  have hagree (g : C(X, ℝ)) (hg : ∀ (x y s r u : ℝ) (hsr : s < r) (hru : r < u),
      (∀ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) ≤
        g (continuumMetricPoint x y s u (hsr.trans hru))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z s r hsr) +
        g (continuumMetricPoint z y r u hru) =
        g (continuumMetricPoint x y s u (hsr.trans hru))) :
      R (continuumAdjacentFields g t ht) = fun u : F => g u.val.val := by
    funext u
    dsimp only [R]
    rw [continuumGridBlockReconstruction_eq_path g hg t ht]
    congr 1
    apply Subtype.ext
    simp only [continuumMetricPoint, hi, hj]
    funext a
    fin_cases a <;> simp
  -- Measurable reconstruction agrees almost surely with every evaluation.
  calc
    P.toMeasure.map (fun g u => g u.val.val) =
        P.toMeasure.map (fun g => R (continuumAdjacentFields g t ht)) :=
      Measure.map_congr (hP.mono fun g hg => (hagree g hg).symm)
    _ = (P.toMeasure.map (fun g => continuumAdjacentFields g t ht)).map R :=
      (Measure.map_map hR hfields).symm
    _ = (Q.toMeasure.map (fun g => continuumAdjacentFields g t ht)).map R := by rw [hlaw]
    _ = Q.toMeasure.map (fun g => R (continuumAdjacentFields g t ht)) :=
      Measure.map_map hR hfields
    _ = Q.toMeasure.map (fun g u => g u.val.val) :=
      Measure.map_congr (hQ.mono fun g hg => hagree g hg)

end PathLaws.DL
