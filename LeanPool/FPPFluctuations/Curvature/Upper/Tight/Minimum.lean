/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith

/-! Attainment and measurable compact-open representatives for a coercive two-grid minimum
(pl:1087–1096). -/

public section

namespace FPPCurvature

open MeasureTheory Set
open scoped NNReal

private theorem upper_tight_finite_band (w : ℝ) (hw : 0 < w) (a R : ℝ) :
    {i : ℤ | |((i : ℝ) - a) / w| ≤ R}.Finite := by
  obtain ⟨l, hl⟩ := exists_int_gt (|a| + R * w)
  refine (finite_Icc (-l) l).subset ?_
  intro i hi
  change |((i : ℝ) - a) / w| ≤ R at hi
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hi
  have hb := abs_add_le ((i : ℝ) - a) a
  rw [sub_add_cancel] at hb
  have h := abs_le.mp (hb.trans (by
    simpa only [add_comm] using (add_le_add_right hi |a|).trans hl.le))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem upper_tight_pair_lower {x y a b r J m : ℝ} (φ ψ : ℝ → ℝ)
    (hm : 0 ≤ m) (hr : -J - (|x| + |y|) / 4 ≤ r)
    (hφ : ∀ s, m * |s| ≤ φ s) (hψ : ∀ s, m * |s| ≤ ψ s) :
    (m - 1 / 4) * (|x| + |y|) - J - m * (|a| + |b|) ≤ r + (φ (x - a) + ψ (y - b)) := by
  have htriangle (s t : ℝ) : |s| - |t| ≤ |s - t| := by
    have h := abs_add_le (s - t) t
    rw [sub_add_cancel] at h
    linarith only [h]
  have h₀ := (mul_le_mul_of_nonneg_left (htriangle x a) hm).trans (hφ (x - a))
  have h₁ := (mul_le_mul_of_nonneg_left (htriangle y b) hm).trans (hψ (y - b))
  linarith only [hr, h₀, h₁]

private theorem upper_tight_exists_grid_minimum (w : ℝ) (hw : 0 < w) (v J : ℝ)
    (f : ℤ → ℤ → ℝ)
    (h : ∀ i k : ℤ, (|(i : ℝ) / w| + |((k : ℝ) - v) / w|) / 4 - J ≤ f i k) :
    ∃ i k, ∀ i' k', f i k ≤ f i' k' := by
  let S := {q : ℤ × ℤ | f q.1 q.2 ≤ f 0 0}
  let R := 4 * (f 0 0 + J)
  have hS : S.Finite := by
    refine ((upper_tight_finite_band w hw 0 R).prod (upper_tight_finite_band w hw v R)).subset ?_
    rintro ⟨i, k⟩ (hik : f i k ≤ f 0 0)
    have hsum : |(i : ℝ) / w| + |((k : ℝ) - v) / w| ≤ R := by
      dsimp only [R]
      linarith only [h i k, hik]
    exact ⟨by simpa only [mem_ofPred_eq, sub_zero] using
      (le_add_of_nonneg_right (abs_nonneg (((k : ℝ) - v) / w))).trans hsum,
      (le_add_of_nonneg_left (abs_nonneg ((i : ℝ) / w))).trans hsum⟩
  obtain ⟨⟨i, k⟩, hik, hmin⟩ := S.exists_min_image (fun q => f q.1 q.2) hS ⟨(0, 0), show f 0 0 ≤
    f 0 0 from le_rfl⟩
  refine ⟨i, k, fun i' k' => ?_⟩
  by_cases hp : (i', k') ∈ S
  · exact hmin (i', k') hp
  · exact (show f i k ≤ f 0 0 from hik).trans (le_of_not_ge hp)

private theorem upper_tight_coord_dist (z z' : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i - z' i| ≤ dist z z' := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (z - z') i

theorem upper_tight_grid_representative {Ω : Type*} [MeasurableSpace Ω] (G : Set Ω)
    (hG : MeasurableSet G) (f : Ω → ℤ → ℤ → ℝ) (hf : ∀ i k, Measurable (fun ω => f ω i k))
    (w : ℝ) (hw : 0 < w) (v : ℝ) (J : Ω → ℝ)
    (hfree : ∀ ω ∈ G, ∀ i k : ℤ, -J ω - (|(i : ℝ) / w| + |((k : ℝ) - v) / w|) / 4 ≤ f ω i k)
    (φ : Fin 2 → ℝ → ℝ) (K : ℝ≥0)
    (hlower : ∀ l s, |s| / 2 ≤ φ l s)
    (hLip : ∀ l s t, |φ l s - φ l t| ≤ (K : ℝ) * |s - t|) :
    ∃ U : Ω → C(EuclideanSpace ℝ (Fin 2), ℝ),
      Measurable U ∧ (∀ ω, LipschitzWith (2 * K) (U ω : _ → ℝ)) ∧
      ∀ ω ∈ G, ∀ z, (⨅ i : ℤ, ⨅ k : ℤ,
        ((f ω i k + (φ 0 ((i : ℝ) / w - z 0) + φ 1 (((k : ℝ) - v) / w - z 1)) : ℝ) : EReal)) =
        (U ω z : EReal) ∧
        ∃ i k, U ω z = f ω i k + (φ 0 ((i : ℝ) / w - z 0) + φ 1 (((k : ℝ) - v) / w - z 1)) := by
  classical
  let g (ω : Ω) (z : EuclideanSpace ℝ (Fin 2)) (i k : ℤ) :=
    f ω i k + (φ 0 ((i : ℝ) / w - z 0) + φ 1 (((k : ℝ) - v) / w - z 1))
  let m (ω : Ω) (z : EuclideanSpace ℝ (Fin 2)) : EReal := ⨅ i : ℤ, ⨅ k : ℤ, (g ω z i k : EReal)
  have hle ω z i k : m ω z ≤ g ω z i k := iInf₂_le (f := fun i k => (g ω z i k : EReal)) i k
  have hmin ω (hω : ω ∈ G) z : ∃ i k, m ω z = g ω z i k := by
    obtain ⟨i, k, hik⟩ := upper_tight_exists_grid_minimum w hw v
      (J ω + (|z 0| + |z 1|) / 2) (g ω z) (fun i k => by
        have h := upper_tight_pair_lower (a := z 0) (b := z 1) (φ 0) (φ 1) (by norm_num : (0 : ℝ) ≤
          1 / 2)
          (hfree ω hω i k) (fun s => by linarith only [hlower 0 s])
          (fun s => by linarith only [hlower 1 s])
        dsimp only [g]
        linarith only [h])
    exact ⟨i, k, le_antisymm (hle ω z i k) (le_iInf₂ fun i' k' => EReal.coe_le_coe_iff.mpr (hik i'
      k'))⟩
  have hlip ω (hω : ω ∈ G) : LipschitzWith (2 * K) (fun z => (m ω z).toReal) := by
    have hd (z z' : EuclideanSpace ℝ (Fin 2)) :
        (m ω z).toReal - (m ω z').toReal ≤ 2 * (K : ℝ) * dist z z' := by
      obtain ⟨i, k, hik⟩ := hmin ω hω z'
      obtain ⟨i', k', hik'⟩ := hmin ω hω z
      have hh := hle ω z i k
      rw [hik', EReal.coe_le_coe_iff] at hh
      have hc (l : Fin 2) (s : ℝ) : φ l (s - z l) - φ l (s - z' l) ≤ (K : ℝ) * dist z z' := by
        have hh' := hLip l (s - z l) (s - z' l)
        rw [show s - z l - (s - z' l) = z' l - z l by ring, abs_sub_comm (z' l) (z l)] at hh'
        exact (le_abs_self _).trans (hh'.trans
          (mul_le_mul_of_nonneg_left (upper_tight_coord_dist z z' l) K.coe_nonneg))
      rw [hik, hik', EReal.toReal_coe, EReal.toReal_coe]
      dsimp only [g] at hh ⊢
      linarith only [hh, hc 0 ((i : ℝ) / w), hc 1 (((k : ℝ) - v) / w)]
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, abs_le]
    have h := hd z' z
    rw [dist_comm z' z] at h
    exact ⟨by linarith only [h], hd z z'⟩
  let U (ω : Ω) : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    if hω : ω ∈ G then ⟨fun z => (m ω z).toReal, (hlip ω hω).continuous⟩
    else ContinuousMap.const _ 0
  refine ⟨U, ContinuousMap.measurable_iff_eval.mpr fun z => ?_, fun ω => ?_, fun ω hω z => ?_⟩
  · have hm : Measurable (fun ω => m ω z) :=
      Measurable.iInf fun i => Measurable.iInf fun k => ((hf i k).add_const _).coe_real_ereal
    convert hm.ereal_toReal.indicator hG using 1
    funext ω
    by_cases hω : ω ∈ G <;> simp [U, hω]
  · by_cases hω : ω ∈ G
    · simpa only [U, dite_eq_left hω, ContinuousMap.coe_mk] using hlip ω hω
    · have hconst : U ω = ContinuousMap.const (EuclideanSpace ℝ (Fin 2)) 0 := by
        dsimp only [U]
        rw [dite_eq_right hω]
      rw [hconst]
      exact LipschitzWith.const' (0 : ℝ)
  · obtain ⟨i, k, hik⟩ := hmin ω hω z
    change m ω z = (U ω z : EReal) ∧ _
    simp only [U, dite_eq_left hω, ContinuousMap.coe_mk, hik, EReal.toReal_coe]
    exact ⟨trivial, i, k, rfl⟩

end FPPCurvature
