/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith

/-! The duration-one mean bound gives an open epigraph hit with a fixed probability margin. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace FPPLattice

/-- A probability lower bound survives removing an exceptional event of bounded mass. -/
theorem int_return_measure_of_cover {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {S A B : Set Ω} (hcover : S ⊆ A ∪ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ENNReal.ofReal (a + b) ≤ P S) (hB : P B ≤ ENNReal.ofReal b) :
    ENNReal.ofReal a ≤ P A := by
  rw [ENNReal.ofReal_add ha hb] at hS
  have h := hS.trans ((measure_mono hcover).trans
    ((measure_union_le A B).trans (add_le_add_right hB _)))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

private theorem int_return_fiber_min {E : intEpiSpace} {x y z b : ℝ}
    (hs : ∀ a, intEpiReach E x y a → b ≤ a)
    (hf : intEpiCost E x y = (z : EReal)) : b ≤ z ∧ intEpiReach E x y z := by
  let S : Set ℝ := {a | intEpiReach E x y a}
  have hB : BddBelow S := ⟨b, hs⟩
  have hne : S.Nonempty := by
    by_contra hn
    have htop := (int_epiCost_eq_top_iff E x y).mpr hn
    exact (EReal.coe_ne_top z) (hf.symm.trans htop)
  have hm : sInf S ∈ S := (int_isClosed_epiFiber E x y).csInf_mem hne hB
  have he : intEpiCost E x y = ((sInf S : ℝ) : EReal) := by
    unfold intEpiCost
    apply le_antisymm
    · exact sInf_le ⟨_, hm, rfl⟩
    · apply le_sInf
      rintro _ ⟨a, ha, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le hB ha)
  have hz : sInf S = z := EReal.coe_injective (he.symm.trans hf)
  rw [← hz]
  exact ⟨hs _ hm, hm⟩

theorem int_return_middle_hit
    (ν : ProbabilityMeasure intEpiSpace) (γ x y C r δ : ℝ)
    (hC : 0 < C) (hr : 0 < r) (hδ : 0 < δ)
    (hs : ∀ᵐ E ∂(ν : Measure intEpiSpace), ∀ z, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hf : ∀ᵐ E ∂(ν : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal))
    (hi : Integrable (fun E => (intEpiCost E x y).toReal) (ν : Measure intEpiSpace))
    (hm : (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(ν : Measure intEpiSpace)) ≤ 6 * C * r) :
    ENNReal.ofReal (0.995 : ℝ) ≤
      (ν : Measure intEpiSpace) {E | ∃ u ∈ Ioo (x - δ) (x + δ),
        ∃ v ∈ Ioo (y - δ) (y + δ), ∃ z,
          z < 1200 * C * r + γ * (v - u) ∧ intEpiReach E u v z} := by
  let M : Measure intEpiSpace := ν
  let f := fun E => (intEpiCost E x y).toReal - γ * (y - x)
  let A := {E | ∃ u ∈ Ioo (x - δ) (x + δ), ∃ v ∈ Ioo (y - δ) (y + δ), ∃ z,
    z < 1200 * C * r + γ * (v - u) ∧ intEpiReach E u v z}
  let B := {E | 1200 * C * r ≤ f E}
  have hfib : ∀ᵐ E ∂M, ∃ z : ℝ, f E = z - γ * (y - x) ∧
      γ * (y - x) ≤ z ∧ intEpiReach E x y z := by
    filter_upwards [hs, hf] with E hE hfin
    obtain ⟨z, hz⟩ := hfin
    obtain ⟨hb, hreach⟩ := int_return_fiber_min hE hz
    exact ⟨z, by simp only [f, hz, EReal.toReal_coe], hb, hreach⟩
  have hnon : 0 ≤ᵐ[M] f := hfib.mono fun E ⟨z, he, hb, _⟩ => by
    change 0 ≤ f E
    rw [he]
    exact sub_nonneg.mpr hb
  have hmark := (mul_meas_ge_le_integral_of_nonneg hnon (hi.sub (integrable_const _))
    (1200 * C * r)).trans hm
  have hB : M B ≤ ENNReal.ofReal (0.005 : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top M B)]
    apply ENNReal.ofReal_le_ofReal
    change M.real B ≤ _
    have hp : 0 < 1200 * C * r := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    convert hmark using 1
    ring
  have hcover : ∀ᵐ E ∂M, E ∈ A ∪ B := by
    filter_upwards [hfib] with E ⟨z, he, _, hz⟩
    by_cases h : E ∈ B
    · exact Or.inr h
    · left
      change ¬ 1200 * C * r ≤ f E at h
      rw [he] at h
      exact ⟨x, ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩,
        y, ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, z,
        sub_lt_iff_lt_add.mp (lt_of_not_ge h), hz⟩
  have hu : M (A ∪ B) = 1 :=
    le_antisymm (prob_le_one) (measure_mono_ae (show ∀ᵐ E ∂M, E ∈ univ → E ∈ A ∪ B from
      hcover.mono fun _ h _ => h) |> fun h => by simpa only [measure_univ] using h)
  exact int_return_measure_of_cover M (Subset.rfl : A ∪ B ⊆ A ∪ B)
    (by norm_num) (by norm_num) (by rw [hu]; norm_num) hB

theorem int_return_eventually_middle_hit {νj : ℕ → ProbabilityMeasure intEpiSpace}
    {ν : ProbabilityMeasure intEpiSpace} (hν : Tendsto νj atTop (𝓝 ν))
    (γ x y a δ : ℝ)
    (h : ENNReal.ofReal (0.995 : ℝ) ≤
      (ν : Measure intEpiSpace) {E | ∃ u ∈ Ioo (x - δ) (x + δ),
        ∃ v ∈ Ioo (y - δ) (y + δ), ∃ z, z < a + γ * (v - u) ∧ intEpiReach E u v z}) :
    ∀ᶠ j in atTop, ENNReal.ofReal (0.99 : ℝ) ≤
      (νj j : Measure intEpiSpace) {E | ∃ u ∈ Ioo (x - δ) (x + δ),
        ∃ v ∈ Ioo (y - δ) (y + δ), ∃ z, z < a + γ * (v - u) ∧ intEpiReach E u v z} := by
  let : MetricSpace intEpiSpace := TopologicalSpace.metrizableSpaceMetric _
  have ho := int_isOpen_epiHit_below (I := Ioo (x - δ) (x + δ))
    (Y := Ioo (y - δ) (y + δ)) isOpen_Ioo isOpen_Ioo γ a
  exact (eventually_lt_of_lt_liminf
    ((show ENNReal.ofReal (0.99 : ℝ) < ENNReal.ofReal (0.995 : ℝ) by norm_num).trans_le
      (h.trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν ho)))).mono
    fun _ hj => hj.le

end FPPLattice
