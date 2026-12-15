/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
public import LeanPool.FPPFluctuations.Lattice.PowGain.Switch
public import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! The common endpoint gives a switch on the unit lag interval for almost every lag and field. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem pow_gain_contactDist_measurable (n : ℕ) (u v : Vertex 1) :
    Measurable (fun ω => contactDist n ω u v) :=
  (measurable_stripTime 0 n u v).ennreal_toReal

theorem pow_gain_ae_no_ties (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ) (i j : ℤ) (p : ℝ) :
    ∀ᵐ lag : ℝ ∂volume, ∀ᵐ ω ∂P, ∀ x : Vertex 1,
      contactDist n ω (vtx 0 i) x + p * i - (contactDist n ω (vtx 0 j) x + p * j) ≠ lag := by
  let d (ω : Config 1) (x : Vertex 1) :=
    contactDist n ω (vtx 0 i) x + p * i - (contactDist n ω (vtx 0 j) x + p * j)
  have hm (x : Vertex 1) : Measurable (d · x) :=
    ((pow_gain_contactDist_measurable n _ x).add_const _).sub
      ((pow_gain_contactDist_measurable n _ x).add_const _)
  have h : MeasurableSet {z : ℝ × Config 1 | ∀ x, d z.2 x ≠ z.1} := by
    rw [show {z : ℝ × Config 1 | ∀ x, d z.2 x ≠ z.1} =
      ⋂ x : Vertex 1, {z | d z.2 x ≠ z.1} by ext z; simp]
    refine MeasurableSet.iInter fun x => ?_
    have hmx : Measurable (fun z : ℝ × Config 1 => d z.2 x) :=
      (hm x).comp measurable_snd
    rw [show {z : ℝ × Config 1 | d z.2 x ≠ z.1} =
      {z | d z.2 x < z.1} ∪ {z | z.1 < d z.2 x} by ext z; exact ne_iff_lt_or_gt]
    exact (measurableSet_lt hmx measurable_fst).union (measurableSet_lt measurable_fst hmx)
  apply (Measure.ae_ae_comm h).mpr
  exact ae_of_all _ fun ω => ae_all_iff.mpr fun x => ae_iff.mpr (by
    change volume {a | ¬d ω x ≠ a} = 0
    rw [show {a | ¬d ω x ≠ a} = {d ω x} by ext a; simp [eq_comm]]
    exact measure_singleton _)

theorem pow_gain_switch_of_common_endpoint {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (i j : ℤ) (p M κ H lag sep : ℝ) (f : ℤ → ℝ)
    (hκ : 0 < κ) (hp : |p| ≤ M - 4 * κ) (hsep : sep ≤ (j : ℝ) - i)
    (hd : 0 < (j : ℝ) - i) (hH : H ≤ κ * ((j : ℝ) - i)) (hlag : lag ≤ H)
    (hvertical : (M - 2 * κ) * ((j : ℝ) - i) ≤ contactDist n ω (vtx 0 i) (vtx 0 j))
    (hfinite₁ : ∃ r : ℝ, famMin n ω {i} (fun x => p * x) f = r)
    (hfinite₂ : ∃ r : ℝ, famMin n ω {j} (fun x => p * x) f = r)
    (hgeo : ∀ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y),
      IsStripWalk 0 n q ∧ q.IsPath ∧ (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω (vtx 0 j) (vtx n y))
    (hendpoint : ∃ y : ℤ,
      (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(p * i + f y) =
        famMin n ω {i} (fun x => p * x) f ∧
      (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(p * j + f y) ≤
        famMin n ω {j} (fun x => p * x) f + 1)
    (hnoband : ∀ x : Vertex 1,
      contactDist n ω (vtx 0 i) x + p * i - (contactDist n ω (vtx 0 j) x + p * j) ≠ lag)
    (hl : (famMin n ω {i} (fun x => p * x) f).toReal -
      (famMin n ω {j} (fun x => p * x) f).toReal + 1 < lag)
    (hu : lag < (famMin n ω {i} (fun x => p * x) f).toReal -
      (famMin n ω {j} (fun x => p * x) f).toReal + 2) :
    PowSwitch n sep ω {i} {j} (fun x => p * x) (fun x => p * x) f lag := by
  obtain ⟨r₁, hr₁⟩ := hfinite₁
  obtain ⟨r₂, hr₂⟩ := hfinite₂
  rw [hr₁, hr₂, EReal.toReal_coe, EReal.toReal_coe] at hl hu
  obtain ⟨y, hy₁, hy₂⟩ := hendpoint
  obtain ⟨q, hq, hqpath, hqcost⟩ := hgeo y
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hi : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hj : InStrip 0 n (vtx 0 j) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hy : InStrip 0 n (vtx n y) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hsing (k : ℤ) (x : Vertex 1) (hx : InStrip 0 n x) :
      famArrival n ω {k} (fun x => p * x) x = ↑(contactDist n ω (vtx 0 k) x + p * k) := by
    simp only [famArrival, Finset.mem_singleton, iInf_iInf_eq_left]
    rw [EReal.coe_add, contactDist_coe hn' ω ⟨le_rfl, Int.natCast_nonneg n⟩ hx, add_comm]
  refine pow_gain_switch_of_geodesic hn ω i j y _ _ f sep lag hsep q hq hqpath hqcost
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hr₁, hr₂, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hl]
  · rw [hr₁, hr₂, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
    linarith only [hu]
  · rw [← hqcost, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add] at hy₂
    convert hy₂ using 2; ring
  · unfold PowStrictSecond
    rw [hsing i _ hj, hsing j _ hj, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hself : contactDist n ω (vtx 0 j) (vtx 0 j) = 0 := by
      simp only [contactDist, stripTime_self, ENNReal.toReal_zero]
    rw [hself, zero_add]
    have hmul := mul_le_mul_of_nonneg_right ((le_abs_self p).trans hp) hd.le
    have hpos := mul_pos hκ hd
    nlinarith only [hmul, hpos, hvertical, hH, hlag]
  · rw [hr₁, ← contactDist_coe hn' ω hi hy, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hy₁
    have hlow : r₂ ≤ contactDist n ω (vtx 0 j) (vtx n y) + (p * j + f y) := by
      rw [← EReal.coe_le_coe_iff, ← hr₂, EReal.coe_add, contactDist_coe hn' ω hj hy]
      exact (iInf₂_le j (Finset.mem_singleton_self j) : famMin n ω {j} (fun x => p * x) f ≤ _).trans
        ((iInf_le _ y).trans_eq (by rw [EReal.coe_add]; ac_rfl))
    unfold PowStrictFirst
    rw [hsing i _ hy, hsing j _ hy, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hy₁, hlow, hl]
  · intro x hx he
    have hxs := contact_support_inStrip q hq hj hx
    rw [hsing i _ hxs, hsing j _ hxs, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    exact hnoband x (by linarith only [he])

end FPPLattice
