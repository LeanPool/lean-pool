/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.Crude.ContactIntegral
import LeanPool.FPPFluctuations.Lattice.Crude.ContactRoute
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The contact count has cubic growth at fixed width and start budget. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance

/-- Crude contact mass, uniform in starting and terminal offers for a fixed width and start budget.
-/
theorem exists_contactMass_le_cubic_of_vertical_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (N : ℤ) (hN : 2 ≤ N) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : StripCompetition, K.N = N →
      K.I₁.Nonempty → K.I₂.Nonempty → K.I₁.card + K.I₂.card ≤ m →
      (∀ j k : ℤ, |K.F j - K.F k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
      ∀ h : ℝ, 1 ≤ h → K.contactMass P h ≤ ENNReal.ofReal (C * (1 + h) ^ 3) := by
  classical
  obtain ⟨R, _, hR, _, hrad⟩ := crude_exists_radius F hexp hzero P hP μ hμ κ hκ
  have hN₀ : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  let L := 2 * R * ((N : ℝ) + 4) + 3
  let C := 6 * L ^ 2 * R * ((m : ℝ) + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro K hKN hI₁ hI₂ hm hf h hh
  have hh₀ := zero_le_one.trans hh
  have hKN₂ : 2 ≤ K.N := hKN.symm ▸ hN
  let A := L ^ 2 * (1 + h) ^ 2 * (6 * h)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  choose Y hYm hYone _ hYmom hYae using
    fun i : ℤ => hrad K.N hKN₂ (vtx 0 i) (crude_inStrip_vtx_left (by omega) i)
  have hAll := ae_all_iff.mpr hYae
  have hg := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    hzero P hP
  have ht := ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hfw := ae_exists_famMin_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hlags : ∀ᵐ ω ∂P, (∑' p, volume {c : ℝ | K.IsContact ω c h p}) ≤
      ∑ i ∈ K.I₁, ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2) := by
    filter_upwards [hAll, hg, ht, hfw] with ω hrω hgω htω hfwω
    obtain ⟨i₁, _, j₁, γ₁, _, _, h₁⟩ := hfwω K.N hKN₂ K.I₁ hI₁ K.G₁ K.F hf
    obtain ⟨i₂, _, j₂, γ₂, _, _, h₂⟩ := hfwω K.N hKN₂ K.I₂ hI₂ K.G₂ K.F hf
    let B (i : ℤ) := stripCompareBox (vtx 0 i) ⌈R * ((N : ℝ) + 3 * h + Y i ω)⌉₊
    have hcover (c : ℝ) (p : Vertex 1) (hp : K.IsContact ω c h p) : p ∈ K.I₁.biUnion B := by
      obtain ⟨i, hi, j, γ, hs, hpγ, hnear⟩ := K.crude_contact_route hKN₂ ω hh₀ hp
        (fun u v hu hv => hgω 0 K.N (by simpa using hKN₂) u v hu hv)
        (htω K.N hKN₂ K.F hf)
      have hbound := ((hrω i K.F hf).2.2 (3 * h) (by linarith) j γ hs hnear).2 p hpγ
      rw [hKN] at hbound
      exact Finset.mem_biUnion.mpr ⟨i, hi, stripCompare_mem_box (hbound.trans (Nat.le_ceil _))⟩
    refine (K.crude_lag_count_le ω hh₀ h₁ h₂ _ hcover).trans ?_
    have hcards : ((K.I₁.biUnion B).card : ℝ≥0∞) ≤ ∑ i ∈ K.I₁, ((B i).card : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_biUnion_le : (K.I₁.biUnion B).card ≤ ∑ i ∈ K.I₁, (B i).card)
    refine (mul_le_mul_left hcards _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard := crude_card_radius_box_le (vtx 0 i) hR.le hN₀ hh₀ (hYone i ω)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (L ^ 2 * (1 + h) ^ 2 * Y i ω ^ 2) * (6 * h) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by dsimp [A]; ring
  rw [K.crude_contactMass_eq P h]
  refine (lintegral_mono_ae hlags).trans ?_
  have hmeas (i : ℤ) : Measurable (fun ω => ENNReal.ofReal (Y i ω ^ 2)) :=
    (hYm i |>.pow_const 2).ennreal_ofReal
  rw [lintegral_finsetSum (f := fun i ω => ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2))
    _ (fun i _ => measurable_const.mul (hmeas i))]
  simp_rw [lintegral_const_mul _ (hmeas _)]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ K.I₁) => mul_le_mul_right (hYmom i) _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (K.I₁.card : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (show K.I₁.card ≤ m + 1 by omega)
  calc
    _ ≤ ((m : ℝ) + 1) * (A * R) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * ((1 + h) ^ 2 * h) := by dsimp [A, C]; ring
    _ ≤ _ := by
      rw [show (1 + h) ^ 3 = (1 + h) ^ 2 * (1 + h) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
        (by dsimp [C]; positivity)

end FPPLattice
