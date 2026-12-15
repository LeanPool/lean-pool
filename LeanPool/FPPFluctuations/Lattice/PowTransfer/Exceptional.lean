/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer.Integral
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Moment
import LeanPool.FPPFluctuations.Lattice.Crude.ContactIntegral
import LeanPool.FPPFluctuations.Lattice.Crude.ContactRoute
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The lag band and a fourth moment of the radius bound give the first-movement
estimate on the exceptional event (power.tex, lines 385–387). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance

private theorem powTransfer_start_card_le {I : Finset ℤ} {n : ℕ}
    (hI : ∀ i ∈ I, |(i : ℝ)| ≤ n) : I.card ≤ 2 * n + 1 := by
  classical
  have hsub : I ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro i hi
    have hh : |i| ≤ (n : ℤ) := by exact_mod_cast hI i hi
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

private theorem powTransfer_exceptional_arithmetic (R D : ℝ) (hR : 0 < R) (hD : 0 < D)
    {r h : ℝ} (hr : 2 ≤ r) (hh : 1 ≤ h) (hhD : h ≤ D * r) :
    (2 * R * (r + 4) + 3) ^ 2 * (1 + h) ^ 2 * (6 * h) * (2 * r + 1) ≤
      ((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (18 * D)) * r ^ 6 := by
  have h₁ : 2 * R * (r + 4) + 3 ≤ (6 * R + 3) * r := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left (show r + 4 ≤ 3 * r by linarith) hR.le]
  have h₂ : 1 + h ≤ (1 + D) * r := by nlinarith only [hr, hhD]
  have h₃ : 2 * r + 1 ≤ 3 * r := by linarith
  calc
    _ ≤ ((6 * R + 3) * r) ^ 2 * ((1 + D) * r) ^ 2 * (6 * (D * r)) * (3 * r) := by gcongr
    _ = _ := by ring

theorem powTransfer_exists_exceptional_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ D : ℝ) (hκ : 0 < κ) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ), PowOrderedOffers μ κ I J g₁ g₂ f →
      (∀ i ∈ I, |(i : ℝ)| ≤ n) →
      ∀ h : ℝ, 1 ≤ h → h ≤ D * n →
      ∀ E : Set (Config 1), MeasurableSet E → P E ≤ ENNReal.ofReal ((n : ℝ) ^ (-20 : ℝ)) →
      powTransferRestrictedMass P (powCompetition n I J g₁ g₂ f) h (fun _ => E) ≤
        ENNReal.ofReal (B * (n : ℝ) ^ (-4 : ℝ)) := by
  classical
  obtain ⟨R, c, hR, hc, hrad⟩ := crude_exists_radius F hexp hzero P hP μ hμ κ hκ
  obtain ⟨M, hM, hmom⟩ := powTransfer_exists_restricted_second_moment R c hR hc
  let B := ((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (18 * D)) * M
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n hn I J g₁ g₂ f hord hbounded h hh hhD E hE hPE
  let K := powCompetition n I J g₁ g₂ f
  have hKN : 2 ≤ K.N := by
    change (2 : ℤ) ≤ n
    exact_mod_cast hn
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn₂]
  have hh₀ := zero_le_one.trans hh
  have hIJ : I.Nonempty ∧ J.Nonempty := by
    rcases hord.2 with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, _, _, _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    · exact ⟨⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩⟩
  let A := (2 * R * ((n : ℝ) + 4) + 3) ^ 2 * (1 + h) ^ 2 * (6 * h)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  choose Y hYm hYone hYtail _ hYae using
    fun i : ℤ => hrad K.N hKN (vtx 0 i) (crude_inStrip_vtx_left (by omega) i)
  have hAll := ae_all_iff.mpr hYae
  have hg := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    hzero P hP
  have ht := ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hfw := ae_exists_famMin_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hlags : ∀ᵐ ω ∂P, (∑' p, volume {lag : ℝ | K.IsContact ω lag h p}) ≤
      ∑ i ∈ I, ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2) := by
    filter_upwards [hAll, hg, ht, hfw] with ω hrω hgω htω hfwω
    obtain ⟨_, _, _, _, _, _, h₁⟩ := hfwω K.N hKN I hIJ.1 g₁ f hord.1
    obtain ⟨_, _, _, _, _, _, h₂⟩ := hfwω K.N hKN J hIJ.2 g₂ f hord.1
    let B₀ (i : ℤ) := stripCompareBox (vtx 0 i) ⌈R * ((n : ℝ) + 3 * h + Y i ω)⌉₊
    have hcover (lag : ℝ) (p : Vertex 1) (hp : K.IsContact ω lag h p) : p ∈ I.biUnion B₀ := by
      obtain ⟨i, hi, j, γ, hs, hpγ, hnear⟩ := K.crude_contact_route hKN ω hh₀ hp
        (fun u v hu hv => hgω 0 K.N (by simpa using hKN) u v hu hv)
        (htω K.N hKN f hord.1)
      have hbound := ((hrω i f hord.1).2.2 (3 * h) (by linarith) j γ hs hnear).2 p hpγ
      have hhbound : ‖point p - point (vtx 0 i)‖ ≤ R * ((n : ℝ) + 3 * h + Y i ω) := by
        simpa only [K, powCompetition, Int.cast_natCast] using hbound
      exact Finset.mem_biUnion.mpr ⟨i, hi, stripCompare_mem_box (hhbound.trans (Nat.le_ceil _))⟩
    refine (K.crude_lag_count_le ω hh₀ h₁ h₂ _ hcover).trans ?_
    have hcards : ((I.biUnion B₀).card : ℝ≥0∞) ≤ ∑ i ∈ I, ((B₀ i).card : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_biUnion_le : (I.biUnion B₀).card ≤ ∑ i ∈ I, (B₀ i).card)
    refine (mul_le_mul_left hcards _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard := crude_card_radius_box_le (vtx 0 i) hR.le hn₀.le hh₀ (hYone i ω)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((2 * R * ((n : ℝ) + 4) + 3) ^ 2 * (1 + h) ^ 2 * Y i ω ^ 2) * (6 * h) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by dsimp [A]; ring
  rw [powTransfer_restrictedMass_eq P _ h E hE]
  refine (lintegral_mono_ae (ae_mono (Measure.restrict_le_self) hlags)).trans ?_
  have hmeas (i : ℤ) : Measurable (fun ω => ENNReal.ofReal (Y i ω ^ 2)) :=
    (hYm i |>.pow_const 2).ennreal_ofReal
  rw [lintegral_finsetSum (f := fun i ω => ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2))
    _ (fun i _ => measurable_const.mul (hmeas i))]
  simp_rw [lintegral_const_mul _ (hmeas _)]
  have hEpow : (P E) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((n : ℝ) ^ (-10 : ℝ)) := by
    have hh' := ENNReal.rpow_le_rpow hPE (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn₀.le _) (by norm_num),
      ← Real.rpow_mul hn₀.le, show (-20 : ℝ) * (1 / 2) = -10 by norm_num] at hh'
    exact hh'
  refine (Finset.sum_le_sum fun i (_ : i ∈ I) => mul_le_mul_right
    ((hmom P (hYm i) (fun ω => zero_le_one.trans (hYone i ω)) (hYtail i) E hE).trans
      (mul_le_mul_right hEpow _)) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (I.card : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    exact_mod_cast powTransfer_start_card_le hbounded
  calc
    _ ≤ (2 * (n : ℝ) + 1) * (A * (M * (n : ℝ) ^ (-10 : ℝ))) := by gcongr
    _ = (A * (2 * (n : ℝ) + 1)) * M * (n : ℝ) ^ (-10 : ℝ) := by ring
    _ ≤ (((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (18 * D)) * (n : ℝ) ^ 6) *
        M * (n : ℝ) ^ (-10 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (powTransfer_exceptional_arithmetic R D hR hD hn₂ hh hhD) hM.le)
        (Real.rpow_nonneg hn₀.le _)
    _ = B * (n : ℝ) ^ (-4 : ℝ) := by
      dsimp [B]
      rw [mul_right_comm _ ((n : ℝ) ^ 6) M, mul_assoc, ← Real.rpow_natCast (n : ℝ) 6,
        ← Real.rpow_add hn₀, show ((6 : ℕ) : ℝ) + -10 = -4 by norm_num]

end FPPLattice
