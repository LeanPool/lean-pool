/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegCancel.Segment
public import LeanPool.FPPFluctuations.Lattice.RegCancel.Cuts
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec

/-! Simultaneous strip transfer on the geodesic box, and the per-column comparison. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_vertex_eq (u : Vertex 1) : vtx u.1 (u.2 0) = u :=
  Prod.ext rfl (funext fun j => congrArg u.2 (Subsingleton.elim 0 j))

/-- The box event that one eligible pair fails the strip comparison. -/
@[expose] noncomputable def regCancelTransferFailure (n R : ℕ) (D : ℝ) : Set (Config 1) :=
  {ω | ∃ u ∈ stripCompareBox 0 (R * n), ∃ v ∈ stripCompareBox 0 (R * n),
    let r := (v.1 - u.1).toNat
    2 ≤ r ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤ r ∧ |(v.2 0 : ℝ) - u.2 0| ≤ 2 * r ∧
      (passageTime ω u v : ℝ≥0∞) + ENNReal.ofReal (D * Real.log r ^ D) <
        stripTime u.1 v.1 ω u v}

theorem regCancel_measure_transferFailure_le {P : Measure (Config 1)} {D B p : ℝ}
    (hB : 0 < B) (hp : 0 < p) {n R : ℕ} (hn : 1 ≤ n)
    (htail : ∀ r : ℕ, 2 ≤ r → ∀ a x y : ℤ, |(y : ℝ) - x| ≤ 2 * r →
      P {ω | (passageTime ω (vtx a x) (vtx (a + r) y) : ℝ≥0∞) +
            ENNReal.ofReal (D * Real.log r ^ D) <
          stripTime a (a + r) ω (vtx a x) (vtx (a + r) y)} ≤
        ENNReal.ofReal (B * (r : ℝ) ^ (-(4 * (p + 4))))) :
    P (regCancelTransferFailure n R D) ≤ ENNReal.ofReal
      ((2 * (R : ℝ) + 1) ^ 4 * B * (n : ℝ) ^ (-p)) := by
  let S := stripCompareBox 0 (R * n)
  let E (u v : Vertex 1) := {ω : Config 1 |
    let r := (v.1 - u.1).toNat
    2 ≤ r ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤ r ∧ |(v.2 0 : ℝ) - u.2 0| ≤ 2 * r ∧
      (passageTime ω u v : ℝ≥0∞) + ENNReal.ofReal (D * Real.log r ^ D) <
        stripTime u.1 v.1 ω u v}
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hexp : -(4 * (p + 4)) ≤ 0 := by linarith
  have hE (u v : Vertex 1) : P (E u v) ≤ ENNReal.ofReal (B * (n : ℝ) ^ (-(p + 4))) := by
    let r := (v.1 - u.1).toNat
    by_cases h : 2 ≤ r ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤ r ∧ |(v.2 0 : ℝ) - u.2 0| ≤ 2 * r
    · have hcast : u.1 + (r : ℤ) = v.1 := by omega
      have ht := htail r h.1 u.1 (u.2 0) (v.2 0) h.2.2
      rw [hcast, regCancel_vertex_eq, regCancel_vertex_eq] at ht
      refine (measure_mono (s := E u v) (fun ω hω => hω.2.2.2)).trans
        (ht.trans (ENNReal.ofReal_le_ofReal ?_))
      apply mul_le_mul_of_nonneg_left _ hB.le
      have hc := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn₀ _) h.2.1 hexp
      rw [← Real.rpow_mul hn₀.le, show (1 / 4 : ℝ) * -(4 * (p + 4)) = -(p + 4) by ring] at hc
      exact hc
    · have he : E u v = ∅ := by
        ext ω
        exact iff_false_intro fun hω => h ⟨hω.1, hω.2.1, hω.2.2.1⟩
      simp [he]
  have hcard : (S.card : ℝ) ≤ ((2 * (R : ℝ) + 1) * n) ^ 2 := by
    have hh : (S.card : ℝ) ≤ (2 * ((R : ℝ) * n) + 1) ^ 2 := by
      exact_mod_cast stripCompare_card_box_le 0 (R * n)
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    linarith only [hnR]
  calc
    _ = P (⋃ u ∈ S, ⋃ v ∈ S, E u v) := by
      congr 1
      ext ω
      simp only [regCancelTransferFailure, S, E, mem_iUnion, mem_ofPred_eq, exists_prop]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, P (E u v) := (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ _u ∈ S, ∑ _v ∈ S, ENNReal.ofReal (B * (n : ℝ) ^ (-(p + 4))) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hE u v
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hcard 2
      calc
        _ = (S.card : ℝ) ^ 2 * (B * (n : ℝ) ^ (-(p + 4))) := by ring
        _ ≤ (((2 * (R : ℝ) + 1) * n) ^ 2) ^ 2 * (B * (n : ℝ) ^ (-(p + 4))) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by
          rw [← pow_mul, mul_pow, show (2 * 2 : ℕ) = 4 by decide,
            show (2 * (R : ℝ) + 1) ^ 4 * (n : ℝ) ^ 4 * (B * (n : ℝ) ^ (-(p + 4))) =
              ((2 * (R : ℝ) + 1) ^ 4 * B) * ((n : ℝ) ^ 4 * (n : ℝ) ^ (-(p + 4))) by ring,
            ← Real.rpow_ofNat (n : ℝ) 4, ← Real.rpow_add hn₀]
          congr 2
          ring

private theorem regCancel_unit_norm_le {t : ℝ} (ht : |t| ≤ 1) : ‖pt2 1 t‖ ≤ 2 := by
  have hsq : ‖pt2 1 t‖ ^ 2 = 1 + t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [pt2, Real.norm_eq_abs, sq_abs]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  nlinarith only [hsq, hh, norm_nonneg (pt2 1 t)]

private theorem regCancel_strip_comparison {μ : PtNorm 1} {t b D : ℝ} (hD : 0 < D)
    {n R r : ℕ} {a x y : ℤ} {ω : Config 1}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hrlower : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r)
    (hu : vtx a x ∈ stripCompareBox 0 (R * n))
    (hv : vtx (a + r) y ∈ stripCompareBox 0 (R * n))
    (hs : |(y : ℝ) - x| ≤ 2 * r) (hω : ω ∉ regCancelTransferFailure n R D) :
    (regStripCost μ t b (a + r) a y x ω).toReal ≤
      (passageTime ω (vtx a x) (vtx (a + r) y) : ℝ) -
        regLinear μ t b (vtx a x) (vtx (a + r) y) + D * Real.log n ^ D := by
  have har : a < a + (r : ℤ) := by omega
  have hw : 2 ≤ |a - (a + (r : ℤ))| := by
    rw [abs_of_nonpos (by omega)]
    omega
  rw [regStripCost_eq_coe μ t b hw, EReal.toReal_coe, regForwardCharge, ite_eq_right (not_le.mpr
    har),
    min_eq_right har.le, max_eq_left har.le, stripTime_symm]
  have hh : stripTime a (a + (r : ℤ)) ω (vtx a x) (vtx (a + r) y) ≤
      (passageTime ω (vtx a x) (vtx (a + r) y) : ℝ≥0∞) + ENNReal.ofReal (D * Real.log r ^ D) := by
    apply le_of_not_gt
    intro h
    apply hω
    refine ⟨vtx a x, hu, vtx (a + r) y, hv, ?_⟩
    change 2 ≤ ((a + (r : ℤ)) - a).toNat ∧
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((a + (r : ℤ)) - a).toNat ∧
      |(y : ℝ) - x| ≤ 2 * (((a + (r : ℤ)) - a).toNat : ℕ) ∧
      (passageTime ω (vtx a x) (vtx (a + r) y) : ℝ≥0∞) +
        ENNReal.ofReal (D * Real.log (((a + (r : ℤ)) - a).toNat : ℕ) ^ D) <
        stripTime a (a + r) ω (vtx a x) (vtx (a + r) y)
    have he : ((a + (r : ℤ)) - a).toNat = r := by omega
    simpa only [he] using And.intro hr (And.intro hrlower (And.intro hs h))
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hlog' := Real.log_le_log (show (0 : ℝ) < r by exact_mod_cast (show 0 < r by omega))
    (show (r : ℝ) ≤ n by exact_mod_cast hrn)
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
    ENNReal.ofReal_ne_top⟩) hh
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity)] at he
  have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog hlog' hD.le) hD.le
  linarith only [he, hmono]

/-- Comparison for one history. The prefix errors (e) are paid after dividing
each prefix by its last scale. -/
theorem regCancel_history_on_good (μ : PtNorm 1) {t : ℝ} (ht : |t| ≤ 1)
    {L n R D₀ : ℕ} (hL : 2 ≤ L) (hn : 36 ≤ n) {D e : ℝ} (hD : 0 < D)
    (hcut : Real.log n ^ D₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (htwo : 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ)) {i y : ℤ} (hi : i ∈ regMiddle n)
    (ω : Config 1) (w : (latticeGraph 1).Walk 0 (regTarget n t))
    (hopt : walkCost ω w = passageTime ω 0 (regTarget n t))
    (hy : regFirstHit i w = some (vtx i y))
    (hbox : ∀ z ∈ w.support, z ∈ stripCompareBox 0 (R * n))
    (hdir : ∀ k l : ℕ, k ≤ l → l ≤ w.length →
      let z := point (w.getVert l) - point (w.getVert k)
      Real.log n ^ D₀ ≤ ‖z‖ → ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / 8)
    (htrans : ω ∉ regCancelTransferFailure n R D)
    (herr : ∀ j ∈ regHistoryIndices L n,
      ((j : ℝ) + 1) * (D * Real.log n ^ D) / regLagScale μ t L n j ≤ e)
    (H : ℝ)
    (hH : ∀ hgt : ℕ → ℤ, hgt 0 = y →
      H ≤ ∑ l ∈ regHistoryIndices L n,
        (∑ j ∈ Finset.range (l + 1),
          (regStripCost μ t (deriv (slopeCost μ) t)
            (i - (regLag L n j : ℤ)) (i - (regLag L n (j + 1) : ℤ))
            (hgt j) (hgt (j + 1)) ω).toReal) / regLagScale μ t L n l) :
    let A := fun j => regPrefixCost μ t (deriv (slopeCost μ) t) j ω w
    H ≤ ∑ l ∈ regHistoryIndices L n,
      ((A i - A (i - (regLag L n (l + 1) : ℤ))) / regLagScale μ t L n l + e) := by
  intro A
  classical
  have hn₁ : 1 ≤ n := by omega
  let b := deriv (slopeCost μ) t
  let J := regHistoryIndices L n
  let a := fun j => i - (regLag L n j : ℤ)
  let hgt (j : ℕ) := ((regFirstHit (a j) w).map (fun v => v.2 0)).getD 0
  have hzero : a 0 = i := by simp [a, regLag]
  have hgt₀ : hgt 0 = y := by simp [hgt, hzero, hy, vtx]
  have hhgt (l : ℕ) (hl : l ∈ J) (j : ℕ) (hj : j ≤ l + 1) :
      regFirstHit (a j) w = some (vtx (a j) (hgt j)) := by
    obtain ⟨hj₀, hjn⟩ := regCancel_cut_interior hL hn hl hj hi
    obtain ⟨z, hz⟩ := regFirstHit_exists w hj₀.le hjn.le
    change regFirstHit (a j) w = some (vtx (a j) z) at hz
    dsimp only [hgt]
    rw [hz]
    rfl
  refine (hH hgt hgt₀).trans (Finset.sum_le_sum fun l hl => ?_)
  have hq : 0 < regLagScale μ t L n l := by
    unfold regLagScale
    exact (scaleR_spec μ (by exact_mod_cast regLag_gap_pos hL hn₁ l) t).1
  have hstep (j : ℕ) (hj : j ∈ Finset.range (l + 1)) :
      (regStripCost μ t b (a j) (a (j + 1)) (hgt j) (hgt (j + 1)) ω).toReal ≤
        A (a j) - A (a (j + 1)) + D * Real.log n ^ D := by
    have hjl : j ≤ l := by have := Finset.mem_range.mp hj; omega
    let r := regLag L n (j + 1) - regLag L n j
    have hgap := regCancel_gap_bounds hL hn₁ hl hjl
    have hr : 2 ≤ r := by exact_mod_cast htwo.trans hgap.1
    have ha : a (j + 1) + (r : ℤ) = a j := by
      dsimp [a, r]
      rw [Nat.cast_sub ((regLag_strictMono hL hn₁).monotone (Nat.le_succ j))]
      ring
    obtain ⟨h₀, _⟩ := regCancel_cut_interior hL hn hl (show j + 1 ≤ l + 1 by omega) hi
    obtain ⟨⟨k, k', hk, hk', he₁, he₂⟩, hcost⟩ := regCancel_firstHit_segment μ t b w hopt
      h₀.le (by rw [← ha]; exact le_add_of_nonneg_right (Int.natCast_nonneg r)) (hhgt l hl (j + 1)
      (by omega)) (hhgt l hl j (by omega))
    let z := point (w.getVert k') - point (w.getVert k)
    have hz : z.fst = r := by
      dsimp [z]
      rw [he₁, he₂]
      change (a j : ℝ) - (a (j + 1) : ℝ) = r
      exact_mod_cast (show a j - a (j + 1) = r by omega)
    have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hnrm : (r : ℝ) ≤ ‖z‖ := by
      simpa only [hz, abs_of_nonneg hrR.le] using stripCompare_abs_fst_le_norm z
    have hd := hdir k k' hk hk' ((hcut.trans hgap.1).trans hnrm)
    have hsl := regCancel_slope_le_two ht (hrR.trans_le hnrm) (regCancel_unit_norm_le ht) hd
    rw [hz] at hsl
    have hsl' : |(hgt j : ℝ) - hgt (j + 1)| ≤ 2 * r := by
      convert hsl using 1
      dsimp [z]
      rw [he₁, he₂]
      rfl
    have hu := hbox _ (he₁ ▸ w.getVert_mem_support k)
    have hv := hbox _ (he₂ ▸ w.getVert_mem_support k')
    have h := regCancel_strip_comparison (μ := μ) (t := t) (b := b) hD hr hgap.2 hgap.1
      hu (ha.symm ▸ hv) hsl' htrans
    rw [ha, ← hcost] at h
    exact h
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_range_sub', hzero] at hsum
  exact (div_le_div_of_nonneg_right hsum hq.le).trans (by
    rw [add_div]
    exact add_le_add le_rfl (herr l hl))

end FPPLattice
