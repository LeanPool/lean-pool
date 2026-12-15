/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Comparison
import LeanPool.FPPFluctuations.Lattice.FKG
import Mathlib.Tactic.Linarith

/-! Cover the outer cap face by short cells and attach their anchors to the
inner endpoint. Positive association combines the localized connections. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal

theorem intCaps_assemble (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {t b w R D ε Hs Hl H : ℝ} (hw : 0 < w)
    (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hrnd : (1 / 2) / w ≤ ε)
    (hH : Hs + Hl ≤ H) (n m : ℕ) (hnm : n ≤ m) (a u v : ℤ) (s : ℝ)
    (hshort :
      (∀ a' j : ℤ, ∀ z : ℝ,
        |z - s| ≤ D / 4 + 1 → |intSpace t w hw (a' + n) j - z| ≤ ε →
        ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R Hs
          (intCapsBand t w hw a' z ε) {j})) ∧
      (∀ a' i : ℤ, ∀ z : ℝ,
        |z - s| ≤ D / 4 + 1 → |intSpace t w hw a' i - z| ≤ ε →
        ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R Hs
          {i} (intCapsBand t w hw (a' + n) z ε))))
    (hlong : ∀ a' i j : ℤ,
      |intSpace t w hw a' i - s| ≤ D / 4 + 2 →
      |intSpace t w hw (a' + (m - n : ℕ)) j - s| ≤ D / 4 + 2 →
      |intSpace t w hw (a' + (m - n : ℕ)) j - intSpace t w hw a' i| ≤ D / 4 + 3 →
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + (m - n : ℕ)) s R Hl {i} {j})) :
    let I := Finset.Icc ⌊-(D / 4) / ε⌋ ⌊(D / 4) / ε⌋
    (|intSpace t w hw (a + m) v - s| ≤ 1 →
      ENNReal.ofReal ((1 / 4 : ℝ) ^ I.card) ≤
        P (intWindowLinks μ t b w hw a (a + m) s R H {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
    (|intSpace t w hw a u - s| ≤ 1 →
      ENNReal.ofReal ((1 / 4 : ℝ) ^ I.card) ≤
        P (intWindowLinks μ t b w hw a (a + m) s R H {u} {i | |intSpace t w hw (a + m) i - s| ≤
          D / 4})) := by
  let I := Finset.Icc ⌊-(D / 4) / ε⌋ ⌊(D / 4) / ε⌋
  let z (k : ℤ) := s + ε * k
  have hz (k : ℤ) (hk : k ∈ I) : |z k - s| ≤ D / 4 + 1 := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
    have hl' : (⌊-(D / 4) / ε⌋ : ℝ) ≤ k := by exact_mod_cast hl
    have hh' : (k : ℝ) ≤ ⌊(D / 4) / ε⌋ := by exact_mod_cast hh
    have hl'' : -(D / 4) / ε - 1 ≤ k := by linarith only [Int.lt_floor_add_one (-(D / 4) / ε), hl']
    have hh'' := hh'.trans (Int.floor_le ((D / 4) / ε))
    have hlo := mul_le_mul_of_nonneg_right hl'' hε.le
    have hhi := mul_le_mul_of_nonneg_right hh'' hε.le
    rw [sub_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hlo
    rw [div_mul_cancel₀ _ hε.ne'] at hhi
    apply abs_le.mpr
    dsimp [z]
    constructor <;> linarith only [hlo, hhi, hε₁]
  let J (d k : ℤ) := round (z k * w + t * d)
  have hj (d k : ℤ) : |intSpace t w hw d (J d k) - z k| ≤ ε :=
    (intCaps_round t w hw d (z k)).trans hrnd
  have hj' (d k : ℤ) (hk : k ∈ I) : |intSpace t w hw d (J d k) - s| ≤ D / 4 + 2 := by
    have hh := abs_sub_le (intSpace t w hw d (J d k)) (z k) s
    linarith only [hh, hj d k, hz k hk, hε₁]
  have hsplit : (a + n : ℤ) + (m - n : ℕ) = a + m := by
    rw [Int.natCast_sub hnm]
    omega
  have hsplit' : (a + (m - n : ℕ) : ℤ) + n = a + m := by omega
  dsimp only
  constructor
  · intro hv
    let d := a + (n : ℤ)
    let A (k : ℤ) := intWindowLinks μ t b w hw a d s R Hs (intCapsBand t w hw a (z k) ε) {J d k}
    let C (k : ℤ) := intWindowLinks μ t b w hw d (a + m) s R Hl {J d k} {v}
    let E (k : ℤ) := A k ∩ C k
    have hA (k : ℤ) := int_measurableSet_windowLinks μ t b w hw a d s R Hs
      (intCapsBand t w hw a (z k) ε) {J d k}
    have hC (k : ℤ) := int_measurableSet_windowLinks μ t b w hw d (a + m) s R Hl {J d k} {v}
    have hp (k : ℤ) (hk : k ∈ I) : ENNReal.ofReal (1 / 4) ≤ P (E k) := by
      have ha := hshort.1 a (J d k) (z k) (hz k hk) (hj d k)
      have hd : d + (m - n : ℕ) = a + m := hsplit
      have hnear : |intSpace t w hw (d + (m - n : ℕ)) v - s| ≤ D / 4 + 2 := by
        rw [hd]
        linarith only [hv, hD]
      have hdiff : |intSpace t w hw (d + (m - n : ℕ)) v - intSpace t w hw d (J d k)| ≤ D / 4 + 3 :=
        by
        rw [hd]
        linarith only [abs_sub_le (intSpace t w hw (a + m) v) s (intSpace t w hw d (J d k)),
          hv, hj' d k hk, abs_sub_comm s (intSpace t w hw d (J d k))]
      have hc := hlong d (J d k) v (hj' d k hk) hnear hdiff
      change ENNReal.ofReal (1 / 4) ≤ P (A k ∩ C k)
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, ENNReal.ofReal_mul (by norm_num)]
      rw [hd] at hc
      exact (mul_le_mul' ha hc).trans
        (measure_mul_measure_le_measure_inter_of_isLowerSet hP (hA k).2 (hC k).2 (hA k).1 (hC k).1)
    rw [ENNReal.ofReal_pow (by norm_num)]
    refine (intCaps_measure_iInter_ge hP I E _ (fun k _ => (hA k).1.inter (hC k).1)
      (fun k _ => (hA k).2.inter (hC k).2) hp).trans (measure_mono ?_)
    intro ω hω i hi j hjv
    rw [mem_singleton_iff.mp hjv]
    obtain ⟨k, hk, hki⟩ := intCaps_cover s (intSpace t w hw a i) (D / 4) ε hε hi
    have he := mem_iInter.mp (mem_iInter.mp hω k) hk
    have his : ω ∈ intWindowLinks μ t b w hw a d s R Hs {i} {J d k} := by
      intro i' hi' j' hj'
      rw [mem_singleton_iff.mp hi']
      exact he.1 i (intCaps_mem_band.mpr hki) j' hj'
    exact intCaps_join (by dsimp [d]; omega) (by dsimp [d]; omega) hH his he.2 i rfl v rfl
  · intro hu
    let d := a + ((m - n : ℕ) : ℤ)
    let A (k : ℤ) := intWindowLinks μ t b w hw a d s R Hl {u} {J d k}
    let C (k : ℤ) := intWindowLinks μ t b w hw d (a + m) s R Hs {J d k}
      (intCapsBand t w hw (a + m) (z k) ε)
    let E (k : ℤ) := A k ∩ C k
    have hA (k : ℤ) := int_measurableSet_windowLinks μ t b w hw a d s R Hl {u} {J d k}
    have hC (k : ℤ) := int_measurableSet_windowLinks μ t b w hw d (a + m) s R Hs
      {J d k} (intCapsBand t w hw (a + m) (z k) ε)
    have hp (k : ℤ) (hk : k ∈ I) : ENNReal.ofReal (1 / 4) ≤ P (E k) := by
      have hnear : |intSpace t w hw a u - s| ≤ D / 4 + 2 := by
        linarith only [hu, hD]
      have hdiff : |intSpace t w hw d (J d k) - intSpace t w hw a u| ≤ D / 4 + 3 := by
        linarith only [abs_sub_le (intSpace t w hw d (J d k)) s (intSpace t w hw a u),
          hu, hj' d k hk, abs_sub_comm s (intSpace t w hw a u)]
      have ha := hlong a u (J d k) hnear (hj' d k hk) hdiff
      have hc := hshort.2 d (J d k) (z k) (hz k hk) (hj d k)
      have hd : d + (n : ℤ) = a + m := hsplit'
      change ENNReal.ofReal (1 / 4) ≤ P (A k ∩ C k)
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, ENNReal.ofReal_mul (by norm_num)]
      rw [hd] at hc
      exact (mul_le_mul' ha hc).trans
        (measure_mul_measure_le_measure_inter_of_isLowerSet hP (hA k).2 (hC k).2 (hA k).1 (hC k).1)
    rw [ENNReal.ofReal_pow (by norm_num)]
    refine (intCaps_measure_iInter_ge hP I E _ (fun k _ => (hA k).1.inter (hC k).1)
      (fun k _ => (hA k).2.inter (hC k).2) hp).trans (measure_mono ?_)
    intro ω hω i hi j hjv
    rw [mem_singleton_iff.mp hi]
    obtain ⟨k, hk, hkj⟩ := intCaps_cover s (intSpace t w hw (a + m) j) (D / 4) ε hε hjv
    have he := mem_iInter.mp (mem_iInter.mp hω k) hk
    have hjs : ω ∈ intWindowLinks μ t b w hw d (a + m) s R Hs {J d k} {j} := by
      intro i' hi' j' hj'
      rw [mem_singleton_iff.mp hj']
      exact he.2 i' hi' j (intCaps_mem_band.mpr hkj)
    exact intCaps_join (by dsimp [d]; omega) (by dsimp [d]; omega)
      (by linarith only [hH]) he.1 hjs u rfl j rfl

end FPPLattice

end
