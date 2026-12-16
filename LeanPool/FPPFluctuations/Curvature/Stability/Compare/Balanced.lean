/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Main
import Mathlib.Tactic.Linarith

/-! Band comparison using an evenly distributed integer partition. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The comparison estimate with the box hypothesis on all short strips. -/
theorem compare_of_useful_of_inputs
    (h_scaleW_ratio_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
          scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t)
    (h_crossing_typical_pieces_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
          (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
            ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
          ∀ (h : ℝ) (G : Set (Edge 1)),
          let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
              IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
              x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
              2 * ((Finset.range m).filter fun j =>
                |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
                -(B * scaleR μ (s / m : ℕ) t) ≤
                  segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                    tangentLine μ t (deriv (slopeCost μ) t)
                      (π.getVert (firstHitIndex π (cut (j + 1))) -
                        π.getVert (firstHitIndex π (cut j)))).card < m}
          (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
          P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar → ∀ l₀ : ℕ,
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
    (∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a' : ℤ) (h' : ℝ),
      ENNReal.ofReal pstar ≤ P (boxEvent μ t h' Adm B L₀ l a' l')) →
    ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
    ∀ (a : ℤ) (h : ℝ) {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
      (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
      (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
    (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
    Measurable Z →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      (avail k ω ↔ avail k ω')) →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      ω ≤ ω' → val k ω ≤ val k ω') →
    (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s t)) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
    (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      Z ω = Z ω') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
      {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
        ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
          IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
      ENNReal.ofReal (C * (m : ℝ) ^ (-γ)) := by
  obtain ⟨γ, B, hγ, hB, hpart⟩ := compare_partition_of_useful_of_inputs
    h_scaleW_ratio_of_useful h_crossing_typical_pieces_of_useful h_scaleR_growth F hU P hP μ hμ
  refine ⟨γ, B, hγ, hB, ?_⟩
  intro L pstar hp l₀
  obtain ⟨C, C₀, hC, hC₀, m₀, hmain⟩ := hpart L pstar hp
  refine ⟨C, max C₀ (2 * (l₀ : ℝ) + 2), hC, hC₀.trans_le (le_max_left _ _), max m₀ 1, ?_⟩
  intro t ht Adm hL hbox m hm s hs R hR hRm d hd hd' a h ι _ src tgt wk avail val U Z
    havail hval hUm hZm havel hmono hsubst hmin hZ
  have hm₀ : 0 < m := (le_max_right _ _).trans hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hC₀s : C₀ * m ≤ s := (mul_le_mul_of_nonneg_right (le_max_left _ _) hmR.le).trans hs
  have hsl : (2 * (l₀ : ℝ) + 2) * m ≤ s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hmR.le).trans hs
  let l := s / m
  let b := s % m
  have hb : b < m := Nat.mod_lt _ hm₀
  have hsl' : (2 * l₀ + 2) * m ≤ s := by exact_mod_cast hsl
  have hl : 2 * l₀ + 2 ≤ l := (Nat.le_div_iff_mul_le hm₀).mpr hsl'
  have hminl : l₀ ≤ l := by omega
  have hdiv : l * m ≤ s := Nat.div_mul_le_self ..
  have hsup : s < (l + 1) * m := (Nat.div_lt_iff_lt_mul hm₀).mp (Nat.lt_succ_self l)
  have hle (j : ℕ) : min j b ≤ min (j + 1) b := min_le_min_right _ (Nat.le_succ j)
  have hhi (j : ℕ) : min (j + 1) b ≤ min j b + 1 := by omega
  let cut (j : ℕ) : ℤ := a + (j : ℤ) * (l : ℤ) + (min j b : ℕ)
  have hc0 : cut 0 = a := by simp [cut]
  have hcm : cut m = a + s := by
    unfold cut
    rw [min_eq_right hb.le, mul_comm, add_assoc, add_comm ((l : ℤ) * m)]
    congr 1
    exact_mod_cast (show b + l * m = s by
      simpa only [b, l, mul_comm (s / m) m] using Nat.mod_add_div s m)
  have hlower (j : ℕ) : (l : ℤ) ≤ cut (j + 1) - cut j := by
    have hh : ((min j b : ℕ) : ℤ) ≤ ((min (j + 1) b : ℕ) : ℤ) := by exact_mod_cast hle j
    simp only [cut, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]
  have hupper (j : ℕ) : cut (j + 1) - cut j ≤ (l : ℤ) + 1 := by
    have hh : ((min (j + 1) b : ℕ) : ℤ) ≤ ((min j b : ℕ) : ℤ) + 1 := by exact_mod_cast hhi j
    simp only [cut, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]
  have hlen (j : ℕ) : l ≤ (cut (j + 1) - cut j).toNat ∧
      (cut (j + 1) - cut j).toNat ≤ l + 1 := by
    have hnn : 0 ≤ cut (j + 1) - cut j := (Int.natCast_nonneg l).trans (hlower j)
    exact ⟨by exact_mod_cast (show (l : ℤ) ≤ ((cut (j + 1) - cut j).toNat : ℤ) by
      rw [Int.toNat_of_nonneg hnn]
      exact hlower j),
      by exact_mod_cast (show ((cut (j + 1) - cut j).toNat : ℤ) ≤ (l : ℤ) + 1 by
        rw [Int.toNat_of_nonneg hnn]
        exact hupper j)⟩
  have hparts (j : ℕ) (_hj : j < m) :
      (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
      ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m := by
    have hlo : (l : ℝ) ≤ (s : ℝ) / m :=
      (le_div_iff₀ hmR).mpr (by exact_mod_cast hdiv)
    have hhi' : (s : ℝ) / m ≤ (l : ℝ) + 1 :=
      (div_le_iff₀ hmR).mpr (by exact_mod_cast hsup.le)
    have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    have hlr : (l : ℝ) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) := by exact_mod_cast hlower j
    have hur : ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hupper j
    rw [mul_comm (2 : ℝ) (m : ℝ), ← div_div, mul_div_assoc]
    constructor <;> linarith only [hlo, hhi', hl₁, hlr, hur]
  refine hmain t ht Adm hL m ((le_max_left _ _).trans hm) s hC₀s R hR hRm d hd hd'
    a h cut hc0 hcm hparts (fun j _ h' _ => ?_) src tgt wk avail val U Z
    havail hval hUm hZm havel hmono (fun k x y p q r heq _ => hsubst k x y p q r heq) hmin hZ
  have hh := hlen j
  exact hbox l hminl _ (by omega) (by omega) _ h'

end FPPCurvature
