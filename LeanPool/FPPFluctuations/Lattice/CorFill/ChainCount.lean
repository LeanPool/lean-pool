/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.TileMark
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A union bound over the initial tile and the simple path of a fixed length supplied
by each bad chain. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem corFill_measure_iUnion_fintype_le {ι : Type*} [Fintype ι]
    (P : Measure (Config 1)) (E : ι → Set (Config 1)) {b : ℝ≥0∞}
    (h : ∀ i, P (E i) ≤ b) : P (⋃ i, E i) ≤ (Fintype.card ι : ℝ≥0∞) * b := by
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : ι, b := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem corFill_measure_badChain_le_of_tileMark (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {k N : ℤ} {ℓ K K' : ℕ} {h u v : ℝ} (hk : |k| ≤ 1) (hℓ : 0 < ℓ)
    (hK : K ≤ K') (hv : 0 ≤ v) (p : Vertex 1) (R : ℕ)
    (hmark : ∀ t, P (corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u t) ≤
      ENNReal.ofReal (Real.exp (-v))) :
    P {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h u ω} ≤
      ENNReal.ofReal (361 * Real.exp ((R / (4 * ℓ) : ℕ) * Real.log 36 -
        v * ((↑(R / (4 * ℓ) : ℕ) + 1 : ℝ) / (2 * K' + 3)^2))) := by
  classical
  let q := R / (4 * ℓ)
  let t₀ := corFillTile k ℓ p
  let b := 8 * (q + 1) + 1
  let T := (Finset.Icc (t₀.1 - b) (t₀.1 + b) ×ˢ Finset.Icc (t₀.2 - b) (t₀.2 + b) :
    Finset (ℤ × ℤ))
  let M := corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u
  let E (t : ℤ × ℤ) := {ω | ∃ (z : ℤ × ℤ) (γ : corFillTileGraph.Walk t z),
    γ.IsPath ∧ γ.length = q ∧ ∀ w ∈ γ.support, ω ∈ M w}
  have hqR : R < (q + 1) * (4 * ℓ) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
  have hstart {x : Vertex 1} (hx : x ∈ corBox k p (2 * R)) : corFillTile k ℓ x ∈ T := by
    obtain ⟨hl, hu, hb, ht⟩ := (mem_corBox_iff ..).mp hx
    have hR' : (R : ℤ) < (q + 1) * (4 * ℓ) := by exact_mod_cast hqR
    have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
    have hdist {a z : ℤ} (ha : |z - a| ≤ 2 * (R : ℤ)) :
        |z / (ℓ : ℤ) - a / (ℓ : ℤ)| ≤ b := by
      have h₁ : 2 * (R : ℤ) ≤ ℓ * (8 * (q + 1)) := by linarith only [hR']
      exact corFill_ediv_sub_le_of_abs hℓ' (ha.trans h₁)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hdist (a := corColumn k p) (z := corColumn k x)
      (abs_le.mpr ⟨by omega, by omega⟩))
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hdist (a := p.2 0) (z := x.2 0)
      (abs_le.mpr ⟨by omega, by omega⟩))
    apply Finset.mem_product.mpr
    dsimp only [t₀, corFillTile] at *
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsub : {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h u ω} ⊆ ⋃ t : T, E t := by
    rintro ω ⟨x, y, γ, _, hdiam, hbad⟩
    obtain ⟨z, η, hη, hlen, hmap⟩ := corFill_tile_path_prefix hk hℓ γ hdiam
    refine mem_iUnion.mpr ⟨⟨corFillTile k ℓ x, hstart (hbad x γ.start_mem_support).2.1⟩,
      z, η, hη, hlen, ?_⟩
    intro w hw
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp (hmap hw)
    exact ⟨a, heq, (hbad a ha).1, (hbad a ha).2.2⟩
  let e := Real.exp (-(v * ((q + 1 : ℝ) / (2 * K' + 3)^2)))
  have hE (t : ℤ × ℤ) : P (E t) ≤ (9 : ℝ≥0∞)^q * ENNReal.ofReal e := by
    obtain ⟨inst, hcount⟩ := corFill_tile_walk_count t q
    let W := {p : Σ z, corFillTileGraph.Walk t z // p.2.length = q}
    let _ : Fintype W := inst
    let H (w : W) := {ω | w.val.2.IsPath ∧ ∀ z ∈ w.val.2.support, ω ∈ M z}
    have heq : E t = ⋃ w : W, H w := by
      ext ω
      rw [mem_iUnion]
      exact ⟨fun ⟨z, γ, hp, hl, hgood⟩ => ⟨⟨⟨z, γ⟩, hl⟩, hp, hgood⟩,
        fun ⟨w, hp, hgood⟩ => ⟨w.val.1, w.val.2, hp, w.property, hgood⟩⟩
    rw [heq]
    refine (corFill_measure_iUnion_fintype_le P H (b := ENNReal.ofReal e) fun w => ?_).trans ?_
    · by_cases hw : w.val.2.IsPath
      · simpa only [H, hw, true_and, w.property] using
          corFill_measure_tile_path_le F P hP μ hℓ hK hv hmark w.val.2 hw
      · simp [H, hw]
    · refine mul_le_mul_left ?_ _
      exact_mod_cast hcount
  have hcard : T.card ≤ 361 * 4 ^ q := by
    have hb' : (0 : ℤ) ≤ b := by dsimp [b]; positivity
    have heq : T.card = (16 * (q + 1) + 3)^2 := by
      simp only [T, Finset.card_product, Int.card_Icc, sq]
      congr 1 <;> dsimp only [b] <;> omega
    have hpow : q + 1 ≤ 2 ^ q := by
      induction q with
      | zero => simp
      | succ q ih => rw [pow_succ]; omega
    have hpower : 361 * 4 ^ q = (19 * 2 ^ q) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm q, pow_mul]
      norm_num
    rw [heq, hpower]
    have hsmall : 16 * (q + 1) + 3 ≤ 19 * (q + 1) := by
      nlinarith only [Nat.zero_le q]
    exact Nat.pow_le_pow_left (hsmall.trans (Nat.mul_le_mul_left 19 hpow)) 2
  refine (measure_mono hsub).trans ((corFill_measure_iUnion_fintype_le P
    (fun t : T => E t.val) (fun t => hE t.val)).trans ?_)
  rw [Fintype.card_coe]
  have hcard' : (T.card : ℝ≥0∞) ≤ (361 : ℝ≥0∞) * 4 ^ q := by exact_mod_cast hcard
  refine (mul_le_mul_left hcard' _).trans ?_
  rw [show (361 : ℝ≥0∞) = ENNReal.ofReal 361 by exact (ENNReal.ofReal_natCast 361).symm,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by exact (ENNReal.ofReal_natCast 4).symm,
    show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by exact (ENNReal.ofReal_natCast 9).symm]
  simp only [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 9)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [e]
  change _ ≤ 361 * Real.exp ((q : ℝ) * Real.log 36 - _)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 36)]
  rw [show (36 : ℝ) = 4 * 9 by norm_num, mul_pow]
  exact le_of_eq (by ring)

end FPPLattice
