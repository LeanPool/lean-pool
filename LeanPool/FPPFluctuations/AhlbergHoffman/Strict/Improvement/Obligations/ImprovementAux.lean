/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoad
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ImprovementAuxGeometry
import Mathlib.Tactic

/-!
# Helpers for `improvement`: the assembly of Proposition 9.1

Source: Part V, Proposition 9.1 and Section 9.5 (proof of `improvement:contraction-proposition`).
`improvement_main` is the statement
of `improvement`. The constants are chosen in the paper's order.

* `L` is the larger of the structural thresholds of `blockRoad` and `blockPrice_mean`; `C_tr, L_b`
  come from `blockRoad` at `L`, and `D = b k` is a multiple of the block length `b = 24 L` with
  `C_tr / D ≤ 1/1000`
  and `L_b / D ≤ 10` (Part V, Section 9.5).
* The slope `s = 8000 / q_s` of the phase cycle `q_s ≡ 1 (mod 8000)` is below the thresholds `s₀,
s₁, 1/10` and
  satisfies `D C₁ s < 1/4` (Part V, Section 9.5).
* `ζ = 1/(4 D)`, `T` and `J` make the other three positive terms of `block:price`, multiplied by
`D`, at most `1/4`
  each, so `D c ≤ 1` for their sum `c` (Part V, Section 9.5).
* The rational geometry `g` with `g.s = 8000 / q_s` and `v, w` within the final tolerance of the
endpoints of the face
  is `exists_nearby_geometry` (Part V, Section 9.5).
* For a pair `π`, `blockPrice_mean` for `π` and `π.swap` and the choice of one phase below the phase
average,
  then `blockRoad`, give an output pair at `D n` of value at most `1 + max` of the two rescaled
  block means,
  which is at most `β - 1` because `β ≥ 1` (`periodMean_nonneg`) and `D β c - 4 D ≤ β - 4 D` (Part
  V, Section 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ImprovementAux

/-- Some summand is at most the average. -/
theorem exists_le_avg (q : ℕ) (hq : 0 < q) (x : ℕ → ℝ) :
    ∃ a, a < q ∧ x a ≤ (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, x a := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.2 hq⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne
    (fun a ha => hcon a (Finset.mem_range.1 ha))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (q : ℝ) * ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, x a) = ∑ a ∈ Finset.range q, x a := by
    field_simp
  linarith

/-- The arithmetic of one output road: a block mean at most `c - 4/β` with `D c ≤ 1` gives the
decrease.
-/
theorem value_step {β D b I c : ℝ} (hβ : 1 ≤ β) (hD : 2 ≤ D) (hDc : D * c ≤ 1)
    (hI : b⁻¹ * I ≤ c - 4 / β) : 1 + (D / b) * β * I ≤ β - 1 := by
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have h1 : (D / b) * β * I = (D * β) * (b⁻¹ * I) := by
    rw [div_eq_mul_inv]; ring
  have h2 : (D * β) * (b⁻¹ * I) ≤ (D * β) * (c - 4 / β) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  have h3 : (D * β) * (c - 4 / β) = β * (D * c) - 4 * D := by
    field_simp
  have h4 : β * (D * c) ≤ β := by nlinarith
  rw [h1]
  linarith

/-- The additive improvement of admissible pairs (Proposition 9.1, Part V, Proposition 9.1 and
Section 9.5).
-/
theorem improvement_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (B : RoadGeometry f → ℕ+ → ℝ)
    (hB : ∀ g, Tendsto (fun n : ℕ+ => B g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ g : RoadGeometry f, ∃ D : ℕ+, 2 ≤ D ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      ∀ π : RoadPair P g n, π.value ≤ B g n →
        ∃ π' : RoadPair P g (D * n), π'.value ≤ π.value - 1 := by
  classical
  obtain ⟨δR, hδR, L₀R, hL₀R, hRoad⟩ := blockRoad P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δM, hδM, L₀M, hL₀M, C₁, s₀, hC₁, hs₀, hMean⟩ :=
    blockPrice_mean P F hPF p hp hMoment hAtom μ hμ f
  -- the structural block, then the road constants
  set L : ℕ := max L₀R L₀M with hLdef
  have hL1 : L₀R ≤ L := le_max_left _ _
  have hL2 : L₀M ≤ L := le_max_right _ _
  have hL10 : 10 ≤ L := le_trans hL₀R hL1
  obtain ⟨C_tr, L_b, s₁, hCtr, hLb, hs₁, hs₁', hRoadL⟩ := hRoad L hL1
  -- the multiplier `D`
  set k : ℕ := 1000 * ⌈C_tr⌉₊ + ⌈L_b⌉₊ + 1 with hkdef
  have hDpos : 0 < 24 * L * k := by positivity
  let D : ℕ+ := ⟨24 * L * k, hDpos⟩
  have hDval : (D : ℕ) = 24 * L * k := rfl
  have hk1 : 1 ≤ k := by omega
  have hDk : k ≤ (D : ℕ) := by
    rw [hDval]; nlinarith
  have hD2 : 2 ≤ D := by
    rw [← PNat.coe_le_coe]
    change 2 ≤ 24 * L * k
    nlinarith
  have hbL : (blockLength L).toNat = 24 * L := by unfold blockLength; omega
  have hDb : (blockLength L).toNat ∣ (D : ℕ) := by
    rw [hbL, hDval]; exact Dvd.intro k rfl
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
  have hDR0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hCD : C_tr / (D : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hDR0 (by norm_num)]
    have h1 : C_tr ≤ (⌈C_tr⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (1000 * ⌈C_tr⌉₊ : ℕ) ≤ (D : ℕ) := le_trans (by omega) hDk
    have h3 : (1000 * (⌈C_tr⌉₊ : ℝ)) ≤ (D : ℝ) := by exact_mod_cast h2
    linarith
  have hLD : L_b / (D : ℝ) ≤ 10 := by
    rw [div_le_iff₀ hDR0]
    have h1 : L_b ≤ (⌈L_b⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈L_b⌉₊ ≤ (D : ℕ) := le_trans (by omega) hDk
    have h3 : (⌈L_b⌉₊ : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2
    linarith
  -- the slope `s = 8000 / q_s`
  set η : ℝ := min (min s₁ s₀) (min (1 / 10) (1 / (4 * (D : ℝ) * (C₁ + 1)))) with hηdef
  have hη : 0 < η := by
    refine lt_min (lt_min hs₁ hs₀) (lt_min (by norm_num) ?_)
    positivity
  set q_s : ℕ := 8000 * ⌈1 / η⌉₊ + 1 with hqsdef
  have hq : q_s % 8000 = 1 := by omega
  have hqs0 : (0 : ℝ) < (q_s : ℝ) := by positivity
  have hsη : 8000 / (q_s : ℝ) < η := by
    rw [div_lt_iff₀ hqs0]
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (q_s : ℝ) = 8000 * (⌈1 / η⌉₊ : ℝ) + 1 := by simp [hqsdef]
    have h3 : 1 < η * (q_s : ℝ) / 8000 := by
      rw [h2]
      have : 1 ≤ η * (⌈1 / η⌉₊ : ℝ) := by
        calc (1 : ℝ) = η * (1 / η) := by field_simp
          _ ≤ η * (⌈1 / η⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h1 hη.le
      nlinarith
    linarith
  have hsη1 : 8000 / (q_s : ℝ) < s₁ := lt_of_lt_of_le hsη (le_trans (min_le_left _ _) (min_le_left
    _ _))
  have hsη0 : 8000 / (q_s : ℝ) < s₀ := lt_of_lt_of_le hsη (le_trans (min_le_left _ _) (min_le_right
    _ _))
  have hsη10 : 8000 / (q_s : ℝ) < 1 / 10 := lt_of_lt_of_le hsη (le_trans (min_le_right _ _)
    (min_le_left _ _))
  have hsC : (D : ℝ) * (C₁ * (8000 / (q_s : ℝ))) < 1 / 4 := by
    have h1 : 8000 / (q_s : ℝ) < 1 / (4 * (D : ℝ) * (C₁ + 1)) :=
      lt_of_lt_of_le hsη (le_trans (min_le_right _ _) (min_le_right _ _))
    have hpos : 0 < 4 * (D : ℝ) * (C₁ + 1) := by positivity
    rw [lt_div_iff₀ hpos] at h1
    nlinarith [mul_nonneg hC₁ (le_of_lt (div_pos (by norm_num : (0:ℝ) < 8000) hqs0)), hDR0]
  -- the block-price constants at this slope
  obtain ⟨Q₀, T₀, C₁b, C₂b, hQ₀, hT₀, hC₁b, hC₂b, hQ⟩ :=
    hMean L hL2 q_s hq hsη0 hsη10
  set ζ : ℝ := 1 / (4 * (D : ℝ)) with hζdef
  have hζ0 : 0 < ζ := by positivity
  have hDζ : (D : ℝ) * ζ = 1 / 4 := by rw [hζdef]; field_simp
  have hζ1 : ζ ≤ 1 := by
    rw [hζdef, div_le_one (by positivity)]; linarith
  obtain ⟨T_min, hTmin, hT⟩ := hQ Q₀ le_rfl ζ hζ0 hζ1
  set T : ℝ := max (max T_min T₀) (4 * (D : ℝ) * C₁b) with hTdef
  have hTT : max T_min T₀ ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le one_pos hT₀) (le_trans (le_max_right _ _) hTT)
  have hDT : (D : ℝ) * (C₁b / T) ≤ 1 / 4 := by
    have h1 : 4 * (D : ℝ) * C₁b ≤ T := le_max_right _ _
    rw [← mul_div_assoc, div_le_iff₀ hT0]
    linarith
  set J : ℕ := ⌈4 * (D : ℝ) * C₂b * (1 + Q₀)⌉₊ + 1 with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hDJ : (D : ℝ) * (C₂b * (1 + Q₀) / (J : ℝ)) ≤ 1 / 4 := by
    have h1 : 4 * (D : ℝ) * C₂b * (1 + Q₀) ≤ (J : ℝ) := by
      have := Nat.le_ceil (4 * (D : ℝ) * C₂b * (1 + Q₀))
      have h2 : (J : ℝ) = (⌈4 * (D : ℝ) * C₂b * (1 + Q₀)⌉₊ : ℝ) + 1 := by simp [hJdef]
      linarith
    rw [← mul_div_assoc, div_le_iff₀ hJ0]
    nlinarith
  obtain ⟨δ, hδ0, hδM', hg⟩ := hT T hTT J hJ1
  -- the geometry
  have hsq_real : (((8000 : ℚ) / (q_s : ℚ) : ℚ) : ℝ) = 8000 / (q_s : ℝ) := by push_cast; ring
  have hsq : (0 : ℚ) < 8000 / (q_s : ℚ) := by positivity
  have hsq4 : (8000 : ℚ) / (q_s : ℚ) < 1 / 4 := by
    have h : (((8000 : ℚ) / (q_s : ℚ) : ℚ) : ℝ) < (((1 / 4 : ℚ)) : ℝ) := by
      rw [hsq_real]; push_cast; linarith
    exact_mod_cast h
  obtain ⟨g, hgs, hgv, hgw⟩ :=
    exists_nearby_geometry f (8000 / (q_s : ℚ)) hsq hsq4 (min δ δR) (lt_min hδ0 hδR)
  have hgsR : (g.s : ℝ) = 8000 / (q_s : ℝ) := by rw [hgs]; exact hsq_real
  have hgsR' : ((geometrySwap g).s : ℝ) = 8000 / (q_s : ℝ) := hgsR
  have hnear : NearFaceEndpoints (min δ δR) g := Or.inl ⟨hgv, hgw⟩
  have hnearδ : NearFaceEndpoints δ g := hnear.mono (min_le_left _ _)
  have hnearR : NearFaceEndpoints δR g := hnear.mono (min_le_right _ _)
  obtain ⟨N₁, q₁, h1⟩ := hg g hgsR hnearδ (B g) (hB g)
  obtain ⟨N₂, q₂, h2⟩ := hg (geometrySwap g) hgsR' ((nearFaceEndpoints_swap _ g).2 hnearδ) (B g)
    (hB g)
  obtain ⟨N₃, q₃, h3⟩ := hRoadL q_s hq hsη1 D hD2 hDb hCD hLD g hgsR hnearR
  refine ⟨g, D, hD2, q₁ * q₂ * q₃, max (max N₁ N₂) N₃, fun n hqn hNn π hπ => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hNn
  have hd1 : (q₁ : ℕ) ∣ (n : ℕ) := by
    refine dvd_trans ?_ hqn
    simp only [PNat.mul_coe]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd2 : (q₂ : ℕ) ∣ (n : ℕ) := by
    refine dvd_trans ?_ hqn
    simp only [PNat.mul_coe]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd3 : (q₃ : ℕ) ∣ (n : ℕ) := by
    refine dvd_trans ?_ hqn
    simp only [PNat.mul_coe]
    exact dvd_mul_left _ _
  have hβ1 : 1 ≤ π.value := by
    unfold RoadPair.value
    have h1 := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have h2 := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    linarith
  have hπs : π.swap.value ≤ B g n := by rw [RoadPair.value_swap]; exact hπ
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.swap.U BlockLabel
  obtain ⟨-, hmA⟩ := h1 n hn1 hd1 π hπ 0
  obtain ⟨-, hmB⟩ := h2 n hn2 hd2 π.swap hπs 0
  have hq0 : 0 < q_s := by omega
  obtain ⟨aA, haA, hIA⟩ := exists_le_avg q_s hq0
    (fun a => ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) 0 x ∂(worldLaw P π.U BlockLabel))
  obtain ⟨aB, haB, hIB⟩ := exists_le_avg q_s hq0
    (fun a => ∫ x, blockPrice π.swap L ((a : ℝ) * rowSpacing (geometrySwap g)) 0 x
      ∂(worldLaw P π.swap.U BlockLabel))
  obtain ⟨π', hπ'⟩ := h3 n hn3 hd3 π aA aB haA haB
  refine ⟨π', ?_⟩
  rw [RoadPair.value_swap] at hπ'
  have hbpos : (0 : ℝ) < (blockLength L : ℝ) := by
    have : (blockLength L : ℝ) = 24 * (L : ℝ) := by unfold blockLength; push_cast; ring
    rw [this]; have : (10 : ℝ) ≤ L := by exact_mod_cast hL10
    linarith
  have hDc : (D : ℝ) * (C₁ * (g.s : ℝ) + ζ + C₁b / T + C₂b * (1 + Q₀) / (J : ℝ)) ≤ 1 := by
    rw [hgsR]
    have := hsC
    rw [mul_add, mul_add, mul_add]
    have h5 : (D : ℝ) * (C₂b * (1 + Q₀) / (J : ℝ)) ≤ 1 / 4 := hDJ
    linarith
  have hXA := value_step (D := (D : ℝ)) (b := (blockLength L : ℝ)) hβ1 hDR hDc
    (I := ∫ x, blockPrice π L ((aA : ℝ) * rowSpacing g) 0 x ∂(worldLaw P π.U BlockLabel))
    (le_trans (mul_le_mul_of_nonneg_left hIA (inv_nonneg.2 hbpos.le)) hmA)
  have hXB := value_step (D := (D : ℝ)) (b := (blockLength L : ℝ)) (β := π.value) hβ1 hDR hDc
    (I := ∫ x, blockPrice π.swap L ((aB : ℝ) * rowSpacing (geometrySwap g)) 0 x
      ∂(worldLaw P π.swap.U BlockLabel))
    (by
      have := le_trans (mul_le_mul_of_nonneg_left hIB (inv_nonneg.2 hbpos.le)) hmB
      rw [RoadPair.value_swap] at this
      exact this)
  refine le_trans hπ' ?_
  rw [← max_add_add_left]
  exact max_le hXA hXB

end AhlbergHoffman.Strict.Improvement.ImprovementAux
