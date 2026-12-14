/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Cells.Ratio
public import LeanPool.FPPFluctuations.Tube.Ratio
import LeanPool.FPPFluctuations.Arr.Euclid
import LeanPool.FPPFluctuations.Arr.Modulus.Confinement
import LeanPool.FPPFluctuations.Arr.Modulus.Grid
import LeanPool.FPPFluctuations.Arr.Modulus.Short
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Comparing nearby prelimit endpoints by rerouting at interior cuts -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Filter
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

private theorem modulus_prelim_triangle (X : Setting.{u} 1) {L A : ℝ} (hA : 0 < A) (ω : X.Ω)
    (u w v x z y : ℝ) :
    prelimReal X L A ω u v (x, y) ≤ prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z,
      y) := by
  simp only [prelimReal, ← add_div]
  apply div_le_div_of_nonneg_right _ hA.le
  have ht := Infra.TimeConstant.setting_passTime_triangle X ω (pt (u * L) (x * arrW L A))
    (pt (w * L) (z * arrW L A)) (pt (v * L) (y * arrW L A))
  linarith only [ht, show (w - u) * L + (v - w) * L = (v - u) * L by ring]

private theorem modulus_short_difference (X : Setting.{u} 1)
    {L A τ K α δ u v u' v' x y x' y' : ℝ} (hL : 0 < L) (hA : 0 < A)
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (hδ : δ ≤ α / (1 + 4 * K / τ + 8 * K ^ 2 / τ ^ 2))
    (ht : τ ≤ v - u) (ht' : τ ≤ v' - u')
    (hd : |(v - u) - (v' - u')| ≤ δ) (hb : |(y - x) - (y' - x')| ≤ δ)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (hx' : |x'| ≤ K) (hy' : |y'| ≤ K)
    {ω : X.Ω} (hgood : ω ∉ modulusChordBad X L A u v K α)
    (hgood' : ω ∉ modulusChordBad X L A u' v' K α) :
    |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u' v' (x', y')| ≤ 3 * α := by
  have h₀ : |prelimReal X L A ω u v (x, y) - eucCorr L A u v x y| ≤ α :=
    le_of_not_gt fun h => hgood ⟨x, y, hx, hy, h⟩
  have h₁ : |prelimReal X L A ω u' v' (x', y') - eucCorr L A u' v' x' y'| ≤ α :=
    le_of_not_gt fun h => hgood' ⟨x', y', hx', hy', h⟩
  have hg : |eucCorr L A u v x y - eucCorr L A u' v' x' y'| ≤ α := by
    rw [eucCorr_eq_phiCorr hL hA (by linarith only [ht, hτ]) x y,
      eucCorr_eq_phiCorr hL hA (by linarith only [ht', hτ]) x' y']
    have h₂ : |y - x| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith only [hx, hy])
    have h₂' : |y' - x'| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith only [hx', hy'])
    refine (abs_phiCorr_sub_le (div_nonneg hA.le hL.le) hτ ht ht' h₂ h₂').trans ?_
    have hB : 0 < 1 + 4 * K / τ + 8 * K ^ 2 / τ ^ 2 := by positivity
    have hδ₀ := (abs_nonneg _).trans hd
    have hbudget := (le_div_iff₀ hB).mp hδ
    calc
      _ ≤ 2 * (2 * K) / τ * δ + 2 * (2 * K) ^ 2 / τ ^ 2 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
          (mul_le_mul_of_nonneg_left hd (by positivity))
      _ ≤ δ * (1 + 4 * K / τ + 8 * K ^ 2 / τ ^ 2) := by
        linear_combination hδ₀
      _ ≤ α := hbudget
  exact (abs_sub_le _ (eucCorr L A u v x y) _).trans
    (by have h := abs_sub_le (eucCorr L A u v x y) (eucCorr L A u' v' x' y')
          (prelimReal X L A ω u' v' (x', y'))
        rw [abs_sub_comm (eucCorr L A u' v' x' y')] at h
        linarith only [h, h₀, h₁, hg])

private theorem modulus_compare_terminal (X : Setting.{u} 1) {L A u v v' w x y y' N K b : ℝ}
    (hL : 0 < L) (hA : 0 < A) {ω : X.Ω}
    (hgood : ω ∉ modulusConfineBad X L A u v N K)
    (hgood' : ω ∉ modulusConfineBad X L A u v' N K)
    (hx : |x| ≤ N) (hy : |y| ≤ N) (hy' : |y'| ≤ N)
    (huw : u ≤ w) (hwv : w ≤ v) (hwv' : w ≤ v')
    (hshort : ∀ z, |z| ≤ K →
      |prelimReal X L A ω w v (z, y) - prelimReal X L A ω w v' (z, y')| ≤ b) :
    |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u v' (x, y')| ≤ b + 1 / A := by
  obtain ⟨z, hz, hc⟩ := modulus_split_of_not_mem_confineBad X hL hA hgood hx hy huw hwv
  obtain ⟨z', hz', hc'⟩ := modulus_split_of_not_mem_confineBad X hL hA hgood' hx hy' huw hwv'
  exact abs_le.mpr ⟨by linarith only [hc, (abs_le.mp (hshort z hz)).1,
      modulus_prelim_triangle X (L := L) hA ω u w v' x z y'],
    by linarith only [hc', (abs_le.mp (hshort z' hz')).2,
      modulus_prelim_triangle X (L := L) hA ω u w v x z' y]⟩

private theorem modulus_compare_initial (X : Setting.{u} 1) {L A u u' v w x x' y N K b : ℝ}
    (hL : 0 < L) (hA : 0 < A) {ω : X.Ω}
    (hgood : ω ∉ modulusConfineBad X L A u v N K)
    (hgood' : ω ∉ modulusConfineBad X L A u' v N K)
    (hx : |x| ≤ N) (hx' : |x'| ≤ N) (hy : |y| ≤ N)
    (huw : u ≤ w) (huw' : u' ≤ w) (hwv : w ≤ v)
    (hshort : ∀ z, |z| ≤ K →
      |prelimReal X L A ω u w (x, z) - prelimReal X L A ω u' w (x', z)| ≤ b) :
    |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u' v (x', y)| ≤ b + 1 / A := by
  obtain ⟨z, hz, hc⟩ := modulus_split_of_not_mem_confineBad X hL hA hgood hx hy huw hwv
  obtain ⟨z', hz', hc'⟩ := modulus_split_of_not_mem_confineBad X hL hA hgood' hx' hy huw' hwv
  exact abs_le.mpr ⟨by linarith only [hc, (abs_le.mp (hshort z hz)).1,
      modulus_prelim_triangle X (L := L) hA ω u' w v x' z y],
    by linarith only [hc', (abs_le.mp (hshort z' hz')).2,
      modulus_prelim_triangle X (L := L) hA ω u w v x z' y]⟩

/-- At fixed neighboring time pairs the same exceptional set works for all nearby spatial pairs. -/
theorem modulus_compare_of_trialScale_of_cells (m M : ℝ)
    (hcell : cellEstimateRatio.{u} m M) (htube : tubeEstimateRatio.{u} m M)
    {d₀ d₁ N η ε : ℝ} (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ d₁) (hN : 0 ≤ N)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ ε₀ L₀ : ℝ, 0 < δ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L →
    TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v u' v' : ℝ, d₀ ≤ v - u → v - u ≤ d₁ → |u' - u| ≤ δ → |v' - v| ≤ δ →
      ∃ E : Set X.Ω, X.P E ≤ ENNReal.ofReal ε ∧
        ∀ ω ∉ E, ∀ x y x' y' : ℝ, |x| ≤ N → |y| ≤ N → |x'| ≤ N → |y'| ≤ N →
          |x' - x| ≤ δ → |y' - y| ≤ δ →
          |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u' v' (x', y')| ≤ η := by
  let α := η / 16
  have hα : 0 < α := by dsimp [α]; positivity
  have hε₈ : 0 < ε / 8 := by positivity
  obtain ⟨K, e₁, T₁, hNK, he₁, hconf⟩ :=
    modulus_confine_bad_le m M htube (d := d₀ / 2) (D := d₁ + d₀)
      (by positivity) (by linarith only [hd₀, hd₁]) hN hε₈
  have hK := hN.trans hNK
  obtain ⟨τ, e₂, T₂, hτ, _, ht, he₂, hshort⟩ :=
    modulus_chord_bad_le m M hcell hK hα hε₈ (tmax := d₀ / 8) (by positivity)
  have hρpos : 0 < rhoExp := by norm_num [rhoExp]
  obtain ⟨T₃, hlarge⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hρpos).eventually_ge_atTop (1 / α))
  let δ := min (τ / 2) (α / (1 + 4 * K / τ + 8 * K ^ 2 / τ ^ 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδτ : δ ≤ τ / 2 := min_le_left _ _
  have hδcost : δ ≤ α / (1 + 4 * K / τ + 8 * K ^ 2 / τ ^ 2) := min_le_right _ _
  refine ⟨δ, min e₁ e₂, max T₁ (max T₂ T₃), hδ, lt_min he₁ he₂, ?_⟩
  intro X hX hm hρ L A hL hT hA u v u' v' huv hv hu' hv'
  have hLpos := zero_lt_one.trans_le hT.1
  have hApos := (Real.rpow_pos_of_pos hLpos rhoExp).trans_le hT.2.1
  have hA₁ := hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLpos.le)
  have hA₂ := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le)
  have hL₁ := (le_max_left T₁ (max T₂ T₃)).trans hL
  have hL₂ := ((le_max_left T₂ T₃).trans (le_max_right T₁ _)).trans hL
  have hL₃ := ((le_max_right T₂ T₃).trans (le_max_right T₁ _)).trans hL
  have htol : 1 / A ≤ α := by
    rw [one_div]
    exact (inv_le_comm₀ hApos hα).mpr ((by simpa only [one_div] using hlarge L hL₃ :
      α⁻¹ ≤ L ^ rhoExp).trans hT.2.1)
  let a := u + 3 * τ / 2
  let b := v - 3 * τ / 2
  have huDiff := abs_le.mp hu'
  have hvDiff := abs_le.mp hv'
  have h₀ : τ ≤ v - b ∧ v - b ≤ 2 * τ := by dsimp [b]; constructor <;> linarith only [hτ]
  have h₁ : τ ≤ v' - b ∧ v' - b ≤ 2 * τ := by
    dsimp [b]
    constructor <;> linarith only [hvDiff.1, hvDiff.2, hδτ]
  have h₂ : τ ≤ a - u ∧ a - u ≤ 2 * τ := by dsimp [a]; constructor <;> linarith only [hτ]
  have h₃ : τ ≤ a - u' ∧ a - u' ≤ 2 * τ := by
    dsimp [a]
    constructor <;> linarith only [huDiff.1, huDiff.2, hδτ]
  have hub : u ≤ b := by dsimp [b]; linarith only [huv, ht, hd₀]
  have hav' : a ≤ v' := by dsimp [a]; linarith only [huv, ht, hd₀, hvDiff.1, hδτ]
  let C₀ := modulusConfineBad X L A u v N K
  let C₁ := modulusConfineBad X L A u v' N K
  let C₂ := modulusConfineBad X L A u' v' N K
  let S₀ := modulusChordBad X L A b v K α
  let S₁ := modulusChordBad X L A b v' K α
  let S₂ := modulusChordBad X L A u a K α
  let S₃ := modulusChordBad X L A u' a K α
  let C : Fin 3 → Set X.Ω := ![C₀, C₁, C₂]
  let S : Fin 4 → Set X.Ω := ![S₀, S₁, S₂, S₃]
  have hC₀ : X.P C₀ ≤ ENNReal.ofReal (ε / 8) :=
    hconf X hX hm hρ L A hL₁ hT hA₁ u v
      (by linarith only [huv, hd₀]) (by linarith only [hv, hd₀])
  have hC₁ : X.P C₁ ≤ ENNReal.ofReal (ε / 8) :=
    hconf X hX hm hρ L A hL₁ hT hA₁ u v'
      (by linarith only [huv, hvDiff.1, hδτ, ht, hd₀])
      (by linarith only [hv, hvDiff.2, hδτ, ht, hd₀])
  have hC₂ : X.P C₂ ≤ ENNReal.ofReal (ε / 8) :=
    hconf X hX hm hρ L A hL₁ hT hA₁ u' v'
      (by linarith only [huv, hvDiff.1, huDiff.2, hδτ, ht, hd₀])
      (by linarith only [hv, hvDiff.2, huDiff.1, hδτ, ht, hd₀])
  have hC (i : Fin 3) : X.P (C i) ≤ ENNReal.ofReal (ε / 8) := by
    fin_cases i
    · exact hC₀
    · exact hC₁
    · exact hC₂
  have hS (i : Fin 4) : X.P (S i) ≤ ENNReal.ofReal (ε / 8) := by
    have hs := hshort X hX hm hρ L A hL₂ hT hA₂
    fin_cases i
    · exact hs b v h₀.1 h₀.2
    · exact hs b v' h₁.1 h₁.2
    · exact hs u a h₂.1 h₂.2
    · exact hs u' a h₃.1 h₃.2
  refine ⟨(⋃ i, C i) ∪ ⋃ j, S j, ?_, ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add
      (modulus_measure_iUnion_le X.P C hC) (modulus_measure_iUnion_le X.P S hS)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith only [hε]
  intro ω hω x y x' y' hx hy hx' hy' hxd hyd
  have hCg (i : Fin 3) : ω ∉ C i := fun hi => hω (Or.inl (mem_iUnion_of_mem i hi))
  have hSg (i : Fin 4) : ω ∉ S i := fun hi => hω (Or.inr (mem_iUnion_of_mem i hi))
  have hterm : |prelimReal X L A ω u v (x, y) - prelimReal X L A ω u v' (x, y')| ≤
      3 * α + 1 / A := by
    refine modulus_compare_terminal X hLpos hApos (hCg 0) (hCg 1) hx hy hy' hub
      (by linarith only [h₀.1, hτ]) (by linarith only [h₁.1, hτ]) ?_
    intro z hz
    refine modulus_short_difference X hLpos hApos hτ hK hδcost h₀.1 h₁.1 ?_ ?_
      hz (hy.trans hNK) hz (hy'.trans hNK) (hSg 0) (hSg 1)
    · rw [show v - b - (v' - b) = -(v' - v) by ring, abs_neg]
      exact hv'
    · rw [show y - z - (y' - z) = -(y' - y) by ring, abs_neg]
      exact hyd
  have hinit : |prelimReal X L A ω u v' (x, y') - prelimReal X L A ω u' v' (x', y')| ≤
      3 * α + 1 / A := by
    refine modulus_compare_initial X hLpos hApos (hCg 1) (hCg 2) hx hx' hy'
      (by linarith only [h₂.1, hτ]) (by linarith only [h₃.1, hτ]) hav' ?_
    intro z hz
    refine modulus_short_difference X hLpos hApos hτ hK hδcost h₂.1 h₃.1 ?_ ?_
      (hx.trans hNK) hz (hx'.trans hNK) hz (hSg 2) (hSg 3)
    · rw [show a - u - (a - u') = u' - u by ring]
      exact hu'
    · rw [show z - x - (z - x') = x' - x by ring]
      exact hxd
  refine (abs_sub_le _ (prelimReal X L A ω u v' (x, y')) _).trans ?_
  dsimp [α] at hterm hinit htol
  linarith only [hterm, hinit, htol, hη]

end FPPFluctuations.Arr
