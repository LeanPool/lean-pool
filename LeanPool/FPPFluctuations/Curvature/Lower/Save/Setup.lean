/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
public import LeanPool.FPPFluctuations.Curvature.Lower.Save.Exceptional
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Cutoffs

/-! Scale choices and the two contact-error estimates used in the saving
argument (pl:1446–1448, 1527–1529). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

open scoped Classical in
/-- Choose a fixed regularity cutoff before the movement scale is selected. -/
theorem planarSave_local_cutoff (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (κ a : ℝ) (K : ℕ) (A ε : ℝ) (hε : 0 < ε)
    (hrare : ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
      (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
        ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
        (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
          if C * l < powMoveCharge n m x ω ∧
            (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
            ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))))) :
    ∃ l H : ℝ, 2 ≤ l ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I J g₁ g₂ f →
      let B := powSaveExceptional μ n K A a l H (powCompetition n I J g₁ g₂ f) univ
      MeasurableSet B ∧ (volume.prod P) B ≤ ENNReal.ofReal (ε / 2) := by
  obtain ⟨l₁, c₁, C₁, hl₁, hc₁, hC₁, hr₁⟩ := hrare 1 zero_lt_one
  let E := max 1 C₁
  have hE : 1 ≤ E := le_max_left _ _
  obtain ⟨l₂, c₂, C₂, _, hc₂, hC₂, hr₂⟩ := hrare E (zero_lt_one.trans_le hE)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (powTransfer_eventually_rare_charge a c₁ c₂ C₁ C₂ E (ε / 2) hc₁ hc₂ hC₁ hC₂
      (zero_lt_one.trans_le hE) (by positivity))
  let l := max 2 (max l₁ (max l₂ R))
  have hl : 2 ≤ l := le_max_left _ _
  have hla : l₁ ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hlb : l₂ ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlR : R ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let H := E * l
  have hH : 1 ≤ H := by
    nlinarith only [mul_le_mul_of_nonneg_right hE (show 0 ≤ l by linarith only [hl]), hl]
  refine ⟨l, H, hl, fun n hn I J g₁ g₂ f hord => ?_⟩
  let C := powCompetition n I J g₁ g₂ f
  obtain ⟨hB, hmass⟩ := planarSave_local_exception P μ n K A a l H hH C
  refine ⟨hB, hmass.trans ?_⟩
  let u := C₁ * Real.exp (-(c₁ * l / (Real.log l) ^ (4 * a / 10)))
  let v := C₂ * Real.exp (-(c₂ * l / (Real.log l) ^ (4 * a / 10)))
  have hlarge := (hr₁ n hn I J g₁ g₂ f hord l hla).2 1 le_rfl (by
    simp only [Nat.cast_one, one_mul]
    linarith only [hl])
  have hu : (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
      if H < powMoveCharge n 1 x ω ∧ C.IsContact ω lag (powMoveCharge n 1 x ω) x then
        ENNReal.ofReal (powMoveCharge n 1 x ω) else 0 ∂P) ≤ ENNReal.ofReal u := by
    refine le_trans (lintegral_mono fun lag => lintegral_mono fun ω =>
      tsum_le_tsum fun x => ?_) hlarge
    split
    · rename_i h
      rw [ite_eq_left ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by linarith only [hl])) h.1, h.2⟩]
    · exact bot_le
  refine (add_le_add hu (hr₂ n hn I J g₁ g₂ f hord l hlb).1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ u) (by positivity : 0 ≤ v)]
  apply ENNReal.ofReal_le_ofReal
  have hh : 4 * u + 2 * H * v ≤ ε / 2 := hR l hlR
  nlinarith only [hh, show 0 ≤ u by positivity, show 0 ≤ v by positivity,
    mul_le_mul_of_nonneg_right hH (show 0 ≤ v by positivity)]

/-- Choose the detour scale and bound the number of tested destinations. -/
theorem planarSave_detour_scale (l S₀ cstar D : ℝ)
    (hl : 2 ≤ l) (hcstar : 0 < cstar) :
    ∃ S : ℝ, S₀ ≤ S ∧ l ≤ Real.sqrt S ∧ 6 ≤ cstar * S ∧
    ∃ N : ℕ, 3 * (2 * ⌈D * S⌉₊ + 1) ^ 2 ≤ N ∧ ∃ e : ℝ, 0 < e ∧ e * N ≤ 1 := by
  let S := max S₀ (max (l ^ 2) (6 / cstar))
  have hlS : l ^ 2 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS : 0 ≤ S := (sq_nonneg _).trans hlS
  have hsave := (div_le_iff₀ hcstar).mp
    (show 6 / cstar ≤ S from (le_max_right _ _).trans (le_max_right _ _))
  let N := 3 * (2 * ⌈D * S⌉₊ + 1) ^ 2
  have hN : 0 < (N : ℝ) := by
    dsimp only [N]
    push_cast
    positivity
  exact ⟨S, le_max_left _ _, (Real.le_sqrt (by linarith only [hl]) hS).mpr hlS,
    by simpa only [mul_comm] using hsave, N, le_rfl, (N : ℝ)⁻¹, inv_pos.mpr hN,
    (inv_mul_cancel₀ hN.ne').le⟩

/-- A sufficiently large movement puts the switch to the right of the initial face
and separates the ray below the detour from the first route. -/
theorem planarSave_movement_cutoff (l D D₀ S β : ℝ) (hβ : 0 < β) :
    ∃ M : ℝ, ∀ m : ℝ, M ≤ m →
      1 ≤ m ∧ l ≤ m / 100 ∧ D₀ * S + 1 ≤ β * m ∧
      2 * (D * S + 1) ≤ m ∧ D * S + 1 < β * (m / 4) := by
  let M := max 1 (max (100 * l) (max ((D₀ * S + 1) / β)
    (max (2 * (D * S + 1)) (4 * (D * S + 2) / β))))
  refine ⟨M, fun m hm => ?_⟩
  have h₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have h₂ : 100 * l ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have h₃ : (D₀ * S + 1) / β ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have htail : max (2 * (D * S + 1)) (4 * (D * S + 2) / β) ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have h₅ := (div_le_iff₀ hβ).mp ((le_max_right _ _).trans htail)
  refine ⟨h₁, by linarith only [h₂], ?_, (le_max_left _ _).trans htail, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ hβ).mp h₃
  · nlinarith only [h₅]

end FPPCurvature
