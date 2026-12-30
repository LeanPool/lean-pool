/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.ScCell.Rounded
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Geometry
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Grid
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Marginal
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Restriction
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Large positive deviations from independent chord classes (SC-5 upper) -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

open CurvatureVariance.Infra.FPP

private theorem scLargeUpper_chord_indep {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (α a c : ℝ) (n k : ℕ) (y : ℤ)
    (hnk : 4 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 2)
    {J : ℕ} (hJ : 0 < J) (hJK : J = 12 * restrictFactor F α a c + 2)
    (Q : ℝ) (centre : Fin k → ℝ) :
    let p := scLargeUpperVertex n k y
    ∀ l : Fin J, iIndepFun (fun i : {i : Fin k // scLargeUpperColor hJ i = l} =>
      fun ω => (restrictedTime F α a c (p i.val) (p (i.val.val + 1)) ω - centre i) / Q) P := by
  intro p
  let K := restrictFactor F α a c
  let L (i : Fin k) := l1Dist (p i) (p (i.val + 1))
  let color := scLargeUpperColor (k := k) hJ
  have hL (i : Fin k) : (n : ℝ) / k / 2 ≤ L i ∧ (L i : ℝ) + 1 ≤ 6 * ((n : ℝ) / k) :=
    scLargeUpper_l1Dist_bounds n k y i hnk ht
  have hsep {i i' : Fin k} (hlt : i < i') (hcol : color i = color i') :
      (restrictLength F α a c (p i) (p (i.val + 1)) : ℝ) +
          restrictLength F α a c (p i') (p (i'.val + 1)) <
        |((p i).1 : ℝ) - ((p i').1 : ℝ)| := by
    have hgap := scLargeUpper_separated n k J y hJ hlt hcol
    have hrad (l : Fin k) : (restrictLength F α a c (p l) (p (l.val + 1)) : ℝ) ≤
        (K : ℝ) * (6 * ((n : ℝ) / k)) := by
      change ((K * (L l + 1) : ℕ) : ℝ) ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_left (hL l).2 (Nat.cast_nonneg _)
    have hJ' : (J : ℝ) = 12 * (K : ℝ) + 2 := by rw [hJK]; push_cast; rfl
    change (J : ℝ) * ((n : ℝ) / k) - 1 ≤ ((p i').1 : ℝ) - ((p i).1 : ℝ) at hgap
    rw [hJ', add_mul] at hgap
    have hh : (K : ℝ) * (6 * ((n : ℝ) / k)) + (K : ℝ) * (6 * ((n : ℝ) / k)) <
        ((p i').1 : ℝ) - ((p i).1 : ℝ) := by
      linarith only [hgap, hnk]
    rw [abs_sub_comm]
    exact (add_le_add (hrad i) (hrad i')).trans_lt (hh.trans_le (le_abs_self _))
  intro l
  have hp : Pairwise fun i i' : {i // color i = l} =>
        (restrictLength F α a c (p i.val) (p (i.val.val + 1)) : ℝ) +
            restrictLength F α a c (p i'.val) (p (i'.val.val + 1)) <
          |((p i.val).1 : ℝ) - ((p i'.val).1 : ℝ)| := by
    intro i i' hne
    have hh := i.property.trans i'.property.symm
    have hne' : i.val ≠ i'.val := fun he => hne (Subtype.ext he)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hsep hlt hh
    · rw [add_comm, abs_sub_comm]
      exact hsep hgt hh.symm
  let I := {i // color i = l}
  let first (i : I) := p i.val
  let last (i : I) := p (i.val.val + 1)
  have hi : iIndepFun (fun i : I => restrictedTime F α a c (first i) (last i)) P :=
    scLargeUpper_iIndep_restricted hP α a c first last hp
  let f (i : I) (v : ℝ) := (v - centre i.val) / Q
  have hf (i : I) : Measurable (f i) := (measurable_id.sub_const (centre i.val)).div_const Q
  exact hi.comp f hf

private theorem scLargeUpper_chord_cover (F : Measure ℝ≥0) (α a c : ℝ) (μ : PtNorm 1)
    (n k : ℕ) (y : ℤ) (hk : k ≠ 0) (hnk : 4 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 2)
    {Q : ℝ} (hQ₀ : 0 < Q) (hR : (k : ℝ) * (3 * μ.val (pt2 0 1)) ≤ Q / 8) :
    let t := (y : ℝ) / n
    let p := scLargeUpperVertex n k y
    let centre (i : Fin k) := (scLargeUpperLength n k i : ℝ) *
      slopeCost μ ((scLargeUpperHeight k y i : ℝ) / scLargeUpperLength n k i)
    let U (i : Fin k) := restrictedTime F α a c (p i) (p (i.val + 1))
    let E (i : Fin k) (ω : Config 1) := (U i ω - centre i) / Q
    {ω | Q / 4 < (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t} ⊆
      {ω | (1 : ℝ) / 8 < ∑ i, max 0 (E i ω)} := by
  intro t p centre U E
  let R : ℝ := (k : ℝ) * (3 * μ.val (pt2 0 1))
  let d : ℝ := 1 / 8
  intro ω hω
  have hp := scLargeUpper_passage_le_sum p ω k
  have hp0 : p 0 = 0 := scLargeUpper_vertex_zero n k y
  have hpk : p k = vtx n y := scLargeUpper_vertex_end n k y hk
  rw [hp0, hpk] at hp
  have hsum : (passageTime ω 0 (vtx n y) : ℝ) ≤ ∑ i, U i ω :=
    hp.trans (Finset.sum_le_sum (fun i _ => passageTime_le_restrictedTime (p i) (p (i.val + 1)) ω))
  have hcenter : ∑ i, centre i ≤ (n : ℝ) * slopeCost μ t + R :=
    scLargeUpper_center_sum μ n k y hnk ht
  have hE (i : Fin k) : U i ω ≤ centre i + max 0 (E i ω) * Q := by
    have h : E i ω * Q = U i ω - centre i := div_mul_cancel₀ _ hQ₀.ne'
    linarith only [h, mul_le_mul_of_nonneg_right (le_max_right 0 (E i ω)) hQ₀.le]
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hE i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
  change d < ∑ i, max 0 (E i ω)
  apply (lt_of_mul_lt_mul_right · hQ₀.le)
  change Q / 4 < (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t at hω
  dsimp only [d]
  linarith only [hsum, hcenter, htot, hR, hω]

/-- The upper half of the SC-5 probability budget, from the rounded chords of the straight line. -/
theorem sc_large_upper_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ (X₀ ε₀ : ℝ) (n₀ : ℕ), 1 ≤ X₀ ∧ 0 < ε₀ ∧ 2 ≤ n₀ ∧
    ∀ (n : ℕ) (A x : ℝ) (y : ℤ), n₀ ≤ n → 1 ≤ A → X₀ ≤ x → |(y : ℝ)| ≤ 2 * n →
      ScRecordTail P μ ρ n A →
      let t := (y : ℝ) / n
      let Q := envelopeB μ ρ (A * x) n t
      let w := scWidth μ n t Q
      x ≤ ε₀ * n → w ≤ ε₀ * n →
      P {ω | Q / 4 < (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t} ≤
        ENNReal.ofReal (Real.exp (-x) / 2) := by
  classical
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨α, a, c, hconc⟩ := exists_concHyp_of_kestenEstimate hW (kestenEstimate le_rfl F hW.2)
  have hcP := hconc P hP
  obtain ⟨C, hC, hpair⟩ := sc_rounded_pair_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨q, _, hq, _, hEnv⟩ := envelopeB_bounds μ hρ hρ'.le
  let K := restrictFactor F α a c
  let J := 12 * K + 2
  have hJ : 0 < J := by dsimp [J]; omega
  let B : ℝ := C * (2 ^ ρ + 1 / q)
  have hB : 0 < B := by dsimp [B]; positivity
  let b := min 1 (1 / B)
  have hb : 0 < b := lt_min zero_lt_one (one_div_pos.mpr hB)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hbB : B * b ≤ 1 := by
    simpa only [mul_one_div_cancel (ne_of_gt hB)] using
      mul_le_mul_of_nonneg_left (min_le_right 1 (1 / B)) hB.le
  let d : ℝ := 1 / 8
  have hd : 0 < d := by norm_num [d]
  obtain ⟨k, Xg, hk, hXg, hgrid⟩ := scLargeUpper_grid_bound hρ (half_pos hb) hd hJ
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let κ := decayRate F α
  have hκ : 0 < κ := zero_lt_one.trans_le hcP.one_le_decayRate
  let D := badConst c
  have hD : 0 < D := hcP.badConst_pos
  let M (u : ℝ) := min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u))
  have hM : Monotone M := fun _ _ h => min_le_min
    (mul_le_mul_of_nonneg_left h (by positivity)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h
      (by positivity)))
  let δ := d / (4 * (k : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hMδ : 0 < M δ := lt_min (by positivity) (Real.sqrt_pos_of_pos (by positivity))
  let X₀ := max Xg (2 * (1 + D) / (b * M δ))
  let ε₀ := κ / (2 * k * b * ((k : ℝ) ^ ρ * d))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let R : ℝ := (k : ℝ) * (3 * μ.val (pt2 0 1))
  have he : ∀ᶠ n : ℕ in atTop, 8 * R / q ≤ (n : ℝ) ^ ρ :=
    ((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let n₀ := max N (4 * k)
  have hn₀ : 2 ≤ n₀ := (by omega : 2 ≤ 4 * k).trans (le_max_right _ _)
  have hX₀ : 1 ≤ X₀ := hXg.trans (le_max_left _ _)
  refine ⟨X₀, ε₀, n₀, hX₀, hε₀, hn₀, ?_⟩
  intro n A x y hn hA hx hy hreg t Q w hxe _hw
  have hn₂ := hn₀.trans hn
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn₂
  have hn₁' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn' := zero_lt_one.trans_le hn₁'
  have hnk : 4 ≤ (n : ℝ) / k := by
    apply (le_div_iff₀ hk₀).mpr
    exact_mod_cast ((le_max_right N (4 * k)).trans hn)
  have ht : |t| ≤ 2 := by
    change |(y : ℝ) / n| ≤ 2
    rwa [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  have hx₁ := hX₀.trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  let z := A * x
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx₁
  have hQ := (hEnv t (ht.trans (by norm_num)) z n hz hn₁').1
  have hQ₀ : 0 < Q := (show 0 < q * z ^ 2 * (n : ℝ) ^ ρ by positivity).trans_le hQ
  have hR : R ≤ Q / 8 := by
    have h₁ := (div_le_iff₀ hq).mp (hN n ((le_max_left _ _).trans hn))
    have h₂ : (n : ℝ) ^ ρ * q ≤ Q := calc
      _ = q * (n : ℝ) ^ ρ := mul_comm _ _
      _ ≤ q * z ^ 2 * (n : ℝ) ^ ρ := by
        have h₁z := one_le_pow₀ hz (n := 2)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le h₁z) (by positivity)
      _ ≤ Q := hQ
    linarith only [h₁, h₂]
  let p := scLargeUpperVertex n k y
  let s (i : Fin k) := scLargeUpperLength n k i
  let j (i : Fin k) := scLargeUpperHeight k y i
  let centre (i : Fin k) := (s i : ℝ) * slopeCost μ ((j i : ℝ) / s i)
  let L (i : Fin k) := l1Dist (p i) (p (i.val + 1))
  let T (i : Fin k) (ω : Config 1) := (passageTime ω (p i) (p (i.val + 1)) : ℝ)
  let U (i : Fin k) := restrictedTime F α a c (p i) (p (i.val + 1))
  let E (i : Fin k) (ω : Config 1) := (U i ω - centre i) / Q
  let color := scLargeUpperColor (k := k) hJ
  have hL (i : Fin k) : (n : ℝ) / k / 2 ≤ L i ∧ (L i : ℝ) + 1 ≤ 6 * ((n : ℝ) / k) :=
    scLargeUpper_l1Dist_bounds n k y i hnk ht
  have hind := scLargeUpper_chord_indep hP α a c n k y hnk ht hJ rfl Q centre
  have htail (i : Fin k) (u : ℝ) (hu : δ ≤ u) (hud : u ≤ d) :
      P {ω | u < E i ω} ≤ ENNReal.ofReal (Real.exp (-((b / 2) * x * M u))) := by
    let v := b * x * M u
    have huv : 2 * (1 + D) ≤ v := by
      have h := (div_le_iff₀ (mul_pos hb hMδ)).mp ((le_max_right _ _).trans hx)
      have hm := mul_le_mul_of_nonneg_left (hM hu) (mul_nonneg hb.le hx₀.le)
      linarith only [h, hm, show x * (b * M δ) = b * x * M δ by ring]
    have hv : 1 ≤ v := by linarith only [huv, hD]
    have hvs : v ≤ κ * ((L i : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left
        ((show M u ≤ (k : ℝ) ^ ρ * u from min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left hud (by positivity))) (mul_nonneg hb.le hx₀.le)
      have hcoef := mul_le_mul_of_nonneg_right hxe (show 0 ≤ b * ((k : ℝ) ^ ρ * d) by positivity)
      have hcancel : ε₀ * (n : ℝ) * (b * ((k : ℝ) ^ ρ * d)) = κ * ((n : ℝ) / k / 2) := by
        dsimp [ε₀]
        field_simp
      rw [hcancel] at hcoef
      have hbound := mul_le_mul_of_nonneg_left (hL i).1 hκ.le
      calc
        v ≤ b * x * ((k : ℝ) ^ ρ * d) := hmul
        _ = x * (b * ((k : ℝ) ^ ρ * d)) := by ring
        _ ≤ κ * ((n : ℝ) / k / 2) := hcoef
        _ ≤ κ * (L i : ℝ) := hbound
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ.le
    obtain ⟨hs, _, hsn, hj, hj'⟩ := scLargeUpper_step_bounds n k y i hnk ht
    have hround : |(j i : ℝ) - t * s i - w * 0| ≤ 10 := by
      rw [mul_zero, sub_zero]
      exact hj'.trans (by norm_num)
    have hpair' := hpair n A x t hn₁ hA hx₁ ht hreg (p i) (s i) (j i) 0 hs hj hround v hv
    have hcomp := scLargeUpper_threshold_le hρ hρ' hC hq (by exact_mod_cast hk) hnk
      (by exact_mod_cast hs) hsn hz hQ hb hb₁ hbB (hδ.le.trans hu)
    have hvx : v / x = b * M u := by dsimp [v]; field_simp
    have hpstep : p (i.val + 1) = p i + vtx (s i) (j i) :=
      scLargeUpper_step n k y i hnk
    rw [hvx, ← hpstep] at hpair'
    have hT : P {ω | centre i + u * Q < T i ω} ≤ ENNReal.ofReal (Real.exp (-v)) :=
      (measure_mono (fun ω hω => hcomp.trans_lt
        ((show u * Q < T i ω - centre i by exact lt_sub_iff_add_lt.mpr (by
          rw [add_comm]; exact hω)).trans_le (le_abs_self _)))).trans hpair'
    have hU : P {ω | U i ω ≠ T i ω} ≤
        ENNReal.ofReal (D * Real.exp (-(κ * ((L i : ℝ) + 1)))) :=
      hcP.measure_restrictedTime_ne_le (p i) (p (i.val + 1))
    have hh := scLargeUpper_transfer_tail P (T i) (U i) hD huv hvs hT hU
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    · intro ω hω
      change u < (U i ω - centre i) / Q at hω
      change centre i + u * Q < U i ω
      linarith only [(lt_div_iff₀ hQ₀).mp hω]
    · congr 1
      dsimp [v]
      ring
  refine (measure_mono ?_).trans (hgrid P color E hind x ((le_max_left _ _).trans hx) htail)
  exact scLargeUpper_chord_cover F α a c μ n k y (by omega) hnk ht hQ₀ hR

end FPPLattice
