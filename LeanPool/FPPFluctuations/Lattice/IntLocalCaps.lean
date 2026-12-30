/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.IntPair
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Assembly
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Chord
import LeanPool.FPPFluctuations.Lattice.IntCaps
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Uniform cost of all cap connections in a bounded window
(`intrinsic.tex`, lines 598–600). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem intCaps_tail_threshold {A b θ e : ℝ} (hb : 0 < b) (hθ : 0 < θ) (he : 0 < e) :
    ∃ V : ℝ, 1 ≤ V ∧ A * Real.exp (-(b * V ^ θ)) ≤ e := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hθ).const_mul_atTop hb)).const_mul A
  have ht' : Tendsto (fun V : ℝ => A * Real.exp (-(b * V ^ θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht
  obtain ⟨V, hV, hV₁⟩ := ((ht'.eventually_lt_const he).and (eventually_ge_atTop 1)).exists
  exact ⟨V, hV₁, hV.le⟩

private abbrev WindowProbability (P : Measure (Config 1)) (μ : PtNorm 1)
    {t b w q : ℝ} (hw : 0 < w) (hq : 0 < q) (n : ℕ) (D s R B budget : ℝ) : Prop :=
  ∀ (a' : ℤ) (l : ℕ), n ≤ l → (l : ℝ) ≤ 2 * D * n →
    ∀ (S T : Finset ℤ) (H : ℝ), H ≤ budget → S.card * T.card ≤ 4 * n →
      (∀ i ∈ S, |intSpace t w hw a' i - s| ≤ B) →
      (∀ j ∈ T, |intSpace t w hw (a' + l) j - s| ≤ B) →
      (∀ i ∈ S, ∀ j ∈ T, |(j : ℝ) - i| ≤ 2 * l) →
      P {ω | ∃ i ∈ S, ∃ j ∈ T,
        H - 2 < intFreeCost μ t b q hq ω (vtx a' i) (vtx (a' + l) j)} ≤ ENNReal.ofReal (1 / 8) →
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + l) s R (H * q) S T)

private theorem window_short_caps {P : Measure (Config 1)} {μ : PtNorm 1}
    {t b w q D s R B budget ε Cs θ A v₀ : ℝ} {n : ℕ} (hw : 0 < w) (hq : 0 < q)
    (ht : |t| ≤ 1) (hn₁ : 1 ≤ n) (hwle : w ≤ n) (hnmax : (n : ℝ) ≤ 2 * D * n)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hεeq : ε = θ / 4) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 32)
    (hB : B = D / 4 + 2) (hCs : Cs = A * v₀ ^ 2 + 2) (hCs' : Cs ≤ budget)
    (hvprob : A * Real.exp (-v₀) ≤ 1 / 8)
    (hConnect : ∀ x : Vertex 1,
      P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - 1 * n| ≤ θ * 1 * n ∧
        |(d.2 0 : ℝ) - t * d.1| ≤ θ * 1 * w ∧
        (A * (1 : ℝ) ^ (1 / 10 : ℝ) * v₀ ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
          A * (1 : ℝ) ^ (1 / 10 : ℝ) * v₀ ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
        ENNReal.ofReal (A * Real.exp (-v₀)))
    (hwindow : WindowProbability P μ (t := t) (b := b) hw hq n D s R B budget) :
    (∀ (a' j : ℤ) (z : ℝ), |z - s| ≤ D / 4 + 1 → |intSpace t w hw (a' + n) j - z| ≤ ε →
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R (Cs * q)
        (intCapsBand t w hw a' z ε) {j})) ∧
    (∀ (a' i : ℤ) (z : ℝ), |z - s| ≤ D / 4 + 1 → |intSpace t w hw a' i - z| ≤ ε →
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R (Cs * q)
        {i} (intCapsBand t w hw (a' + n) z ε))) := by
  have hshort_space {a' : ℤ} {z : ℝ} {i j : ℤ}
      (hi : |intSpace t w hw a' i - z| ≤ ε) (hj : |intSpace t w hw (a' + n) j - z| ≤ ε) :
      |((j : ℝ) - i - t * n) / w| ≤ 2 * ε := by
    have h := abs_sub_le (intSpace t w hw (a' + n) j) z (intSpace t w hw a' i)
    rw [abs_sub_comm z] at h
    rw [intCaps_space_sub, Int.cast_add, Int.cast_natCast, add_sub_cancel_left] at h
    linarith only [h, hi, hj]
  have hshort_slope {a' : ℤ} {z : ℝ} {i j : ℤ}
      (hi : |intSpace t w hw a' i - z| ≤ ε) (hj : |intSpace t w hw (a' + n) j - z| ≤ ε) :
      |(j : ℝ) - i| ≤ 2 * n := by
    apply intCaps_abs_height_le ht hw (hshort_space hi hj)
    have hε' : 2 * ε ≤ 1 := by linarith only [hεeq, hθ₁]
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε' hw.le : 2 * ε * w ≤ w).trans
      hwle
  have hshort_close {a' : ℤ} {z : ℝ} {i : ℤ}
      (hz : |z - s| ≤ D / 4 + 1) (hi : |intSpace t w hw a' i - z| ≤ ε) :
      |intSpace t w hw a' i - s| ≤ B := by
    have h := abs_sub_le (intSpace t w hw a' i) z s
    linarith only [h, hi, hz, hε₁, hB]
  have hcap_cost (i j : ℤ) (h : |((j : ℝ) - i - t * n) / w| ≤ 2 * ε) :
      |(j : ℝ) - i - t * n| ≤ θ * 1 * w := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at h
    have hh : 2 * ε ≤ θ * 1 := by linarith only [hεeq, hθ]
    exact h.trans (mul_le_mul_of_nonneg_right hh hw.le)
  have hshortL (a' j : ℤ) (z : ℝ) (hz : |z - s| ≤ D / 4 + 1)
      (hj : |intSpace t w hw (a' + n) j - z| ≤ ε) :
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R (Cs * q)
        (intCapsBand t w hw a' z ε) {j}) := by
    let S := intCapsBand t w hw a' z ε
    rw [← Finset.coe_singleton]
    refine hwindow a' n le_rfl hnmax S {j} Cs hCs' ?_ ?_ ?_ ?_ ?_
    · simpa only [Finset.card_singleton, mul_one] using intCaps_card_band a' z hε.le hε₁ hn₁ hwle
    · exact fun _ hi => hshort_close hz (intCaps_mem_band.mp hi)
    · intro j' hj'
      rw [Finset.mem_singleton.mp hj']
      exact hshort_close hz hj
    · intro i hi j' hj'
      rw [Finset.mem_singleton.mp hj']
      exact hshort_slope (intCaps_mem_band.mp hi) hj
    · have h := hConnect (vtx (a' + n) j)
      refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal hvprob))
      rintro ω ⟨i, hi, j', hj', hcost⟩
      have heq := Finset.mem_singleton.mp hj'
      subst j'
      let d : Vertex 1 := vtx n (j - i)
      have hd : vtx (a' + n) j - d = vtx a' i := by
        apply Prod.ext
        · change a' + n - n = a'
          omega
        · funext k'
          change j - (j - i) = i
          omega
      refine ⟨d, ?_, ?_, Or.inr ?_⟩
      · change |(n : ℝ) - 1 * n| ≤ θ * 1 * n
        simp only [one_mul, sub_self, abs_zero]
        positivity
      · change |((j - i : ℤ) : ℝ) - t * (n : ℕ)| ≤ θ * 1 * w
        rw [Int.cast_sub]
        exact hcap_cost i j (hshort_space (intCaps_mem_band.mp hi) hj)
      · rw [hd, Real.one_rpow]
        rw [hCs] at hcost
        linarith only [hcost]
  have hshortR (a' i : ℤ) (z : ℝ) (hz : |z - s| ≤ D / 4 + 1)
      (hi : |intSpace t w hw a' i - z| ≤ ε) :
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + n) s R (Cs * q)
        {i} (intCapsBand t w hw (a' + n) z ε)) := by
    let T := intCapsBand t w hw (a' + n) z ε
    rw [← Finset.coe_singleton]
    refine hwindow a' n le_rfl hnmax {i} T Cs hCs' ?_ ?_ ?_ ?_ ?_
    · simpa only [Finset.card_singleton, one_mul] using
        (intCaps_card_band (a' + n) z hε.le hε₁ hn₁ hwle)
    · intro i' hi'
      rw [Finset.mem_singleton.mp hi']
      exact hshort_close hz hi
    · exact fun _ hj => hshort_close hz (intCaps_mem_band.mp hj)
    · intro i' hi' j hj
      rw [Finset.mem_singleton.mp hi']
      exact hshort_slope hi (intCaps_mem_band.mp hj)
    · have h := hConnect (vtx a' i)
      refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal hvprob))
      rintro ω ⟨i', hi', j, hj, hcost⟩
      have heq := Finset.mem_singleton.mp hi'
      subst i'
      let d : Vertex 1 := vtx n (j - i)
      have hd : vtx a' i + d = vtx (a' + n) j := by
        apply Prod.ext
        · rfl
        · funext k'
          change i + (j - i) = j
          omega
      refine ⟨d, ?_, ?_, Or.inl ?_⟩
      · change |(n : ℝ) - 1 * n| ≤ θ * 1 * n
        simp only [one_mul, sub_self, abs_zero]
        positivity
      · change |((j - i : ℤ) : ℝ) - t * (n : ℕ)| ≤ θ * 1 * w
        rw [Int.cast_sub]
        exact hcap_cost i j (hshort_space hi (intCaps_mem_band.mp hj))
      · rw [hd, Real.one_rpow]
        rw [hCs] at hcost
        linarith only [hcost]
  exact ⟨hshortL, hshortR⟩

private theorem window_long_cap {P : Measure (Config 1)} {μ : PtNorm 1}
    {t w q D s R B budget Cl Ac : ℝ} {n m : ℕ} (hw : 0 < w) (hq : 0 < q)
    (ht : |t| ≤ 1) (hn₁ : 1 ≤ n) (hnpos : (0 : ℝ) < n) (hwle : w ≤ n)
    (hD : 12 ≤ D) (hnD : (D - 1) * (n : ℝ) ≤ (m : ℝ) - n)
    (hlen : n ≤ m - n) (hlen' : ((m - n : ℕ) : ℝ) ≤ 2 * D * n)
    (hm_n : ((m - n : ℕ) : ℝ) = (m : ℝ) - n)
    (hqeq : (n : ℝ) * secondDiff μ t (w / n) = q)
    (hAc : 0 < Ac) (hCl : Cl = 2 * (1 + 2 * Ac * (3 : ℝ) ^ 2) + 2) (hCl' : Cl * D ≤ budget)
    (hPair : ∀ (a i : ℤ) (l : ℕ), 1 ≤ l → ∀ j : ℤ, |(j : ℝ) / l| ≤ 2 →
      P {ω | Ac * q * (3 : ℝ) ^ 2 * (intTimeFactor ((l : ℝ) / n) +
          Real.sqrt (|(j - t * l) / w|)) <
        |(passageTime ω (vtx a i) (vtx (a + l) (i + j)) : ℝ) -
          l * slopeCost μ ((j : ℝ) / l)|} ≤ ENNReal.ofReal (Real.exp (-3)))
    (hwindow :
      WindowProbability P μ (t := t) (b := symmSecant μ t (w / n)) hw hq n D s R B budget) :
    let b := symmSecant μ t (w / n)
    ∀ (a' i j : ℤ),
      |intSpace t w hw a' i - s| ≤ B →
      |intSpace t w hw (a' + (m - n : ℕ)) j - s| ≤ B →
      |intSpace t w hw (a' + (m - n : ℕ)) j - intSpace t w hw a' i| ≤ D / 4 + 3 →
      ENNReal.ofReal (1 / 2) ≤ P (intWindowLinks μ t b w hw a' (a' + (m - n : ℕ)) s R
        (Cl * D * q) {i} {j}) := by
  intro b a' i j hi hj hij
  let l := m - n
  let r := (l : ℝ) / n
  let X := ((j : ℝ) - i - t * l) / w
  have hlenR : (n : ℝ) ≤ l := by exact_mod_cast hlen
  have hr : 1 ≤ r := (le_div_iff₀ hnpos).mpr (by simpa only [one_mul] using hlenR)
  have hr' : r ≤ 2 * D := (div_le_iff₀ hnpos).mpr hlen'
  have hD' : D - 1 ≤ r := (le_div_iff₀ hnpos).mpr (hm_n.symm ▸ hnD)
  have hX : |X| ≤ D / 4 + 3 := by
    rwa [intCaps_space_sub, Int.cast_add, Int.cast_natCast, add_sub_cancel_left] at hij
  have hX' : |X| ≤ r := hX.trans (by linarith only [hD, hD'])
  have hl₁ : 1 ≤ l := hn₁.trans hlen
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hfit : r * w ≤ l := by
    calc
      _ ≤ r * n := mul_le_mul_of_nonneg_left hwle (zero_le_one.trans hr)
      _ = _ := div_mul_cancel₀ _ hnpos.ne'
  have hs := intCaps_abs_height_le ht hw hX' hfit
  rw [← Finset.coe_singleton i, ← Finset.coe_singleton j]
  refine hwindow a' l hlen hlen' {i} {j} (Cl * D) hCl' ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.card_singleton, mul_one]
    omega
  · intro i' hi'
    simpa only [Finset.mem_singleton.mp hi'] using hi
  · intro j' hj'
    simpa only [Finset.mem_singleton.mp hj'] using hj
  · intro i' hi' j' hj'
    simpa only [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] using hs
  · have hs' : |(((j - i : ℤ) : ℝ) / l)| ≤ 2 := by
      rw [Int.cast_sub, abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos]
      exact hs
    have hh := hPair a' i l hl₁ (j - i) hs'
    have he3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
      have h1 : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div, div_one]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith only [h1, mul_nonneg (sub_nonneg.mpr h1)
        (show 0 ≤ Real.exp 1 * Real.exp 1 + 2 * Real.exp 1 + 4 by positivity)]
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal he3))
    rintro ω ⟨i', hi', j', hj', hcost⟩
    rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hcost
    simp only [Int.cast_sub, add_sub_cancel]
    have hnorm := intCaps_chord_norm μ hnpos hq hw hqeq a' i j l hlpos hX'
    have herr := intCaps_chord_error (v := 3) hq hAc hr hX'
    have hcl : (1 + 2 * Ac * (3 : ℝ) ^ 2) * r ≤ Cl * D - 2 := by
      have hh' := mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 1 + 2 * Ac * (3 : ℝ) ^ 2)
      rw [hCl]
      nlinarith only [hh', hD]
    have hcl' := mul_le_mul_of_nonneg_right hcl hq.le
    have hg := (lt_div_iff₀ hq).mp hcost
    change _ < |(passageTime ω (vtx a' i) (vtx (a' + l) j) : ℝ) -
      l * slopeCost μ (((j : ℝ) - i) / l)|
    apply lt_of_lt_of_le _ (le_abs_self _)
    change Ac * q * (3 : ℝ) ^ 2 * (intTimeFactor r + Real.sqrt |X|) <
      (passageTime ω (vtx a' i) (vtx (a' + l) j) : ℝ) - l * slopeCost μ (((j : ℝ) - i) / l)
    change (l : ℝ) * slopeCost μ (((j : ℝ) - i) / l) ≤
      scLinear μ t b (vtx (a' + l) j - vtx a' i) + r * q at hnorm
    change Ac * q * (3 : ℝ) ^ 2 * (intTimeFactor r + Real.sqrt |X|) ≤
      2 * Ac * (3 : ℝ) ^ 2 * r * q at herr
    change (1 + 2 * Ac * (3 : ℝ) ^ 2) * r * q ≤ (Cl * D - 2) * q at hcl'
    change (Cl * D - 2) * q < (passageTime ω (vtx a' i) (vtx (a' + l) j) : ℝ) -
      scLinear μ t b (vtx (a' + l) j - vtx a' i) at hg
    linarith only [hnorm, herr, hcl', hg]

/-- The statement assumed as `h_strictConvex` in `int_measure_windowed_caps_of_inputs`. -/
private abbrev StrictConvexInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_int_free_connect` in `int_measure_windowed_caps_of_inputs`. -/
private abbrev IntFreeConnectInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
          0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t
          ≤ K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
            let b := symmSecant μ t (w / n)
            P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
              |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
              (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
              ENNReal.ofReal (C * Real.exp (-v))

/-- The statement assumed as `h_int_pair_tail` in `int_measure_windowed_caps_of_inputs`. -/
private abbrev IntPairTailInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
        ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
              Real.sqrt (|(j - t * m) / w|)) <
            |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
              m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))

/-- The statement assumed as `h_int_cell_deficit` in `int_measure_windowed_caps_of_inputs`. -/
private abbrev IntCellDeficitInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))

/-- The statement assumed as `h_isC1HolderOnCircle_of_atom_lt_half` in
`int_measure_windowed_caps_of_inputs`. -/
private abbrev IsC1HolderOnCircleOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε)

/-- The proof of `int_measure_windowed_caps_of_inputs`, stated with names for its long hypotheses.
-/
private theorem int_measure_windowed_caps_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : StrictConvexInput Adm)
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F) (h_int_free_connect : IntFreeConnectInput Adm)
    (h_int_pair_tail : IntPairTailInput Adm) (h_int_cell_deficit : IntCellDeficitInput Adm)
    (h_isC1HolderOnCircle_of_atom_lt_half : IsC1HolderOnCircleOfAtomLtHalfInput Adm)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
        let q := scaleR μ n t
        let w := q ^ 2
        let b := symmSecant μ t (w / n)
        ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
          D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
          (|intSpace t w hw (a + m) v - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
          (|intSpace t w hw a u - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})) := by
  obtain ⟨A, θ, hA, hθ, hθ₁, hcap⟩ := h_int_free_connect F hexp hatom P hP μ hμ K hK
  obtain ⟨Ac, hAc, hpair⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  obtain ⟨v₀, hv₀, hvprob⟩ := intCaps_tail_threshold (A := A) (b := 1) (θ := 1) (e := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one, one_mul] at hvprob
  obtain ⟨ncap, _, hcap'⟩ := hcap 1 (by norm_num) le_rfl
  let ε := θ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 := by dsimp [ε]; linarith only [hθ₁]
  let Cs := A * v₀ ^ 2 + 2
  let Cl := 2 * (1 + 2 * Ac * (3 : ℝ) ^ 2) + 2
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  have hCl : 0 < Cl := by dsimp [Cl]; positivity
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
      norm_num)
  obtain ⟨Ccmp, hCcmp, hcmp⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F (h_assumptionW F hexp hatom) P hP μ hμ hS
    (by norm_num) (by norm_num) hC1 2 (by norm_num)
  obtain ⟨Cp, hCp, hcmp'⟩ := hcmp 2
  obtain ⟨s₀, _, hw_bound⟩ := envelopeB_le_mul_sqrt μ hS
    (ρ := 1 / 10) (by norm_num) (by norm_num) (ε := 1) (by norm_num)
  obtain ⟨nw, hnw⟩ := exists_nat_ge s₀
  obtain ⟨k, _, hk, _, henv⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  let κ := k / K
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hκ : 0 < κ := div_pos hk hK₀
  have hklarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul_atTop hκ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨nr, hnr⟩ := eventually_atTop.mp (hklarge.eventually_ge_atTop (max 1 ((1 / 2) / ε)))
  refine ⟨Cs + Cl, add_pos hCs hCl, fun D hD => ?_⟩
  have hD₁ : 1 ≤ D := by linarith only [hD]
  let B := D / 4 + 2
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hD]
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (2 * B + 2))
  have hN₁ : 1 ≤ (N : ℝ) := (le_max_left _ _).trans hN
  let e := 1 / (8 * (N : ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨c, Adef, bdef, τ, hc, _, hbdef, hτ, ndef, _, hdef⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ K (2 * D) hK (by positivity)
  obtain ⟨V, hV, hprob⟩ := intCaps_tail_threshold (A := Adef) hbdef hτ he
  have heN : (N : ℝ≥0∞) * ENNReal.ofReal e ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [e]
    have hn0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  let R := (Cs + Cl * D + 2 * V) / (2 * c) + B
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨ncmp, hncmp, hcomparison⟩ := intCaps_eventually_comparison hCcmp hCp hκ hD₁
  let I := Finset.Icc ⌊-(D / 4) / ε⌋ ⌊(D / 4) / ε⌋
  let p := (1 / 4 : ℝ) ^ I.card
  let n₀ := max nr (max nw (max ndef (max ncap ncmp)))
  have hn₀ : 2 ≤ n₀ := by dsimp [n₀]; omega
  refine ⟨R, p, hR, by dsimp [p]; positivity, n₀, by omega, ?_⟩
  intro n hn t ht hnear
  have hn₂ : 2 ≤ n := hn₀.trans hn
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let q := scaleR μ n t
  let w := q ^ 2
  let b := symmSecant μ t (w / n)
  obtain ⟨hq, hqeq⟩ := scaleR_spec μ hnpos t
  have hw : 0 < w := pow_pos hq _
  have ht₄ : |t| ≤ 4 := ht.trans (by norm_num)
  have henv' := (henv t ht₄ 1 n le_rfl hnR).1
  rw [one_pow, mul_one] at henv'
  have hqfloor : κ * (n : ℝ) ^ (1 / 10 : ℝ) ≤ q := by
    dsimp [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hK₀]
    exact henv'.trans (by simpa only [mul_comm] using hnear)
  have hqenv : q ≤ K * envelopeB μ (1 / 10) 1 n t := by
    have hh := scaleRA_le_envelopeB μ (ρ := 1 / 10) (A := 1) (by norm_num) (by norm_num) hnR t
    rw [scaleRA_one] at hh
    exact hh.trans (le_mul_of_one_le_left (hq.le.trans hh) hK)
  have hnw' : nw ≤ n := by dsimp [n₀] at hn; omega
  have hwle : w ≤ n := by
    have h := (hw_bound n (hnw.trans (by exact_mod_cast hnw')) t ht₄).1
    simpa only [one_mul] using h
  have hnr' : nr ≤ n := by dsimp [n₀] at hn; omega
  have hlarge : max 1 ((1 / 2) / ε) ≤ q := (hnr n hnr').trans hqfloor
  have hrnd : (1 / 2) / w ≤ ε := by
    have hq₁ := (le_max_left _ _).trans hlarge
    have hwq : q ≤ w := by dsimp [w]; nlinarith only [hq₁, mul_nonneg hq.le (sub_nonneg.mpr hq₁)]
    apply (div_le_iff₀ hw).mpr
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans (hlarge.trans hwq))
    simpa only [mul_comm] using h
  refine ⟨hw, ?_⟩
  intro a u v m s hm hm'
  have hnD : (D - 1) * (n : ℝ) ≤ (m : ℝ) - n := by linarith only [hm]
  have hnm : n ≤ m := by
    have h := mul_le_mul_of_nonneg_right hD₁ hnpos.le
    have : (n : ℝ) ≤ m := by linarith only [h, hm]
    exact_mod_cast this
  have hlen : n ≤ m - n := by
    have hd := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D by linarith only [hD]) hnpos.le
    have h : (2 : ℝ) * n ≤ m := hd.trans hm
    have hI : 2 * n ≤ m := by exact_mod_cast h
    omega
  have hm_n : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := Nat.cast_sub hnm
  have hlen' : ((m - n : ℕ) : ℝ) ≤ 2 * D * n := by rw [hm_n]; linarith only [hm', hnpos]
  have hn_cmp : ncmp ≤ n := by dsimp [n₀] at hn; omega
  have hn_def : ndef ≤ n := by dsimp [n₀] at hn; omega
  have hn_cap : ncap ≤ n := by dsimp [n₀] at hn; omega
  have hfwd := hdef t ht n hn_def q w hq hw le_rfl hqenv hnear hqeq
  have hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ (2 * D) * n ∧
        scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - V} ≤
      ENNReal.ofReal e := by
    intro a' i
    refine (measure_mono ?_).trans ((hfwd a' i V hV).trans (ENNReal.ofReal_le_ofReal hprob))
    rintro ω ⟨x, y, hx, hxy, htime, hphase, hcost⟩
    refine ⟨x, y, hx, hxy, htime, ?_, ?_⟩
    · rwa [← hx, intCaps_coord]
    · rwa [← hx, intCaps_coord, intCaps_coord]
  have hwindow : WindowProbability P μ (t := t) (b := b) hw hq n D s R B (Cs + Cl * D) := by
    intro a' l hnl hl S T H hH hcard hS' hT' hslope hfree
    let L := Ccmp * Real.log l ^ Ccmp
    have hl₂ : 2 ≤ l := hn₂.trans hnl
    have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    have hL : 0 ≤ L := mul_nonneg hCcmp.le (Real.rpow_nonneg (Real.log_nonneg hl₁) _)
    obtain ⟨hLq, hstrip⟩ := hcomparison n hn_cmp l hnl hl
    have hstrip' := intCaps_measure_strip_bad_le P a' (a' + l) L S T
      (ENNReal.ofReal (Cp * (l : ℝ) ^ (-2 : ℝ))) (fun i hi j hj => hcmp' l hl₂ a' i j (hslope i hi j
      hj))
    have hc' : (S.card : ℝ≥0∞) * T.card ≤ 4 * n := by exact_mod_cast hcard
    have hsub := (mul_le_mul' hc' (le_refl (ENNReal.ofReal (Cp * (l : ℝ) ^ (-2 : ℝ))))).trans hstrip
    refine intCaps_measure_window F P hP μ hq hw hc _ hforward (by omega) ?_
      hB hL (hLq.trans hqfloor) ?_ S T hS' hT' N ((le_max_right _ _).trans hN) heN
      (hstrip'.trans hsub) hfree
    · simpa only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left] using hl
    · dsimp [R]
      exact add_le_add (div_le_div_of_nonneg_right (add_le_add hH le_rfl)
        (show 0 ≤ 2 * c by positivity)) le_rfl
  have hnmax : (n : ℝ) ≤ 2 * D * n := by
    have h := mul_le_mul_of_nonneg_right hD₁ hnpos.le
    linarith only [h, hnpos]
  have hCs' : Cs ≤ Cs + Cl * D := le_add_of_nonneg_right (by positivity)
  have hCl' : Cl * D ≤ Cs + Cl * D := le_add_of_nonneg_left hCs.le
  have hConnect (x : Vertex 1) := hcap' t ht n hn_cap q w hq hw le_rfl hqenv hnear hqeq x v₀ hv₀
  obtain ⟨hshortL, hshortR⟩ := window_short_caps hw hq ht hn₁ hwle hnmax hε hε₁ rfl hθ hθ₁
    rfl rfl hCs' hvprob hConnect hwindow
  have hPair (a' i : ℤ) (l : ℕ) (hl₁ : 1 ≤ l) (j : ℤ) (hj : |(j : ℝ) / l| ≤ 2) :=
    hpair t ht n hn₁ q w hq hw hnear le_rfl a' i l hl₁ j hj 3 (by norm_num)
  have hlong := window_long_cap hw hq ht hn₁ hnpos hwle hD hnD hlen hlen' hm_n hqeq
    hAc rfl hCl' hPair hwindow
  have hbudget : Cs * q + Cl * D * q ≤ (Cs + Cl) * D * q := by
    have hh := mul_le_mul_of_nonneg_right hD₁ hCs.le
    have hh' := mul_le_mul_of_nonneg_right hh hq.le
    nlinarith only [hh']
  exact intCaps_assemble F P hP μ hw (zero_le_one.trans hD₁) hε hε₁ hrnd hbudget n m hnm a u v s
    ⟨hshortL, hshortR⟩ hlong

/-- Uniform windowed caps, conditional on the published free-cost, pair,
cell deficit and circle regularity estimates. -/
theorem int_measure_windowed_caps_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_free_connect :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
          0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t
          ≤ K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
            let b := symmSecant μ t (w / n)
            P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
              |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
              (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
              ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_pair_tail :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
        ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
              Real.sqrt (|(j - t * m) / w|)) <
            |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
              m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_cell_deficit :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
        let q := scaleR μ n t
        let w := q ^ 2
        let b := symmSecant μ t (w / n)
        ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
          D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
          (|intSpace t w hw (a + m) v - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
          (|intSpace t w hw a u - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})) :=
  int_measure_windowed_caps_of_inputs_core h_strictConvex h_assumptionW h_int_free_connect
    h_int_pair_tail h_int_cell_deficit h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ
    K hK

end FPPLattice

end
