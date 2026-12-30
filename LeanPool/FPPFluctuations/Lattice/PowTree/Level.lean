/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Geometry
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Chain
import LeanPool.FPPFluctuations.Lattice.PowTree.LevelProbability
import LeanPool.FPPFluctuations.Lattice.PowTree.LevelSum
import LeanPool.FPPFluctuations.Lattice.PowTree.Scale
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Probability and rounding estimates for binary steps at each depth. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The statement assumed as `htail` in `powTree_exists_edge_envelope`. -/
private abbrev PowTreeExistsEdgeEnvelopeHtail (P : Measure (Config 1)) (μ : PtNorm 1)
    (C : ℝ) : Prop :=
    ∀ (m : ℕ), 1 ≤ m → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * m → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ (1 / 10) 1 m ((y : ℝ) / m) <
          |(passageTime ω 0 (vtx m y) : ℝ) - m * slopeCost μ ((y : ℝ) / m)|} ≤
        ENNReal.ofReal (Real.exp (-x))

/-- The conclusion of `powTree_exists_edge_envelope`. -/
private abbrev PowTreeExistsEdgeEnvelopeConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (n J : ℕ), N ≤ n → 8 ≤ corDyadicScale n J →
        ∀ (t w : ℝ), |t| ≤ 3 / 2 → 0 ≤ w → w ≤ n / 4 →
        DifferentiableAt ℝ (slopeCost μ) t → ∀ (k : ℤ) (j : ℕ), j < J →
        let l := t - w / (2 * n)
        let u := t + w / (2 * n)
        let s := corDyadicScale n (j + 1)
        let d := (j : ℝ) + 2
        let H := powErrorScale μ n t w
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤
            K * (d ^ 2 * (s / n) ^ (1 / 10 : ℝ) * H + d ^ 2 + (n : ℝ) ^ (1 / 40 : ℝ) +
              Real.log n ^ L + 1) ∧
          ∀ i < 2 ^ (j + 1), ∀ ω,
            let a := powTreeVertex n k l u j (i / 2)
            let b := powTreeVertex n k l u (j + 1) i
            a.1 + 2 ≤ b.1 ∧
              (stripTime a.1 b.1 ω a b).toReal - powTangent μ t (point b - point a) ≤
                V ω + s * max
                  (slopeCost μ l - slopeCost μ t - deriv (slopeCost μ) t * (l - t))
                  (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (u - t)) +
                14 * μ.val (pt2 0 1)

/-- The proof of `powTree_exists_edge_envelope`, stated with names for its long hypotheses and its
conclusion. -/
private theorem powTree_exists_edge_envelope_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {C : ℝ} (hC : 0 < C)
    (htail : PowTreeExistsEdgeEnvelopeHtail P μ C) :
    PowTreeExistsEdgeEnvelopeConclusion P μ := by
  unfold PowTreeExistsEdgeEnvelopeConclusion
  let hW := assumptionW_of_atom_lt_half F hexp hatom
  have hStrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨L, hL, hcompare⟩ :=
    measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle F hW P hP μ hμ hStrict
      (by norm_num) (by norm_num) hC1 2 (by norm_num)
  obtain ⟨Q, hQ, hcompare⟩ := hcompare 160
  obtain ⟨A, D, hA, hD, hpaths⟩ := powTree_strip_path_tail F hexp P hP
  obtain ⟨K, hK, N, hN, hlevel⟩ := powTree_exists_level_envelope P hA hD hL hQ
  obtain ⟨G, hG, hscale⟩ := powTree_envelope_step_le μ
  let C₁ := max 1 (C * G + 1)
  have hC₁ : 1 ≤ C₁ := le_max_left ..
  refine ⟨K * (C₁ + 1), L, by positivity, hL, N, hN, ?_⟩
  intro n J hn hJ t w ht hw hwn hd k j hj
  dsimp only
  let l := t - w / (2 * n)
  let u := t + w / (2 * n)
  let s := corDyadicScale n (j + 1)
  let d := (j : ℝ) + 2
  let H := powErrorScale μ n t w
  let a := round (powTreeColumn n j)
  let a' := round (powTreeColumn n (j + 1))
  let m := (a' - a).toNat
  let i₀ := fun i : ℕ => round (powTreeHeight n k l u j (i / 2))
  let i₁ := fun i : ℕ => round (powTreeHeight n k l u (j + 1) i)
  let v := fun i : ℕ => if i % 2 = 0 then l else u
  let I := Finset.range (2 ^ (j + 1))
  have hn₂ : 2 ≤ n := hN.trans hn
  have hn₁ : 1 ≤ n := by omega
  have hsl : 8 ≤ s := hJ.trans (powTree_scale_mono n (Nat.succ_le_of_lt hj))
  obtain ⟨hl, hu⟩ := powTree_boundary_slopes hn₁ ht hw hwn
  have hv (i) : |v i| ≤ 13 / 8 := by dsimp [v]; split <;> assumption
  have hround (i) : |(a' : ℝ) - a - s| ≤ 1 ∧
      |(i₁ i : ℝ) - i₀ i - s * v i| ≤ 1 := powTree_rounded_step n k l u j i
  have hslopes (i) := powTree_rounded_slope_bound hsl (hv i) (hround i).1 (hround i).2
  have hstep : a + 2 ≤ a' := by
    have hh : (2 : ℝ) ≤ ((a' - a : ℤ) : ℝ) := by push_cast; exact (hslopes 0).1
    have hh' : (2 : ℤ) ≤ a' - a := by exact_mod_cast hh
    omega
  have hmZ : (m : ℤ) = a' - a := Int.toNat_of_nonneg (by omega)
  have ha' : a + (m : ℤ) = a' := by omega
  have hmR : (m : ℝ) = (a' : ℝ) - a := by
    exact_mod_cast hmZ
  have hm : 2 ≤ m := by omega
  have hmn : m ≤ n := by
    have ha := (powTree_column_mem n k l u j 0).1
    have ha' := (powTree_column_mem n k l u (j + 1) 0).2
    change 0 ≤ a at ha
    change a' ≤ (n : ℤ) at ha'
    omega
  have hm₂s : (m : ℝ) ≤ 2 * s := by
    rw [hmR]
    linarith only [(abs_le.mp (hround 0).1).2, hsl]
  let T i ω := (passageTime ω (vtx a (i₀ i)) (vtx (a + m) (i₁ i)) : ℝ)
  let S i ω := (stripTime a (a + m) ω (vtx a (i₀ i)) (vtx (a + m) (i₁ i))).toReal
  let g i := (m : ℝ) * slopeCost μ (((i₁ i : ℝ) - i₀ i) / m)
  let E := (s / n) ^ (1 / 10 : ℝ) * H
  let B := C₁ * (E + 1)
  have hH : 0 ≤ H := by
    have h := powTree_envelopes_le_error_scale μ hn₁ ht hw hwn hd (v := l) (Or.inl rfl)
    obtain ⟨c, _, hc, _, hh⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
    exact (by positivity : 0 ≤ c * 1 ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ)).trans
      ((hh l (hl.trans (by norm_num)) 1 n le_rfl (by exact_mod_cast hn₁)).1.trans h)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) _) hH
  have hB : 0 < B := by dsimp [B]; positivity
  have hT (i) : Measurable (T i) ∧ Integrable (T i) P :=
    ⟨NNReal.continuous_coe.measurable.comp
      (measurable_passageTime _ _), integrable_passageTime_of_exp F hexp P hP _ _⟩
  obtain ⟨b, hb, hi⟩ := hexp
  have hF := integrable_coe_of_exp hb hi
  have hS (i) : Measurable (S i) ∧ Integrable (S i) P ∧ ∀ ω, 0 ≤ S i ω :=
    ⟨(measurable_stripTime _ _ _ _).ennreal_toReal, powTree_integrable_strip F hF P hP hm _ _ _,
      fun _ => ENNReal.toReal_nonneg⟩
  have hfree (i) (x : ℝ) (hx : 1 ≤ x) :
      P {ω | B * x ^ 2 < T i ω - g i} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    let y := i₁ i - i₀ i
    have hy : (y : ℝ) = (i₁ i : ℝ) - i₀ i := Int.cast_sub ..
    have hsy : |(y : ℝ)| ≤ 2 * m := by rw [hy, hmR]; exact (hslopes i).2.1
    have hB' : C * envelopeB μ (1 / 10) 1 m ((y : ℝ) / m) ≤ B := by
      have hh := hscale (by omega : 1 ≤ m) hmn (show 0 ≤ s by linarith) hm₂s
        (show |(y : ℝ) - (m : ℝ) * v i| ≤ 3 by rw [hy, hmR]; exact (hslopes i).2.2)
      have hV : v i = l ∨ v i = u := by
        dsimp [v]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hHv := powTree_envelopes_le_error_scale μ hn₁ ht hw hwn hd hV
      have hz := mul_le_mul_of_nonneg_left hHv
        (Real.rpow_nonneg (div_nonneg (show 0 ≤ s by linarith) (Nat.cast_nonneg n)) (1 / 10 : ℝ))
      calc
        _ ≤ C * (G * (E + 1)) :=
          mul_le_mul_of_nonneg_left (hh.trans
            (mul_le_mul_of_nonneg_left (add_le_add_left hz _) hG.le)) hC.le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_right ..)) (by positivity)
    have hadd : vtx (m : ℤ) y + vtx a (i₀ i) = vtx (a + m) (i₁ i) := by
      apply Prod.ext
      · change (m : ℤ) + a = a + m
        omega
      · funext r
        change y + i₀ i = i₁ i
        dsimp [y]
        omega
    let A₀ : Set ℝ := {z | B * x ^ 2 < z - g i}
    have hA₀ : MeasurableSet A₀ := measurableSet_lt measurable_const (measurable_id.sub_const _)
    change P {ω | (passageTime ω (vtx a (i₀ i)) (vtx (a + m) (i₁ i)) : ℝ) ∈ A₀} ≤ _
    rw [← hadd, powTree_measure_free_translate F P hP _ _ _ hA₀]
    refine (measure_mono ?_).trans (htail m (by omega) y hsy x hx)
    intro ω hω
    have hs : C * x ^ 2 * envelopeB μ (1 / 10) 1 m ((y : ℝ) / m) ≤ B * x ^ 2 := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hB' (sq_nonneg _)
    exact (hs.trans_lt (by simpa only [A₀, mem_ofPred_eq, g, hy] using hω)).trans_le (le_abs_self _)
  have hpath (i) (x : ℝ) (hx : 1 ≤ x) :
      P {ω | A * (3 * m + 2) + D * x ^ 2 < S i ω} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_mono ?_).trans (hpaths m hm a (i₀ i) (i₁ i) x hx)
    intro ω hω
    have hs := (hslopes i).2.1
    rw [← hmR] at hs
    have hh : A * ((m : ℝ) + |(i₁ i : ℝ) - i₀ i| + 2) + D * x ^ 2 ≤
        A * (3 * m + 2) + D * x ^ 2 := by gcongr; linarith only [hs]
    exact hh.trans_lt hω
  have hstrip (i) : P {ω | T i ω + L * Real.log m ^ L < S i ω} ≤
      ENNReal.ofReal (Q * (m : ℝ) ^ (-160 : ℝ)) := by
    have hs := (hslopes i).2.1
    rw [← hmR] at hs
    refine (measure_mono ?_).trans (hcompare m hm a (i₀ i) (i₁ i) hs)
    intro ω hω
    change T i ω + L * Real.log m ^ L < S i ω at hω
    change (passageTime ω (vtx a (i₀ i)) (vtx (a + m) (i₁ i)) : ℝ≥0∞) +
      ENNReal.ofReal (L * Real.log m ^ L) < _
    apply lt_of_not_ge
    intro hh
    have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hh
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by positivity)] at hc
    exact (not_le_of_gt hω) hc
  obtain ⟨V, hV, hV₀, hVmean, hVle⟩ := hlevel I hn hm hmn
    (by simpa only [I, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat] using
      (show (2 : ℝ) ^ (j + 1) ≤ n by exact_mod_cast powTree_card_le hJ (Nat.succ_le_of_lt hj)))
    (d := d) (b := B) (by dsimp [d]; linarith only [Nat.cast_nonneg (α := ℝ) j]) (by
      simpa only [I, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, d] using powTree_card_exp_le
        j) hB T S g
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    (fun i _ => hT i) (fun i _ => hS i) (fun i _ => hfree i) (fun i _ => hpath i)
    (fun i _ => hstrip i)
  refine ⟨V, hV, hV₀, ?_, ?_⟩
  · have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn₁)
    refine hVmean.trans ?_
    dsimp only [B, E]
    have h₁ := mul_nonneg (show 0 ≤ C₁ by linarith) (Real.rpow_nonneg hnlog L)
    have h₂ := mul_nonneg (show 0 ≤ C₁ by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 40 : ℝ))
    have h₃ := mul_nonneg (sq_nonneg d) hE
    dsimp only [E] at h₃
    nlinarith only [h₁, h₂, h₃, hK, hC₁, mul_nonneg hK.le (by linarith : 0 ≤ C₁)]
  · intro i hi ω
    have hlt : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hX : |(m : ℝ) - s| ≤ 1 := by rw [hmR]; exact (hround i).1
    have hY : |(i₁ i : ℝ) - i₀ i - m * v i| ≤ 3 := by rw [hmR]; exact (hslopes i).2.2
    have hcost := powTree_rounded_tangent_excess μ (ht.trans (by norm_num))
      ((hv i).trans (by norm_num)) hlt hX hY
    have hrem : slopeCost μ (v i) - slopeCost μ t - deriv (slopeCost μ) t * (v i - t) ≤
        max (slopeCost μ l - slopeCost μ t - deriv (slopeCost μ) t * (l - t))
          (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (u - t)) := by
      dsimp [v]
      split
      · exact le_max_left ..
      · exact le_max_right ..
    have hcost' := mul_le_mul_of_nonneg_left hrem (show 0 ≤ s by linarith)
    rw [powTree_norm_pt2_of_pos μ hlt] at hcost
    refine ⟨hstep, ?_⟩
    change (stripTime a a' ω (vtx a (i₀ i)) (vtx a' (i₁ i))).toReal -
      powTangent μ t (point (vtx a' (i₁ i)) - point (vtx a (i₀ i))) ≤ _
    rw [← ha', powTree_point_vtx_sub]
    simp only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
    have h := hVle i (Finset.mem_range.mpr hi) ω
    change S i ω - g i ≤ V ω at h
    have huEq : u - t = w / (2 * n) := by dsimp [u]; ring
    rw [huEq] at hcost'
    change S i ω - powTangent μ t (pt2 (m : ℝ) ((i₁ i : ℝ) - i₀ i)) ≤ _
    dsimp only [s, l, u] at hcost'
    change g i - powTangent μ t (pt2 (m : ℝ) ((i₁ i : ℝ) - i₀ i)) ≤ _ at hcost
    linarith only [h, hcost, hcost']

theorem powTree_exists_edge_envelope
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {C : ℝ} (hC : 0 < C)
    (htail : ∀ (m : ℕ), 1 ≤ m → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * m → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ (1 / 10) 1 m ((y : ℝ) / m) <
          |(passageTime ω 0 (vtx m y) : ℝ) - m * slopeCost μ ((y : ℝ) / m)|} ≤
        ENNReal.ofReal (Real.exp (-x))) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (n J : ℕ), N ≤ n → 8 ≤ corDyadicScale n J →
        ∀ (t w : ℝ), |t| ≤ 3 / 2 → 0 ≤ w → w ≤ n / 4 →
        DifferentiableAt ℝ (slopeCost μ) t → ∀ (k : ℤ) (j : ℕ), j < J →
        let l := t - w / (2 * n)
        let u := t + w / (2 * n)
        let s := corDyadicScale n (j + 1)
        let d := (j : ℝ) + 2
        let H := powErrorScale μ n t w
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤
            K * (d ^ 2 * (s / n) ^ (1 / 10 : ℝ) * H + d ^ 2 + (n : ℝ) ^ (1 / 40 : ℝ) +
              Real.log n ^ L + 1) ∧
          ∀ i < 2 ^ (j + 1), ∀ ω,
            let a := powTreeVertex n k l u j (i / 2)
            let b := powTreeVertex n k l u (j + 1) i
            a.1 + 2 ≤ b.1 ∧
              (stripTime a.1 b.1 ω a b).toReal - powTangent μ t (point b - point a) ≤
                V ω + s * max
                  (slopeCost μ l - slopeCost μ t - deriv (slopeCost μ) t * (l - t))
                  (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (u - t)) +
                14 * μ.val (pt2 0 1) :=
  powTree_exists_edge_envelope_core F hexp hatom P hP μ hμ hC1 hC htail

end FPPLattice
