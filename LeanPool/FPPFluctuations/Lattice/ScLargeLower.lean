/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cover
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Estimates
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # Large negative deviations from disjoint cheap steps (SC-5 lower)

The tests cut a self-avoiding geodesic in the scaled chart of
`scales.tex`, lines 329–354. A capped list has a separate remainder test.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem scLargeLower_union_bound {ι : Type*} [Fintype ι]
    (P : Measure (Config 1)) (E : ι → Set (Config 1)) {D : ℝ}
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal D) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * D) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : ι, ENNReal.ofReal D := tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem scLargeLower_prefactor {D x : ℝ} (hx : 2 * D ≤ x) :
    D * Real.exp (-(2 * x)) ≤ Real.exp (-x) / 2 := by
  have hh : D ≤ Real.exp x / 2 := by
    linarith only [hx, Real.add_one_le_exp x]
  calc
    _ ≤ (Real.exp x / 2) * Real.exp (-(2 * x)) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

private theorem scLargeLower_absorb_marginal {C v : ℝ} (hv : 2 * (C + 1) ≤ v) :
    C * Real.exp (-v) ≤ Real.exp (-(v / 2)) := by
  have hc : C ≤ Real.exp (v / 2) := by
    linarith only [hv, Real.add_one_le_exp (v / 2)]
  calc
    _ ≤ Real.exp (v / 2) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem large_lower_width_budget {H L δ g ε₁ : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hδ : 0 < δ) (hg : 0 < g) (hε₁ : 0 < ε₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ε₀ * 80 ≤ 1 / 2 ∧
      ε₀ * (2 * (H + 3)) ≤ 1 / 2 ∧ ε₀ * (L * (2 * δ + 14 * δ)) ≤ (δ / 40) * g ∧
      ε₀ * (L * (H + (12 * (1 + H) + 1))) ≤ g := by
  let K := 160 + 4 * (H + 3) +
    L * (2 * δ + 14 * δ) / ((δ / 40) * g) + L * (H + (12 * (1 + H) + 1)) / g
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 160 ≤ K := by
    dsimp [K]
    linarith only [hH, show 0 ≤ L * (2 * δ + 14 * δ) / ((δ / 40) * g) by positivity,
      show 0 ≤ L * (H + (12 * (1 + H) + 1)) / g by positivity]
  have hK₂ : 4 * (H + 3) ≤ K := by
    dsimp [K]
    linarith only [show 0 ≤ L * (2 * δ + 14 * δ) / ((δ / 40) * g) by positivity,
      show 0 ≤ L * (H + (12 * (1 + H) + 1)) / g by positivity]
  have hK₃ : L * (2 * δ + 14 * δ) / ((δ / 40) * g) ≤ K := by
    dsimp [K]
    linarith only [hH, show 0 ≤ L * (H + (12 * (1 + H) + 1)) / g by positivity]
  have hK₄ : L * (H + (12 * (1 + H) + 1)) / g ≤ K := by
    dsimp [K]
    linarith only [hH, show 0 ≤ L * (2 * δ + 14 * δ) / ((δ / 40) * g) by positivity]
  let ε₀ := min ε₁ (1 / K)
  have hε₀ : 0 < ε₀ := lt_min hε₁ (one_div_pos.mpr hK)
  have hεK : ε₀ * K ≤ 1 := (le_div_iff₀ hK).mp (min_le_right _ _)
  have hε₂ : ε₀ * 80 ≤ 1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hK₁ hε₀.le, hεK]
  have hε₃ : ε₀ * (2 * (H + 3)) ≤ 1 / 2 := by
    have h₃ := mul_le_mul_of_nonneg_left hK₂ hε₀.le
    linarith only [h₃, hεK, show ε₀ * (4 * (H + 3)) = 2 * (ε₀ * (2 * (H + 3))) by ring]
  have hεneg : ε₀ * (L * (2 * δ + 14 * δ)) ≤ (δ / 40) * g := by
    have he := (mul_le_mul_of_nonneg_left hK₃ hε₀.le).trans hεK
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < (δ / 40) * g by positivity), one_mul] at he
    exact he
  have hεfar : ε₀ * (L * (H + (12 * (1 + H) + 1))) ≤ g := by
    have he := (mul_le_mul_of_nonneg_left hK₄ hε₀.le).trans hεK
    rw [← mul_div_assoc, div_le_iff₀ hg, one_mul] at he
    exact he
  exact ⟨ε₀, hε₀, min_le_left _ _, hε₂, hε₃, hεneg, hεfar⟩

theorem sc_large_lower_of_atom_lt_half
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
      P {ω | Q / 4 < n * slopeCost μ t - (passageTime ω 0 (vtx n y) : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-x) / 2) := by
  classical
  obtain ⟨C, θ₀, hC, hθ₀, hExt⟩ := scLargeLower_extension F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨g, hg, hg'⟩ := scLargeLower_exists_slopeCost_lower μ
  obtain ⟨q, hq, hWidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨M, hM, hMbig⟩ := scLargeLower_exists_cap hρ hρ' hC
  have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos := zero_lt_one.trans_le hM₁
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  let H : ℝ := 2 * (M : ℝ) + 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let D := 48 * C * (H + 3) ^ (1 - ρ / 2)
  have hMbig' : 27 + D ≤ (M : ℝ) / 10 := by
    simpa only [D, H, add_assoc, show (2 : ℝ) + 3 = 5 by norm_num] using hMbig
  let θ := min θ₀ (1 / (10 * ((C + 1) * M)))
  obtain ⟨hθ, hθ', hθM, hθC, hθlim⟩ := scLargeLower_angle_budget hθ₀ hC hM₁
  let d : ℝ := 1 / 8
  let b₀ := min 1 (1 / (5 * C))
  have hb₀ : 0 < b₀ := lt_min zero_lt_one (by positivity)
  have hb₀' : b₀ ≤ 1 := min_le_left _ _
  have hbC : 5 * C * b₀ ≤ 1 := by
    simpa only [mul_comm (5 * C), div_mul_cancel₀ _ (show 5 * C ≠ 0 by positivity)] using
      mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (5 * C))) (show 0 ≤ 5 * C by positivity)
  obtain ⟨c, hc, hGrid⟩ :=
    scLargeLower_grid_measure hρ (half_pos hb₀) hMpos (show 0 < d by norm_num [d])
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 /
      c))
  let k := max k₀ 2
  have hk₂ : 2 ≤ k := le_max_right _ _
  have hk : 1 ≤ k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
  have hkpos := (by norm_num : (0 : ℝ) < 2).trans_le hk'
  have hrate : 2 ≤ c * (k : ℝ) ^ (ρ / 2) := by
    have h := (div_le_iff₀ hc).mp (hk₀ k (le_max_left _ _))
    simpa only [Function.comp_apply, mul_comm] using h
  obtain ⟨Ck, hCk, hGridk⟩ := hGrid k hk
  let δ : ℝ := 1 / k
  let a := δ / 20
  let h := θ * a
  let loss := (C + 1) * h
  obtain ⟨hδ, hδ', ha, ha', hh, hh', hloss, hloss', hmass⟩ :=
    scLargeLower_grid_budget hk' hC hθ hθlim hθC hθM
  obtain ⟨n₁, ε₁, hn₁, hε₁, hExt₁⟩ := hExt θ a hθ hθ' ha ha'
  obtain ⟨ε₀, hε₀, hε₀₁, hε₂, hε₃, hεneg, hεfar⟩ :=
    large_lower_width_budget hH hL hδ hg hε₁
  let NQ := max (C / h) (20 / (q * δ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (NQ / q))
  let n₀ := max n₁ (max N (10 * k))
  have hn₀ : 2 ≤ n₀ := hn₁.trans (le_max_left _ _)
  let B : ℤ := ⌈H / h⌉ + 1
  let I := (ScLargeLowerCell B × ScLargeLowerCell B) ⊕ ScLargeLowerList (M * k) B
  let U := (Fintype.card I : ℝ) * max C Ck
  let mfun (u : ℝ) := min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u))
  let s₀ := d / (4 * (M : ℝ) * k)
  have hs₀ : 0 < s₀ := by dsimp [s₀, d]; positivity
  let X₀ := max 1 (max (2 * U) (2 * (C + 1) / (b₀ * mfun s₀)))
  have hX₀ : 1 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, ε₀, n₀, hX₀, hε₀, hn₀, ?_⟩
  intro n A x y hn hA hx hy hreg t Q w _hxε hwε
  have hn₂ := hn₀.trans hn
  have hn₁' : 1 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : |t| ≤ 2 := by
    change |(y : ℝ) / n| ≤ 2
    rwa [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  have hx₁ := hX₀.trans hx
  have hxpos := zero_lt_one.trans_le hx₁
  have hAx := one_le_mul_of_one_le_of_one_le hA hx₁
  obtain ⟨hQlow, hwlow, _, hpbound⟩ := hWidth n (A * x) t hn₁' hAx (ht.trans (by norm_num))
  have hQ : 0 < Q := (show 0 < q * (A * x) ^ 2 * (n : ℝ) ^ ρ by positivity).trans_le hQlow
  have hw : 0 < w := (mul_pos hq hQ).trans_le hwlow
  have hQin : NQ ≤ Q := by
    have h₁ := hN n ((le_max_left N (10 * k)).trans ((le_max_right _ _).trans hn))
    have h₂ : NQ ≤ q * (n : ℝ) ^ ρ := by
      have hh' := (div_le_iff₀ hq).mp h₁
      simpa only [Function.comp_apply, mul_comm] using hh'
    have h₃ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le
      (one_le_pow₀ hAx (n := 2))) (Real.rpow_nonneg hn'.le ρ)
    exact h₂.trans (h₃.trans hQlow)
  have hnmesh : 10 * (k : ℝ) ≤ n := by exact_mod_cast
    ((le_max_right N (10 * k)).trans ((le_max_right n₁ _).trans hn))
  obtain ⟨hround, hwstep, hnstep⟩ :=
    scLargeLower_mesh_resolution (δ := δ) (h := h) hq hδ hh hQ rfl hkpos hnmesh hQin hwlow
  obtain ⟨hhquarter, herr⟩ := scLargeLower_remainder_budget (θ := θ) (h := h) hθ hθC hδ' hh' hround
  have hQw : Q ≤ L * w := by
    apply (div_le_iff₀ hw).mp
    linarith only [hpbound, abs_nonneg (symmSecant μ t (w / n))]
  have hd : 0 < secondDiff μ t (w / n) := by
    have h := (scWidth_spec μ hn' hQ t).2
    have hh' := hQ
    rw [← h] at hh'
    exact pos_of_mul_pos_right hh' hn'.le
  obtain ⟨b, hb⟩ := reg_exists_supporting_slope μ t
  let tilt (cap : Bool) := if cap then symmSecant μ t (w / n) else b
  have htilt (cap : Bool) : |tilt cap| ≤ L := by
    cases cap
    · exact scLargeLower_abs_support_le μ hb
    · change |symmSecant μ t (w / n)| ≤ L
      have hh' := div_nonneg hQ.le hw.le
      linarith only [hpbound, hh']
  have htilt' (cap : Bool) :
      if cap then tilt cap = symmSecant μ t (w / n)
      else ∀ s, slopeCost μ t + tilt cap * (s - t) ≤ slopeCost μ s := by
    cases cap
    · exact hb
    · rfl
  have hExt' (a' : ℝ) (hal : a ≤ a') (hau : a' ≤ 1) (cap : Bool)
      (i j : ScLargeLowerCell B) :=
    hExt₁ n A x t a' ((le_max_left _ _).trans hn) hal hau hA hx₁ ht hreg
      (hwε.trans (mul_le_mul_of_nonneg_right hε₀₁ (Nat.cast_nonneg _)))
      cap (tilt cap) (htilt' cap) i j
  have hshort (cap : Bool) (i j : ScLargeLowerCell B) (s : ℝ) (hs : s₀ ≤ s) :
      P (witnessEvent (scStepWitness (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
        (scLargeLowerStepThreshold μ n t w Q (tilt cap) δ loss cap s))) ≤
        ENNReal.ofReal (Real.exp (-((b₀ / 2) * x * mfun s))) := by
    let v := b₀ * x * mfun s
    obtain ⟨hv, hv₁, herror⟩ := scLargeLower_marginal_budget (ρ := ρ)
      hkpos hC hC hb₀ hb₀' hbC hxpos hs₀ hs
      ((le_max_right _ _).trans ((le_max_right 1 _).trans hx))
    have hs' := hs₀.le.trans hs
    have he := scLargeLower_short_measure μ (P := P) i j cap hn' hw hQ hd hδ hδ' rfl hh.le hh'
      hC hρ hρ' hQw hL (htilt cap) hg (hg' t ht) ht hε₀.le hwε hε₂ hεneg hround
      le_rfl hloss' herror hs'
    refine (he ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro hr hτ
      exact hExt' a le_rfl ha' cap i j hr hτ v hv₁
    · have h' := scLargeLower_absorb_marginal hv
      convert h' using 2
      dsimp [v]
      ring
  have hrem (i j : ScLargeLowerCell B) :
      P (scLargeLowerRemainderBad μ n t w Q (tilt true) H D
        (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)) ≤
        ENNReal.ofReal (C * Real.exp (-(4 * x))) := by
    refine scLargeLower_remainder_measure μ i j hn' hw hd hH
      hhquarter hx₁ hC hρ hρ' ht hε₀.le hwε hε₃ herr ?_
    intro hr hτ
    have hv : (1 : ℝ) ≤ 4 * x := by linarith only [hx₁]
    simpa only [scLargeLowerExtentLevel, mul_one] using
      (hExt' 1 ha' le_rfl true i j (by simpa only [mul_one] using hr)
        (by simpa only [mul_one] using hτ) (4 * x) hv)
  let Events : I → Set (Config 1) :=
    Sum.elim (fun ij => scLargeLowerRemainderBad μ n t w Q (tilt true) H D
      (scLargeLowerCell n t w h ij.1) (scLargeLowerCell n t w h ij.2))
      (scLargeLowerListEvent μ n t w Q h δ loss k M tilt)
  have hEvents (i : I) : P (Events i) ≤ ENNReal.ofReal (max C Ck * Real.exp (-(2 * x))) := by
    cases i with
    | inl ij =>
      exact (hrem ij.1 ij.2).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith only [hxpos]))
          (Real.exp_nonneg _) (hC.le.trans (le_max_left _ _))))
    | inr l =>
      have hm : (l.1.val : ℝ) ≤ (M : ℝ) * k := by
        exact_mod_cast Nat.lt_succ_iff.mp l.1.isLt
      have hp := hGridk hP hm hxpos _ (fun i s hs => hshort l.2.1 (l.2.2 i.castSucc) (l.2.2 i.succ)
        s hs)
      refine hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hxpos.le)))
        (Real.exp_nonneg _) (hCk.le.trans (le_max_right _ _))))
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hae := CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
    (m := 1) le_rfl F hW.2 P hP
  refine (measure_mono_ae ?_).trans ((scLargeLower_union_bound P Events hEvents).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [hae] with ω hgeo hω
    obtain ⟨γ, hγ, hcost⟩ := hgeo 0 (vtx n y)
    have hcheap : (CurvatureVariance.walkCost ω γ : ℝ) < (n : ℝ) * slopeCost μ t - Q / 4 := by
      rw [hcost]
      exact lt_sub_comm.mp hω
    have hh' := scLargeLower_cover μ γ hγ hk hM hn' hw hQ hh hloss hg hL hwε hQw hmass
      hMbig' tilt (htilt true) hnstep hwstep ht (hg' t ht) hεfar hcheap
    rw [mem_iUnion]
    rcases hh' with ⟨i, j, hij⟩ | ⟨l, hl⟩
    · exact ⟨Sum.inl (i, j), hij⟩
    · exact ⟨Sum.inr l, hl⟩
  · rw [← mul_assoc]
    exact scLargeLower_prefactor ((le_max_left _ _).trans ((le_max_right _ _).trans hx))

end FPPLattice
