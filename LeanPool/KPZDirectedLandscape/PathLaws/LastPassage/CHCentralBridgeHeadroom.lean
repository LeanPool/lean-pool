/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHOneCutCorridorMass

/-! # CH central bridge headroom -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws PathLaws.BrownianBridgeGibbs
open scoped ENNReal
namespace PathLaws.DL

/-- The two affine floor bounds imply clearance by the common tent in the
guarded construction for the Lemma 5.16 application. Corwin–Hammond's printed
argument chooses a corridor center for each row according to its endpoints. -/
theorem ch_central_tent_clearance {D K h x y t f : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (ht0 : 0 ≤ t) (htD : t ≤ D)
    (hfL : f ≤ x - h + K * t) (hfR : f ≤ y - h + K * (D - t)) :
    f + h ≤ x + t / D * (y - x) + 2 * K * min t (D - t) := by
  have ha : 0 ≤ t / D := div_nonneg ht0 hD.le
  have hb : 0 ≤ 1 - t / D := by
    have := (div_le_one hD).2 htD
    linarith
  have hL := mul_le_mul_of_nonneg_left hfL hb
  have hR := mul_le_mul_of_nonneg_left hfR ha
  have hc : t / D * D = t := div_mul_cancel₀ t hD.ne'
  have h1 : t / D * (D - t) ≤ t := by
    have hp := mul_nonneg ha ht0
    nlinarith
  have h2 : t / D * (D - t) ≤ D - t := by
    have hp := mul_nonneg hb (sub_nonneg.mpr htD)
    nlinarith
  have ht : t / D * (D - t) ≤ min t (D - t) := le_min h1 h2
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * K by positivity)
  nlinarith

/-- The midpoint specialization of `ch_bridge_one_cut_corridor_mass_uniform`
provides the scalar tube mass in the guarded corridor for Lemma 5.16. -/
theorem ch_central_midpoint_corridor_mass_uniform
    (U K ρ : ℝ) (hU : 1 ≤ U) (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ {T : NNReal} (hT : (0 : ℝ) < T) (_hTlo : 1 ≤ (T : ℝ))
        (_hThi : (T : ℝ) ≤ U) (x y : ℝ),
        let s : NNReal := T / 2
        let hs : (0 : ℝ) < s := by change 0 < (T : ℝ) / 2; linarith
        let hst : s < T := by
          change (T : ℝ) / 2 < T
          linarith
        q ≤ (brownianBridgeLaw hT x y standardWienerPathLaw :
          MeasureTheory.Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          {p | ‖prefixPath hst.le p -
            brownianBridgePath hs x ((x + y) / 2 + K * T)
              (ContinuousMap.const NNReal 0)‖ < ρ ∧
            ‖bridgeSuffix (c := s) p -
            brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
              ((x + y) / 2 + K * T) y (ContinuousMap.const NNReal 0)‖ < ρ} := by
  -- The scalar mass is uniform over duration and endpoint heights.
  obtain ⟨q, hq, hq1, hc⟩ := ch_bridge_one_cut_corridor_mass_uniform U (K * U) ρ
    (1 / 4) (U / 4) (by linarith) (mul_nonneg hK (by linarith)) hρ
    (by norm_num) (by linarith)
  refine ⟨q, hq, hq1, ?_⟩
  intro T hT hTlo hThi x y
  dsimp only
  apply hc hT _ _ hThi x ((x + y) / 2 + K * T) y
  -- At the midpoint the displacement is K*T and the variance is T/4.
  · simp only [NNReal.coe_div, NNReal.coe_ofNat]
    have he : (T : ℝ) / 2 / T = 1 / 2 := by field_simp
    rw [he]
    have he2 : (x + y) / 2 + K * T - (x + 1 / 2 * (y - x)) = K * T := by ring
    rw [he2, abs_of_nonneg (mul_nonneg hK hT.le)]
    exact mul_le_mul_of_nonneg_left hThi hK
  · simp only [NNReal.coe_div, NNReal.coe_ofNat]
    have he : (T : ℝ) / 2 * ((T : ℝ) - T / 2) / T = T / 4 := by field_simp; all_goals ring
    rw [he]; linarith
  · simp only [NNReal.coe_div, NNReal.coe_ofNat]
    have he : (T : ℝ) / 2 * ((T : ℝ) - T / 2) / T = T / 4 := by field_simp; all_goals ring
    rw [he]; linarith


-- A norm bound on each physical half gives a pointwise bound about the tent.
private theorem midpoint_tube_pointwise {T : NNReal} (hT : (0 : ℝ) < T)
    (K ρ x y : ℝ) (p : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hp : let s : NNReal := T / 2
      let hs : (0 : ℝ) < s := by change 0 < (T : ℝ) / 2; linarith
      let hst : s < T := by change (T : ℝ) / 2 < T; linarith
      ‖prefixPath hst.le p - brownianBridgePath hs x ((x+y)/2+K*T)
        (ContinuousMap.const NNReal 0)‖ < ρ ∧
      ‖bridgeSuffix (c := s) p - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
        ((x+y)/2+K*T) y (ContinuousMap.const NNReal 0)‖ < ρ) :
    ∀ t : Icc (0 : ℝ) (T : ℝ),
      |p t - (x + (t : ℝ) / T * (y-x) + 2*K*min (t : ℝ) ((T : ℝ)-t))| < ρ := by
  intro t
  let s : NNReal := T / 2
  have hs : (0 : ℝ) < s := by dsimp [s]; change 0 < (T : ℝ) / 2; linarith
  have hst : s < T := by dsimp [s]; change (T : ℝ) / 2 < T; linarith
  have hsval : (s : ℝ) = (T : ℝ) / 2 := rfl
  by_cases ht : (t : ℝ) ≤ s
  · let u : Icc (0 : ℝ) (s : ℝ) := ⟨t, t.2.1, ht⟩
    have hb := (ContinuousMap.norm_coe_le_norm
      (prefixPath hst.le p - brownianBridgePath hs x ((x+y)/2+K*T)
        (ContinuousMap.const NNReal 0)) u).trans_lt hp.1
    have he : (prefixPath hst.le p - brownianBridgePath hs x ((x+y)/2+K*T)
        (ContinuousMap.const NNReal 0)) u =
        p t - (x + (t : ℝ) / T * (y-x) + 2*K*min (t : ℝ) ((T : ℝ)-t)) := by
      simp only [ContinuousMap.sub_apply, prefixPath, brownianBridgePath,
        ContinuousMap.coe_mk, ContinuousMap.const, sub_zero, mul_zero]
      rw [min_eq_left (by rw [hsval] at ht; linarith)]
      dsimp [u]
      rw [hsval]
      field_simp
      all_goals ring
    rw [he, Real.norm_eq_abs] at hb
    exact hb
  · have ht' : (s : ℝ) ≤ t := le_of_not_ge ht
    let u : Icc (s : ℝ) (T : ℝ) := ⟨t, ht', t.2.2⟩
    have hb := (ContinuousMap.norm_coe_le_norm
      (bridgeSuffix (c := s) p - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
        ((x+y)/2+K*T) y (ContinuousMap.const NNReal 0)) u).trans_lt hp.2
    have he : (bridgeSuffix (c := s) p - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
        ((x+y)/2+K*T) y (ContinuousMap.const NNReal 0)) u =
        p t - (x + (t : ℝ) / T * (y-x) + 2*K*min (t : ℝ) ((T : ℝ)-t)) := by
      simp only [ContinuousMap.sub_apply, bridgeSuffix, brownianBridgePath,
        ContinuousMap.coe_mk, ContinuousMap.const, sub_zero, mul_zero]
      rw [min_eq_right (by rw [hsval] at ht'; linarith)]
      dsimp [u]
      rw [hsval]
      field_simp
      all_goals ring
    rw [he, Real.norm_eq_abs] at hb
    exact hb


/-- Guarded central corridor bound for the Corwin–Hammond Lemma 5.16
application. Fixed endpoint gaps and headroom give a uniform lower bound for
the literal strict order and floor event. Every row uses the common midpoint
tent. The printed close and non-close cases choose centers row by row.
`ch_central_midpoint_corridor_mass_uniform` supplies the scalar mass. -/
theorem ch_central_bridge_headroom (n : ℕ) (K U d h : ℝ)
    (hK : 0 ≤ K) (hU : 1 ≤ U) (hd : 0 < d) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : NNReal} (hT : (0 : ℝ) < T)
      (_hTlo : 1 ≤ (T : ℝ)) (_hThi : (T : ℝ) ≤ U)
      (x y : Fin (n+1) → ℝ)
      (_hx : ∀ i : Fin n, d ≤ x i.succ - x i.castSucc)
      (_hy : ∀ i : Fin n, d ≤ y i.succ - y i.castSucc)
      (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
      (_hfL : ∀ t, f t ≤ x 0 - h + K * (t : ℝ))
      (_hfR : ∀ t, f t ≤ y 0 - h + K * ((T : ℝ) - t)),
      c ≤ (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).real
        {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ t, f t < P 0 t} := by
  classical
  let ρ := min (h / 2) (d / 4)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρh : ρ ≤ h / 2 := min_le_left _ _
  have hρd : ρ ≤ d / 4 := min_le_right _ _
  obtain ⟨q, hq, hq1, hc⟩ := ch_central_midpoint_corridor_mass_uniform U K ρ hU hK hρ
  refine ⟨(q ^ (n+1)).toReal, ENNReal.toReal_pos (pow_ne_zero _ hq.ne') (ne_top_of_le_ne_top
    ENNReal.one_ne_top (pow_le_one₀ (by positivity) hq1)), ?_⟩
  intro T hT hTlo hThi x y hx hy f hfL hfR
  let E := C(Icc (0 : ℝ) (T : ℝ), ℝ)
  let μ (i : Fin (n+1)) : Measure E := brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw
  let s : NNReal := T / 2
  have hs : (0 : ℝ) < s := by dsimp [s]; change 0 < (T : ℝ) / 2; linarith
  have hst : s < T := by dsimp [s]; change (T : ℝ) / 2 < T; linarith
  let A (i : Fin (n+1)) : Set E := {p |
    ‖prefixPath hst.le p - brownianBridgePath hs (x i) ((x i+y i)/2+K*T)
      (ContinuousMap.const NNReal 0)‖ < ρ ∧
    ‖bridgeSuffix (c := s) p - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
      ((x i+y i)/2+K*T) (y i) (ContinuousMap.const NNReal 0)‖ < ρ}
  have hrow (i : Fin (n+1)) : q ≤ μ i (A i) := hc hT hTlo hThi (x i) (y i)
  let B : Set (Fin (n+1) → E) :=
    {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ t, f t < P 0 t}
  -- The common tent preserves the interpolated endpoint gaps.
  have hsub : univ.pi A ⊆ B := by
    intro P hP
    have htube (i : Fin (n+1)) (t : Icc (0 : ℝ) (T : ℝ)) :
        |P i t - (x i + (t : ℝ) / T * (y i-x i) +
          2*K*min (t : ℝ) ((T : ℝ)-t))| < ρ :=
      midpoint_tube_pointwise hT K ρ (x i) (y i) (P i) (hP i (mem_univ i)) t
    have hw (t : Icc (0 : ℝ) (T : ℝ)) : 0 ≤ (t : ℝ) / T ∧ (t : ℝ) / T ≤ 1 :=
      ⟨div_nonneg t.2.1 hT.le, (div_le_one hT).2 t.2.2⟩
    constructor
    · intro t
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hi := abs_lt.mp (htube i.castSucc t)
      have hj := abs_lt.mp (htube i.succ t)
      have hgap1 := mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr (hw t).2)
      have hgap2 := mul_le_mul_of_nonneg_left (hy i) (hw t).1
      nlinarith
    · intro t
      have ht := abs_lt.mp (htube 0 t)
      have hclear := ch_central_tent_clearance hT hK t.2.1 t.2.2 (hfL t) (hfR t)
      linarith
  -- Independence multiplies the scalar masses, then monotonicity reaches B.
  have hmass : q ^ (n+1) ≤ (Measure.pi μ) B := by
    calc
      _ = ∏ _i : Fin (n+1), q := by simp
      _ ≤ ∏ i, μ i (A i) := Finset.prod_le_prod fun i _ => hrow i
      _ = (Measure.pi μ) (univ.pi A) := (Measure.pi_pi _ _).symm
      _ ≤ (Measure.pi μ) B := measure_mono hsub
  change (q ^ (n+1)).toReal ≤ ((Measure.pi μ) B).toReal
  exact ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) B) hmass

end PathLaws.DL
