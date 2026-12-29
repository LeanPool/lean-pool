/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Core
import LeanPool.FPPFluctuations.Curvature.Upper.Pair.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Geometry
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Grid
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Marginal
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper.Restriction
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large positive deviations at a failed planar record

The proof of pl:965–966 combines the pair estimate on rounded chords with the
finite-grid bound of pl:954–962 for a bounded number of independence classes.
The chord independence and covering arguments follow the lattice SC-5 proof.
-/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem upperLarge_chord_indep {F : Measure ℝ≥0} [IsProbabilityMeasure F]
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

private theorem upperLarge_chord_cover (F : Measure ℝ≥0) (α a c : ℝ) (μ : PtNorm 1)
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

private theorem upperLarge_x_le_mul {C ε n x q A Q : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hn : 1 ≤ n) (hx : 0 < x) (hA : 3 * C * (1 / ε + 1) ≤ q * A)
    (hlo : q * A * x ≤ Q)
    (hhi : Q ≤ C * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x)) :
    x ≤ ε * n := by
  have hn₀ := zero_lt_one.trans_le hn
  have hlog : Real.log (2 + n) ≤ 4 * n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + n by positivity)
    linarith only [h, hn]
  have h₁ : Real.sqrt (n * Real.log (2 + n)) ≤ 2 * n := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * n by positivity)]
    exact Real.sqrt_le_sqrt (by
      nlinarith only [mul_le_mul_of_nonneg_left hlog hn₀.le])
  have h₂ : Real.sqrt (n * x) ≤ n + x := by
    rw [← Real.sqrt_sq (show 0 ≤ n + x by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg n, sq_nonneg x, mul_nonneg hn₀.le hx.le])
  have hupper : Q ≤ 3 * C * (n + x) := calc
    _ ≤ C * (2 * n + (n + x) + x) :=
      hhi.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) le_rfl) hC.le)
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le hx.le]
  by_contra! h
  have hnx : n < x / ε := (lt_div_iff₀ hε).mpr (by simpa only [mul_comm n ε] using h)
  have hlt : Q < 3 * C * (1 / ε + 1) * x := calc
    _ ≤ 3 * C * (n + x) := hupper
    _ < 3 * C * (x / ε + x) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hnx le_rfl) (by positivity)
    _ = _ := by ring
  exact hlt.not_ge ((mul_le_mul_of_nonneg_right hA hx.le).trans hlo)

private theorem upperLarge_threshold_le {ρ C n k s Q w j t b u : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hC : 0 < C) (hk : 2 ≤ k) (hn : 4 ≤ n / k)
    (hs : 1 ≤ s) (hsk : s ≤ n / k + 1) (hQ : 0 < Q)
    (hw : 3 * (k ^ ρ) ^ 2 ≤ w) (hj : |j - t * s| ≤ 3)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbC : C * (2 ^ ρ + 1) * b ≤ 1) (hu : 0 ≤ u) :
    let m := min (k ^ ρ * u) (Real.sqrt (k ^ ρ * u))
    C * max (b * m) ((b * m) ^ 2) * scPairWeight ρ (s / n) ((j - t * s) / w) * Q ≤ u * Q := by
  intro m
  have hk₀ : 0 < k := by linarith only [hk]
  have hn₀ : 0 < n := by
    have h := (le_div_iff₀ hk₀).mp hn
    linarith only [h, hk]
  have hs₀ : 0 ≤ s / n := div_nonneg (by linarith only [hs]) hn₀.le
  have hks : s / n ≤ 2 / k := by
    rw [div_le_div_iff₀ hn₀ hk₀]
    have hn' := (le_div_iff₀ hk₀).mp hn
    have h := mul_le_mul_of_nonneg_right hsk hk₀.le
    rw [add_mul, div_mul_cancel₀ _ hk₀.ne', one_mul] at h
    linarith only [hn', h, hk]
  have hsn : s / n ≤ 1 := hks.trans ((div_le_one hk₀).mpr hk)
  have hexp : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hm₁ : max 1 ((s / n) ^ ((1 - ρ) / 4)) = 1 :=
    max_eq_left (Real.rpow_le_one hs₀ hsn hexp)
  have hkρ : 0 < k ^ ρ := Real.rpow_pos_of_pos hk₀ _
  have hw₀ : 0 < w := (show 0 < 3 * (k ^ ρ) ^ 2 by positivity).trans_le hw
  have hround : Real.sqrt |(j - t * s) / w| ≤ 1 / k ^ ρ := by
    rw [← Real.sqrt_sq (show 0 ≤ 1 / k ^ ρ by positivity)]
    apply Real.sqrt_le_sqrt
    rw [abs_div, abs_of_pos hw₀, div_pow, one_pow, div_le_div_iff₀ hw₀ (by positivity),
      one_mul]
    exact (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans hw
  have hW : scPairWeight ρ (s / n) ((j - t * s) / w) ≤ (2 ^ ρ + 1) / k ^ ρ := by
    simp only [scPairWeight, scTimeFactor, ite_eq_left hsn, hm₁, one_mul, add_div]
    refine add_le_add ?_ hround
    rw [← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hk₀.le]
    exact Real.rpow_le_rpow hs₀ hks hρ.le
  let r := k ^ ρ * u
  have hr : 0 ≤ r := mul_nonneg hkρ.le hu
  have hm : 0 ≤ m := le_min hr (Real.sqrt_nonneg _)
  have hbm : max (b * m) ((b * m) ^ 2) ≤ b * r := by
    have hms : m ^ 2 ≤ r := by
      rw [← Real.sq_sqrt hr]
      exact pow_le_pow_left₀ hm (min_le_right _ _) _
    have hb' : (b * m) ^ 2 ≤ b * m ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hb₁ hb.le])
        (sq_nonneg _)
    exact max_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)
      (hb'.trans (mul_le_mul_of_nonneg_left hms hb.le))
  calc
    _ ≤ C * max (b * m) ((b * m) ^ 2) * ((2 ^ ρ + 1) / k ^ ρ) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hQ.le
    _ ≤ C * (b * r) * ((2 ^ ρ + 1) / k ^ ρ) * Q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm hC.le) (by positivity)) hQ.le
    _ = (C * (2 ^ ρ + 1) * b) * (u * Q) := by dsimp [r]; field_simp
    _ ≤ u * Q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbC (mul_nonneg hu hQ.le)

/-- Upper deviation step of u:bounded (pl:965–966). -/
theorem upper_large_upperDeviation (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
      UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
        ENNReal.ofReal (Real.exp (-x)) <
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)} ≤
          ENNReal.ofReal (Real.exp (-x) / 2) := by
  classical
  have hW := hF.assumptionW
  obtain ⟨α, a, c, hconc⟩ := exists_concHyp_of_kestenEstimate hW (kestenEstimate le_rfl F hW.2)
  have hcP := hconc P hP
  obtain ⟨C, hC, hpair⟩ := measure_pair_error_gt_le F hF P hP μ hμ ρ hρ hρ' 3 1 one_pos
  obtain ⟨q, B₀, hq, hB₀, hscales⟩ := upper_failure_scales F hF P hP μ hμ ρ hρ hρ'
  let K := restrictFactor F α a c
  let J := 12 * K + 2
  have hJ : 0 < J := by dsimp [J]; omega
  let B : ℝ := C * (2 ^ ρ + 1)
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
  -- The first bound keeps the chords long enough to round. The second keeps
  -- the grid tail parameter below the exponent of the restriction error.
  let η := κ / (2 * k * b * ((k : ℝ) ^ ρ * d))
  let ε : ℝ := min (1 / (4 * (k : ℝ))) η
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let R : ℝ := (k : ℝ) * (3 * μ.val (pt2 0 1))
  -- A large record amplitude enforces the ratio bound and absorbs rounding.
  let A₁ := max 1
    (max (3 * B₀ * (1 / ε + 1) / q) (max (8 * R / q) (3 * ((k : ℝ) ^ ρ) ^ 2 / q ^ 2)))
  have hA₁ : 1 ≤ A₁ := le_max_left _ _
  have hX₀ : 1 ≤ X₀ := hXg.trans (le_max_left _ _)
  refine ⟨X₀, A₁, hX₀, hA₁, ?_⟩
  intro n A hn hA' hreg y hy x hx hfail
  let t := (y : ℝ) / n
  let z := A * x
  let Q := envelopeB μ ρ z n t
  let w := scWidth μ n t Q
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have ht : |t| ≤ 1 := by
    change |(y : ℝ) / n| ≤ 1
    rwa [abs_div, abs_of_pos hn₀, div_le_one hn₀]
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  have hx₁ := hX₀.trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hA := hA₁.trans hA'
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx₁
  have hxz : x ≤ z := le_mul_of_one_le_left hx₀.le hA
  obtain ⟨hupper, hQ, hqw, hwidth, _⟩ := hscales n z x y hn hz hx₁ hxz hy hfail
  have hQ₀ : 0 < Q := (show 0 < q * z ^ 2 * (n : ℝ) ^ ρ by positivity).trans_le hQ
  have hAzx : q * A * x ≤ Q := calc
    _ = q * z := mul_assoc _ _ _
    _ ≤ q * z ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide : 2 ≠ 0)) hq.le
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn₁ hρ.le)).trans hQ
  have hAq : q * A ≤ Q := (le_mul_of_one_le_right (by positivity) hx₁).trans hAzx
  have hxe : x ≤ ε * (n : ℝ) := upperLarge_x_le_mul hB₀ hε hn₁ hx₀
    (by
      have hh := (div_le_iff₀ hq).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hA'))
      simpa only [mul_comm A q] using hh) hAzx hupper
  have hnk : 4 ≤ (n : ℝ) / k := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (1 / (4 * (k : ℝ))) η) hn₀.le
    have h := hx₁.trans (hxe.trans hh)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ)), one_mul] at h
    exact (le_div_iff₀ hk₀).mpr h
  have hR : R ≤ Q / 8 := by
    have hh := (div_le_iff₀ hq).mp ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hA')))
    rw [mul_comm A q] at hh
    linarith only [hh, hAq]
  have hw : 3 * ((k : ℝ) ^ ρ) ^ 2 ≤ w := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hq)).mp ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hA')))
    calc
      _ ≤ A * q ^ 2 := hh
      _ = q * (q * A) := by ring
      _ ≤ q * Q := mul_le_mul_of_nonneg_left hAq hq.le
      _ ≤ w := hqw
  have hprofile := upperTailProfile_of_upperRecordTail P μ hρ hρ' hA hx₁ hreg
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
    scLargeUpper_l1Dist_bounds n k y i hnk ht₂
  have hind := upperLarge_chord_indep hP α a c n k y hnk ht₂ hJ rfl Q centre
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
      have hxe' : x ≤ η * (n : ℝ) :=
        hxe.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀.le)
      have hcoef := mul_le_mul_of_nonneg_right hxe' (show 0 ≤ b * ((k : ℝ) ^ ρ * d) by positivity)
      have hcancel : η * (n : ℝ) * (b * ((k : ℝ) ^ ρ * d)) = κ * ((n : ℝ) / k / 2) := by
        dsimp [η]
        field_simp
      rw [hcancel] at hcoef
      have hbound := mul_le_mul_of_nonneg_left (hL i).1 hκ.le
      calc
        v ≤ b * x * ((k : ℝ) ^ ρ * d) := hmul
        _ = x * (b * ((k : ℝ) ^ ρ * d)) := by ring
        _ ≤ κ * ((n : ℝ) / k / 2) := hcoef
        _ ≤ κ * (L i : ℝ) := hbound
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ.le
    obtain ⟨hs, _, hsn, hj, hj'⟩ := scLargeUpper_step_bounds n k y i hnk ht₂
    have hpair' := hpair n z x t hn hz hx₁ ht hprofile hwidth (p i) (s i) (j i) hs hj v hv
    have hcomp := upperLarge_threshold_le hρ hρ' hC (by exact_mod_cast hk) hnk
      (by exact_mod_cast hs) hsn hQ₀ hw hj' hb hb₁ hbB (hδ.le.trans hu)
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
  exact upperLarge_chord_cover F α a c μ n k y (by omega) hnk ht₂ hQ₀ hR

end FPPCurvature
