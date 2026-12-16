/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Bounds
import LeanPool.FPPFluctuations.Lattice.ScExtend
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Simultaneous lower bounds for the two orientations of a near cut. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem grid_distance {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    |y - θ * (⌊y / θ⌋ : ℝ)| ≤ θ := by
  apply abs_le.mpr
  have h₁ := Int.floor_le (y / θ)
  have h₂ := Int.lt_floor_add_one (y / θ)
  have h₁' := (le_div_iff₀ hθ).1 h₁
  have h₂' := (div_lt_iff₀ hθ).1 h₂
  constructor <;> linarith only [h₁', h₂', hθ,
    show (↑⌊y / θ⌋ + 1) * θ = θ * ↑⌊y / θ⌋ + θ by ring,
    mul_comm θ (⌊y / θ⌋ : ℝ)]

private theorem grid_mem {θ y T : ℝ} (hθ : 0 < θ) (hy : |y| ≤ T) {M : ℕ}
    (hM : (T + θ) / θ ≤ M) :
    ⌊y / θ⌋ ∈ Finset.Icc (-(M : ℤ)) M := by
  have hh : |θ * (⌊y / θ⌋ : ℝ)| ≤ T + θ := calc
    _ ≤ |y| + |y - θ * (⌊y / θ⌋ : ℝ)| := by
      simpa only [sub_sub_cancel] using abs_sub y (y - θ * (⌊y / θ⌋ : ℝ))
    _ ≤ _ := add_le_add hy (grid_distance hθ y)
  rw [abs_mul, abs_of_pos hθ, mul_comm] at hh
  have hh' := ((le_div_iff₀ hθ).2 hh).trans hM
  rw [Finset.mem_Icc]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hh'
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem near_cut_drift (μ : PtNorm 1) {ρ C R D : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (hC : 0 < C) (hR : 1 ≤ R) (hD : 0 < D) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {r y u Q θ x : ℝ}, 1 ≤ r → r ≤ R → T ≤ |y| →
      0 < u → 1 ≤ Q → θ ≤ 1 → 1 ≤ x →
      ∀ t : ℝ, 0 < secondDiff μ t u →
        let v := |y| ^ (1 / 8 : ℝ)
        D < r * reducedSlopeCost μ t u (y / r) - C * θ -
          C * max (v / x) ((v / x) ^ 2) * (1 + scPairWeight ρ r y) - C / Q := by
  let K := 2 * R + 2 * C + C * (1 + 2 * R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (K + D + 1))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro r y u Q θ x hr hrR hy hu hQ hθ' hx t hdiff v
  let s := |y|
  have hs : 1 ≤ s := (le_max_left 1 T).trans hy
  have hs₀ : 0 ≤ s := abs_nonneg _
  have hs' := hT s ((le_max_right 1 T).trans hy)
  have hv : 1 ≤ v := Real.one_le_rpow hs (by norm_num)
  have hvx : v / x ≤ v := (div_le_iff₀ (zero_lt_one.trans_le hx)).2
    (le_mul_of_one_le_right (zero_le_one.trans hv) hx)
  have hvx₀ : 0 ≤ v / x := div_nonneg (zero_le_one.trans hv) (zero_le_one.trans hx)
  have hv2 : v ^ 2 = s ^ (1 / 4 : ℝ) := by
    change (s ^ (1 / 8 : ℝ)) ^ 2 = _
    rw [← Real.rpow_two, ← Real.rpow_mul hs₀]
    norm_num
  have hmax : max (v / x) ((v / x) ^ 2) ≤ s ^ (1 / 4 : ℝ) := by
    rw [← hv2]
    refine max_le (hvx.trans ?_) (pow_le_pow_left₀ hvx₀ hvx 2)
    nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hv) (zero_le_one.trans hv)]
  have hrpow {b : ℝ} (hb : b ≤ 1) : r ^ b ≤ R := calc
    _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hb
    _ = r := Real.rpow_one _
    _ ≤ _ := hrR
  have htime : scTimeFactor ρ r ≤ R := by
    unfold scTimeFactor
    split <;> apply hrpow <;> linarith only [hρ, hρ']
  have hweight : 1 + scPairWeight ρ r y ≤ (1 + 2 * R) * Real.sqrt s := by
    have hm : max 1 (r ^ ((1 - ρ) / 4)) ≤ R :=
      max_le hR (hrpow (by linarith only [hρ]))
    have hsq : 1 ≤ Real.sqrt s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
    have hmul := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg s)
    have hmul' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + R by linarith only [hR])
    unfold scPairWeight
    change 1 + (scTimeFactor ρ r + max 1 (r ^ ((1 - ρ) / 4)) * Real.sqrt s) ≤ _
    linarith only [htime, hmul, hmul', show (1 + 2 * R) * Real.sqrt s =
      (1 + R) * Real.sqrt s + R * Real.sqrt s by ring]
  have hweight₀ : 0 ≤ 1 + scPairWeight ρ r y := by
    unfold scPairWeight scTimeFactor
    split <;> positivity
  have hs34 : 1 ≤ s ^ (3 / 4 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have herr : C * max (v / x) ((v / x) ^ 2) * (1 + scPairWeight ρ r y) ≤
      C * (1 + 2 * R) * s ^ (3 / 4 : ℝ) := calc
    _ ≤ C * s ^ (1 / 4 : ℝ) * ((1 + 2 * R) * Real.sqrt s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmax hC.le) hweight hweight₀ (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        show C * s ^ (1 / 4 : ℝ) * ((1 + 2 * R) * s ^ (2⁻¹ : ℝ)) =
          C * (1 + 2 * R) * (s ^ (1 / 4 : ℝ) * s ^ (2⁻¹ : ℝ)) by ring,
        ← Real.rpow_add (zero_lt_one.trans_le hs)]
      norm_num
  have hshape := (reducedSlopeCost_bounds μ hu hdiff).2.2.2.2.2 (y / r)
  have hrp := zero_lt_one.trans_le hr
  have hshape' : s - 2 * R ≤ r * reducedSlopeCost μ t u (y / r) := by
    have hh := mul_le_mul_of_nonneg_left hshape hrp.le
    rw [abs_div, abs_of_pos hrp, mul_sub, mul_comm r (|y| / r), div_mul_cancel₀ _ hrp.ne'] at hh
    linarith only [hh, hrR]
  have hCθ := mul_le_mul_of_nonneg_left hθ' hC.le
  have hCQ : C / Q ≤ C := (div_le_iff₀ (zero_lt_one.trans_le hQ)).2
    (le_mul_of_one_le_right hC.le hQ)
  have hKs : 2 * R + 2 * C ≤ (2 * R + 2 * C) * s ^ (3 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hs34
  have hsMul : s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hs)]
    norm_num
  have hdom := mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hs₀ (3 / 4))
  rw [hsMul] at hdom
  have hD' : D + 1 ≤ (D + 1) * s ^ (3 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hs34
  rw [show (K + D + 1) * s ^ (3 / 4 : ℝ) =
    (2 * R + 2 * C) * s ^ (3 / 4 : ℝ) +
    C * (1 + 2 * R) * s ^ (3 / 4 : ℝ) + (D + 1) * s ^ (3 / 4 : ℝ) by dsimp [K]; ring] at hdom
  linarith only [hdom, hD', hKs, hshape', hCθ, hCQ, herr]


private theorem near_scaled_cut_geometry {H B T V θ n w r₀ l u p p₀ z₀ : ℝ}
    {j : ℤ} (rev : Bool) (hB : 0 ≤ B) (hT : 1 ≤ T) (hV : 0 ≤ V)
    (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (hθ₁ : θ ≤ 1) (hnpos : 0 < n) (hwpos : 0 < w)
    (hw₂ : w ≤ (1 / (8 * (B + 2))) * n)
    (hr₀ : 0 ≤ r₀) (hr₀' : r₀ ≤ H) (hrl : 0 ≤ l) (hrl' : l ≤ H)
    (ho : if rev then l ≤ r₀ else r₀ ≤ l) (hi : |p₀| ≤ B)
    (hk : 2 * (B + θ + T + V + 1) < |z₀|) (hqabs : |z₀| ≤ (n / 8) / w)
    (hrd : |l - u| ≤ θ) (hpd : |p₀ - p| ≤ θ) (hjd : |z₀ - θ * (j : ℝ)| ≤ θ) :
    let R := H + 3
    let q := θ * (j : ℝ)
    let r₁ := if rev then u else r₀
    let r₂ := if rev then r₀ else u
    let y₁ := if rev then q else p
    let y₂ := if rev then p else q
    let r := r₂ - r₁ + 2
    let s := |y₂ - y₁|
    (1 ≤ r ∧ r ≤ R) ∧ T ≤ s ∧ V ≤ s ∧ (θ / 2) * |(j : ℝ)| ≤ s ∧
      0 < |(j : ℝ)| ∧ |(w / n) * ((y₂ - y₁) / r)| ≤ 1 / 2 := by
  intro R q r₁ r₂ y₁ y₂ r s
  let L := 2 * (B + θ + T + V + 1)
  have hr : 1 ≤ r ∧ r ≤ R := by
    have hdist := abs_le.mp hrd
    cases rev
    · change r₀ ≤ l at ho
      change 1 ≤ u - r₀ + 2 ∧ u - r₀ + 2 ≤ R
      dsimp only [R]
      constructor <;> linarith only [hdist.1, hdist.2, hθ', ho, hr₀, hrl']
    · change l ≤ r₀ at ho
      change 1 ≤ r₀ - u + 2 ∧ r₀ - u + 2 ≤ R
      dsimp only [R]
      constructor <;> linarith only [hdist.1, hdist.2, hθ', ho, hr₀', hrl]
  have hsp : s = |q - p| := by
    cases rev
    · rfl
    · exact abs_sub_comm _ _
  have hpy : |p| ≤ B + θ := by
    have hh := abs_sub (p₀) (p₀ - p)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add hi hpd)
  have hjlower : L - θ < |q| := by
    have hh := abs_sub (z₀ - q) (-q)
    rw [sub_neg_eq_add, sub_add_cancel, abs_neg] at hh
    linarith only [hh, hk, hjd]
  have hslow : |q| - (B + θ) ≤ s :=
    (sub_le_sub_left hpy _).trans (hsp.symm ▸ abs_sub_abs_le_abs_sub _ _)
  have hsT : T ≤ s := by dsimp only [L] at hjlower; linarith only [hslow, hjlower, hB, hT, hV]
  have hsV : V ≤ s := by dsimp only [L] at hjlower; linarith only [hslow, hjlower, hB, hT, hV]
  have hsj : (θ / 2) * |(j : ℝ)| ≤ s := by
    have hhalf : |q| / 2 ≤ s := by
      dsimp only [L] at hjlower
      linarith only [hslow, hjlower, hT, hV, hθ₁]
    dsimp only [q] at hhalf
    rw [abs_mul, abs_of_pos hθ] at hhalf
    convert hhalf using 1
    ring
  have hjpos : 0 < |(j : ℝ)| := by
    have hpos : 0 < |q| := by dsimp only [L] at hjlower; linarith only [hjlower, hB, hT,
    hV, hθ]
    dsimp only [q] at hpos
    rw [abs_mul, abs_of_pos hθ] at hpos
    exact pos_of_mul_pos_right hpos hθ.le
  have hsu : s ≤ (n / 8) / w + (B + 2 * θ) := calc
    s ≤ |q| + |p| := hsp ▸ abs_sub _ _
    _ ≤ _ := by
      have hh := abs_sub (z₀) (z₀ - q)
      rw [sub_sub_cancel] at hh
      linarith only [hh, hqabs, hjd, hpy]
  have hwsmall : (w / n) * (B + 2 * θ) ≤ 1 / 8 := calc
    _ ≤ (1 / (8 * (B + 2))) * (B + 2) := by
      exact mul_le_mul ((div_le_iff₀ hnpos).2 hw₂) (by linarith only [hθ₁])
        (by positivity) (by positivity)
    _ = _ := by field_simp
  have hrs : |(w / n) * ((y₂ - y₁) / r)| ≤ 1 / 2 := by
    have hrpos := zero_lt_one.trans_le hr.1
    rw [abs_mul, abs_of_pos (div_pos hwpos hnpos), abs_div, abs_of_pos hrpos]
    change (w / n) * (s / r) ≤ _
    have hh : s / r ≤ s := (div_le_iff₀ hrpos).2 (le_mul_of_one_le_right (abs_nonneg _) hr.1)
    have hmul := mul_le_mul_of_nonneg_left (hh.trans hsu) (div_nonneg hwpos.le hnpos.le)
    rw [mul_add, show (w / n) * (n / 8 / w) = 1 / 8 by field_simp] at hmul
    linarith only [hmul, hwsmall]
  exact ⟨hr, hsT, hsV, hsj, hjpos, hrs⟩

/-- For a cut within physical residual (n/8), a fixed transverse radius
controls every reduced-cost segment from an endpoint window. -/
theorem sc_tight_loc_near (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (H B D η : ℝ)
    (hH : 0 < H) (hB : 0 < B) (hD : 0 < D) (hη : 0 < η) :
    ∃ (L e₀ : ℝ) (n₀ : ℕ), 0 < L ∧ 0 < e₀ ∧ 2 ≤ n₀ ∧
      ∀ (c : ScStripFrame) (A x : ℝ), n₀ ≤ c.n → 1 ≤ A → 1 ≤ x → |c.t| ≤ 2 →
        ScRecordTail P μ ρ c.n A → c.Q = envelopeB μ ρ (A * x) c.n c.t →
        c.width μ ≤ e₀ * c.n →
      ∀ (o : Vertex 1) (a : ℤ), 0 ≤ a → (a : ℝ) ≤ H * c.n → ∀ rev : Bool,
      P {ω | ∃ i l k : ℤ, 0 ≤ l ∧ (l : ℝ) ≤ H * c.n ∧
        (if rev then l ≤ a else a ≤ l) ∧
        |scCoordY c.t (c.width μ) (vtx a i)| ≤ B ∧
        L < |scCoordY c.t (c.width μ) (vtx l k)| ∧
        |(k : ℝ) - c.t * l| ≤ c.n / 8 ∧
        (if rev then c.reduced μ (o + vtx l k) (o + vtx a i)
          (passageTime ω (o + vtx l k) (o + vtx a i) : ℝ)
        else c.reduced μ (o + vtx a i) (o + vtx l k)
          (passageTime ω (o + vtx a i) (o + vtx l k) : ℝ)) ≤ D} ≤ ENNReal.ofReal η := by
  obtain ⟨C, θ₀, hC, hθ₀, hext⟩ :=
    sc_extend_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' 1 one_pos
  let θ := min θ₀ (1 / 4)
  have hθ : 0 < θ := lt_min hθ₀ (by norm_num)
  have hθ' : θ ≤ 1 / 4 := min_le_right _ _
  have hθ₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  obtain ⟨n₁, e₁, hn₁, he₁, htail⟩ := hext θ 1 hθ (min_le_left _ _) one_pos le_rfl
  obtain ⟨c₀, hc₀, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hρ).const_mul_atTop hc₀).eventually_ge_atTop (1 : ℝ))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge U
  let e₀ := min e₁ (1 / (8 * (B + 2)))
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  let R := H + 3
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [hH]
  obtain ⟨T, hT, hdrift⟩ := near_cut_drift μ hρ hρ' hC hR hD
  obtain ⟨M, hM⟩ := exists_nat_ge ((max H B + θ) / θ)
  let I := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  let g (j : ℤ) := 1 / |(j : ℝ)| ^ (2 : ℝ)
  have hg (j : ℤ) : 0 ≤ g j := by dsimp [g]; positivity
  let G := ∑' j, g j
  have hG : 0 ≤ G := tsum_nonneg hg
  let β := η / ((I.card + 1) * (G + 1))
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨V, hV, hExp⟩ := sc_tight_loc_exp_rpow_small (β * (θ / 2) ^ 2 / C) (by positivity)
  let L := 2 * (B + θ + T + V + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, e₀, max n₁ n₂, hL, he₀, hn₁.trans (le_max_left _ _), ?_⟩
  intro c A x hn hA hx ht hreg hQeq hw o a ha haH rev
  let n : ℝ := c.n
  let w := c.width μ
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast (zero_lt_one.trans_le c.hn)
  have hw₁ : w ≤ e₁ * n := hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le)
  have hw₂ : w ≤ (1 / (8 * (B + 2))) * n :=
    hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnpos.le)
  obtain ⟨hwpos, hweq⟩ := scWidth_spec μ hnpos c.hQ c.t
  have hdiff : 0 < secondDiff μ c.t (w / n) := by
    have hh : 0 < n * secondDiff μ c.t (w / n) := hweq.symm ▸ c.hQ
    exact pos_of_mul_pos_right hh hnpos.le
  have hz : 1 ≤ A * x := one_le_mul_of_one_le_of_one_le hA hx
  have hQ : 1 ≤ c.Q := calc
    _ ≤ c₀ * n ^ ρ := hU _ (hn₂.trans (by
      dsimp only [n]; exact_mod_cast (le_max_right n₁ n₂ |>.trans hn)))
    _ ≤ c₀ * (A * x) ^ 2 * n ^ ρ := by
      have hh := one_le_pow₀ hz (n := 2)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh hc₀.le) (Real.rpow_nonneg hnpos.le ρ)
    _ ≤ _ := hQeq ▸ (hwidth c.n (A * x) c.t c.hn hz (ht.trans (by norm_num))).1
  let r₀ := (a : ℝ) / n
  let Z (l k : ℤ) := scCoordY c.t w (vtx l k)
  let Rcut (l : ℤ) := (l : ℝ) / n
  let re (m : ℤ) := θ * (m : ℝ)
  let Ycut (j : ℤ) := θ * (j : ℝ)
  let Gc (mp : ℤ × ℤ) (j i l k : ℤ) : Prop :=
    0 ≤ l ∧ (l : ℝ) ≤ H * n ∧ (if rev then l ≤ a else a ≤ l) ∧
      |Z a i| ≤ B ∧ L < |Z l k| ∧ |(k : ℝ) - c.t * l| ≤ n / 8 ∧
      mp.1 = ⌊Rcut l / θ⌋ ∧ mp.2 = ⌊Z a i / θ⌋ ∧ j = ⌊Z l k / θ⌋
  let E (mp : ℤ × ℤ) (j : ℤ) := {ω | ∃ i l k : ℤ, Gc mp j i l k ∧
    (if rev then c.reduced μ (o + vtx l k) (o + vtx a i)
      (passageTime ω (o + vtx l k) (o + vtx a i) : ℝ)
    else c.reduced μ (o + vtx a i) (o + vtx l k)
      (passageTime ω (o + vtx a i) (o + vtx l k) : ℝ)) ≤ D}
  have hE (mp : ℤ × ℤ) (j : ℤ) : P (E mp j) ≤ ENNReal.ofReal (β * g j) := by
    by_cases h : ∃ i l k, Gc mp j i l k
    · obtain ⟨i, l, k, hl, hlH, ho, hi, hk, hkn, hm, hp, hj⟩ := h
      let r₁ := if rev then re mp.1 else r₀
      let r₂ := if rev then r₀ else re mp.1
      let y₁ := if rev then Ycut j else re mp.2
      let y₂ := if rev then re mp.2 else Ycut j
      let r := r₂ - r₁ + 2
      let s := |y₂ - y₁|
      have hr₀ : 0 ≤ r₀ := by
        exact div_nonneg (by exact_mod_cast ha) hnpos.le
      have hr₀' : r₀ ≤ H := (div_le_iff₀ hnpos).2 haH
      have hrl : 0 ≤ Rcut l := div_nonneg (by exact_mod_cast hl) hnpos.le
      have hrl' : Rcut l ≤ H := (div_le_iff₀ hnpos).2 hlH
      have hrd : |Rcut l - re mp.1| ≤ θ := hm.symm ▸ grid_distance hθ (Rcut l)
      have hpd : |Z a i - re mp.2| ≤ θ := hp.symm ▸ grid_distance hθ (Z a i)
      have hjd : |Z l k - Ycut j| ≤ θ := hj.symm ▸ grid_distance hθ (Z l k)
      change 0 < w at hwpos
      have hqabs : |Z l k| ≤ (n / 8) / w := by
        simpa only [Z, scCoordY, vtx, abs_div, abs_of_pos hwpos] using
          div_le_div_of_nonneg_right hkn hwpos.le
      have horder : if rev then Rcut l ≤ r₀ else r₀ ≤ Rcut l := by
        cases rev
        · change a ≤ l at ho
          exact div_le_div_of_nonneg_right (by exact_mod_cast ho) hnpos.le
        · change l ≤ a at ho
          exact div_le_div_of_nonneg_right (by exact_mod_cast ho) hnpos.le
      obtain ⟨hr, hsT, hsV, hsj, hjpos, hrs⟩ :=
        near_scaled_cut_geometry rev hB.le hT (zero_le_one.trans hV) hθ hθ' hθ₁ hnpos hwpos hw₂
          hr₀ hr₀' hrl hrl' horder hi hk hqabs hrd hpd hjd
      have hτ : |c.t + (w / n) * ((y₂ - y₁) / r)| ≤ 5 / 2 :=
        (abs_add_le _ _).trans (by linarith only [ht, hrs])
      let v := s ^ (1 / 8 : ℝ)
      have hv : 1 ≤ v := Real.one_le_rpow (hT.trans hsT) (by norm_num)
      have hbad := hdrift hr.1 hr.2 hsT (div_pos hwpos hnpos) hQ hθ₁ hx c.t hdiff
      have hwext : scWidth μ c.n c.t (envelopeB μ ρ (A * x) c.n c.t) ≤ e₁ * c.n := by
        rw [← hQeq]
        exact hw₁
      have hh := htail c.n A x c.t 1 ((le_max_left n₁ n₂).trans hn) le_rfl le_rfl hA hx ht hreg
        hwext o r₁ y₁ r₂ y₂ (by simpa only [one_mul, mul_one, r] using hr.1)
        (by rw [← hQeq, mul_one]; exact hτ) v hv
      refine ((measure_mono ?_).trans hh).trans (ENNReal.ofReal_le_ofReal ?_)
      · rintro ω ⟨i', l', k', hgeom, hcost⟩
        obtain ⟨_, _, _, _, _, _, hm', hp', hj'⟩ := hgeom
        have hrd' : |Rcut l' - re mp.1| ≤ θ := hm'.symm ▸ grid_distance hθ (Rcut l')
        have hpd' : |Z a i' - re mp.2| ≤ θ := hp'.symm ▸ grid_distance hθ (Z a i')
        have hjd' : |Z l' k' - Ycut j| ≤ θ := hj'.symm ▸ grid_distance hθ (Z l' k')
        have ha' (j' : ℤ) : scCoordR n (o + vtx a j' - o) = r₀ := by
          rw [add_sub_cancel_left]; rfl
        have hal' : scCoordR n (o + vtx l' k' - o) = Rcut l' := by
          rw [add_sub_cancel_left]; rfl
        rw [← hQeq]
        have hgood : D < r * reducedSlopeCost μ c.t (w / n) ((y₂ - y₁) / r) -
            C * θ - C * max (v / x) ((v / x) ^ 2) * (1 + scPairWeight ρ r (y₂ - y₁)) - C / c.Q :=
          hbad
        cases rev
        · refine ⟨o + vtx a i', o + vtx l' k', ?_, ?_, ?_, ?_, ?_⟩
          · change |scCoordR n (o + vtx a i' - o) - r₀| ≤ θ * 1
            rw [ha', sub_self, abs_zero, mul_one]
            exact hθ.le
          · change |scCoordY c.t w (o + vtx a i' - o) - re mp.2| ≤ θ * 1
            rwa [add_sub_cancel_left, mul_one]
          · change |scCoordR n (o + vtx l' k' - o) - re mp.1| ≤ θ * 1
            rwa [hal', mul_one]
          · change |scCoordY c.t w (o + vtx l' k' - o) - Ycut j| ≤ θ * 1
            rwa [add_sub_cancel_left, mul_one]
          · change c.reduced μ (o + vtx a i') (o + vtx l' k') _ ≤ D at hcost
            simpa only [mul_one, Real.one_rpow, r, ScStripFrame.reduced, ScStripFrame.secant,
              ScStripFrame.width, w, n] using hcost.trans_lt hgood
        · refine ⟨o + vtx l' k', o + vtx a i', ?_, ?_, ?_, ?_, ?_⟩
          · change |scCoordR n (o + vtx l' k' - o) - re mp.1| ≤ θ * 1
            rwa [hal', mul_one]
          · change |scCoordY c.t w (o + vtx l' k' - o) - Ycut j| ≤ θ * 1
            rwa [add_sub_cancel_left, mul_one]
          · change |scCoordR n (o + vtx a i' - o) - r₀| ≤ θ * 1
            rw [ha', sub_self, abs_zero, mul_one]
            exact hθ.le
          · change |scCoordY c.t w (o + vtx a i' - o) - re mp.2| ≤ θ * 1
            rwa [add_sub_cancel_left, mul_one]
          · change c.reduced μ (o + vtx l' k') (o + vtx a i') _ ≤ D at hcost
            simpa only [mul_one, Real.one_rpow, r, ScStripFrame.reduced, ScStripFrame.secant,
              ScStripFrame.width, w, n] using hcost.trans_lt hgood
      · have ht' := hExp s hsV
        have hsj2 : ((θ / 2) * |(j : ℝ)|) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsj 2
        have hdiv : ((θ / 2) ^ 2) / s ^ 2 ≤ 1 / |(j : ℝ)| ^ 2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hjpos)).2
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (hT.trans hsT)))).2
          rwa [one_mul, ← mul_pow]
        calc
          C * Real.exp (-v) ≤ C * ((β * (θ / 2) ^ 2 / C) * (1 / s ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left ht' hC.le
          _ = β * ((θ / 2) ^ 2 / s ^ 2) := by rw [Real.rpow_two]; field_simp
          _ ≤ β * g j := by
            dsimp only [g]
            rw [Real.rpow_two]
            exact mul_le_mul_of_nonneg_left hdiv hβ.le
    · have hEmpty : E mp j = ∅ := by
        ext ω
        exact ⟨fun ⟨i, l, k, hw', _⟩ => (h ⟨i, l, k, hw'⟩).elim, False.elim⟩
      rw [hEmpty, measure_empty]
      exact zero_le
  refine (measure_mono ?_).trans ((sc_tight_loc_measure_finset_iUnion P I E (fun j => β * g j)
    (fun j => mul_nonneg hβ.le (hg j)) (sc_tight_loc_summable_int_inv_sq.mul_left _) (fun mp _ j =>
    hE mp j)).trans ?_)
  · rintro ω ⟨i, l, k, hl, hlH, ho, hi, hk, hkn, hcost⟩
    let mp := (⌊Rcut l / θ⌋, ⌊Z a i / θ⌋)
    have hrl : |Rcut l| ≤ max H B := by
      rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hl) hnpos.le : 0 ≤ Rcut l)]
      exact ((div_le_iff₀ hnpos).2 hlH).trans (le_max_left _ _)
    have hmi : mp ∈ I := Finset.mem_product.2
      ⟨grid_mem hθ hrl hM, grid_mem hθ (hi.trans (le_max_right _ _)) hM⟩
    exact Set.mem_iUnion.2 ⟨mp, Set.mem_iUnion.2 ⟨hmi, Set.mem_iUnion.2
      ⟨⌊Z l k / θ⌋, i, l, k, ⟨hl, hlH, ho, hi, hk, hkn, rfl, rfl, rfl⟩, hcost⟩⟩⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left]
    have hden : 0 < ((I.card : ℝ) + 1) * (G + 1) := by positivity
    calc
      _ = β * ((I.card : ℝ) * G) := by ring
      _ ≤ β * (((I.card : ℝ) + 1) * (G + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (le_add_of_nonneg_right zero_le_one) hG (by positivity)) hβ.le
      _ = η := div_mul_cancel₀ η hden.ne'

end FPPLattice
