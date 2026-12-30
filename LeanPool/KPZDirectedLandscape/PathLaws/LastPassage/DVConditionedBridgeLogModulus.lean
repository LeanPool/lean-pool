/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedCellModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicGaussianLogModulus

/-! Rescaling the strict-pin bridge increments to the unit interval. -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The physical affine clock used in the scaling in Dauvergne–Virág Proposition 3.5. -/
def dvBridgeUnitClock (T : ℝ≥0) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) (T : ℝ) :=
  ⟨T * u, mul_nonneg T.coe_nonneg u.property.1,
    mul_le_of_le_one_right T.coe_nonneg u.property.2⟩

/-- The affine clock is continuous, as used in Dauvergne–Virág Proposition 3.5. -/
theorem continuous_dvBridgeUnitClock (T : ℝ≥0) : Continuous (dvBridgeUnitClock T) := by
  apply Continuous.subtype_mk
  exact continuous_const.mul continuous_subtypeVal

/-- A chord-centered strict-pin bridge sample on the unit interval, scaled by
its duration, as in Dauvergne–Virág Proposition 3.5. -/
noncomputable def dvBridgeUnitSample {n : ℕ} (T : ℝ≥0)
    (x y : Fin (n + 1) → ℝ) (r : Fin (n + 1))
    (X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun u := (X r (dvBridgeUnitClock T u) - x r - (y r - x r) * (u : ℝ)) / Real.sqrt T
  continuous_toFun := by
    exact ((((X r).continuous.comp (continuous_dvBridgeUnitClock T)).sub continuous_const).sub
      (continuous_const.mul continuous_subtypeVal)).div_const _

/-- The normalized sample is measurable on the original path space, as required
for the chaining step in Dauvergne–Virág Proposition 3.5. -/
theorem measurable_dvBridgeUnitSample {n : ℕ} (T : ℝ≥0)
    (x y : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    Measurable (dvBridgeUnitSample T x y r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((((ContinuousMap.measurable_eval (dvBridgeUnitClock T u)).comp
    (measurable_pi_apply r)).sub measurable_const).sub measurable_const).div_const _

open PathLaws.LastPassage.AiryBridgeRepresentationLaw

/-- The closed increment threshold has a Gaussian tail on every positive
threshold. The strict event is tested at half the threshold, and its factor
four is absorbed using rank at least one (Dauvergne–Virág Lemma 3.2). -/
theorem dv_varianceTwo_closed_abs_increment_tail {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T)
    (x y : {z : Fin (n + 1) → ℝ // StrictMono z})
    (u v : Icc (0 : ℝ) (T : ℝ)) (huv : (u : ℝ) < v)
    (r : Fin (n + 1)) (a : ℝ) (ha : 0 < a) :
    let h : ℝ := (v : ℝ) - u
    varianceTwoBridgeLaw T hT x y
      {X | a * Real.sqrt h ≤ |X r v - X r u - (y.val r - x.val r) * h / T|} ≤
      ENNReal.ofReal (Real.exp ((2 + Real.log 4) * (n + 1 : ℝ) - a ^ 2 / 128)) := by
  intro h
  have hh : 0 < h := sub_pos.mpr huv
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsub : {X : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      a * Real.sqrt h ≤ |X r v - X r u - (y.val r - x.val r) * h / T|} ⊆
      {X | (a / 2) * Real.sqrt h <
        |X r v - X r u - (y.val r - x.val r) * h / T|} := by
    intro X hX
    have hhalf : (a / 2) * Real.sqrt h < a * Real.sqrt h := by nlinarith
    exact lt_of_lt_of_le hhalf hX
  have hstrict := dv_varianceTwo_abs_increment_tail T hT x y u v huv r (a / 2)
    (le_of_lt (by positivity))
  have hrank : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hlog : Real.log 4 ≤ Real.log 4 * (n + 1 : ℝ) := by
    have hlogpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  have hexp : 4 * Real.exp (2 * (n + 1 : ℝ) - (a / 2) ^ 2 / 32) ≤
      Real.exp ((2 + Real.log 4) * (n + 1 : ℝ) - a ^ 2 / 128) := by
    have hfactor : 4 * Real.exp (2 * (n + 1 : ℝ) - (a / 2) ^ 2 / 32) =
        Real.exp (Real.log 4 + (2 * (n + 1 : ℝ) - (a / 2) ^ 2 / 32)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [hfactor, show (a / 2) ^ 2 / 32 = a ^ 2 / 128 by ring]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (measure_mono hsub).trans (hstrict.trans (ENNReal.ofReal_le_ofReal hexp))

/-- The normalized sample has the unit Gaussian increment tail from
`dv_varianceTwo_abs_increment_tail` (Dauvergne–Virág Lemma 3.2). -/
theorem dvBridgeUnitSample_increment_tail {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : {z : Fin (n + 1) → ℝ // StrictMono z}) (r : Fin (n + 1))
    (u v : Icc (0 : ℝ) 1) (huv : (u : ℝ) < v) (a : ℝ) (ha : 0 ≤ a) :
    varianceTwoBridgeLaw T hT x y
      {X | a * Real.sqrt ((v : ℝ) - u) <
        |dvBridgeUnitSample T x.val y.val r X v - dvBridgeUnitSample T x.val y.val r X u|} ≤
      ENNReal.ofReal ((4 * Real.exp (2 * (n + 1 : ℝ))) * Real.exp (-(1 / 32 : ℝ) * a ^ 2)) := by
  -- The clock sends ordered unit times to ordered physical times.
  let U := dvBridgeUnitClock T u
  let V := dvBridgeUnitClock T v
  have hUV : (U : ℝ) < V := mul_lt_mul_of_pos_left huv hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hd : (V : ℝ) - U = (T : ℝ) * ((v : ℝ) - u) := by
    dsimp [U, V, dvBridgeUnitClock]; ring
  -- Multiplication by the positive square root of the duration identifies the events.
  have hevent : {X | a * Real.sqrt ((v : ℝ) - u) <
        |dvBridgeUnitSample T x.val y.val r X v - dvBridgeUnitSample T x.val y.val r X u|} =
      {X | a * Real.sqrt ((V : ℝ) - U) <
        |X r V - X r U - (y.val r - x.val r) * ((V : ℝ) - U) / T|} := by
    ext X
    simp only [mem_ofPred_eq, dvBridgeUnitSample, ContinuousMap.coe_mk, hd]
    have hchord : (y.val r - x.val r) * ((T : ℝ) * ((v : ℝ) - u)) / T =
        (y.val r - x.val r) * ((v : ℝ) - u) := by field_simp
    rw [hchord]
    have hid : (X r V - x.val r - (y.val r - x.val r) * (v : ℝ)) / Real.sqrt T -
        (X r U - x.val r - (y.val r - x.val r) * (u : ℝ)) / Real.sqrt T =
        (X r V - X r U - (y.val r - x.val r) * ((v : ℝ) - u)) / Real.sqrt T := by ring
    rw [hid, abs_div, abs_of_pos hs, lt_div_iff₀ hs, Real.sqrt_mul hT.le]
    constructor <;> intro h <;> nlinarith
  rw [hevent]
  -- Apply the physical strict-pin tail and factor its exponential.
  have ht := dv_varianceTwo_abs_increment_tail T hT x y U V hUV r a ha
  convert ht using 1
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  ring_nf

-- The chaining tail constants absorb the prefactor at every rank.
private theorem modulus_tail_arithmetic (C d k m : ℝ) (hC : 0 < C) (hd : 0 < d)
    (hk : 1 ≤ k) (hm : 0 < m) :
    (C ≤ m → C * (4 * Real.exp (2 * k)) * Real.exp (-d * (m / C) ^ 2) ≤
      Real.exp ((2 + max 0 (Real.log (4 * C)) + d + 1) * k - d / C ^ 2 * m ^ 2)) ∧
    (m < C → 0 ≤ (2 + max 0 (Real.log (4 * C)) + d + 1) * k - d / C ^ 2 * m ^ 2) := by
  have hmax : 0 ≤ max 0 (Real.log (4 * C)) := le_max_left _ _
  have hscale : d * (m / C) ^ 2 = d / C ^ 2 * m ^ 2 := by
    field_simp
  constructor
  · intro _
    have hcore : Real.log (4 * C) + 2 * k - d * (m / C) ^ 2 ≤
        (2 + max 0 (Real.log (4 * C)) + d + 1) * k - d / C ^ 2 * m ^ 2 := by
      rw [hscale]
      have hh := mul_nonneg (add_nonneg hmax (by linarith : 0 ≤ d + 1)) (sub_nonneg.mpr hk)
      have hl := le_max_right (0 : ℝ) (Real.log (4 * C))
      nlinarith only [hh, hl, hd]
    have hfactor : C * (4 * Real.exp (2 * k)) * Real.exp (-d * (m / C) ^ 2) =
        Real.exp (Real.log (4 * C) + 2 * k - d * (m / C) ^ 2) := by
      rw [show Real.log (4 * C) + 2 * k - d * (m / C) ^ 2 =
        Real.log (4 * C) + 2 * k + (-d * (m / C) ^ 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by positivity : 0 < 4 * C)]
      ring
    rw [hfactor]
    exact Real.exp_le_exp.mpr hcore
  · intro hsmall
    have hratio : m / C < 1 := (div_lt_one hC).2 hsmall
    have hratio0 : 0 ≤ m / C := div_nonneg hm.le hC.le
    have hsq : (m / C) ^ 2 ≤ 1 := by nlinarith
    have hdsq : d / C ^ 2 * m ^ 2 ≤ d := by
      rw [← hscale]
      nlinarith
    have hh := mul_nonneg (show 0 ≤ 2 + max 0 (Real.log (4 * C)) + d + 1 by positivity)
      (sub_nonneg.mpr hk)
    nlinarith only [hh, hdsq, hmax, hd]

/-- The strict-pin variance-two bridge has the random logarithmic modulus in
Dauvergne–Virág Proposition 3.5, with a measurable witness. -/
theorem dv_varianceTwo_bridge_log_modulus :
    ∃ C d c d' : ℝ, 0 < C ∧ 0 < d ∧ 0 < c ∧ 0 < d' ∧
      ∀ {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
      (x y : {z : Fin (n + 1) → ℝ // StrictMono z}) (r : Fin (n + 1)),
      ∃ M : (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ,
        Measurable M ∧ (∀ X, 0 ≤ M X) ∧
        (∀ᵐ X ∂varianceTwoBridgeLaw T hT x y,
          ∀ (u v : Icc (0 : ℝ) (T : ℝ)), (u : ℝ) < v →
            |X r v - X r u - (y.val r - x.val r) * ((v : ℝ) - u) / T| ≤
              M X * Real.sqrt (((v : ℝ) - u) * Real.log (2 * T / ((v : ℝ) - u)))) ∧
        ∀ m : ℝ, 0 < m →
          varianceTwoBridgeLaw T hT x y {X | m < M X} ≤
            ENNReal.ofReal (Real.exp (c * (n + 1 : ℝ) - d' * m ^ 2)) := by
  -- Apply Gaussian dyadic chaining with the exact variance-two constants.
  obtain ⟨C, d, hC, hd, hmod⟩ := gaussianDyadic_random_modulus (1 / 32) (by norm_num)
  let c' := 2 + max 0 (Real.log (4 * C)) + d + 1
  let d' := d / C ^ 2
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hd' : 0 < d' := by dsimp [d']; positivity
  refine ⟨C, d, c', d', hC, hd, hc', hd', ?_⟩
  intro n T hT x y r
  let μ := varianceTwoBridgeLaw T hT x y
  let : IsProbabilityMeasure μ := varianceTwoBridgeLaw_isProbability T hT x y
  obtain ⟨M, hM, hMpos, hbound, htail⟩ := hmod μ (dvBridgeUnitSample T x.val y.val r)
    (measurable_dvBridgeUnitSample T x.val y.val r) (4 * Real.exp (2 * (n + 1 : ℝ)))
    (by positivity) (dvBridgeUnitSample_increment_tail T hT x y r)
  refine ⟨M, hM, hMpos, ?_, ?_⟩
  · filter_upwards [hbound] with X hX
    intro u v huv
    -- Divide physical times by the duration and invert the affine clock.
    let U : Icc (0 : ℝ) 1 := ⟨(u : ℝ) / T, div_nonneg u.property.1 hT.le,
      (div_le_one hT).2 u.property.2⟩
    let V : Icc (0 : ℝ) 1 := ⟨(v : ℝ) / T, div_nonneg v.property.1 hT.le,
      (div_le_one hT).2 v.property.2⟩
    have hUV : (U : ℝ) < V := div_lt_div_of_pos_right huv hT
    have hu : dvBridgeUnitClock T U = u := by
      apply Subtype.ext
      dsimp [dvBridgeUnitClock, U]
      field_simp
    have hv : dvBridgeUnitClock T V = v := by
      apply Subtype.ext
      dsimp [dvBridgeUnitClock, V]
      field_simp
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    -- The square-root and logarithmic factors scale back to physical time.
    have hratio : (V : ℝ) - U = ((v : ℝ) - u) / T := by dsimp [U, V]; ring
    have hlog : 2 / ((V : ℝ) - U) = 2 * T / ((v : ℝ) - u) := by
      rw [hratio]; field_simp
    have hscale : Real.sqrt T * Real.sqrt (((V : ℝ) - U) * Real.log (2 / ((V : ℝ) - U))) =
        Real.sqrt (((v : ℝ) - u) * Real.log (2 * T / ((v : ℝ) - u))) := by
      rw [← Real.sqrt_mul hT.le, hlog, hratio]
      congr 1
      field_simp
    -- Undo the path and chord normalization in the almost-sure bound.
    have hi := hX U V hUV
    simp only [dvBridgeUnitSample, ContinuousMap.coe_mk, hu, hv] at hi
    have hid : (X r v - x.val r - (y.val r - x.val r) * (V : ℝ)) / Real.sqrt T -
        (X r u - x.val r - (y.val r - x.val r) * (U : ℝ)) / Real.sqrt T =
        (X r v - X r u - (y.val r - x.val r) * ((v : ℝ) - u) / T) / Real.sqrt T := by
      dsimp [U, V]; ring
    rw [hid, abs_div, abs_of_pos hs, div_le_iff₀ hs] at hi
    rw [← hscale]
    nlinarith
  · intro m hm
    by_cases hlarge : C ≤ m
    · let z := m / C
      have hz : 1 ≤ z := (one_le_div hC).2 hlarge
      have htail' := htail z hz
      have hevent : {X | m < M X} = {X | C * z < M X} := by
        ext X
        simp only [mem_ofPred_eq, z]
        rw [mul_div_cancel₀ m hC.ne']
      rw [hevent]
      have hrank : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      have hexp := (modulus_tail_arithmetic C d (n + 1) m hC hd hrank hm).1 hlarge
      exact htail'.trans (ENNReal.ofReal_le_ofReal hexp)
    · have hsmall : m < C := lt_of_not_ge hlarge
      have hrank : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      have hexp := (modulus_tail_arithmetic C d (n + 1) m hC hd hrank hm).2 hsmall
      calc
        μ {X | m < M X} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal (Real.exp 0) := by simp only [Real.exp_zero, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (Real.exp (c' * (n + 1 : ℝ) - d' * m ^ 2)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)

end PathLaws.DL
