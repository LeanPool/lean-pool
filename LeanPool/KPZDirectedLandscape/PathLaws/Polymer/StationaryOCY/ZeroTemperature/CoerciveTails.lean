/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.MomentsAux
public import Mathlib.Topology.Order.Compact

/-! # Coercive tails -/

@[expose] public section

/-!
# Coercivity for the zero-temperature stationary polymer

The compact restriction and exponential tail estimates in R, `FE_blpp`,
`unif_coer`, and `as_zero`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Pathwise

/-- Jump coordinates are continuous; R, `FE_blpp`. -/
theorem continuous_jump {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun γ : JumpTimes n => jump γ j) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- The closed simplex with bounded terminal jump is compact; R, `FE_blpp`. -/
theorem compact_simplex (n : ℕ) (r : ℝ) :
    IsCompact {γ : JumpTimes n | γ ∈ closedSimplex n ∧ jump γ (Fin.last n) ≤ r} := by
  have hs : IsClosed (closedSimplex n) := by
    have he : closedSimplex n =
        ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≤ j),
          {γ | jump γ i ≤ jump γ j} := by
      ext γ
      simp only [closedSimplex, mem_ofPred_eq, mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (continuous_jump i) (continuous_jump j)
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => r))).of_isClosed_subset
    (hs.inter (isClosed_le (continuous_jump _) continuous_const))
  intro γ hγ
  constructor
  · intro i
    simpa only [jump_succ] using (jump_bounds hγ.1 i.succ).1
  · intro i
    exact (show γ i ≤ jump γ (Fin.last n) by
      simpa only [jump_succ] using (jump_bounds hγ.1 i.succ).2).trans hγ.2

/-- Scaling the terminal Brownian path preserves the polynomial envelope;
R, `unif_coer`. -/
theorem terminal_bound {n : ℕ} (α : ℝ) (B : Environment n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) :
    ∀ i t, |R.terminalEnvironment α B i t| ≤
      ((|α| + 1) * A) * (1 + |t| ^ (3 / 4 : ℝ)) := by
  intro i t
  have hp : 0 ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) := by positivity
  unfold R.terminalEnvironment
  split
  · simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb i t) (abs_nonneg α)).trans
      (by nlinarith only [hp])
  · exact (hb i t).trans (by nlinarith only [mul_nonneg (abs_nonneg α) hp])

/-- The energy is jointly continuous in the start and jump coordinates;
R, `FE_blpp`. -/
theorem continuous_energy {n : ℕ} (α : ℝ) (B : Environment n) :
    Continuous (fun z : ℝ × JumpTimes n =>
      R.H α B z.1 z.2 - jump z.2 (Fin.last n)) := by
  have hh := (continuous_H_joint (0 : Fin (n + 1))).comp
    (show Continuous (fun z : ℝ × JumpTimes n => ((R.terminalEnvironment α B, z.1), z.2)) by
      fun_prop)
  exact hh.sub ((continuous_jump _).comp continuous_snd)

/-- The all-zero admissible path has the terminal environment's value;
R, `FE_blpp`. -/
theorem energy_zero {n : ℕ} (α : ℝ) (B : Environment n) (u : ℝ) :
    R.H α B u (fun _ => 0) - jump (fun _ => 0) (Fin.last n) =
      R.terminalEnvironment α B (Fin.last n) u := by
  have hj (j : Fin (n + 1)) : jump (fun _ : Fin n => (0 : ℝ)) j = 0 := by
    unfold jump
    split <;> rfl
  simp only [R.H, H, Fin.val_zero, Nat.sub_zero, hj, add_zero, sub_self,
    Finset.sum_const_zero, sub_zero]

/-- One compact simplex computes every variational value on a bounded
spatial interval, and outside it the energy has a uniform gap;
R, `unif_coer` and the tail estimate in `FE_blpp`. -/
theorem common_cutoff {n : ℕ} (α : ℝ) (M : R.Model α n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 ≤ b ∧
      (∀ u, |u| ≤ U → -b ≤ R.L M u) ∧
      (∀ u, |u| ≤ U → R.L M u =
        sSup (range (fun γ : {γ : JumpTimes n |
          γ ∈ closedSimplex n ∧ jump γ (Fin.last n) ≤ r} =>
            R.H α M.val u γ.val - jump γ.val (Fin.last n)))) ∧
      (∀ u, |u| ≤ U → ∀ γ ∈ closedSimplex n,
        r ≤ jump γ (Fin.last n) →
          R.H α M.val u γ - jump γ (Fin.last n) ≤
            -b - 2 - jump γ (Fin.last n) / 4) := by
  let A' := (|α| + 1) * A
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hb' := terminal_bound α M.val A hA hb
  -- Absorb the polynomial growth into half the terminal decay.
  obtain ⟨C, hC, hc⟩ := uniform_H_linear_bound (0 : Fin (n + 1)) A' U (1 / 2)
    hA' hU (by norm_num)
  let b := A' * (1 + U ^ (3 / 4 : ℝ))
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  let r := 4 * (C + b + 2)
  have hr : 0 < r := by dsimp only [r]; linarith only [hC, hb0]
  let z : JumpTimes n := fun _ => 0
  have hz : z ∈ closedSimplex n := by
    intro i j _
    simp only [z, jump, dite_eq_ite, ite_self, le_refl]
  have hzt : jump z (Fin.last n) = 0 := by
    unfold jump
    split <;> rfl
  have hbase (u : ℝ) (hu : |u| ≤ U) :
      -b ≤ R.H α M.val u z - jump z (Fin.last n) := by
    rw [energy_zero]
    have ht := hb' (Fin.last n) u
    have hp := Real.rpow_le_rpow (abs_nonneg u) hu (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hbound : |R.terminalEnvironment α M.val (Fin.last n) u| ≤ b :=
      ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right hp 1) hA')
    exact neg_le_of_abs_le hbound
  have htail (u : ℝ) (hu : |u| ≤ U) (γ : JumpTimes n)
      (hγ : γ ∈ closedSimplex n) (ht : r ≤ jump γ (Fin.last n)) :
      R.H α M.val u γ - jump γ (Fin.last n) ≤ -b - 2 - jump γ (Fin.last n) / 4 := by
    have hh := hc (R.terminalEnvironment α M.val) hb' u hu γ hγ
    change R.H α M.val u γ ≤ C + 1 / 2 * jump γ (Fin.last n) at hh
    dsimp only [r] at ht
    linarith only [hh, ht]
  refine ⟨r, hr, b, hb0, ?_, ?_, htail⟩
  · intro u hu
    exact (hbase u hu).trans (le_csSup (M.property.2 u 0) ⟨⟨z, hz⟩, rfl⟩)
  · intro u hu
    let K : Set (JumpTimes n) := {γ | γ ∈ closedSimplex n ∧ jump γ (Fin.last n) ≤ r}
    let f : JumpTimes n → ℝ := fun γ => R.H α M.val u γ - jump γ (Fin.last n)
    have hKz : z ∈ K := ⟨hz, by rw [hzt]; exact hr.le⟩
    have hsub : range (fun γ : K => f γ.val) ⊆
        range (fun γ : closedSimplex n => f γ.val) := by
      rintro _ ⟨γ, rfl⟩
      exact ⟨⟨γ.val, γ.property.1⟩, rfl⟩
    have hbdAll : BddAbove (range (fun γ : closedSimplex n => f γ.val)) := M.property.2 u 0
    have hbd : BddAbove (range (fun γ : K => f γ.val)) := hbdAll.mono hsub
    change sSup (range (fun γ : closedSimplex n => f γ.val)) = _
    apply le_antisymm
    · apply csSup_le (show (range (fun γ : closedSimplex n => f γ.val)).Nonempty from
        ⟨f z, ⟨⟨z, hz⟩, rfl⟩⟩)
      rintro _ ⟨γ, rfl⟩
      by_cases ht : jump γ.val (Fin.last n) ≤ r
      · exact le_csSup hbd ⟨⟨γ.val, γ.property, ht⟩, rfl⟩
      · have hh := htail u hu γ.val γ.property (le_of_not_ge ht)
        have hnonneg := (jump_bounds γ.property (Fin.last n)).1
        have hsmall : f γ.val ≤ f z := by
          have hh' : f γ.val ≤ -b := hh.trans (by linarith only [hnonneg])
          exact hh'.trans (hbase u hu)
        exact hsmall.trans (le_csSup hbd ⟨⟨z, hKz⟩, rfl⟩)
    · exact csSup_le_csSup hbdAll (by
        exact ⟨f z, ⟨⟨z, hKz⟩, rfl⟩⟩) hsub

/-- Common compactness of the maximizing paths gives continuity of the
last-passage profile; R, `FE_blpp`. -/
theorem continuous_last_passage {n : ℕ} (α : ℝ) (M : R.Model α n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) :
    Continuous (R.L M) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨r, _, _, _, _, heq, _⟩ := common_cutoff α M A hA hb (|u| + 1) (by positivity)
  let K : Set (JumpTimes n) := {γ | γ ∈ closedSimplex n ∧ jump γ (Fin.last n) ≤ r}
  have hc : Continuous (fun v => sSup (range (fun γ : K =>
      R.H α M.val v γ.val - jump γ.val (Fin.last n)))) := by
    have he (v : ℝ) : (range (fun γ : K =>
        R.H α M.val v γ.val - jump γ.val (Fin.last n))) =
        (fun γ : JumpTimes n => R.H α M.val v γ - jump γ (Fin.last n)) '' K :=
      (image_eq_range (fun γ : JumpTimes n =>
        R.H α M.val v γ - jump γ (Fin.last n)) K).symm
    simp_rw [he]
    exact (compact_simplex n r).continuous_sSup (continuous_energy α M.val)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show u - 1 < u by linarith) (show u < u + 1 by linarith)] with v hv
  exact heq v (by
    have hvu : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    calc |v| = |v - u + u| := by rw [sub_add_cancel]
         _ ≤ |v - u| + |u| := abs_add_le _ _
         _ ≤ |u| + 1 := by linarith only [hvu])

/-- Cancelling the reference density and its normalization gives the
Lebesgue partition integral, with its integrability; R, `lap_ZQ`. -/
theorem volume_partition (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
    (β : PositiveReal) (u : ℝ) :
    IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val)))) (simplex n.val) ∧
    R.Z M β u = ∫ γ in simplex n.val,
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val))) := by
  let d : JumpTimes n.val → ℝ := fun γ =>
    β.val ^ n.val * Real.exp (-β.val * jump γ (Fin.last n.val))
  have hd : Measurable (fun γ => ENNReal.ofReal (d γ)) := by
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_jump _).const_mul (-β.val)))).measurable.ennreal_ofReal
  have hd0 (γ) : 0 ≤ d γ :=
    mul_nonneg (pow_nonneg β.property.le _) (Real.exp_pos _).le
  have he (γ : JumpTimes n.val) :
      d γ * Real.exp (β.val * R.H α M.val u γ) =
      β.val ^ n.val * Real.exp
        (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val))) := by
    dsimp only [d]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi := ((R.atTemperature M β).property u 0).1
  change Integrable (fun γ : JumpTimes n.val =>
    Real.exp (β.val * R.H α M.val u γ)) (reference β n.val) at hi
  rw [reference_density_provider β n.val n.pos] at hi
  change Integrable _ ((volume.restrict (simplex n.val)).withDensity
    (fun γ => ENNReal.ofReal (d γ))) at hi
  rw [integrable_withDensity_iff_integrable_smul' hd (by simp)] at hi
  simp only [ENNReal.toReal_ofReal (hd0 _), smul_eq_mul, he] at hi
  have hi' := hi.const_mul (β.val ^ n.val)⁻¹
  have hf : IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val)))) (simplex n.val) := by
    simpa only [IntegrableOn, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ β.property.ne'), one_mul] using hi'
  refine ⟨hf, ?_⟩
  change normalization β n.val *
    (∫ γ : JumpTimes n.val, Real.exp (β.val * R.H α M.val u γ) ∂reference β n.val) = _
  rw [reference_density_provider β n.val n.pos]
  change normalization β n.val *
    (∫ γ : JumpTimes n.val, Real.exp (β.val * R.H α M.val u γ)
      ∂(volume.restrict (simplex n.val)).withDensity (fun γ => ENNReal.ofReal (d γ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd (by simp)]
  simp only [ENNReal.toReal_ofReal (hd0 _), smul_eq_mul, he,
    integral_const_mul, normalization, inv_mul_cancel_left₀ (pow_ne_zero _ β.property.ne')]

/-- The part beyond a common cutoff is exponentially smaller than the
compact contribution; R, `FE_blpp`, the estimate preceding `as_zero`.
The remaining simplex exponential is integrable independently of temperature. -/
theorem tail_integral_bound (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
    (r b u : ℝ) (β : PositiveReal) (hβ : 1 ≤ β.val)
    (htail : ∀ γ ∈ closedSimplex n.val, r ≤ jump γ (Fin.last n.val) →
      R.H α M.val u γ - jump γ (Fin.last n.val) ≤ -b - 2 - jump γ (Fin.last n.val) / 4) :
    let K : Set (JumpTimes n.val) :=
      {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ r}
    IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val)))) (simplex n.val \ K) ∧
    IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val))) (simplex n.val) ∧
    (∫ γ in simplex n.val \ K,
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val)))) ≤
      Real.exp (β.val * (-b - 2)) *
        ∫ γ in simplex n.val, Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val)) := by
  dsimp only
  let K : Set (JumpTimes n.val) :=
    {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ r}
  have hsub : simplex n.val \ K ⊆ simplex n.val := sdiff_subset
  have hi := (volume_partition n α M β u).1.mono_set hsub
  have hg := integrableOn_simplex_exp n.val n.pos (1 / 4) (by norm_num)
  have hgfull : IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (β.val * (-b - 2)) * Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val)))
      (simplex n.val) := hg.const_mul _
  have hg' := hgfull.mono_set hsub
  refine ⟨hi, hg, ?_⟩
  calc
    _ ≤ ∫ γ in simplex n.val \ K,
        Real.exp (β.val * (-b - 2)) * Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val)) := by
      apply integral_mono_ae hi hg'
      have hs : MeasurableSet (simplex n.val \ K) :=
        (isOpen_simplex _).measurableSet.diff (compact_simplex _ _).measurableSet
      filter_upwards [ae_restrict_mem hs] with γ hγ
      have hnot : ¬ jump γ (Fin.last n.val) ≤ r := fun ht => hγ.2 ⟨hγ.1.monotone, ht⟩
      have hh := mul_le_mul_of_nonneg_left
        (htail γ hγ.1.monotone (le_of_not_ge hnot)) β.property.le
      have hT := (jump_bounds hγ.1.monotone (Fin.last n.val)).1
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hβ hT
      linarith only [hh, hmul]
    _ ≤ ∫ γ in simplex n.val,
        Real.exp (β.val * (-b - 2)) * Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val)) :=
      setIntegral_mono_set hgfull (by filter_upwards with γ; positivity)
        (ae_of_all _ fun _ hγ => hsub hγ)
    _ = _ := integral_const_mul _ _

end PathLaws.StationaryOCY.BF.Pathwise
