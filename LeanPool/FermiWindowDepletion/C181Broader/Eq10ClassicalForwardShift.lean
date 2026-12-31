/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10GlobalInversePlancherel
public import LeanPool.C182DirectionalRank.U22P.ForwardShiftFilter

/-! Remainder for the actual finite positive spatial shift filter on ordinary inverse
Fourier fields. The quarter-norm remainder is proved using the checked global
Plancherel formula on a literal residual coefficient, not a supplied physical unitary. -/
public section
noncomputable section
open MeasureTheory Set Filter U22P
open scoped FourierTransform InnerProductSpace
namespace C181Broader
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive cycle-frequency phase of the true translation x ↦ x+a. -/
@[expose] def eq10ShiftPhase (a p : V) : ℂ := Complex.exp (↑(2 * Real.pi * inner ℝ p a) *
  Complex.I)

theorem eq10ShiftPhase_norm (a p : V) : ‖eq10ShiftPhase a p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (a b p : V) :
    eq10ShiftPhase (a + b) p = eq10ShiftPhase a p * eq10ShiftPhase b p := by
  unfold eq10ShiftPhase
  rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_nat (a p : V) (n : ℕ) :
    eq10ShiftPhase ((n : ℝ) • a) p = eq10ShiftPhase a p ^ n := by
  unfold eq10ShiftPhase
  rw [real_inner_smul_right, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private theorem field_rep (f : V → ℂ) (x : V) :
    (𝓕⁻ f : V → ℂ) x = ∫ p, eq10ShiftPhase x p * f p := Real.fourierInv_eq' f x

private theorem phase_i {f : V → ℂ} (hf : Integrable f) (x : V) :
    Integrable (fun p => eq10ShiftPhase x p * f p) := by
  apply hf.bdd_mul (c := 1)
  · have cont : Continuous (fun p ↦ eq10ShiftPhase x p) := by
      unfold eq10ShiftPhase
      fun_prop
    exact cont.aestronglyMeasurable
  · exact Eventually.of_forall fun p => (eq10ShiftPhase_norm x p).le

/-- The classical forward-shift filter, with the fixed-cell coefficients and shifted sample
points. -/
@[expose] def eq10ClassicalForwardFilter (m : ℕ) (a : V) (g : V → ℂ) (x : V) : ℂ :=
  ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2 * m-j + 1), shiftWeight m j l * g (x + ((j + l : ℕ) :
    ℝ) • a)

private theorem residual_rep {f : V → ℂ} (hf : Integrable f) (m : ℕ) (a x : V) :
    (𝓕⁻ (fun p => (1 - shiftFilter m (eq10ShiftPhase a p)) * f p) : V → ℂ) x =
      (𝓕⁻ f : V → ℂ) x - eq10ClassicalForwardFilter m a (𝓕⁻ f) x := by
  let t (j l : ℕ) (p : V) := shiftWeight m j l *
    (eq10ShiftPhase (x + ((j + l : ℕ) : ℝ) • a) p * f p)
  have ti (j l : ℕ) : Integrable (t j l) := (phase_i hf _).const_mul _
  have pi (p : V) :
      eq10ShiftPhase x p * ((1-shiftFilter m (eq10ShiftPhase a p)) * f p) =
      eq10ShiftPhase x p * f p -
        ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2 * m-j + 1), t j l p := by
    simp only [t, phase_add, phase_nat, shiftFilter, sub_mul, one_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [field_rep]
  calc
    _ = ∫ p, (eq10ShiftPhase x p * f p - ∑ j ∈ highShifts m,
        ∑ l ∈ Finset.range (2 * m-j + 1), t j l p) :=
      integral_congr_ae (Eventually.of_forall pi)
    _ = _ := by
      rw [integral_sub (phase_i hf _) (integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun l _ => ti j l))), ← field_rep,
        integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => ti j l))]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun l _ => ti j l)]
      apply Finset.sum_congr rfl
      intro l _
      change (∫ p : V, shiftWeight m j l * (eq10ShiftPhase _ p * f p)) = _
      rw [integral_const_mul, ← field_rep]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem norm_sq_raw {μ : Measure V} {h : V → ℂ} (hm : MemLp h 2 μ) :
    ‖hm.toLp h‖^2 = ∫ p, ‖h p‖^2 ∂μ := by
  let v := hm.toLp h
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with p hp
  rw [hp]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem eq10RawPlancherel_sq {f : V → ℂ} (hi : Integrable f) (hm : MemLp f 2 volume) :
    (∫ x, ‖(𝓕⁻ f : V → ℂ) x‖^2) = ∫ p, ‖f p‖^2 := by
  let w := hm.toLp f
  have hw : Integrable (⇑w) volume := hi.congr hm.coeFn_toLp.symm
  calc
    _ = ∫ x, ‖(𝓕⁻ (⇑w) : V → ℂ) x‖^2 := integral_congr_ae
      (Eventually.of_forall fun x => congrArg (fun z : ℂ => ‖z‖^2) (Real.fourierInv_congr_ae
        hm.coeFn_toLp.symm x))
    _ = ‖w‖^2 := (eq10Classical_inverse_global_mass w hw).2
    _ = _ := norm_sq_raw hm

/-- For coefficients supported in the certified phase arc, the full-plane squared
energy of the difference between the actual inverse wave and its finite positive
shift filter is ≤1/16 times the input squared energy. -/
theorem eq10TrueForward_remainder {m : ℕ} (hm : 1 ≤ m) (a : V)
    (f : V → ℂ) (fi : Integrable f) (fm : MemLp f 2 volume)
    (arc : ∀ᵐ p ∂volume, ‖1 - eq10ShiftPhase a p‖ ≤ 1 / 16 ∨ f p = 0) :
    (∫ x, ‖(𝓕⁻ f : V → ℂ) x - eq10ClassicalForwardFilter m a (𝓕⁻ f) x‖^2) ≤
      (1 / 4 : ℝ)^2 * ∫ p, ‖f p‖^2 := by
  let h (p : V) := (1-shiftFilter m (eq10ShiftPhase a p)) * f p
  have cm : Continuous (fun p : V => (1-shiftFilter m (eq10ShiftPhase a p))) := by
    unfold shiftFilter eq10ShiftPhase
    fun_prop
  have hs : AEStronglyMeasurable h volume := cm.aestronglyMeasurable.mul fi.aestronglyMeasurable
  have hb : ∀ᵐ p ∂volume, ‖h p‖ ≤ (1 / 4 : ℝ) * ‖f p‖ := by
    filter_upwards [arc] with p hp
    rcases hp with hp|hp
    · exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right
        (shiftFilter_error hm (eq10ShiftPhase_norm a p) hp) (norm_nonneg _))
    · simp [h, hp]
  have hi : Integrable h := (fi.norm.const_mul (1 / 4 : ℝ)).mono' hs hb
  have h2 : MemLp h 2 volume := fm.of_le_mul hs hb
  have fe : Integrable (fun p => ‖f p‖^2) :=
    (memLp_two_iff_integrable_sq_norm fm.aestronglyMeasurable).mp fm
  calc
    _ = (∫ x, ‖(𝓕⁻ h : V → ℂ) x‖^2) := integral_congr_ae
      (Eventually.of_forall fun x => congrArg (fun z : ℂ => ‖z‖^2) (residual_rep fi m a x).symm)
    _ = _ := eq10RawPlancherel_sq hi h2
    _ ≤ _ := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (fe.const_mul _)
      filter_upwards [hb] with p hp
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hp 2

end C181Broader
