/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.PhaseFrame

/-! # The inhomogeneities of the actual coupled error equations -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- Discrete-time history of the polarized matter and regulator profiles. -/
abbrev History := ℕ → Profile CubicSite × Profile CubicSite

/-- Unnormalized second time difference centered at layer `n + 1`. -/
def centerDifference (p : ℕ → ℂ) (n : ℕ) : ℂ :=
  p (n + 2) - 2 * p (n + 1) + p n

/-- Linear matter force on the uniform vacuum regulator. -/
def matterFree (p : Profile CubicSite) (i : CubicSite) : ℂ :=
  stencil infiniteC19 p i - 361 * p i

/-- Regulator force after subtracting its bare spatial stencil. -/
def regulatorSource (p c : Profile CubicSite) (i : CubicSite) : ℂ :=
  chiForce infiniteC19 p c i - stencil infiniteC19 c i

/-- What remains of the regulator load after extracting the leading
matter density. This is an exact expression for complex live fields. -/
def regulatorSourceCorrection (p c : Profile CubicSite) (i : CubicSite) : ℂ :=
  -(Complex.normSq (p i) : ℂ) * (c i - 19) -
    (calibrationWell (Complex.normSq (c i)) : ℂ) * c i +
    star (p i) * stencil infiniteC19 (fun j => c j * p j) i / 361

theorem regulator_source_density_split (p c : Profile CubicSite) (i : CubicSite) :
    regulatorSource p c i = -19 * (Complex.normSq (p i) : ℂ) +
      regulatorSourceCorrection p c i := by
  rw [regulatorSource, chiForce_explicit, regulatorSourceCorrection]
  push_cast
  ring

/-- All non-Poisson terms in the native regulator source are cubic in the
small amplitude parameter under weak-field and long-wave bounds. This
estimate allows a complex live regulator and keeps the flat well term. -/
theorem regulator_source_correction_bound (p c : Profile CubicSite) (i : CubicSite)
    {e P C D : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hp : ‖p i‖ ≤ e * P) (hc : ‖c i - 19‖ ≤ e * C)
    (hd : ‖stencil infiniteC19 (fun j => c j * p j) i‖ ≤ e ^ 2 * D) :
    ‖regulatorSourceCorrection p c i‖ ≤ e ^ 3 *
      (P ^ 2 * C + (19 + C) * (3 * ((38 + C) * C) ^ 5 / 19 ^ 8) + P * D / 361) := by
  let L := (38 + C) * C
  let W := 3 * L ^ 5 / 19 ^ 8
  have hnorm : ‖c i‖ ≤ 19 + C := by
    have ha := norm_add_le (c i - 19) (19 : ℂ)
    rw [sub_add_cancel, show ‖(19 : ℂ)‖ = 19 by norm_num] at ha
    linarith only [ha, hc, mul_le_of_le_one_left hC he1]
  have hdiff : |‖c i‖ - 19| ≤ e * C := by
    have hh := abs_norm_sub_norm_le (c i) (19 : ℂ)
    rw [show ‖(19 : ℂ)‖ = 19 by norm_num] at hh
    exact hh.trans hc
  have hdens : |Complex.normSq (c i) - 19 ^ 2| ≤ e * L := by
    rw [Complex.normSq_eq_norm_sq, show ‖c i‖ ^ 2 - 19 ^ 2 =
      (‖c i‖ - 19) * (‖c i‖ + 19) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖c i‖ + 19 by positivity)]
    calc
      _ ≤ (e * C) * (38 + C) :=
        mul_le_mul hdiff (by linarith only [hnorm]) (by positivity) (by positivity)
      _ = e * L := by unfold L; ring
  have hpow : e ^ 5 ≤ e ^ 3 := by
    rw [show e ^ 5 = e ^ 3 * e ^ 2 by ring]
    exact mul_le_of_le_one_right (by positivity) (by
      simpa using pow_le_pow_left₀ he he1 2)
  have hwell : |calibrationWell (Complex.normSq (c i))| ≤ e ^ 3 * W := by
    unfold calibrationWell
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 19 ^ 8)]
    calc
      _ ≤ 3 * (e * L) ^ 5 / 19 ^ 8 := by gcongr
      _ = e ^ 5 * W := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by unfold W L; positivity)
  have hlocal : ‖ - (Complex.normSq (p i) : ℂ) * (c i - 19)‖ ≤ e ^ 3 * (P ^ 2 * C) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    calc
      _ ≤ (e * P) ^ 2 * (e * C) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2) hc (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hradial : ‖(calibrationWell (Complex.normSq (c i)) : ℂ) * c i‖ ≤ e ^ 3 * ((19 + C) * W) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (e ^ 3 * W) * (19 + C) :=
        mul_le_mul hwell hnorm (norm_nonneg _) (by unfold W L; positivity)
      _ = _ := by ring
  have harea : ‖star (p i) * stencil infiniteC19 (fun j => c j * p j) i / 361‖ ≤
      e ^ 3 * (P * D / 361) := by
    rw [norm_div, norm_mul, norm_star, show ‖(361 : ℂ)‖ = 361 by norm_num]
    calc
      _ ≤ (e * P) * (e ^ 2 * D) / 361 :=
        div_le_div_of_nonneg_right (mul_le_mul hp hd (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  unfold regulatorSourceCorrection
  have hh := norm_add_le
    (-(Complex.normSq (p i) : ℂ) * (c i - 19) -
      (calibrationWell (Complex.normSq (c i)) : ℂ) * c i)
    (star (p i) * stencil infiniteC19 (fun j => c j * p j) i / 361)
  have ha := norm_sub_le (-(Complex.normSq (p i) : ℂ) * (c i - 19))
    ((calibrationWell (Complex.normSq (c i)) : ℂ) * c i)
  change _ ≤ e ^ 3 * (P ^ 2 * C + (19 + C) * W + P * D / 361)
  linarith only [hh, ha, hlocal, hradial, harea]

/-- Difference between the native matter force and its vacuum linear part. -/
def matterSource (p c : Profile CubicSite) (i : CubicSite) : ℂ :=
  psiForce infiniteC19 p c i - matterFree p i

/-- Residual of a candidate history in the exact centered matter row. -/
def matterStepDefect (h : ℝ) (p : History) (n : ℕ) (i : CubicSite) : ℂ :=
  centerDifference (fun j => (p j).1 i) n -
    (h : ℂ) ^ 2 * psiForce infiniteC19 (p (n + 1)).1 (p (n + 1)).2 i

/-- Residual of a candidate history in the exact centered regulator row. -/
def regulatorStepDefect (h : ℝ) (p : History) (n : ℕ) (i : CubicSite) : ℂ :=
  centerDifference (fun j => (p j).2 i) n -
    (h : ℂ) ^ 2 * chiForce infiniteC19 (p (n + 1)).1 (p (n + 1)).2 i

/-- Matter source difference and comparison defect in the error recurrence. -/
def matterErrorInput (h : ℝ) (live ref : History) (n : ℕ) (i : CubicSite) : ℂ :=
  (h : ℂ) ^ 2 * (matterSource (live (n + 1)).1 (live (n + 1)).2 i -
    matterSource (ref (n + 1)).1 (ref (n + 1)).2 i) -
    matterStepDefect h ref n i

/-- Regulator source difference and comparison defect in the error recurrence. -/
def regulatorErrorInput (h : ℝ) (live ref : History) (n : ℕ) (i : CubicSite) : ℂ :=
  (h : ℂ) ^ 2 * (regulatorSource (live (n + 1)).1 (live (n + 1)).2 i -
    regulatorSource (ref (n + 1)).1 (ref (n + 1)).2 i) -
    regulatorStepDefect h ref n i

theorem regulator_error_input_density_split
    (h : ℝ) (live ref : History) (n : ℕ) (i : CubicSite) :
    let a := live (n + 1)
    let b := ref (n + 1)
    regulatorErrorInput h live ref n i =
      -19 * (h : ℂ) ^ 2 * ((Complex.normSq (a.1 i) : ℂ) - (Complex.normSq (b.1 i) : ℂ)) +
        (h : ℂ) ^ 2 * (regulatorSourceCorrection a.1 a.2 i - regulatorSourceCorrection b.1 b.2 i) -
        regulatorStepDefect h ref n i := by
  dsimp only
  unfold regulatorErrorInput
  rw [regulator_source_density_split, regulator_source_density_split]
  ring

private theorem stencil_sub (a b : Profile CubicSite) (i : CubicSite) :
    stencil infiniteC19 (fun j => a j - b j) i =
      stencil infiniteC19 a i - stencil infiniteC19 b i := by
  have he : (fun j => a j - b j) = fun j => a j + (-1 : ℂ) * b j := by
    funext j
    ring
  rw [he, stencil_add, stencil_scale]
  ring

private theorem matter_free_sub (a b : Profile CubicSite) (i : CubicSite) :
    matterFree (fun j => a j - b j) i = matterFree a i - matterFree b i := by
  unfold matterFree
  rw [stencil_sub]
  ring

theorem polarized_history_zero_defects (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (n : ℕ) (i : CubicSite) :
    matterStepDefect h (polarizedHistory h p0 c0 p1 c1) n i = 0 ∧
      regulatorStepDefect h (polarizedHistory h p0 c0 p1 c1) n i = 0 := by
  let live := polarizedHistory h p0 c0 p1 c1
  have step : live (n + 2) =
      (fun x => scalarCenteredStep h ((live n).1 x) ((live (n + 1)).1 x)
          (psiForce infiniteC19 (live (n + 1)).1 (live (n + 1)).2 x),
       fun x => scalarCenteredStep h ((live n).2 x) ((live (n + 1)).2 x)
          (chiForce infiniteC19 (live (n + 1)).1 (live (n + 1)).2 x)) := by
    rw [show live (n + 2) = polarizedHistory h p0 c0 p1 c1 (n + 2) from rfl, polarizedHistory]
  change matterStepDefect h live n i = 0 ∧ regulatorStepDefect h live n i = 0
  constructor
  · simp only [matterStepDefect, centerDifference]
    rw [step]
    unfold scalarCenteredStep
    push_cast
    ring
  · simp only [regulatorStepDefect, centerDifference]
    rw [step]
    unfold scalarCenteredStep
    push_cast
    ring

/-- Both error rows use one history of the native two-field update. Their
inputs are exactly the local defects and the nonlinear force differences.
In particular, the regulator input is not just the local consistency defect. -/
theorem live_error_updates (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (ref : History) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    P (n + 2) i = 2 * P (n + 1) i - P n i +
      (h : ℂ) ^ 2 * matterFree (P (n + 1)) i + matterErrorInput h live ref n i ∧
    C (n + 2) i = 2 * C (n + 1) i - C n i +
      (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i + regulatorErrorInput h live ref n i := by
  let live := polarizedHistory h p0 c0 p1 c1
  obtain ⟨hm, hc⟩ := polarized_history_zero_defects h p0 c0 p1 c1 n i
  dsimp only
  constructor
  · rw [matter_free_sub]
    unfold matterErrorInput matterStepDefect matterSource centerDifference at *
    linear_combination hm
  · rw [stencil_sub]
    unfold regulatorErrorInput regulatorStepDefect regulatorSource centerDifference at *
    linear_combination hc

/-- The unoccupied matter sites remain empty until the native support
reaches them. The regulator itself can extend over the entire lattice. -/
def matterSupport (s0 s1 : Finset CubicSite) : ℕ → Finset CubicSite
  | 0 => s0
  | 1 => s1
  | n + 2 =>
    matterSupport s0 s1 n ∪ matterSupport s0 s1 (n + 1) ∪
      (Finset.univ : Finset LeanDirac.C19Neighbor).biUnion (fun d =>
        (matterSupport s0 s1 (n + 1)).image
          (fun i => infiniteC19.neighbor i (LeanDirac.c19Reverse d)))

theorem polarized_matter_supported (h : ℝ) {s0 s1 : Finset CubicSite}
    {p0 p1 : Profile CubicSite} (c0 c1 : Profile CubicSite)
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0) (n : ℕ) :
    ∀ i ∉ matterSupport s0 s1 n, (polarizedHistory h p0 c0 p1 c1 n).1 i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
    intro i hi
    rw [matterSupport] at hi
    have hi0 : i ∉ matterSupport s0 s1 n := by
      intro hm
      exact hi (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hi1 : i ∉ matterSupport s0 s1 (n + 1) := by
      intro hm
      exact hi (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hneighbor (d : LeanDirac.C19Neighbor) :
        infiniteC19.neighbor i d ∉ matterSupport s0 s1 (n + 1) := by
      intro hm
      apply hi
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨d, Finset.mem_univ _, Finset.mem_image.mpr ⟨infiniteC19.neighbor i d, hm, ?_⟩⟩
      exact infiniteC19.neighbor_reverse i d
    rw [polarizedHistory]
    change scalarCenteredStep h ((polarizedHistory h p0 c0 p1 c1 n).1 i)
      ((polarizedHistory h p0 c0 p1 c1 (n + 1)).1 i) _ = 0
    rw [ih0 i hi0, ih1 i hi1, psiForce_explicit, ih1 i hi1]
    simp [scalarCenteredStep, stencil, spectralRulerForce, ih1 i hi1,
      fun d => ih1 _ (hneighbor d)]

/-- A diagnostic Poisson field built from the current native matter
profile. It never enters the native step. -/
def instantaneousRegulator (s : Finset CubicSite) (p : Profile CubicSite) :
    Profile CubicSite :=
  fun i => 19 + (finiteSourcePotential s (fun j => Complex.normSq (p j)) i : ℂ)

theorem instantaneous_regulator_stencil
    (s : Finset CubicSite) (p : Profile CubicSite)
    (support : ∀ i ∉ s, p i = 0) (i : CubicSite) :
    stencil infiniteC19 (instantaneousRegulator s p) i = 19 * (Complex.normSq (p i) : ℂ) := by
  unfold instantaneousRegulator
  rw [stencil_add, stencil_const, zero_add, matter_potential_stencil s p support i]

/-- Removing the instantaneous Poisson response to the exact matter
density cancels the leading density load. The remaining wave sees only
the native source correction and the second time difference of that
Poisson response. This is a rearrangement of the two live equations. -/
theorem live_regulator_poisson_remainder (h : ℝ) {s0 s1 : Finset CubicSite}
    {p0 p1 : Profile CubicSite} (c0 c1 : Profile CubicSite)
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0)
    (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
    let C := fun j x => (live j).2 x - Q j x
    centerDifference (fun j => C j i) n =
      (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i +
      (h : ℂ) ^ 2 * regulatorSourceCorrection (live (n + 1)).1 (live (n + 1)).2 i -
      centerDifference (fun j => Q j i) n := by
  let live := polarizedHistory h p0 c0 p1 c1
  let Q := fun j => instantaneousRegulator (matterSupport s0 s1 j) (live j).1
  have hQ := instantaneous_regulator_stencil (matterSupport s0 s1 (n + 1)) (live (n + 1)).1
    (polarized_matter_supported h c0 c1 h0 h1 (n + 1)) i
  have hLive := (polarized_history_zero_defects h p0 c0 p1 c1 n i).2
  have hSource := regulator_source_density_split (live (n + 1)).1 (live (n + 1)).2 i
  dsimp only
  change centerDifference (fun j => (live j).2 i - Q j i) n =
    (h : ℂ) ^ 2 * stencil infiniteC19 (fun x => (live (n + 1)).2 x - Q (n + 1) x) i +
    (h : ℂ) ^ 2 * regulatorSourceCorrection (live (n + 1)).1 (live (n + 1)).2 i -
    centerDifference (fun j => Q j i) n
  rw [stencil_sub]
  change stencil infiniteC19 (Q (n + 1)) i = _ at hQ
  rw [hQ]
  change regulatorStepDefect h live n i = 0 at hLive
  unfold regulatorStepDefect centerDifference at *
  unfold regulatorSource at hSource
  linear_combination hLive + (h : ℂ) ^ 2 * hSource

end
end C19SchrodingerPoisson
