/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.Phase

/-! # Release -/

@[expose] public section

/-! Two-sample resolution against the local temporal roots. No spatial
eigenmode or transport direction is assumed in this diagnostic. -/

noncomputable section
namespace LeanNewton
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open scoped LeanEinstein.Stage2

/-- The present sample is one and the previous one is the conjugate of d.
The returned coefficient multiplies the opposite temporal rotation. -/
def counter (z d : ℂ) : ℂ :=
  ⟨(z.im - d.im) / (2*z.im), (z.re - d.re) / (2*z.im)⟩

theorem resolved (z d : ℂ) (hz : 0 < z.im) :
    (1 - counter z d) * star z + counter z d * z = star d := by
  apply Complex.ext <;> simp [counter] <;> field_simp <;> ring

theorem unique_counter (z d b : ℂ) (hz : 0 < z.im)
    (hb : (1 - b) * star z + b * z = star d) : b = counter z d := by
  have h : z - star z ≠ 0 := by
    intro eq
    have e := congrArg Complex.im eq
    simp at e
    linarith
  apply mul_right_cancel₀ h
  linear_combination hb - resolved z d hz

theorem no_mixing (z d : ℂ) (hz : 0 < z.im) :
    counter z d = 0 ↔ d = z := by
  constructor
  · intro eq
    have e := resolved z d hz
    apply star_injective
    simpa [eq] using e.symm
  · rintro rfl
    simp [counter, Complex.ext_iff]

/-- The same coefficient also reconstructs the next scalar sample for the
centered local recurrence. Any spatial residual contributes separately. -/
theorem centered (z d residual : ℂ) (hz : 0 < z.im) :
    (1-counter z d)*z + counter z d*star z + residual =
      (2:ℂ) * (z.re : ℂ) - star d + residual := by
  have e : z + star z = (2:ℂ) * (z.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [← e, ← resolved z d hz]
  ring

/-- The uniform reference temporal root. -/
def base : ℂ := V2.harmonicPhaseStep (1/19) (χref^2 + bath)

theorem root_zero (i : Site) : root i 0 = base := by rw [root, load_zero]; rfl

theorem base_pos : 0 < base.im := by
  have h := background_interior.2.2.2
  exact mul_pos (by norm_num : (0:ℝ) < 1/19) (Real.sqrt_pos.mpr h)

theorem admissible_root (i : Site) (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, Complex.normSq (root i s) = 1 ∧ 0 < (root i s).im ∧
      (root i s)^2 = ((2-(1/19)^2*load i s : ℝ) : ℂ)*root i s-1 := by
  have cont : ContinuousAt (fun s => V2.centeredPhaseRateSq (1/19) (load i s)) 0 := by
    have h := (load_slope i hi).continuousAt
    unfold V2.centeredPhaseRateSq
    fun_prop
  have pos : 0 < V2.centeredPhaseRateSq (1/19) (load i 0) := by
    rw [load_zero]; exact background_interior.2.2.2
  filter_upwards [cont.eventually (lt_mem_nhds pos)] with s hs
  have e := V2.harmonic_phase_step_laws (1/19) (load i s) hs.le
  exact ⟨e.1, mul_pos (by norm_num : (0:ℝ) < 1/19) (Real.sqrt_pos.mpr hs), e.2⟩

/-- Interpolate the preparation by varying only the source parameter used
to choose the prior phase. λ = 0 is uniform, λ = 1 is locally matched.
The actual source always has strength s. -/
def admixture (i : Site) (a s : ℝ) : ℂ :=
  counter (root i s) (root i (a*s))

theorem preparation_slope (n : ℕ) (i : Site) (hi : i ≠ 0) (a : ℝ) :
    HasDerivAt (fun s => (admixture i a s).im)
      ((1-a)*sensitivity * deriv (fun s => relativeDent s n i) 0 / (2*base.im)) 0 := by
  have dl := load_slope i hi
  have rate := dl.mul ((((dl.const_mul ((1/19)^2)).div_const 4).const_sub 1))
  have pos : 0 < V2.centeredPhaseRateSq (1/19) (load i 0) := by
    rw [load_zero]; exact background_interior.2.2.2
  have di := (rate.sqrt pos.ne').const_mul (1/19)
  have denom : 2 * (root i 0).im ≠ 0 := by
    rw [root_zero]; exact (mul_pos (by norm_num) base_pos).ne'
  have dr := root_slope i hi
  have das : HasDerivAt (fun s : ℝ => a*s) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
  have shifted := dr
  rw [← mul_zero a] at shifted
  have num := dr.sub (shifted.comp 0 das)
  rw [((measured_point_response n).2.1 i).deriv]
  convert num.div (di.const_mul 2) denom using 1
  · rfl
  · simp only [Pi.sub_apply, Function.comp_apply, mul_zero, sub_self, zero_mul, sub_zero]
    change (_ : ℝ) = (_ * (2*(root i 0).im)) / (2*(root i 0).im)^2
    rw [root_zero]
    have h := base_pos
    field_simp

/-- Outside a finite set every mismatched preparation has a nonzero
opposite temporal component at all sufficiently small nonzero strengths.
The strength neighborhood can depend on the site and on a. -/
theorem far_release (a : ℝ) (ha : a ≠ 1) :
    ∀ᶠ i : Site in cofinite, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Stage1.FreelyEvolves (1/19) (history s) ∧
      Complex.normSq (root i s) = 1 ∧ Complex.normSq (root i (a*s)) = 1 ∧
      admixture i 1 s = 0 ∧ admixture i a s ≠ 0 := by
  have outside : ∀ᶠ i : Site in cofinite, i ≠ 0 := by
    exact (Set.finite_singleton (0 : Site)).compl_mem_cofinite
  have pos : (0:ℝ) < 1/(4*Real.pi) := by positivity
  filter_upwards [outside, c19_slice_kernel_asymptotic.eventually (lt_mem_nhds pos)]
    with i hi h
  have ne : c19SliceKernel i ≠ 0 := by
    intro e
    change 0 < latticeRadius i * c19SliceKernel i at h
    simp [e] at h
  have slopeNe : deriv (fun s => relativeDent s 0 i) 0 ≠ 0 := by
    rw [((measured_point_response 0).2.1 i).deriv]
    exact div_ne_zero ne (by norm_num)
  have nonzero := (preparation_slope 0 i hi a).eventually_ne (c := 0)
    (div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha))
      sensitivity_pos.ne') slopeNe) (mul_ne_zero two_ne_zero base_pos.ne'))
  have scale : Tendsto (fun s : ℝ => a*s) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => a*s) by fun_prop).tendsto 0
  have ok := admissible_root i hi
  filter_upwards [nonzero, point_histories.filter_mono nhdsWithin_le_nhds,
    ok.filter_mono nhdsWithin_le_nhds,
    (scale.eventually ok).filter_mono nhdsWithin_le_nhds] with s hn run hs ht
  refine ⟨run.1, hs.1, ht.1, ?_, ?_⟩
  · simp only [admixture, one_mul, (no_mixing _ _ hs.2.1).2 rfl]
  · exact fun eq => hn (by rw [eq]; rfl)

end LeanNewton
end
