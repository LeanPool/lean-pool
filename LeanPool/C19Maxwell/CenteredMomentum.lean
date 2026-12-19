/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.NativeEnergy

/-! The centered momentum density of an exact prepared carrier.
All site samples below belong to the same discrete history. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology
open Stage1Native Stage1Native.SharedAction
open LeanDirac (latticePhase)
variable {k : V} (m : Mode k)

/-- Translate the site along one chosen coordinate. -/
def moved (i : CubicSite) (j : Fin 3) (s : ℤ) : CubicSite :=
  fun a => i a + if a = j then s else 0

/-- Negative real pairing of the centered time and space differences.
The chord form keeps the normalization explicit. -/
def nativeMomentum (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) : ℝ :=
  let u := (history m e (n+2)).chi i
  let v := (history m e n).chi i
  let a := (history m e (n+1)).chi (moved i j 1)
  let b := (history m e (n+1)).chi (moved i j (-1))
  (density (difference u a) - density (difference u b) -
   density (difference v a) + density (difference v b)) / (8*tick)

theorem centered_pair (u v a b : C3) :
    (density (difference u a) - density (difference u b) -
      density (difference v a) + density (difference v b)) / (8 * tick) =
    -c3RealPair (difference v u) (difference b a) / (4 * tick) := by
  simp only [density,c3RealPair, LeanDirac.c3RealPair,Fin.sum_univ_three,difference,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem moved_phase (p : V) (i : CubicSite) (j : Fin 3) (s : ℤ) :
    latticePhase p (moved i j s) = latticePhase p i + p j * (s : ℝ) := by
  simp [latticePhase, moved, mul_add, Finset.sum_add_distrib, apply_ite Int.cast]

private theorem dist (a b : ℝ) :
    density (difference (carrier m a) (carrier m b)) =
      2 * (1 - Real.cos (a - b)) * strength m := by
  simpa only [add_sub_cancel] using carrier_chord m b (a-b)

theorem native_momentum_eq (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    nativeMomentum m e n i j =
      Real.sin (phaseStep k e) / tick * Real.sin (e * k j) * strength m := by
  simp only [nativeMomentum,history,dist,moved_phase,Int.cast_neg,Int.cast_one,
    mul_one, mul_neg, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,scale]
  generalize latticePhase (scale e k) i = t
  generalize phaseStep k e = w
  generalize e*k j = x
  rw [show t - ((n : ℝ)+2)*w - (t+x-((n : ℝ)+1)*w) = -(w+x) by ring,
      show t - ((n : ℝ)+2)*w - (t+ -x-((n : ℝ)+1)*w) = -(w-x) by ring,
      show t - (n : ℝ)*w - (t+x-((n : ℝ)+1)*w) = w-x by ring,
      show t - (n : ℝ)*w - (t+ -x-((n : ℝ)+1)*w) = w+x by ring]
  rw [Real.cos_neg,Real.cos_neg,Real.cos_add,Real.cos_sub]
  ring

theorem centered_invariant (e : ℝ) (n r : ℕ) (i l : CubicSite) (j : Fin 3) :
    siteKinetic m e n i + sitePotential m e n i =
      siteKinetic m e r l + sitePotential m e r l ∧
    nativeMomentum m e n i j = nativeMomentum m e r l j := by
  simp only [site_kinetic_eq,site_potential_eq,native_momentum_eq,and_self]

theorem momentum_readings (θ : ℝ) (j : Fin 3) :
    momentum m θ j + momentum m (θ - Real.pi / 2) j =
      freq k * k j * strength m := by
  have w (a : Fin 3) : tangent m θ a ^ 2 + tangent m (θ-Real.pi/2) a ^ 2 =
      (m.u a)^2 + (m.v a)^2 := by
    simp [tangent, Real.sin_sub, Real.cos_sub]
    linear_combination ((m.u a)^2 + (m.v a)^2) * Real.sin_sq_add_cos_sq θ
  rw [momentum_formula,momentum_formula]
  unfold strength inner3
  linear_combination (freq k * k j) * (w 0 + w 1 + w 2)

private theorem slope_sin {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a 0) (z : f 0 = 0) :
    Tendsto (fun e => Real.sin (f e) / e) (𝓝[≠] 0) (𝓝 a) := by
  have h := d.sin
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  simpa [z,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

theorem momentum_limit (θ : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    Tendsto (fun e => nativeMomentum m e n i j / e ^ 2) (𝓝[≠] 0)
      (𝓝 (momentum m θ j + momentum m (θ - Real.pi / 2) j)) := by
  rw [momentum_readings]
  have a := slope_sin (phase_derivative k) (by simp [phaseStep])
  have b := slope_sin ((hasDerivAt_id' (0 : ℝ)).mul_const (k j)) (by simp)
  have ht : tick ≠ 0 := by norm_num [tick, ApprovedLight.step]
  have p := (((a.div_const tick).mul b).mul_const (strength m))
  rw [mul_div_cancel_left₀ _ ht,one_mul] at p
  apply p.congr'
  filter_upwards with e
  rw [native_momentum_eq]
  ring

/-- The samples may move with refinement. The exact finite-step invariants
remove any dependency on the center chosen for each observation. -/
theorem joint_limit (θ : ℝ) (n : ℝ → ℕ) (i : ℝ → CubicSite) (j : Fin 3) :
    Tendsto (fun e => ((siteKinetic m e (n e) (i e) + sitePotential m e (n e) (i e)) / e ^ 2,
      nativeMomentum m e (n e) (i e) j / e ^ 2)) (𝓝[≠] 0)
      (𝓝 (energy m θ + energy m (θ - Real.pi / 2),
        momentum m θ j + momentum m (θ - Real.pi / 2) j)) := by
  apply ((energy_limit m θ 0 0).prodMk_nhds (momentum_limit m θ 0 0 j)).congr'
  filter_upwards with e
  obtain ⟨en, mo⟩ := centered_invariant m e 0 (n e) 0 (i e) j
  exact Prod.ext (congrArg (fun a => a / e^2) en) (congrArg (fun a => a / e^2) mo)

end
end LeanEinstein.Wave
