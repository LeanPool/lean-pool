/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Native
public import LeanPool.C19YoungInterference.Receiver
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Young's directional fringe from a single live native history -/
@[expose] public section

namespace YoungInterference

noncomputable section
open scoped BigOperators Topology
open Filter
open Native

/-- Same launch relocated by an integral lattice displacement, with signed
amplitude of the second source. The two preparations are combined before the
nonlinear evolution runs. -/
def pair {N : ℕ} (d : Torus N) (s : ℝ) (u : Layer N) : Layer N :=
  fun x j => u x j + s * u (x - d) j

private theorem linear_pair {N : ℕ} (h : ℝ) (d : Torus N) (s : ℝ) (p q : Layer N) :
    linearStep h (pair d s p) (pair d s q) = pair d s (linearStep h p q) := by
  funext x j
  have hcomm (v : Stage1Native.C19Neighbor) : shift x v - d = shift (x - d) v := by
    funext k
    change x k + _ - d k = x k - d k + _
    abel
  have hLap : laplace (pair d s q) x j =
      laplace q x j + s * laplace q (x - d) j := by
    unfold laplace
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [pair, hcomm]
    ring
  simp only [linearStep, pair, hLap]
  ring

theorem tangent_pair {N : ℕ} (h : ℝ) (d : Torus N) (s : ℝ) (p q : Layer N) (n : ℕ) :
    tangent h (pair d s p) (pair d s q) n = pair d s (tangent h p q n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [tangent, h₀, h₁, linear_pair, ← tangent]

variable {N : ℕ} [NeZero N]

private def dotIndex (k : Fin 3 → ℤ) (x : Torus N) : ZMod N :=
  ∑ j, (k j : ZMod N) * x j

/-- Fourier channel on the periodic cube, indexed by an integer wavevector. -/
def channel {N : ℕ} [NeZero N] (k : Fin 3 → ℤ) : Character (Torus N) where
  toFun x := ZMod.stdAddChar (∑ j, (k j : ZMod N) * Multiplicative.toAdd x j)
  map_one' := by
    have hz : dotIndex k (0 : Torus N) = 0 := by simp [dotIndex]
    change ZMod.stdAddChar (dotIndex k (0 : Torus N)) = 1
    rw [hz, AddChar.map_zero_eq_one]
  map_mul' x y := by
    have ha (a b : Torus N) : dotIndex k (a + b) = dotIndex k a + dotIndex k b := by
      simp only [dotIndex, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change ZMod.stdAddChar (dotIndex k (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      ZMod.stdAddChar (dotIndex k (Multiplicative.toAdd x)) *
        ZMod.stdAddChar (dotIndex k (Multiplicative.toAdd y))
    rw [ha, AddChar.map_add_eq_mul]

/-- The phase comes from the ordinary periodic Fourier character at the actual
source displacement. Representatives may differ by full turns. -/
def baselinePhase {N : ℕ} (k d : Fin 3 → ℤ) : ℝ :=
  2 * Real.pi * (∑ j, (k j : ℝ) * (d j : ℝ)) / (N : ℝ)

theorem channel_baseline (k d : Fin 3 → ℤ) :
    channel (N := N) k (Multiplicative.ofAdd (wrap d)) =
      phasor (baselinePhase (N := N) k d) := by
  have hc : (∑ j, (k j : ZMod N) * (wrap d) j) =
      ((∑ j, k j * d j : ℤ) : ZMod N) := by push_cast; rfl
  change ZMod.stdAddChar (∑ j, (k j : ZMod N) * (wrap d) j) = _
  rw [hc, ZMod.stdAddChar_coe]
  have he : (2 * (Real.pi : ℂ) * Complex.I * ((∑ j, k j * d j : ℤ) : ℂ) / (N : ℂ)) =
      (baselinePhase (N := N) k d : ℂ) * Complex.I := by
    unfold baselinePhase
    push_cast
    ring
  rw [he, Complex.exp_mul_I]
  apply Complex.ext
  · simp [phasor, ← Complex.ofReal_cos]
  · simp [phasor, ← Complex.ofReal_sin]

/-- Tangent amplitude of one source, from one transverse field component. -/
def single (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) : ℂ :=
  detect w (fun x => (tangent h p q n x 1 : ℂ))

/-- Fourier amplitude of the exact nonlinear transverse field at layer n. -/
def measured (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) (a : ℝ) : ℂ :=
  detect w (fun x => (launched h p q a n x 1 : ℂ))


theorem measured_via_core (w : Character (Torus N)) (h : ℝ)
    (p q : Layer N) (n : ℕ) (a : ℝ) :
    measured w h p q n a =
      detect w (fun x =>
        (LeanEinstein.Stage1.InfiniteDynamics.evolve h
          (lift (prepare a p)) (lift (prepare a q)) n).chi
          (fun j => ((x j).val : ℤ)) 1) := by
  unfold measured launched
  rw [history_lift]
  congr 1
  funext x
  have hx : wrap (N := N) (fun j => ((x j).val : ℤ)) = x := by
    funext j
    simp [wrap]
  change (layers h (prepare a p) (prepare a q) n x 1 : ℂ) =
    (layers h (prepare a p) (prepare a q) n
      (wrap (fun j => ((x j).val : ℤ))) 1 : ℂ)
  rw [hx]

@[simp] theorem measured_zero (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) :
    measured w h p q n 0 = 0 := by
  simp [measured, reference, detect]

theorem measured_derivative (w : Character (Torus N)) (h : ℝ)
    (p q : Layer N) (n : ℕ) : HasDerivAt (measured w h p q n) (single w h p q n) 0 := by
  unfold measured single detect
  have hd := HasDerivAt.sum (u := (Finset.univ : Finset (Torus N))) (fun x _ => by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (launched_derivative h p q n x 1)
    exact hd.const_mul (w (Multiplicative.ofAdd x)))
  convert hd using 1
  · funext a
    simp only [Finset.sum_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  · simp only [Complex.ofRealCLM_apply]

theorem single_pair (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ)
    (d : Torus N) (s : ℝ) :
    single w h (pair d s p) (pair d s q) n =
      (1 + (s : ℂ) * w (Multiplicative.ofAdd d)) * single w h p q n := by
  unfold single
  rw [tangent_pair]
  simp only [pair, Complex.ofReal_add, Complex.ofReal_mul, detect_add]
  rw [detect_mul, show (fun x : Torus N => (tangent h p q n (x - d) 1 : ℂ)) =
    translate d (fun x => (tangent h p q n x 1 : ℂ)) from rfl, detect_translate]
  ring

/-- Punctured weak-launch limit. Dividing the amplitude by the launch strength
and taking squared modulus measures the coefficient of quadratic intensity. -/
def intensity (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) (a : ℝ) : ℝ :=
  Complex.normSq ((a⁻¹ : ℝ) • measured w h p q n a)

theorem intensity_limit (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) :
    Tendsto (intensity w h p q n) (𝓝[≠] 0)
      (𝓝 (Complex.normSq (single w h p q n))) := by
  have hd := (measured_derivative w h p q n).tendsto_slope
  have he : Tendsto (fun a : ℝ => (a⁻¹ : ℝ) • measured w h p q n a)
      (𝓝[≠] 0) (𝓝 (single w h p q n)) := by
    rw [slope_fun_def] at hd
    simpa [measured_zero] using hd
  exact (Complex.continuous_normSq.tendsto _).comp he

/-- Two exact live C19 runs, one with equal signs and the other with opposite
signs, give complementary fringe intensities in the weak-launch limit. Both
are expressed relative to the *same* single-source coefficient. -/
theorem young_live (h : ℝ) (p q : Layer N) (n : ℕ) (k d : Fin 3 → ℤ) :
    let w := channel (N := N) k
    let I := Complex.normSq (single w h p q n)
    let t := baselinePhase (N := N) k d
    Tendsto (intensity w h (pair (wrap d) 1 p) (pair (wrap d) 1 q) n) (𝓝[≠] 0)
      (𝓝 (I * (4 * Real.cos (t / 2) ^ 2))) ∧
    Tendsto (intensity w h (pair (wrap d) (-1) p) (pair (wrap d) (-1) q) n) (𝓝[≠] 0)
      (𝓝 (I * (4 * Real.sin (t / 2) ^ 2))) := by
  dsimp only
  constructor
  · have ht := intensity_limit (channel k) h (pair (wrap d) 1 p) (pair (wrap d) 1 q) n
    rw [single_pair, channel_baseline, Complex.ofReal_one, one_mul, map_mul,
      reinforcement_factor, mul_comm] at ht
    exact ht
  · have ht := intensity_limit (channel k) h (pair (wrap d) (-1) p) (pair (wrap d) (-1) q) n
    rw [single_pair, channel_baseline, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      ← sub_eq_add_neg, map_mul, opposite_factor, mul_comm] at ht
    exact ht

end
end YoungInterference
