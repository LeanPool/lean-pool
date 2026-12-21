/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Sampling

/-! Response of the measured quadrature to the complete coupled force. -/

@[expose] public section

namespace LeanEinstein.Wave.Live
noncomputable section
open Stage1Native Stage1Native.SharedAction
open FlatClock (incident)

/-- Sequence of full field layers on the infinite cubic lattice. -/
abbrev Path := ℕ → State CubicSite

/-- Coordinate unit vector in the internal space. -/
def axis (j : Fin 3) : C3 := fun b => if b = j then 1 else 0

theorem project (v : C3) (j : Fin 3) : c3RealPair v (axis j) = (v j).re := by
  fin_cases j <;> simp [c3RealPair, LeanDirac.c3RealPair, axis, Fin.sum_univ_three]

/-- The part of the restoring force beyond the linear spring. The area term
uses both fields at the site and all directed neighbours. -/
def load (s : State CubicSite) (i : CubicSite) (j : Fin 3) : ℝ :=
  (density (s.psi i) + 3 * (density (s.chi i) - 361)^5 / 19^8) * (s.chi i j).re +
    2/361 * c3RealPair (fun l => scalarC19Laplacian infiniteGeometry
      (fun y => wedge (s.chi y) (s.psi y) l) i) (wedge (axis j) (s.psi i))

/-- Real component of the C19 spring response. -/
def spring (s : State CubicSite) (i : CubicSite) (j : Fin 3) : ℝ :=
  (scalarC19Laplacian infiniteGeometry (fun l => s.chi l j) i).re

theorem response {q : Path} (free : Stage1.FreelyEvolves tick q)
    (n : ℕ) (i : CubicSite) (j : Fin 3) :
    ((q (n + 2)).chi i j).re - 2 * ((q (n + 1)).chi i j).re + ((q n).chi i j).re =
      -(2 * tick ^ 2) * spring (q (n + 1)) i j - tick ^ 2 * load (q (n + 1)) i j := by
  let s := q (n+1)
  let v := axis j
  have he := free n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from
    funext fun a => funext fun l => funext fun p => funext fun c =>
      Stage1.incident_is_native a l p c] at he
  obtain ⟨g,hg,hbal⟩ := he i c3Zero v
  have hd := v37_site_slope 19 s i c3Zero v
  dsimp only at hd
  have well := (((density_line_hasDerivAt (s.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (s.chi i) v 0 = s.chi i := by
    funext b
    simp [c3Line, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  rw [line] at well
  have wz (c : C3) : wedge c c3Zero = c3Zero := by
    funext b; fin_cases b <;> simp [wedge, c3Zero, LeanDirac.c3Zero]
  have zp (a : C3) : c3RealPair a c3Zero = 0 := by
    simp [c3RealPair, LeanDirac.c3RealPair, c3Zero, LeanDirac.c3Zero]
  have az (a : C3) : c3Add a c3Zero = a := by
    funext b; simp [c3Add, c3Zero, LeanDirac.c3Add, LeanDirac.c3Zero]
  have grad : HasDerivAt (fun t => incident 19 s i (c3Line (s.psi i) c3Zero t)
      (c3Line (s.chi i) v t)) (load s i j + 2 * spring s i j) 0 := by
    apply (hd.fun_add well).congr_deriv
    simp only [v,load,spring,spring_empty_force_pair,project,zp,wz,az]
    ring
  change c3RealPair (fun b => (q (n+2)).psi i b - 2*s.psi i b + (q n).psi i b) c3Zero +
    1*c3RealPair (fun b => (q (n+2)).chi i b - 2*s.chi i b + (q n).chi i b) (axis j) +
      tick^2*g = 0 at hbal
  rw [zp,project,← grad.unique hg] at hbal
  simp [Complex.mul_re,s] at hbal
  linear_combination hbal

/-- Reference history obeying the centered linear spring equation. -/
def Reference (p : Path) : Prop :=
  ∀ n i j, (p (n+2)).chi i j - 2*(p (n+1)).chi i j + (p n).chi i j =
    ((-(2*tick^2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
      (fun l => (p (n+1)).chi l j) i

/-- Real chi difference between the measured and reference histories. -/
def err (q p : Path) (n : ℕ) (i : CubicSite) (j : Fin 3) : ℝ :=
  ((q n).chi i j).re - ((p n).chi i j).re

/-- Weighted sum over the neighbors of a site. -/
def around (f : CubicSite → ℝ) (i : CubicSite) :=
  ∑ d : C19Neighbor, c19Weight d * f (infiniteGeometry.neighbor i d)

theorem split (s : State CubicSite) (i : CubicSite) (j : Fin 3) :
    spring s i j = 24 * (s.chi i j).re - around (fun l => (s.chi l j).re) i := by
  have wt : ∑ n : C19Neighbor, c19Weight n = 24 := by
    norm_num [c19Weight, LeanDirac.c19Weight, C19Neighbor,Fin.sum_univ_succ]
  simp only [spring,scalarC19Laplacian,Complex.re_sum,Complex.re_ofReal_mul,Complex.sub_re,
    around]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,wt]

theorem transfer {q p : Path} (free : Stage1.FreelyEvolves tick q) (ref : Reference p)
    (n : ℕ) (i : CubicSite) (j : Fin 3) :
    err q p (n + 2) i j =
      (2 - 48 * tick ^ 2) * err q p (n + 1) i j +
      2 * tick ^ 2 * around (fun l => err q p (n + 1) l j) i -
      err q p n i j - tick ^ 2 * load (q (n + 1)) i j := by
  have hp := congrArg Complex.re (ref n i j)
  rw [Complex.re_ofReal_mul] at hp
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, neg_mul] at hp
  have hq := response free n i j
  unfold spring at hq
  simp only [err, around, mul_sub, Finset.sum_sub_distrib]
  have sp := split (p (n+1)) i j
  have sq := split (q (n+1)) i j
  unfold spring around at sp sq
  rw [sp] at hp
  rw [sq] at hq
  linear_combination hq - hp

/-- With matching real launch layers, the entire measured quadrature stays
identical exactly when the three projected contributions cancel at every step.
The imaginary part is free to differ. -/
theorem unchanged {q p : Path} (free : Stage1.FreelyEvolves tick q) (ref : Reference p)
    (first : ∀ i j, err q p 0 i j = 0) (second : ∀ i j, err q p 1 i j = 0) :
    (∀ n i j, err q p n i j = 0) ↔ (∀ n i j, load (q (n + 1)) i j = 0) := by
  constructor
  · intro h n i j
    have e := transfer free ref n i j
    simp only [h, show tick = (1 / 19 : ℝ) from rfl, one_div, inv_pow, mul_zero, around,
      Finset.sum_const_zero, add_zero, sub_self, zero_sub, zero_eq_neg, mul_eq_zero, inv_eq_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, false_or] at e
    exact e
  · intro h n
    induction n using Nat.twoStepInduction with
    | zero => exact first
    | one => exact second
    | more n old now =>
      intro i j
      rw [transfer free ref]
      simp [old,now,h,around]

/-- A site-dependent bound computed from two launch errors and a bound on
the live force. No assumption on later optical errors is needed. -/
def envelope (u v : CubicSite → ℝ) (f : ℕ → CubicSite → ℝ) : ℕ → CubicSite → ℝ
  | 0 => u
  | 1 => v
  | n + 2 => fun i =>
    (2 - 48 * tick ^ 2) * envelope u v f (n + 1) i +
    2 * tick ^ 2 * around (envelope u v f (n + 1)) i +
    envelope u v f n i + tick ^ 2 * f n i

theorem propagate {q p : Path} (free : Stage1.FreelyEvolves tick q) (ref : Reference p)
    {u v : CubicSite → ℝ} {f : ℕ → CubicSite → ℝ}
    (first : ∀ i j, |err q p 0 i j| ≤ u i)
    (second : ∀ i j, |err q p 1 i j| ≤ v i)
    (force : ∀ n i j, |load (q (n + 1)) i j| ≤ f n i) (n : ℕ) :
    ∀ i j, |err q p n i j| ≤ envelope u v f n i := by
  induction n using Nat.twoStepInduction with
  | zero => exact first
  | one => exact second
  | more n h0 h1 =>
    intro i j
    have nb : |around (fun l => err q p (n+1) l j) i| ≤ around (envelope u v f (n+1)) i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [abs_mul,abs_of_pos (c19_weight_positive d)]
      exact mul_le_mul_of_nonneg_left (h1 _ _) (c19_weight_positive d).le
    have c : 0 ≤ 2-48*tick^2 := by rw [show tick = (1/19 : ℝ) from rfl]; norm_num
    rw [transfer free ref, envelope]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (h0 i j))) ?_)
    · rw [abs_mul, abs_of_nonneg c]
      exact mul_le_mul_of_nonneg_left (h1 i j) c
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*tick^2)]
      exact mul_le_mul_of_nonneg_left nb (by positivity)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg tick)]
      exact mul_le_mul_of_nonneg_left (force n i j) (sq_nonneg tick)

/-- Electric readout from adjacent time layers. -/
def electricSample (q : Path) (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :=
  -(((q (n+1)).chi i j).re - ((q n).chi i j).re) / (e*tick)

/-- Face readout from adjacent sites at a common time. -/
def faceSample (q : Path) (e : ℝ) (n : ℕ) (i : CubicSite) (b j : Fin 3) :=
  (((q n).chi (Stage2.CorkscrewMaxwell.shift i b 1) j).re - ((q n).chi i j).re) / e

/-- Magnetic readout assembled from the face samples. -/
def magneticSample (q : Path) (e : ℝ) (n : ℕ) (i : CubicSite) :=
  spin (faceSample q e n i)

/-- Only errors at the points actually read by the difference operators enter. -/
def Window (R : ℕ → CubicSite → ℝ) (n : ℕ) (i : CubicSite) (r : ℝ) : Prop :=
  R n i ≤ r ∧ R (n+1) i ≤ r ∧ ∀ b, R n (Stage2.CorkscrewMaxwell.shift i b 1) ≤ r

theorem observe {q p : Path} {R : ℕ → CubicSite → ℝ}
    (h : ∀ n i j, |err q p n i j| ≤ R n i) {n : ℕ} {i : CubicSite} {e r : ℝ}
    (he : 0 < e) (w : Window R n i r) (j : Fin 3) :
    |electricSample q e n i j - electricSample p e n i j| ≤ 38 * (r / e) ∧
    |magneticSample q e n i j - magneticSample p e n i j| ≤ 4 * (r / e) := by
  have faceBound (b l : Fin 3) :
      |faceSample q e n i b l - faceSample p e n i b l| ≤ 2 * (r / e) := by
    let y := Stage2.CorkscrewMaxwell.shift i b 1
    rw [show faceSample q e n i b l - faceSample p e n i b l =
      (err q p n y l - err q p n i l) / e by unfold faceSample err y; ring,
      abs_div,abs_of_pos he,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ he.le
    exact (abs_sub _ _).trans (by linarith [(h n y l).trans (w.2.2 b), (h n i l).trans w.1])
  constructor
  · rw [show electricSample q e n i j - electricSample p e n i j =
      (err q p n i j - err q p (n+1) i j) * 19 / e by
        unfold electricSample err; rw [show tick = (1/19 : ℝ) from rfl]; ring,
      abs_div,abs_mul,abs_of_pos he,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ he.le
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 19)]
    linarith [abs_sub (err q p n i j) (err q p (n+1) i j),
      (h n i j).trans w.1,(h (n+1) i j).trans w.2.1]
  · have go (a b : Fin 3) :
        |faceSample q e n i a b - faceSample q e n i b a -
          (faceSample p e n i a b - faceSample p e n i b a)| ≤ 4 * (r / e) := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (by linarith [faceBound a b,faceBound b a])
    fin_cases j
    · exact go 1 2
    · exact go 2 0
    · exact go 0 1

end
end LeanEinstein.Wave.Live
