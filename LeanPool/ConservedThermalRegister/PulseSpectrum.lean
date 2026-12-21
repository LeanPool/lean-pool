/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.TranslatedSignEntropy
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Fin

/-! # Complex translated characters and the finite Appendix C entropy bound
One test at each site may depend through a unit-disk phase on already exposed deeper
bits; its value flips sign at its own bit and ignores the shallower ones. -/

@[expose] public section

namespace C200.Entropy

/-- At a node the complex amplitude is known before the next sign is exposed.
Separate left/right subtrees allow arbitrary deeper-bit dependence of later amplitudes. -/
inductive PhaseTree : ℕ → Type
  | nil : PhaseTree 0
  | node {n : ℕ} (z : ℂ) (hz : ‖z‖ ≤ 1) (left right : PhaseTree n) : PhaseTree (n + 1)

/-- The observable attached to the indexed site on a complete canonical binary word. -/
noncomputable def PhaseTree.obs : {n : ℕ} → PhaseTree n → Fin n → Word n → ℂ
  | _, .nil, i, _ => i.elim0
  | _, .node z _ l r, i, (b, w) =>
      Fin.cases (if b then -z else z) (fun j => if b then r.obs j w else l.obs j w) i

/-- Sum over all binary words with complex values. -/
def csum : (n : ℕ) → (Word n → ℂ) → ℂ
  | 0, f => f ()
  | n + 1, f => csum n (fun w => f (false, w)) + csum n (fun w => f (true, w))

private theorem csum_scale (n : ℕ) (z : ℂ) (f : Word n → ℂ) :
    csum n (fun w => z * f w) = z * csum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [csum]
    rw [ih (fun w => f (false, w)), ih (fun w => f (true, w)), mul_add]

private theorem csum_coe (n : ℕ) (f : Word n → ℝ) :
    csum n (fun w => ((f w : ℝ) : ℂ)) = (wordSum n f : ℂ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [csum, wordSum, ih]

/-- Complex means under the actual response law P, not Haar means. -/
noncomputable def PhaseTree.mean {n : ℕ} (g : PhaseTree n) (P : Word n → ℝ) (i : Fin n) : ℂ :=
  csum n (fun w => (P w : ℂ) * g.obs i w)

private theorem norm_mix_sq_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℂ) :
    ‖(p : ℂ) * x + ((1 - p : ℝ) : ℂ) * y‖ ^ 2 ≤ p * ‖x‖ ^ 2 + (1 - p) * ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h := mul_nonneg hp (sub_nonneg.mpr hp1)
  nlinarith [mul_nonneg h (sq_nonneg (x.re - y.re)), mul_nonneg h (sq_nonneg (x.im - y.im))]

private theorem mean_zero {k : ℕ} (p a : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : a ^ 2 ≤ 1)
    (l r : SplitTree k) (z : ℂ) (hz : ‖z‖ ≤ 1) (g h : PhaseTree k) :
    (PhaseTree.node z hz g h).mean (SplitTree.step p a hp hp1 ha l r).mass 0 =
      ((2 * p - 1 : ℝ) : ℂ) * z := by
  simp only [PhaseTree.mean, csum, SplitTree.mass, PhaseTree.obs, Fin.cases_zero,
    Bool.false_eq_true,
    ↓reduceIte, Complex.ofReal_mul]
  have e : ∀ w, (p : ℂ) * (l.mass w : ℂ) * z = ((p : ℂ) * z) * (l.mass w : ℂ) := fun _ => by ring
  have e' : ∀ w, ((1 - p : ℝ) : ℂ) * (r.mass w : ℂ) * -z = (-((1 - p : ℝ) : ℂ) * z) * (r.mass w :
    ℂ) :=
    fun _ => by ring
  simp_rw [e, e', csum_scale, csum_coe, SplitTree.mass_one]
  push_cast
  ring

private theorem mean_succ {k : ℕ} (p a : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : a ^ 2 ≤ 1)
    (l r : SplitTree k) (z : ℂ) (hz : ‖z‖ ≤ 1) (g h : PhaseTree k) (i : Fin k) :
    (PhaseTree.node z hz g h).mean (SplitTree.step p a hp hp1 ha l r).mass i.succ =
      (p : ℂ) * g.mean l.mass i + ((1 - p : ℝ) : ℂ) * h.mean r.mass i := by
  simp only [PhaseTree.mean, csum, SplitTree.mass, PhaseTree.obs, Fin.cases_succ,
    Bool.false_eq_true,
    ↓reduceIte, Complex.ofReal_mul, mul_assoc, csum_scale]

private theorem sum_sq_le_tree {n : ℕ} (t : SplitTree n) (g : PhaseTree n) :
    ∑ i, ‖g.mean t.mass i‖ ^ 2 ≤ 9 * t.loss := by
  induction t with
  | nil => simp [SplitTree.loss]
  | @step k p a hp hp1 ha l r il ir =>
    cases g with
    | node z hz g h =>
      rw [Fin.sum_univ_succ, mean_zero]
      simp_rw [mean_succ]
      have b := bias_sq_le hp hp1
      have hzz : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 + ‖z‖ by
        positivity)]
      have hroot : ‖((2 * p - 1 : ℝ) : ℂ) * z‖ ^ 2 ≤ 9 * bitDeficit p := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_le_mul_of_nonneg_left hzz (sq_nonneg (2 * p - 1))]
      have hm := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ =>
        norm_mix_sq_le p hp hp1 (g.mean l.mass i) (h.mean r.mass i))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm
      change _ ≤ 9 * (bitDeficit p + p * l.loss + (1 - p) * r.loss)
      linarith [mul_le_mul_of_nonneg_left (il g) hp, mul_le_mul_of_nonneg_left (ir h)
        (sub_nonneg.mpr hp1)]

private def zeroTest : (n : ℕ) → SignTest n
  | 0 => .nil
  | n + 1 => .node 0 (by norm_num) (zeroTest n) (zeroTest n)

/-- Sum of squared means of all triangular complex sign observables is bounded by
nine times the entropy deficit. This applies on the complete finite binary word,
for arbitrary probability mass, including zeros, and allows zero inactive sites. -/
theorem PhaseTree.fourier_entropy_budget {n : ℕ} (g : PhaseTree n) (P : Word n → ℝ)
    (hP : ∀ w, 0 ≤ P w) (h1 : wordSum n P = 1) :
    ∑ i, ‖g.mean P i‖ ^ 2 ≤ 9 * (n * Real.log 2 + wordSum n (fun w => P w * Real.log (P w))) := by
  obtain ⟨t, ht, _⟩ := (zeroTest n).realize P hP h1
  have eqP : t.mass = P := funext ht
  simpa only [t.loss_eq_shannon, eqP] using sum_sq_le_tree t g

end C200.Entropy
namespace C200.Entropy

/-- The j-th revealed bit of a fixed-length deepest-first canonical word. -/
def bitAt : {n : ℕ} → Word n → Fin n → Bool
  | 0, _, i => i.elim0
  | _ + 1, (b, w), i => Fin.cases b (fun j => bitAt w j) i

/-- List of bits revealed strictly before site j (no current or future bit). -/
def prefixAt : {n : ℕ} → Word n → Fin n → List Bool
  | 0, _, i => i.elim0
  | _ + 1, (b, w), i => Fin.cases [] (fun j => b :: prefixAt w j) i

/-- Tabulate an arbitrary unit-disk phase depending only on the deeper prefix. -/
noncomputable def phaseFrom : (n : ℕ) → (A : List Bool → ℂ) → (∀ v, ‖A v‖ ≤ 1) → PhaseTree n
  | 0, _, _ => .nil
  | n + 1, A, h => .node (A []) (h [])
    (phaseFrom n (fun v => A (false :: v)) (fun v => h (false :: v)))
    (phaseFrom n (fun v => A (true :: v)) (fun v => h (true :: v)))

/-- Observable is exactly the sign at the first half-phase and the known deeper phase. -/
theorem phaseFrom_obs (n : ℕ) (A : List Bool → ℂ) (h : ∀ v, ‖A v‖ ≤ 1)
    (i : Fin n) (w : Word n) : (phaseFrom n A h).obs i w =
      (if bitAt w i then -(A (prefixAt w i)) else A (prefixAt w i)) := by
  induction n generalizing A with
  | zero => exact i.elim0
  | succ k ih =>
    rcases w with ⟨b, w⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> rfl
    · cases b
      · exact ih _ _ j w
      · exact ih _ _ j w

/-- Concrete character with dyadic half-phase at its pivot. Deeper 1-bits multiply
by their individual phase factors. There is no term from a shallower bit. -/
noncomputable def deeperPhase (Z : ℕ → ℕ → ℂ) (v : List Bool) : ℂ :=
  ∏ j : Fin v.length, if v[j.val] then Z v.length j else 1

private theorem deeperPhase_norm (Z : ℕ → ℕ → ℂ) (hZ : ∀ i j, ‖Z i j‖ ≤ 1) (v : List Bool) :
    ‖deeperPhase Z v‖ ≤ 1 := by
  rw [deeperPhase, norm_prod]
  calc
    _ ≤ ∏ _j : Fin v.length, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro j _; exact norm_nonneg _
      · intro j _; split <;> simp [hZ]
    _ = _ := by simp

/-- Optional site weights zero out unused or non-core placements. -/
noncomputable def pulseObs (mask : ℕ → ℝ) (Z : ℕ → ℕ → ℂ) {n : ℕ} (w : Word n) (i : Fin n) : ℂ :=
  let v := prefixAt w i
  let a := (mask v.length : ℂ) * deeperPhase Z v
  if bitAt w i then -a else a

/-- Direct entropy budget for the translated half-phase characters on full actual binary words.
The means in the left side are literal leaf sums, not auxiliary tree objects. -/
theorem translated_character_entropy_budget {n : ℕ} (P : Word n → ℝ) (hP : ∀ w, 0 ≤ P w)
    (h1 : wordSum n P = 1) (mask : ℕ → ℝ) (hmask : ∀ i, |mask i| ≤ 1)
    (Z : ℕ → ℕ → ℂ) (hZ : ∀ i j, ‖Z i j‖ ≤ 1) :
    ∑ i : Fin n, ‖csum n (fun w => (P w : ℂ) * pulseObs mask Z w i)‖ ^ 2 ≤
      9 * (n * Real.log 2 + wordSum n (fun w => P w * Real.log (P w))) := by
  let A := fun v : List Bool => (mask v.length : ℂ) * deeperPhase Z v
  have hA : ∀ v, ‖A v‖ ≤ 1 := by
    intro v
    dsimp [A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hmask _) (deeperPhase_norm Z hZ v) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hg := (phaseFrom n A hA).fourier_entropy_budget P hP h1
  simpa only [PhaseTree.mean, phaseFrom_obs, pulseObs, A] using hg

end C200.Entropy
