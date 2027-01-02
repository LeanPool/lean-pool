/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Laplace
public import LeanPool.Gichev.Signed.Forms
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases

/-! Lift the canonical angular matrix to homogeneous ternary polynomials. -/

@[expose] public section
noncomputable section
open Real Finset MvPolynomial
open scoped Polynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

theorem unit_coordinates (u : Signed.Sphere) :
    u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 = 1 := by
  have hn := u.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  rw [← Fin.sum_univ_three (fun i => u.val i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]

theorem covers (u : Signed.Sphere) :
    ∃ h ∈ Set.Icc (-1 : ℝ) 1, ∃ t, EuclideanSpace.equiv (Fin 3) ℝ u.val = point h t := by
  let c : ℂ := ⟨u.val 0, u.val 1⟩
  have hu := unit_coordinates u
  have hh : u.val 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (u.val 0), sq_nonneg (u.val 1)]
  have he : radius (u.val 2) = ‖c‖ := by
    rw [radius, Complex.norm_def, Complex.normSq_apply]
    congr 1
    change 1 - u.val 2 ^ 2 = u.val 0 * u.val 0 + u.val 1 * u.val 1
    linarith
  refine ⟨u.val 2, hh, c.arg, ?_⟩
  funext i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg c).symm.trans (congrArg (· * cos c.arg) he.symm)
  · exact (Complex.norm_mul_sin_arg c).symm.trans (congrArg (· * sin c.arg) he.symm)
  · rfl

theorem ext_sphere {d : ℕ} {p r : R} (hp : p.IsHomogeneous d) (hr : r.IsHomogeneous d)
    (he : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = eval (point h t) r) : p = r := by
  by_contra hn
  obtain ⟨u, hu⟩ := Signed.on_sphere_ne_zero (hp.sub hr) (sub_ne_zero.mpr hn)
  obtain ⟨h, hh, t, ht⟩ := covers u
  exact hu (by rw [Signed.value, ht, map_sub, he _ hh t, sub_self])

/-- The height profile `q` on the unit sphere extends to a homogeneous form of degree `d`. -/
def Lift (d : ℕ) (q : ℝ[X]) : Prop :=
  ∃ p : R, p.IsHomogeneous d ∧ ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = q.eval h

theorem raw_diff (d m : ℕ) :
    (raw (d + 1) m).derivative = Polynomial.C (-eigen (d + 1) m) * raw d (m + 1) := by
  rw [raw_succ, derivative_step, raw_ode, ← sub_mul, ← map_sub]
  have he : -eigen d (m + 1) - 2 * ((m : ℝ) + 1) = -eigen (d + 1) m := by
    unfold eigen
    push_cast
    ring
  rw [he]

/-- Multiplication by 1−z² lifts to multiplication by X²+Y² on the sphere. -/
theorem lift_raw (d m : ℕ) : Lift d (raw d m) := by
  induction d using Nat.twoStepInduction generalizing m with
  | zero =>
    refine ⟨1, isHomogeneous_one _ _, ?_⟩
    intro h _ t
    rw [map_one, raw_zero, Polynomial.eval_one]
  | one =>
    refine ⟨C (-(2 * ((m : ℝ) + 1))) * z, (isHomogeneous_X ℝ _).C_mul _, ?_⟩
    intro h _ t
    rw [map_mul, eval_C, z, eval_X, raw_succ, raw_zero, step]
    change -(2 * ((m : ℝ) + 1)) * h = _
    simp
  | more d ih ih' =>
    obtain ⟨P, hp, ep⟩ := ih (m + 1 + 1)
    obtain ⟨Q, hq, eq⟩ := ih' (m + 1)
    let c := -eigen (d + 1) (m + 1)
    refine ⟨(C c * P) * (rho - z ^ 2) - C (2 * ((m : ℝ) + 1)) * (Q * z),
      ((hp.C_mul _).mul (rho_degree.sub (isHomogeneous_X_pow _ _))).sub
        ((hq.mul (isHomogeneous_X ℝ _)).C_mul _), ?_⟩
    intro h hh t
    simp only [map_sub, map_mul, eval_C, ep h hh t, eq h hh t, rho_eval hh t, map_pow, z, eval_X]
    rw [raw_succ (d + 1) m, step, raw_diff]
    simp only [point, v, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
    change c * _ * (1 - h ^ 2) - _ * (_ * h) = _
    unfold c
    ring

theorem lift_base (d m : ℕ) : Lift d (base d m) := by
  obtain ⟨P, hp, ep⟩ := lift_raw d m
  refine ⟨C (scale d m) * P, hp.C_mul _, ?_⟩
  intro h hh t
  rw [map_mul, eval_C, ep h hh t, base, Polynomial.eval_mul, Polynomial.eval_C]

variable {n : ℕ}

theorem lift_row (A : Fin n → Coeff) :
    ∃ p : R, p.IsHomogeneous (n - 1) ∧
      ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = rowX A h t := by
  let L (i : Fin n) := lift_base (n - (i.val + 1)) (i.val + 1)
  let Q (i : Fin n) := Classical.choose (L i)
  refine ⟨∑ i, Q i * solid i.val (A i), IsHomogeneous.sum _ _ _ ?_, ?_⟩
  · intro i _
    have hd : (Q i * solid i.val (A i)).IsHomogeneous (n - (i.val + 1) + i.val) :=
      (Classical.choose_spec (L i)).1.mul (solid_degree _ _)
    rw [show n - (i.val + 1) + i.val = n - 1 by omega] at hd
    exact hd
  · intro h hh t
    rw [map_sum, rowX, wave]
    refine sum_congr rfl fun i _ => ?_
    have he : eval (point h t) (Q i) = (q i).eval h :=
      (Classical.choose_spec (L i)).2 h hh t
    rw [map_mul, he, solid_eval, amplitude, radialPart, Nat.add_zero]
    ring

/-- The restriction of `p` to the sphere has nonzonal harmonic expansion `A`. -/
def Represents (n : ℕ) (p : R) (A : Fin n → Coeff) : Prop :=
  ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = harmonic A h t

theorem point_pole (t : ℝ) : point 1 t = Signed.affine 0 := by
  funext i
  fin_cases i <;> simp [point, radius, Signed.affine]

theorem represents_of_zero {p : R} (hp : Signed.Harmonic n p)
    (hz : Signed.onChart p 0 = 0) : ∃ A, Represents n p A := by
  obtain ⟨F, he⟩ := expand hp.1 hp.2
  have hf : F.value 1 0 = 0 := by
    rw [← he _ (by constructor <;> norm_num) _, point_pole]
    exact hz
  rw [Expansion.at_zero hf] at he
  exact ⟨F.modes, he⟩

theorem factor_polynomial [NeZero n] {p a b : R} {A : Fin n → Coeff} (hp : p.IsHomogeneous n)
    (hA : Represents n p A) (ha : a.IsHomogeneous (n - 1)) (hb : b.IsHomogeneous (n - 1))
    (ea : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) a = rowX A h t)
    (eb : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) b = rowY A h t) :
    p = a * x + b * y := by
  have hd : (a * x + b * y).IsHomogeneous (n - 1 + 1) :=
    (ha.mul (isHomogeneous_X ℝ _)).add (hb.mul (isHomogeneous_X ℝ _))
  have := NeZero.ne n
  rw [show n - 1 + 1 = n by omega] at hd
  apply ext_sphere hp hd
  intro h hh t
  rw [hA h hh t, factor, map_add, map_mul, map_mul, ea h hh t, eb h hh t,
    x, y, eval_X, eval_X]
  rfl

theorem matrix [NeZero n] {f g : R} {A B : Fin n → Coeff}
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (ha : Represents n f A) (hb : Represents n g B) :
    ∃ D : Signed.Rows n f g 0, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t,
      eval (point h t) D.det = determinant A B h t := by
  obtain ⟨a, a₁, a₂⟩ := lift_row A
  obtain ⟨b, b₁, b₂⟩ := lift_row (turn ∘ A)
  obtain ⟨c, c₁, c₂⟩ := lift_row B
  obtain ⟨d, d₁, d₂⟩ := lift_row (turn ∘ B)
  have he := factor_polynomial hf ha a₁ b₁ a₂ b₂
  have he' := factor_polynomial hg hb c₁ d₁ c₂ d₂
  refine ⟨⟨a, b, c, d, a₁, b₁, c₁, d₁, by simpa [x, y] using he, by simpa [x, y] using he'⟩, ?_⟩
  intro h hh t
  change eval (point h t) (a * d - b * c) = _
  rw [map_sub, map_mul, map_mul, a₂ h hh t, b₂ h hh t, c₂ h hh t, d₂ h hh t]
  rfl

end ForgetDB.Harmonics.Angular.Cartesian
