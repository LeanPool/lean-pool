/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Odd
public import LeanPool.Gichev.Arcs.HigherHarmonics

/-!
# Antipodal symmetry of homogeneous zero sets
-/

@[expose] public section

noncomputable section
namespace Extremal
open MvPolynomial Finset OddZero
open ForgetDB.Harmonics.Signed.Gichev.Higher
variable {ι J : Type} [Fintype ι] [Fintype J] {m : ℕ}

/-- The real part of a complex polynomial evaluated at real coordinates. -/
def val (p : Poly ι) (x : ι → ℝ) : ℝ := (eval (fun i => (x i : ℂ)) p).re
/-- The real parts of all the forms vanish at the point `x` on the unit sphere. -/
def Roots (p : J → Poly ι) (x : ι → ℝ) : Prop :=
  (∑ i, (x i) ^ 2) = 1 ∧ ∀ j, val (p j) x = 0

omit [Fintype ι] in
lemma val_smul {p : Poly ι} {d : ℕ} (h : p.IsHomogeneous d) (r : ℝ) (x : ι → ℝ) :
    val p (r • x) = r ^ d * val p x := by
  have hh : (fun i => ((r • x) i : ℂ)) = (r : ℂ) • (fun i => (x i : ℂ)) := by
    funext; simp
  rw [val, hh, h.eval_smul, ←Complex.ofReal_pow]
  simp only [val, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Unequal degrees are allowed in the antipodal lower bound. -/
theorem antipodes [NeZero m] (hi : Fintype.card ι = m + 1) (hj : Fintype.card J = m)
    (p : J → Poly ι) (d : J → ℕ) (hp : ∀ j, (p j).IsHomogeneous (d j))
    (ho : ∀ j, Odd (d j)) :
    ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x) := by
  classical
  let a := Fintype.equivFinOfCardEq hi
  let b := Fintype.equivFinOfCardEq hj
  let f : V (m + 1) → V m := fun x j => val (p (b.symm j)) (fun i => x (a i))
  have cf : Continuous f := by
    apply continuous_pi
    intro j
    exact Complex.continuous_re.comp ((continuous_eval (p (b.symm j))).comp
      (continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply (a i)))))
  have ofn : ∀ x, f (-x) = -f x := by
    intro x;funext j
    have eq := val_smul (hp (b.symm j)) (-1) (fun i => x (a i))
    rw [(ho _).neg_one_pow, neg_one_smul, neg_one_mul] at eq
    exact eq
  obtain ⟨x, hx, hf⟩ := odd_zero f cf ofn
  let y (i : ι) := x (a i)
  have hy : ∃ i, y i ≠ 0 := by
    by_contra! h
    apply hx;funext t
    simpa [y] using h (a.symm t)
  obtain ⟨i, hi'⟩ := hy
  let q := ∑ i, (y i) ^ 2
  have hq : 0 < q := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi'⟩
  let r := (Real.sqrt q)⁻¹
  have hr : r ≠ 0 := by unfold r; positivity
  have hyz (j) : val (p j) y = 0 := by
    simpa [f, y] using congrFun hf (b j)
  have H (s : ℝ) (hs : s ^ 2 * q = 1) : Roots p (s • y) := by
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←mul_sum]
      exact hs
    intro j
    rw [val_smul (hp j), hyz, mul_zero]
  have hr2 : r ^ 2 * q = 1 := by unfold r; rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  refine ⟨r • y, ?_, H r hr2, ?_⟩
  · intro he
    have hh : r * y i = -(r * y i) := congrFun he i
    exact mul_ne_zero hr hi' (by linarith)
  rw [←neg_smul]
  exact H _ (by rw [neg_sq, hr2])

end Extremal
