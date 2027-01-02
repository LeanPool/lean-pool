/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Annulus

/-!
# Rescaling at the first nonvanishing order
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real
/-- A real polynomial in the two coordinates of an affine chart. -/
abbrev Plane := MvPolynomial (Fin 2) ℝ
/-- The exponent vector of a monomial in two variables. -/
abbrev Powers := Fin 2 →₀ ℕ

theorem at_translate (f : Form) (p : Point) (x y : ℝ) :
    eval ![x, y] (translated p f) = onChart f (p.1 + x, p.2 + y) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [translated, onChart]
  | add a b ha hb => simpa [translated, onChart] using congrArg₂ (· + ·) ha hb
  | mul_X a i ha =>
    unfold translated onChart at *
    rw [map_mul, map_mul, ha, map_mul, aeval_X]
    fin_cases i <;> simp [affine, add_comm]

theorem translate_ne {f : Form} {n : ℕ} (hf : f.IsHomogeneous n) (h : f ≠ 0) (p : Point) :
    translated p f ≠ 0 := by
  intro he
  apply h
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  have hn := (show 0 < x 2 from hx 2 trivial).ne'
  have ha := at_translate f p (x 0 / x 2 - p.1) (x 1 / x 2 - p.2)
  rw [he, map_zero, add_sub_cancel, add_sub_cancel] at ha
  have hb : (x 2) ^ n * onChart f (x 0 / x 2, x 1 / x 2) = 0 := by rw [← ha, mul_zero]
  unfold onChart at hb
  rw [← hf.eval_smul, show x 2 • affine (x 0 / x 2, x 1 / x 2) = x from by
    funext i; fin_cases i <;> simp [affine, mul_div_cancel₀ _ hn]] at hb
  rwa [map_zero]

theorem powers_deg (d : Powers) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem plug (d : Powers) (a x y : ℝ) :
    eval ![x, y] (monomial d a) = a * x ^ (d 0) * y ^ (d 1) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_assoc]

/-- Every nonzero term of the polynomial has total degree at least `k`. -/
def starts (P : Plane) (k : ℕ) := ∀ d ∈ P.support, k ≤ d.degree

theorem starts_at (p : Point) (f : Form) : starts (translated p f) (orderAt p f) :=
  fun d hd => Nat.sInf_le ⟨d, hd, rfl⟩

theorem at_order {f : Form} {n : ℕ} (hf : f.IsHomogeneous n) (h : f ≠ 0) (p : Point) :
    homogeneousComponent (orderAt p f) (translated p f) ≠ 0 := by
  let P := translated p f
  obtain ⟨d, hd⟩ := support_nonempty.mpr (translate_ne hf h p)
  have he : {j : ℕ | ∃ d ∈ P.support, d.degree = j}.Nonempty := ⟨_, d, hd, rfl⟩
  obtain ⟨e, he, he'⟩ := (show ∃ e ∈ P.support, e.degree = orderAt p f from Nat.sInf_mem he)
  intro hz
  have hc := congrArg (fun q : Plane => q.coeff e) hz
  rw [coeff_homogeneousComponent, ite_eq_left he'] at hc
  exact mem_support_iff.mp he hc

/-- Rescale each monomial by the power of the radius left after removing order `k`. -/
def blow (P : Plane) (k : ℕ) (r x y : ℝ) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * r ^ (d.degree - k) * x ^ (d 0) * y ^ (d 1)

variable {P : Plane} {k : ℕ}

theorem blow_eq (h : starts P k) (r x y : ℝ) :
    r ^ k * blow P k r x y = eval ![r * x, r * y] P := by
  conv => rhs; rw [P.as_sum, map_sum]
  rw [blow, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [plug, mul_pow, mul_pow]
  calc
    _ = P.coeff d * (r ^ k * r ^ (d.degree - k)) * x ^ (d 0) * y ^ (d 1) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (h d hd), powers_deg, pow_add]; ring

theorem blow_zero (h : starts P k) (x y : ℝ) :
    blow P k 0 x y = eval ![x, y] (homogeneousComponent k P) := by
  rw [blow, homogeneousComponent_apply, map_sum, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rcases (h d hd).eq_or_lt with he|he
  · simp [← he, plug]
  · simp [he.ne', zero_pow (Nat.sub_pos_of_lt he).ne']

theorem blow_not_zero (h : starts P k) (hne : homogeneousComponent k P ≠ 0) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ blow P k 0 x y ≠ 0 := by
  by_contra! h0
  apply hne
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  let r := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)
  have hx0 : 0 < x 0 := hx 0 trivial
  have hr : 0 < r := by unfold r; positivity
  have he : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity : r ^ 2 ≠ 0), one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  have hh := h0 _ _ he
  rw [blow_zero h, show ![x 0 / r, x 1 / r] = r⁻¹ • x from by
    funext j; fin_cases j <;> simp [div_eq_inv_mul],
    (homogeneousComponent_isHomogeneous _ _).eval_smul] at hh
  rw [map_zero]
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

end ForgetDB.Harmonics.Signed.Gichev
