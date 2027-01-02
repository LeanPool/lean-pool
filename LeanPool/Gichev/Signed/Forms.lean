/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Chain
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Ternary forms, sphere averages and local coordinates -/

@[expose] public section

open Finset MeasureTheory MvPolynomial unitInterval Real
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- Real polynomials in the three ambient coordinates of the sphere. -/
abbrev Form := MvPolynomial (Fin 3) ℝ
/-- The Euclidean space of real triples containing the sphere. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- The sphere of radius one centered at the origin of `Space`. -/
abbrev Sphere := Metric.sphere (0 : Space) 1

/-- Homogeneity together with the vanishing Euclidean Laplacian. -/
def Harmonic (n : ℕ) (f : Form) : Prop :=
  f.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i f) = 0

/-- Surface area measure on the sphere induced by Euclidean volume. -/
def area : Measure Sphere := (volume : Measure Space).toSphere

/-- The restriction of a ternary polynomial to a point of the unit sphere. -/
def value (f : Form) (z : Sphere) : ℝ := eval (EuclideanSpace.equiv (Fin 3) ℝ z.val) f

/-- The integral of `f` over the unit sphere divided by its total area. -/
def average (f : Form) : ℝ := (area.real Set.univ)⁻¹ * ∫ z, value f z ∂area

theorem on_sphere_ne_zero {d : ℕ} {f : Form} (hf : f.IsHomogeneous d)
    (hne : f ≠ 0) : ∃ z : Sphere, value f z ≠ 0 := by
  by_contra! h
  apply hne
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let v := e.symm x
  have he : e v = x := e.apply_symm_apply x
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    have := (show 0 < x 0 from hx 0 trivial)
    rw [← he] at this
    exact lt_irrefl _ this
  have hm : ‖v‖⁻¹ • v ∈ Sphere := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hh := h ⟨_, hm⟩
  change eval (e (‖v‖⁻¹ • v)) f = 0 at hh
  rw [map_smul, he, hf.eval_smul] at hh
  rw [map_zero]
  exact (mul_eq_zero.mp hh).resolve_left
    (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)))

/-- Strict positivity on every nonzero homogeneous square follows
from the actual sphere measure and polynomial evaluation. -/
theorem average_square_pos {d : ℕ} {f : Form} (hf : f.IsHomogeneous d)
    (hne : f ≠ 0) : 0 < average (f ^ 2) := by
  let : IsFiniteMeasure area := by unfold area; infer_instance
  let : area.IsOpenPosMeasure := by unfold area; infer_instance
  let : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  obtain ⟨z, hz⟩ := on_sphere_ne_zero hf hne
  have hc : Continuous (value (f ^ 2)) := (MvPolynomial.continuous_eval _).comp
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtypeVal)
  apply mul_pos (inv_pos.mpr measureReal_univ_pos)
  apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) _ (x := z)
  · simpa only [value, map_pow] using pow_ne_zero 2 hz
  · intro y
    simp only [value, map_pow, Pi.zero_apply]
    exact sq_nonneg _

/-- The coordinate triple `(p₁, p₂, 1)` representing an affine point. -/
def affine (p : Point) : Fin 3 → ℝ := ![p.1, p.2, 1]

/-- The value of `f` at the affine point `p` in the chart `Z = 1`. -/
def onChart (f : Form) (p : Point) : ℝ := eval (affine p) f

/-- Expand on Z = 1 around p. The order is the least total degree of
a nonzero term in the translated bivariate polynomial. -/
def translated (p : Point) (f : Form) : MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 + C p.1, X 1 + C p.2, 1] f

/-- The least degree of a nonzero term after translating the chart polynomial to `p`. -/
def orderAt (p : Point) (f : Form) : ℕ :=
  sInf {j : ℕ | ∃ d ∈ (translated p f).support, d.degree = j}

/-- The determinant of the affine derivative of the map `(f, g)` at `p`. -/
def jacobian (f g : Form) (p : Point) : ℝ :=
  onChart (pderiv 0 f) p * onChart (pderiv 1 g) p -
  onChart (pderiv 1 f) p * onChart (pderiv 0 g) p

/-- The circle centered at `p` traced through angle `2πt` with radial parameter `r`. -/
def around (p : Point) (r : ℝ) (t : I) : Point :=
  (p.1 + r * cos (2 * π * t), p.2 + r * sin (2 * π * t))

/-- The complex number with real part `f` and imaginary part `g` in the affine chart. -/
def pairAt (f g : Form) (p : Point) : ℂ := ⟨onChart f p, onChart g p⟩

theorem onChart_continuous (f : Form) : Continuous (onChart f) := by
  apply (MvPolynomial.continuous_eval f).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [affine] <;> fun_prop

theorem around_continuous (p : Point) (r : ℝ) : Continuous (around p r) := by
  unfold around
  fun_prop

/-- The actual curve used for the winding number. -/
def circle (f g : Form) (p : Point) (r : ℝ)
    (h : ∀ t, pairAt f g (around p r t) ≠ 0) : Boundary where
  path := ⟨fun t => pairAt f g (around p r t), by
    let u := (onChart_continuous f).comp (around_continuous p r)
    let v := (onChart_continuous g).comp (around_continuous p r)
    have hcont := (Complex.continuous_ofReal.comp u).add
      ((Complex.continuous_ofReal.comp v).mul (continuous_const (y := Complex.I)))
    refine hcont.congr ?_
    intro t
    exact Complex.re_add_im (pairAt f g (around p r t))⟩
  closes := by simp [around, Real.cos_two_pi, Real.sin_two_pi]
  avoids := h

/-- A homogeneous matrix expressing f and g in the two linear forms
vanishing at the chosen projective point. -/
structure Rows (n : ℕ) (f g : Form) (p : Point) where
  /-- The coefficient of `X - p₁ Z` in the first row, which represents `f`. -/
  a : Form
  /-- The coefficient of `Y - p₂ Z` in the first row, which represents `f`. -/
  b : Form
  /-- The coefficient of `X - p₁ Z` in the second row, which represents `g`. -/
  c : Form
  /-- The coefficient of `Y - p₂ Z` in the second row, which represents `g`. -/
  d : Form
  ha : a.IsHomogeneous (n - 1)
  hb : b.IsHomogeneous (n - 1)
  hc : c.IsHomogeneous (n - 1)
  hd : d.IsHomogeneous (n - 1)
  first : f = a * (X 0 - C p.1 * X 2) + b * (X 1 - C p.2 * X 2)
  second : g = c * (X 0 - C p.1 * X 2) + d * (X 1 - C p.2 * X 2)

variable {n : ℕ} {f g : Form} {p : Point}

/-- The polynomial `ad - bc` of the two homogeneous rows at a common zero. -/
def Rows.det (D : Rows n f g p) : Form := D.a * D.d - D.b * D.c

theorem Rows.homogeneous (D : Rows n f g p) :
    D.det.IsHomogeneous (n - 1 + (n - 1)) := (D.ha.mul D.hd).sub (D.hb.mul D.hc)

theorem Rows.adjugate (D : Rows n f g p) :
    (X 0 - C p.1 * X 2) * D.det = D.d * f - D.b * g ∧
    (X 1 - C p.2 * X 2) * D.det = D.a * g - D.c * f := by
  constructor
  · calc
      _ = D.d * (D.a * (X 0 - C p.1 * X 2) + D.b * (X 1 - C p.2 * X 2)) -
          D.b * (D.c * (X 0 - C p.1 * X 2) + D.d * (X 1 - C p.2 * X 2)) := by
            unfold Rows.det; ring
      _ = _ := congrArg₂ (· - ·) (congrArg (D.d * ·) D.first.symm)
        (congrArg (D.b * ·) D.second.symm)
  · calc
      _ = D.a * (D.c * (X 0 - C p.1 * X 2) + D.d * (X 1 - C p.2 * X 2)) -
          D.c * (D.a * (X 0 - C p.1 * X 2) + D.b * (X 1 - C p.2 * X 2)) := by
            unfold Rows.det; ring
      _ = _ := congrArg₂ (· - ·) (congrArg (D.a * ·) D.second.symm)
        (congrArg (D.c * ·) D.first.symm)

theorem Rows.at_root (D : Rows n f g p) : onChart D.det p = jacobian f g p := by
  have hx : ∀ a b h : Form, h = a * (X 0 - C p.1 * X 2) + b * (X 1 - C p.2 * X 2) →
      onChart (pderiv 0 h) p = onChart a p ∧ onChart (pderiv 1 h) p = onChart b p := by
    rintro a b h rfl
    simp [onChart, affine, pderiv_X, Derivation.leibniz]
  obtain ⟨h₁, h₂⟩ := hx _ _ _ D.first
  obtain ⟨h₃, h₄⟩ := hx _ _ _ D.second
  rw [jacobian, h₁, h₂, h₃, h₄]
  simp [Rows.det, onChart]

theorem Rows.at_other (D : Rows n f g p) {q : Point} (hq : q ≠ p)
    (hf : onChart f q = 0) (hg : onChart g q = 0) : onChart D.det q = 0 := by
  have hx := congrArg (eval (affine q)) D.adjugate.1
  have hy := congrArg (eval (affine q)) D.adjugate.2
  unfold onChart at hf hg ⊢
  simp only [map_mul, map_sub, hf, hg, eval_X, eval_C, mul_zero, sub_zero] at hx hy
  by_contra hn
  have he := (mul_eq_zero.mp hx).resolve_right hn
  have he' := (mul_eq_zero.mp hy).resolve_right hn
  exact hq (Prod.ext (by simpa [affine, sub_eq_zero] using he)
    (by simpa [affine, sub_eq_zero] using he'))

end ForgetDB.Harmonics.Signed
