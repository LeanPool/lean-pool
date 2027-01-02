/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Quotient

/-! # The two unit representatives of each projective root -/

@[expose] public section

open MvPolynomial
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- The points of the unit sphere where both `f` and `g` vanish. -/
abbrev SphereZero (f g : Form) := {z : Sphere // value f z = 0 ∧ value g z = 0}

/-- The linear coordinate equivalence from Euclidean three-space to real triples. -/
def coords := EuclideanSpace.equiv (Fin 3) ℝ

/-- The affine coordinates obtained by dividing the first two components of `z` by the third. -/
def pointOf (z : Sphere) : Point :=
  let v := coords z.val
  (v 0 / v 2, v 1 / v 2)

/-- The chart includes every real projective intersection. -/
def NoRealInfinity (f g : Form) : Prop :=
  ∀ z : SphereZero f g, coords z.val.val 2 ≠ 0

/-- The vector `(p₁, p₂, 1)` in Euclidean three-space before normalization. -/
def vector (p : Point) : Space := coords.symm (affine p)

@[simp] theorem coords_vector (p : Point) : coords (vector p) = affine p :=
  coords.apply_symm_apply _

theorem vector_ne_zero (p : Point) : vector p ≠ 0 := by
  intro h
  have he := coords_vector p
  rw [h, map_zero] at he
  have : (0 : ℝ) = 1 := congrFun he 2
  exact zero_ne_one this

/-- The reciprocal length of `vector p` with the sign chosen by `b`. -/
def scale (p : Point) (b : Bool) : ℝ := if b then ‖vector p‖⁻¹ else -‖vector p‖⁻¹

theorem scale_pos (p : Point) : 0 < ‖vector p‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (vector_ne_zero _))

theorem scale_ne_zero (p : Point) (b : Bool) : scale p b ≠ 0 := by
  cases b <;> simp [scale, (scale_pos p).ne']

/-- One of the two antipodal unit vectors above `p`, selected by `b`. -/
def liftPoint (p : Point) (b : Bool) : Sphere :=
  ⟨scale p b • vector p, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    cases b <;> simp [scale, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
      (vector_ne_zero p))]⟩

@[simp] theorem pointOf_lift (p : Point) (b : Bool) : pointOf (liftPoint p b) = p := by
  simp [pointOf, liftPoint, affine, scale_ne_zero]

theorem lift_eq (p : Point) {a b : Bool} (h : liftPoint p a = liftPoint p b) : a = b := by
  have he := congrArg (fun z : Sphere => coords z.val 2) h
  have hp := scale_pos p
  cases a <;> cases b <;> simp [liftPoint, affine, scale] at he ⊢ <;> linarith

variable {P : Type} {n : ℕ} {f g : Form}

theorem lift_value (hf : f.IsHomogeneous n) (p : Point) (b : Bool) :
    value f (liftPoint p b) = scale p b ^ n * onChart f p := by
  change eval (coords (scale p b • vector p)) f = _
  rw [map_smul, coords_vector, hf.eval_smul]
  rfl

theorem point_decomposition (z : Sphere) (hz : coords z.val 2 ≠ 0) :
    coords z.val = coords z.val 2 • affine (pointOf z) := by
  funext i
  fin_cases i <;> simp [affine, pointOf, mul_div_cancel₀ _ hz]

theorem point_rep (z : Sphere) (hz : coords z.val 2 ≠ 0) :
    ∃ b, liftPoint (pointOf z) b = z := by
  let c := coords z.val 2
  have he : z.val = c • vector (pointOf z) := by
    apply coords.injective
    rw [map_smul, coords_vector]
    exact point_decomposition z hz
  have hu : ‖z.val‖ = 1 := by simp
  have hc : |c| = ‖vector (pointOf z)‖⁻¹ := by
    rw [he, norm_smul, Real.norm_eq_abs] at hu
    exact eq_inv_of_mul_eq_one_left hu
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h] at hc
    exact ⟨true, Subtype.ext (show ‖vector (pointOf z)‖⁻¹ • vector (pointOf z) = z.val by
      rw [← hc]; exact he.symm)⟩
  · rw [abs_of_nonpos h] at hc
    exact ⟨false, Subtype.ext (show -‖vector (pointOf z)‖⁻¹ • vector (pointOf z) = z.val by
      rw [← hc, neg_neg]; exact he.symm)⟩

/-- The common spherical zero obtained by choosing a sign over a chart center. -/
def Chart.lift (D : Chart P n f g) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (ib : P × Bool) : SphereZero f g := by
  obtain ⟨h₁, h₂⟩ := (D.roots (D.center ib.1)).mpr ⟨ib.1, rfl⟩
  exact ⟨liftPoint (D.center ib.1) ib.2, by rw [lift_value hf, h₁, mul_zero],
    by rw [lift_value hg, h₂, mul_zero]⟩

theorem Chart.bijective_lift (D : Chart P n f g)
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (hinf : NoRealInfinity f g) :
    Function.Bijective (D.lift hf hg) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : liftPoint (D.center i) a = liftPoint (D.center j) b := congrArg Subtype.val h
    have hij := D.distinct (by simpa using congrArg pointOf he : D.center i = D.center j)
    subst j
    rw [lift_eq _ he]
  · intro z
    obtain ⟨b, hb⟩ := point_rep z.val (hinf z)
    have h₁ := z.property.1
    have h₂ := z.property.2
    rw [← hb, lift_value hf] at h₁
    rw [← hb, lift_value hg] at h₂
    have hn := pow_ne_zero n (scale_ne_zero (pointOf z.val) b)
    obtain ⟨i, hi⟩ := (D.roots _).mp ⟨(mul_eq_zero.mp h₁).resolve_left hn,
      (mul_eq_zero.mp h₂).resolve_left hn⟩
    exact ⟨(i, b), Subtype.ext (by rw [hi] at hb; exact hb)⟩

/-- The bijection between signed chart centers and spherical zeros when none lie at infinity. -/
def Chart.liftEquiv (D : Chart P n f g) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hinf : NoRealInfinity f g) : P × Bool ≃ SphereZero f g :=
  Equiv.ofBijective _ (D.bijective_lift hf hg hinf)

end ForgetDB.Harmonics.Signed
