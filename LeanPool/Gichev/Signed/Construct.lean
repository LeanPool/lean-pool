/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Motion

/-! # Constructing the interpolation data

Both forms move along arbitrary homogeneous directions. The original
quotient and the nearby ones are represented in the same n² coordinates.
The choice of rows already supplied by an affine chart is immaterial. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Filter Topology Division

variable {P : Type} {n m : ℕ} {f g F G : Form}

theorem slice_multiple (m : ℕ) (hf : f.IsHomogeneous n) (p : Form) :
    ∃ a : Slice.low n m, homogeneousComponent m (p * f) = a.val * f := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [add_mul, map_add, ha, hb, Submodule.coe_add, add_mul]⟩
  | monomial d c =>
    have hd := isHomogeneous_monomial (d := d) c rfl
    rw [homogeneousComponent_of_mem (hd.mul hf)]
    split
    · have hp : monomial d c ∈ Slice.low n m := by
        rw [Slice.low, ite_eq_left (by omega : n ≤ m), show m - n = d.degree by omega]
        exact hd
      exact ⟨⟨_, hp⟩, rfl⟩
    · exact ⟨0, by simp⟩

theorem Motion.ideal_kernel (R : Motion n m f g F G)
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Form, p.IsHomogeneous m →
      (R.reduce t p = 0 ↔ p ∈ Ideal.span ({deformation f F t, deformation g G t} : Set Form)) := by
  filter_upwards [R.exact_kernel, R.kernel] with t ht hu
  intro p hp
  refine ⟨hu p hp, fun h => (ht p hp).mpr ?_⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  obtain ⟨c, hc⟩ := slice_multiple m (deformation_degree hf hF t) a
  obtain ⟨d, hd⟩ := slice_multiple m (deformation_degree hg hG t) b
  refine ⟨c, d, ?_⟩
  rw [← hc, ← hd, ← map_add, hab, homogeneousComponent_of_mem hp, ite_eq_left rfl]

/-- The coefficient row for `f + t F` obtained by combining the rows of `f` and `F`. -/
def Row.line (A : Row n f) (D : Row n F) (t : ℝ) : Row n (deformation f F t) where
  a p := A.a p + C t * D.a p
  b p := A.b p + C t * D.b p
  ha := A.ha.add (D.ha.scale _ continuous_const)
  hb := A.hb.add (D.hb.scale _ continuous_const)
  deg_a p := (A.deg_a p).add ((D.deg_a p).C_mul _)
  deg_b p := (A.deg_b p).add ((D.deg_b p).C_mul _)
  decompose p := by
    have he : onChart (deformation f F t) p = onChart f p + t * onChart F p := by
      simp [deformation, onChart]
    rw [he, map_add, map_mul, deformation]
    linear_combination A.decompose p + (C t) * D.decompose p

/-- The row determinant at `p` for the simultaneous deformations `f + t F` and `g + t G`. -/
def lineDet (A : Row n f) (B : Row n g) (D : Row n F) (E : Row n G) (t : ℝ) (p : Point) :
    Form := (A.line D t).det (B.line E t) p

@[simp] theorem lineDet_zero (A : Row n f) (B : Row n g) (D : Row n F) (E : Row n G)
    (p : Point) : lineDet A B D E 0 p = A.det B p := by
  simp [lineDet, Row.det, Row.line]

theorem lineDet_family (A : Row n f) (B : Row n g) (D : Row n F) (E : Row n G) :
    Family (fun z : Point × Point => lineDet A B D E z.1.1 z.2) := by
  have hc : Continuous (fun z : Point × Point => z.1.1) := by fun_prop
  have hp : Continuous (@Prod.snd Point Point) := continuous_snd
  exact ((A.ha.compose hp |>.add ((D.ha.compose hp).scale _ hc)).mul
    (B.hb.compose hp |>.add ((E.hb.compose hp).scale _ hc))).sub
    ((A.hb.compose hp |>.add ((D.hb.compose hp).scale _ hc)).mul
      (B.ha.compose hp |>.add ((E.ha.compose hp).scale _ hc)))

/-- Interpolation data from a moving quotient, using the first parameter to deform the rows. -/
def Motion.interpolation (R : Motion n (n - 1 + (n - 1)) f g F G)
    (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (D : Chart P n f g) : Interpolation D where
  test := testMap hn
  test_injective := testMap_injective hn
  test_degree := testMap_degree hn
  reduce u := R.reduce u.1
  kernel := R.kernel_zero
  B u p := R.reduce u.1 (lineDet (row hf) (row hg) (row hF) (row hG) u.1 p)
  agrees i := by
    simp only [Prod.fst_zero, lineDet_zero]
    obtain ⟨hz, hw⟩ := (D.roots (D.center i)).mpr ⟨i, rfl⟩
    let E := (row hf).matrix (row hg) hz hw
    change R.reduce 0 E.det = _
    apply sub_eq_zero.mp
    rw [← map_sub, (R.ideal_kernel hf hg hF hG).self_of_nhds _
      (E.homogeneous.sub (D.rows i).homogeneous), deformation_zero, deformation_zero]
    exact E.diff_mem _
  continuous_B := R.continuous_family (lineDet_family _ _ _ _) (by fun_prop)
  continuous_Q := by
    have ha := (linear_family (testMap hn)).compose (continuous_snd (X := Point))
    simp only [sq]
    exact R.continuous_family (ha.mul ha) continuous_fst.fst

theorem interpolation_exists (D : Chart P n f g) (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) [Finite (SphereZero f g)]
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) :
    ∃ R : Interpolation D, ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) →
        (R.reduce (t, 0) p = 0 ↔ p ∈ Ideal.span ({deformation f F t,
          deformation g G t} : Set Form))) ∧
      ∀ p, onChart (deformation f F t) p = 0 → onChart (deformation g G t) p = 0 →
        ∃ E : Rows n (deformation f F t) (deformation g G t) p,
          R.B (t, 0) p = R.reduce (t, 0) E.det := by
  obtain ⟨ha, hb, hc⟩ := harmonic_coprime hf hg hn
  obtain ⟨R⟩ := motion_nonempty hn (Or.inl rfl) hf.1 hg.1 hF hG ha hb hc
  refine ⟨R.interpolation hn hf.1 hg.1 hF hG D, ?_⟩
  filter_upwards [R.ideal_kernel hf.1 hg.1 hF hG] with t ht
  exact ⟨ht, fun p hp hq => ⟨((row hf.1).line (row hF) t).matrix
    ((row hg.1).line (row hG) t) hp hq, rfl⟩⟩

end ForgetDB.Harmonics.Signed
