/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.Compatible31EightAddressCover

/-!
# DRE20 Section 5: actual numerator parametrization and necessary sources

The actual competitor supplies x,q,z,u. No guessed branch, rationality,
distinct-root assumption or positivity of q,z is used. The coefficient/degree
claim for P is conditional on the explicit measured beta34 positivity guard.
This does not prove joint denominator sources, leaf composition, a fixture,
fixed-weight adaptation, edge32, or oriented-pair uniqueness.
-/

@[expose] public section

namespace C109DRE20.Compatible31NumeratorSources

open Polynomial
open CXS6106n.ObservationSeparation CXS6106n.TwoPortForests
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx C109DRE20.PhysicalQx
open C109DRE20.Compatible31PhysicalQuadratics

noncomputable section

/-- The diagonal coordinate of the numerator data. -/
abbrev diag (d : ObservationTable (Fin 5)) (i : Fin 5) : ℝ := extractedDiagonalB d i
/-- The pair-product coordinate of the numerator data. -/
abbrev prod (d : ObservationTable (Fin 5)) (i j : Fin 5) : ℝ := extractedProductB d i j

/-- Recover the reverse entry from the selected pair product and the forward entry. -/
def y (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ := prod d 0 1 / x
/-- The offset from the coordinate `u` to the companion coordinate `u + c0`. -/
def c0 (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ := diag d 0 - x
/-- The reverse entry minus the second diagonal entry. -/
def c1 (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ := y d x - diag d 1
/-- The residual of the equation indexed by `R`. -/
def residualR (d : ObservationTable (Fin 5)) (q : ℝ) : ℝ := prod d 0 3 - prod d 1 3 / q
/-- The residual of the equation indexed by `Z`. -/
def residualZ (d : ObservationTable (Fin 5)) (z : ℝ) : ℝ := prod d 1 4 / z - prod d 0 4

/-- Literal rational matrix C in DRE20 (20.9). -/
def rationalMatrix (d : ObservationTable (Fin 5)) (x q z u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let row0 := ![diag d 0, x, x-diag d 0, u, u+c0 d x]
  let row1 := ![y d x, diag d 1, diag d 1-y d x, q*u, z*(u+c0 d x)]
  ![row0, row1, (fun j => -dataA d * row0 j + dataB d * row1 j),
    ![prod d 0 3/u, prod d 1 3/(q*u), -residualR d q/u,
      diag d 3, diag d 3+residualR d q/u],
    ![prod d 0 4/(u+c0 d x), prod d 1 4/(z*(u+c0 d x)),
      residualZ d z/(u+c0 d x), diag d 4+residualZ d z/(u+c0 d x), diag d 4]]

/-- Literal denominator D0=U(U+c0), with no polynomial inverses. -/
def denominator (d : ObservationTable (Fin 5)) (x : ℝ) : Polynomial ℝ :=
  X * (X + C (c0 d x))

/-- The polynomial numerator matrix, constructed directly as in certificate.py. -/
def numeratorMatrix (d : ObservationTable (Fin 5)) (x q z : ℝ) :
    Matrix (Fin 5) (Fin 5) (Polynomial ℝ) :=
  let U : Polynomial ℝ := X
  let V := U + C (c0 d x)
  let D0 := denominator d x
  let row0 := ![C (diag d 0)*D0, C x*D0, C (x-diag d 0)*D0, D0*U, D0*V]
  let row1 := ![C (y d x)*D0, C (diag d 1)*D0, C (diag d 1-y d x)*D0,
    C q*D0*U, C z*D0*V]
  ![row0, row1, (fun j => C (-dataA d)*row0 j+C (dataB d)*row1 j),
    ![C (prod d 0 3)*V, C (prod d 1 3/q)*V, C (-residualR d q)*V,
      C (diag d 3)*D0, C (diag d 3)*D0+C (residualR d q)*V],
    ![C (prod d 0 4)*U, C (prod d 1 4/z)*U, C (residualZ d z)*U,
      C (diag d 4)*D0+C (residualZ d z)*U, C (diag d 4)*D0]]

/-- The exact quadratic modulus (20.10). -/
def modulus (d : ObservationTable (Fin 5)) (x q z : ℝ) : Polynomial ℝ :=
  C (extractedMinorB d 3 4) * X * (X+C (c0 d x)) +
    C (diag d 3*residualZ d z)*X +
    C (diag d 4*residualR d q)*(X+C (c0 d x)) +
    C (residualR d q*residualZ d z)

/-- The linear polynomial from the second row constraint. -/
def linearSource (d : ObservationTable (Fin 5)) (x q z : ℝ) : Polynomial ℝ :=
  C (q-z)*X+C (c1 d x-z*c0 d x)

/-- The source expression contributing to the diagonal numerator coordinate. -/
def diagonalSource (d : ObservationTable (Fin 5)) (x q z : ℝ) (i : Fin 5) : Polynomial ℝ :=
  numeratorMatrix d x q z i i-C (diag d i)*denominator d x

/-- The source expression contributing to the pair-product numerator coordinate. -/
def productSource (d : ObservationTable (Fin 5)) (x q z : ℝ) (i j : Fin 5) : Polynomial ℝ :=
  numeratorMatrix d x q z i j*numeratorMatrix d x q z j i-
    C (prod d i j)*denominator d x^2

/-- Typed names are exactly the 1+5+10 named numerator sources in the checker. -/
inductive NumeratorSource where
  | linear
  | diagonal (i : Fin 5)
  | product (i j : Fin 5) (ordered : i < j)

/-- The index identifying the numerator equation. -/
def NumeratorSource.name : NumeratorSource → String
  | .linear => "N.linear"
  | .diagonal i => "N.diagonal." ++ toString i.val
  | .product i j _ => "N.product." ++ toString i.val ++ "." ++ toString j.val

/-- The polynomial associated with the indexed source equation. -/
def NumeratorSource.polynomial (s : NumeratorSource)
    (d : ObservationTable (Fin 5)) (x q z : ℝ) : Polynomial ℝ :=
  match s with
  | .linear => linearSource d x q z
  | .diagonal i => diagonalSource d x q z i
  | .product i j _ => productSource d x q z i j

/-- Pure finite algebra: the public row/incidence equations and products force C. -/
theorem matrix_eq_rational (d : ObservationTable (Fin 5))
    (B : Matrix (Fin 5) (Fin 5) ℝ) (x q z u : ℝ)
    (hd : ∀ i, B i i = diag d i)
    (hp : ∀ i j, i ≠ j → B i j * B j i = prod d i j)
    (hr : ∀ j, B 2 j = -dataA d * B 0 j + dataB d * B 1 j)
    (hi2 : ∀ i, B i 2 = B i 1 - B i 0)
    (hi4 : ∀ i, B i 4 = B i 3 - B i 2)
    (h01 : B 0 1 = x) (h03 : B 0 3 = u)
    (h13 : B 1 3 = q * u) (h14 : B 1 4 = z * (u + c0 d x))
    (hx : x ≠ 0) (hu : u ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0)
    (hv : u + c0 d x ≠ 0) : B = rationalMatrix d x q z u := by
  have h00 := hd 0
  have h11 := hd 1
  have h33 := hd 3
  have h44 := hd 4
  have h10 : B 1 0=y d x := by
    apply (eq_div_iff hx).2
    have h := hp 0 1 (by decide)
    rw [h01] at h
    simpa only [y, mul_comm] using h
  have h02 : B 0 2=x-diag d 0 := by rw [hi2, h01, h00]
  have h04 : B 0 4=u+c0 d x := by rw [hi4, h03, h02]; simp [c0]; ring
  have h12 : B 1 2=diag d 1-y d x := by rw [hi2, h11, h10]
  have h30 : B 3 0=prod d 0 3/u := by
    apply (eq_div_iff hu).2
    have h := hp 0 3 (by decide)
    rw [h03] at h
    simpa only [mul_comm] using h
  have h31 : B 3 1=prod d 1 3/(q*u) := by
    apply (eq_div_iff (mul_ne_zero hq hu)).2
    have h := hp 1 3 (by decide)
    rw [h13] at h
    simpa only [mul_comm] using h
  have h32 : B 3 2= -residualR d q/u := by
    rw [hi2, h31, h30]
    dsimp [residualR]
    field_simp
    ring
  have h34 : B 3 4=diag d 3+residualR d q/u := by
    rw [hi4, h33, h32]
    ring
  have h40 : B 4 0=prod d 0 4/(u+c0 d x) := by
    apply (eq_div_iff hv).2
    have h := hp 0 4 (by decide)
    rw [h04] at h
    simpa only [mul_comm] using h
  have h41 : B 4 1=prod d 1 4/(z*(u+c0 d x)) := by
    apply (eq_div_iff (mul_ne_zero hz hv)).2
    have h := hp 1 4 (by decide)
    rw [h14] at h
    simpa only [mul_comm] using h
  have h42 : B 4 2=residualZ d z/(u+c0 d x) := by
    rw [hi2, h41, h40]
    dsimp [residualZ]
    field_simp
  have h43 : B 4 3=diag d 4+residualZ d z/(u+c0 d x) := by
    have h := hi4 4
    rw [h44, h42] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rationalMatrix, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
      h30, h31, h32, h33, h34, h40, h41, h42, h43, h44, hr]

/-- Direct polynomial evaluation gives N(u)=D0(u)C(u), at safe divisors. -/
theorem numerator_eval (d : ObservationTable (Fin 5)) (x q z u : ℝ)
    (hu : u ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) (hv : u + c0 d x ≠ 0)
    (i j : Fin 5) :
    (numeratorMatrix d x q z i j).eval u =
      (denominator d x).eval u*rationalMatrix d x q z u i j := by
  fin_cases i <;> fin_cases j <;>
    simp [numeratorMatrix, rationalMatrix, denominator] <;>
    field_simp [hu, hq, hz, hv]

/-- The literal P has coefficient beta34 regardless of its sign. -/
theorem modulus_coeff_two (d : ObservationTable (Fin 5)) (x q z : ℝ) :
    (modulus d x q z).coeff 2=extractedMinorB d 3 4 := by
  unfold modulus
  rw [mul_add, mul_add]
  simp

/-- All numerator conclusions, with exactly the five coordinate safety guards. -/
structure NumeratorNecessity (d : ObservationTable (Fin 5))
    (B : Matrix (Fin 5) (Fin 5) ℝ) (x q z u : ℝ) : Prop where
  x_ne : x ≠ 0
  u_ne : u ≠ 0
  q_ne : q ≠ 0
  z_ne : z ≠ 0
  shifted_u_ne : u+c0 d x ≠ 0
  matrix_eq : B=rationalMatrix d x q z u
  denominator_ne : (denominator d x).eval u ≠ 0
  numerator_eq : ∀ i j, (numeratorMatrix d x q z i j).eval u =
    (denominator d x).eval u*B i j
  modulus_zero : (modulus d x q z).eval u=0
  linear_zero : (linearSource d x q z).eval u=0
  diagonal_zero : ∀ i, (diagonalSource d x q z i).eval u=0
  product_zero : ∀ i j, i<j → (productSource d x q z i j).eval u=0
  coeff_two : (modulus d x q z).coeff 2=extractedMinorB d 3 4

/-- Given the derived rational matrix, all named numerator sources are necessary.
No positivity assumption on beta34 is needed for their vanishing. -/
theorem numerator_necessity_of_matrix (d : ObservationTable (Fin 5))
    (B : Matrix (Fin 5) (Fin 5) ℝ) (x q z u : ℝ)
    (hd : ∀ i, B i i = diag d i)
    (hp : ∀ i j, i ≠ j → B i j * B j i = prod d i j)
    (hi4 : ∀ i, B i 4 = B i 3 - B i 2)
    (heq : B = rationalMatrix d x q z u)
    (hx : x ≠ 0) (hu : u ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0)
    (hv : u + c0 d x ≠ 0) : NumeratorNecessity d B x q z u := by
  have hn : ∀ i j, (numeratorMatrix d x q z i j).eval u =
      (denominator d x).eval u*B i j := by
    intro i j
    rw [heq]
    exact numerator_eval d x q z u hu hq hz hv i j
  refine ⟨hx, hu, hq, hz, hv, heq, ?_, hn, ?_, ?_, ?_, ?_,
    modulus_coeff_two d x q z⟩
  · simpa only [denominator, eval_mul, eval_X, eval_add, eval_C] using mul_ne_zero hu hv
  · have hp34 := hp 3 4 (by decide)
    have hp34' : (diag d 3+residualR d q/u)*
        (diag d 4+residualZ d z/(u+c0 d x))=prod d 3 4 := by
      simpa [heq, rationalMatrix] using hp34
    have halgebra : (modulus d x q z).eval u =
        u*(u+c0 d x)*((diag d 3+residualR d q/u)*
          (diag d 4+residualZ d z/(u+c0 d x))-prod d 3 4) := by
      simp only [modulus, eval_add, eval_mul, eval_X, eval_C]
      unfold prod extractedProductB
      dsimp only [diag]
      field_simp [hu, hv]
      ring
    rw [hp34', sub_self, mul_zero] at halgebra
    exact halgebra
  · have h := hi4 1
    rw [heq] at h
    simp [rationalMatrix] at h
    simp only [linearSource, eval_add, eval_mul, eval_C, eval_X, c1]
    linear_combination -h
  · intro i
    simp only [diagonalSource, eval_sub, eval_mul, eval_C]
    rw [hn, hd]
    ring
  · intro i j hij
    simp only [productSource, eval_sub, eval_mul, eval_C, eval_pow]
    rw [hn, hn]
    calc
      ((denominator d x).eval u*B i j)*((denominator d x).eval u*B j i)-
          prod d i j*((denominator d x).eval u)^2 =
        ((denominator d x).eval u)^2*(B i j*B j i-prod d i j) := by ring
      _=0 := by rw [hp i j (ne_of_lt hij), sub_self, mul_zero]

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Every actual raw31-compatible physical competitor has the literal C(u),
N(u)=D0(u)B, P(u)=0 and every named numerator-source zero in DRE20 Section 5.
The five measured guards are exactly those of the accepted initial cover. -/
theorem compatible31_numerator_parametrization_and_sources
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : prod D.normalized 0 1 ≠ 0)
    (hp03 : prod D.normalized 0 3 ≠ 0)
    (hp13 : prod D.normalized 1 3 ≠ 0)
    (hp04 : prod D.normalized 0 4 ≠ 0)
    (hp14 : prod D.normalized 1 4 ≠ 0) :
    NumeratorNecessity D.normalized m.B (m.B 0 1)
      (m.B 1 3/m.B 0 3) (m.B 1 4/m.B 0 4) (m.B 0 3) := by
  have he := compatible31_extracts_invariants D m hc hflat
  have hr := compatible31_transfer_relations D m hc hflat
  obtain ⟨_, _, hx, hu, hq, hz, hvdef, hv, _⟩ :=
    compatible31_forces_initial_quadratics D m hc hflat hp01 hp03 hp13 hp04 hp14
  have h13 : m.B 1 3=(m.B 1 3/m.B 0 3)*m.B 0 3 := by
    field_simp
  have h14 : m.B 1 4=(m.B 1 4/m.B 0 4)*
      (m.B 0 3+c0 D.normalized (m.B 0 1)) := by
    unfold c0
    rw [← hvdef]
    have hv04 : m.B 0 4 ≠ 0 := by rw [hvdef]; exact hv
    field_simp
  have hd : ∀ i, m.B i i=diag D.normalized i := fun i => (he.1 i).2
  have hp : ∀ i j, i ≠ j → m.B i j*m.B j i=prod D.normalized i j :=
    fun i j hij => (he.2 i j hij).2.2.2
  have hmatrix := matrix_eq_rational D.normalized m.B _ _ _ _ hd hp
    hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 rfl rfl h13 h14 hx hu hq hz hv
  exact numerator_necessity_of_matrix D.normalized m.B _ _ _ _ hd hp
    hr.2.2.2.2 hmatrix hx hu hq hz hv

/-- Typed checker names refer exactly to the already proved vanishing sources. -/
theorem NumeratorNecessity.named_zero {d : ObservationTable (Fin 5)}
    {B : Matrix (Fin 5) (Fin 5) ℝ} {x q z u : ℝ}
    (h : NumeratorNecessity d B x q z u) (s : NumeratorSource) :
    (s.polynomial d x q z).eval u=0 := by
  cases s with
  | linear => exact h.linear_zero
  | diagonal i => exact h.diagonal_zero i
  | product i j hij => exact h.product_zero i j hij

/-- The checker permits u_power=0 or 1; both remain necessary at the real u. -/
theorem NumeratorNecessity.powered_named_zero {d : ObservationTable (Fin 5)}
    {B : Matrix (Fin 5) (Fin 5) ℝ} {x q z u : ℝ}
    (h : NumeratorNecessity d B x q z u) (s : NumeratorSource) (power : Fin 2) :
    (X^power.val*s.polynomial d x q z).eval u=0 := by
  simp only [eval_mul, eval_pow, eval_X, h.named_zero s, mul_zero]

/-- The modulus is at most quadratic even when beta34 vanishes. -/
theorem modulus_natDegree_le_two (d : ObservationTable (Fin 5)) (x q z : ℝ) :
    (modulus d x q z).natDegree ≤ 2 := by
  unfold modulus
  compute_degree

/-- Positive leading coefficient and exact degree two require the explicit
measured certificate guard. No physical forest-positivity theorem is asserted. -/
theorem modulus_degree_two_of_beta34_positive
    (d : ObservationTable (Fin 5)) (x q z : ℝ)
    (hbeta34 : 0 < extractedMinorB d 3 4) :
    (modulus d x q z).natDegree=2 ∧
      (modulus d x q z).leadingCoeff=extractedMinorB d 3 4 ∧
      0<(modulus d x q z).leadingCoeff := by
  have hn : (modulus d x q z).natDegree=2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (modulus_natDegree_le_two d x q z)
      (by rw [modulus_coeff_two]; exact ne_of_gt hbeta34)
  have hl : (modulus d x q z).leadingCoeff=extractedMinorB d 3 4 := by
    rw [leadingCoeff, hn, modulus_coeff_two]
  exact ⟨hn, hl, hl ▸ hbeta34⟩

/-- Thin transport to the actual competitor's covered address, never to an
independently guessed branch. Repeated or irrational factor roots remain live. -/
theorem compatible31_covered_numerator_sources
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : prod D.normalized 0 1 ≠ 0)
    (hp03 : prod D.normalized 0 3 ≠ 0)
    (hp13 : prod D.normalized 1 3 ≠ 0)
    (hp04 : prod D.normalized 0 4 ≠ 0)
    (hp14 : prod D.normalized 1 4 ≠ 0)
    (coverX : QuadraticCover (Qx D.normalized))
    (coverQ : QuadraticCover (Qq D.normalized))
    (coverZ : QuadraticCover (Qz D.normalized)) :
    ∃ bits : InitialRootAddress,
      m.B 0 1=coverX.rootAt (bits 0) ∧
      m.B 1 3/m.B 0 3=coverQ.rootAt (bits 1) ∧
      m.B 1 4/m.B 0 4=coverZ.rootAt (bits 2) ∧
      NumeratorNecessity D.normalized m.B
        (coverX.rootAt (bits 0)) (coverQ.rootAt (bits 1)) (coverZ.rootAt (bits 2))
        (m.B 0 3) := by
  obtain ⟨bits, hx, hq, hz⟩ :=
    Compatible31EightAddressCover.compatible31_in_complete_initial_cover D m hc hflat
      hp01 hp03 hp13 hp04 hp14 coverX coverQ coverZ
  refine ⟨bits, hx, hq, hz, ?_⟩
  rw [← hx, ← hq, ← hz]
  exact compatible31_numerator_parametrization_and_sources D m hc hflat
    hp01 hp03 hp13 hp04 hp14

end
end C109DRE20.Compatible31NumeratorSources
