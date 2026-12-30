/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.EC.Theta
public import LeanPool.EllipticCurveModularity.RankCircuits.Place
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! # Arithmetic model data for elliptic curves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Place on the complex field. -/
inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

/-- The absolute value of a world: the complex one, or the `p`-adic one, pulled back along its
embedding. -/
def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin g => (NormedField.toAbsoluteValue _).comp g.toRingHom.injective

/-- The short Weierstrass curve `y^2 = x^3 + ax + b` over `ℤ`. -/
def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0,0,0,a,b⟩

/-- The trace `p + 1 - #E(𝔽_p)` of the reduction of `W` modulo `p`. -/
def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
/-- Theta for a short integral nonsingular curve, with automorphism
action on geometric points. -/
structure Model where
  /-- The theta data giving the complex uniformization of the curve. -/
  T : Theta
  /-- The coefficients of the short Weierstrass equation `y² = x³ + a x + b`. -/
  (a b : ℤ)
  g2 : (stdPair T.tau).g₂ = -4 * (a : ℂ) * T.s ^ 4
  g3 : (stdPair T.tau).g₃ = -4 * (b : ℂ) * T.s ^ 6
  disc : 4*a^3 + 27*b^2 ≠ 0
  /-- The action of each automorphism of `ℂ` on the point group. -/
  auto : (ℂ ≃+* ℂ) → Pt ≃+ Pt
  auto_x : ∀ g P, T.x (auto g P) = g (T.x P)
  auto_y : ∀ g P, T.y (auto g P) = g (T.y P)

/-- The predicate that `p ≥ 5` and `p` does not divide `4a^3 + 27b^2`. -/
def Model.Good (E : Model) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4*E.a^3 + 27*E.b^2

/-- The trace of Frobenius at each prime of the model's short Weierstrass curve. -/
def Model.tr (E : Model) : Nat.Primes → ℤ :=
  curveTrace (shortCurve E.a E.b)

/-- Geometric data: the metric and a crude bound. -/
structure Geo extends Model where
  /-- For each world, a real function on points measuring proximity to the origin. -/
  delta : World → Pt → ℝ
  /-- For each world, the logarithmic correction function on points relating `sigma` to `delta`. -/
  logN : World → Pt → ℝ
  metric : ∀ w z, w.v (T.sigma z) = delta w (pr z) * Real.exp (logN w (pr z))
  quadratic : ∀ w P Q, logN w (P+Q) + logN w (P-Q) = 2*(logN w P + logN w Q)
  /-- The geometric comparison constant. -/
  Cgeo : ℕ
  Cgeo_pos : 0 < Cgeo
  coeff : a.natAbs + b.natAbs ≤ Cgeo
  x_metric : ∀ w P, P ≠ 0 →
    delta w P ^ 2 * max 1 (w.v (T.x P)) ∈ Set.Icc ((1:ℝ)/Cgeo) Cgeo
  arch_upper : ∀ g P, delta (.inf g) P ≤ Cgeo * ‖auto g P‖
  arch_lower : ∀ g P, ‖auto g P‖ ≤ Cgeo * delta (.inf g) P
  x_exact : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1

/-- Environment before adjoining fields. The MW seeds have been
normalized, rank-positive, and the auxiliary prime has been chosen. -/
structure Base extends Geo where
  /-- The rank parameter, the dimension of the Euclidean space receiving the height embedding. -/
  r : ℕ
  r_pos : 0 < r
  /-- The distinguished torsion-free subgroup of points fixed by all automorphisms. -/
  seed : AddSubgroup Pt
  seed_torsion : ∀ P ∈ seed, IsOfFinAddOrder P → P = 0
  seed_fixed : ∀ g P, P ∈ seed → auto g P = P
  /-- The homomorphism into Euclidean space whose squared norm gives the archimedean height on the
  seed subgroup. -/
  vec : Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed : ∀ g P, P ∈ seed → logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ∈ seed → logN (.fin g) P = 0
  /-- Auxiliary prime. -/
  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  ell_good : toModel.Good ell
  ell_seed : ∀ (g : ℂ ≃+* Cp ell) P, P ∈ seed → delta (.fin g) P < 1
  /-- Integer quadratic radicand for optionally changing signs. -/
  rad : ℤ
  rad_ne : rad ≠ 0
  ell_rad : ¬ (ell.val : ℤ) ∣ rad
  /-- A complex square root of `rad`. -/
  root : ℂ
  root_sq : root ^ 2 = (rad : ℂ)
  /-- The finite set of bad primes. -/
  bad : Finset Nat.Primes
  ell_bad : ell ∈ bad
  clean_good : ∀ p, p ∉ bad → toModel.Good p
  clean_large : ∀ p, p ∉ bad → 11 ≤ p.val
  clean_rad : ∀ p, p ∉ bad → ¬ (p.val : ℤ) ∣ rad

  /-- Fixed large slack. Job index will be at least this. -/
  C : ℕ
  C_large : 100 ≤ C
  C_dom : r + Cgeo + bad.card + rad.natAbs ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  dense : ∀ v, ∃ P ∈ seed, dist (vec P) v ≤ C
  sep : ∀ p ∈ bad, ∀ (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    IsOfFinAddOrder P → 1 / (C : ℝ) ≤ delta (.fin g) P

namespace Base

variable (E : Base)

/-- The distinguished prime `ell` of the model, as a natural number. -/
abbrev ℓ : ℕ := E.ell.val

/-- The subgroup of points `P` with `n • P` in the seed subgroup. -/
def level (n : ℕ) : AddSubgroup Pt :=
  E.seed.comap (nsmulAddMonoidHom n)

/-- The squared norm of the image of `P` in Euclidean space. -/
def height (P : Pt) : ℝ := ‖E.vec P‖ ^ 2

end Base

/-- The level `32 * (ℓ^k)^32`. -/
def fullLevel (E : Base) (k : ℕ) : ℕ :=
  32 * (E.ℓ ^ k) ^ 32

/-- Inertia criterion, for the finite Galois K. -/
def UnramifiedAt (K : Type*) [Field K] [CharZero K] (p : Nat.Primes) : Prop :=
  ∀ (e : FinEmb K p) (σ : K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1) → σ = 1

/-- Adequacy certificate for K. -/
structure Adequate (E : Base) (k : ℕ) (S : Subfield ℂ) : Prop where
  nf : NumberField S
  gal : IsGalois ℚ S
  unr : ∀ p, p ∉ E.bad → UnramifiedAt S p
  degree : Module.finrank ℚ S ∣ E.C * E.ℓ ^ (k*E.C)
  roots : ∀ z : ℂ, z ^ ((E.ℓ ^ k) ^ (256 + E.ℓ)) = 1 → z ∈ S
  root : E.root ∈ S
  x : ∀ P ∈ E.level (fullLevel E k), E.T.x P ∈ S
  y : ∀ P ∈ E.level (fullLevel E k), E.T.y P ∈ S
  sigma : ∀ z, pr z ∈ E.level (fullLevel E k) → E.T.sigma z ∈ S
  phase : ∀ z w, pr z ∈ E.level (fullLevel E k) → pr w ∈ E.level (fullLevel E k) → phase z w ∈ S

/-- Arithmetic environment. -/
structure Env extends Base where
  /-- The sequence of subfields of `ℂ`, one for each level `k`. -/
  sub : ℕ → Subfield ℂ
  adequate : ∀ k, C ≤ k → Adequate toBase k (sub k)

/-- Field-level parameter. -/
structure Job (E : Env) where
  /-- The chosen level exponent. -/
  k : ℕ
  large : E.C ≤ k

namespace Job

variable {E : Env} (J : Job E)

/-- The `k`-th power of the distinguished prime. -/
def d : ℕ := E.ℓ ^ J.k

/-- The main level `32 d^4`. -/
def mainN : ℕ := 32 * J.d ^ 4

/-- The full level `32 d^32`. -/
def fullN : ℕ := 32 * J.d ^ 32

/-- The subgroup of points whose `mainN` multiple lies in the seed subgroup. -/
def main : AddSubgroup Pt := E.level J.mainN

/-- The subgroup of points whose `fullN` multiple lies in the seed subgroup. -/
def full : AddSubgroup Pt := E.level J.fullN

/-- The predicate selecting test primes: not bad and at most `d`. -/
def Test (p : Nat.Primes) : Prop := p ∉ E.bad ∧ p.val ≤ J.d

instance : NeZero J.k := ⟨(lt_of_lt_of_le (by decide : 0 < 100) (E.C_large.trans J.large)).ne'⟩

theorem d_pos : 0 < J.d := pow_pos E.ell.prop.pos _

instance : NeZero J.d := ⟨J.d_pos.ne'⟩

instance : NeZero J.mainN := by unfold mainN; infer_instance

instance : NeZero J.fullN := by unfold fullN; infer_instance

/-- Auxiliary torsion point. -/
def b : Pt :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose

theorem b_order : addOrderOf J.b = J.d ^ 8 :=
  (exists_order (J.d ^ 8) (pow_pos J.d_pos _)).choose_spec

/-- Field of scalars for the job. -/
def K := ↥(E.sub J.k)

instance : Field J.K := inferInstanceAs (Field ↥(E.sub J.k))

instance : NumberField J.K := (E.adequate _ J.large).nf

instance : IsGalois ℚ J.K := (E.adequate _ J.large).gal

/-- The inclusion of the chosen subfield into `ℂ`. -/
def incl : J.K →+* ℂ := (E.sub J.k).subtype

open Classical in
/-- Reinterpret a scalar in the job field (zero if missing). -/
def read (x : ℂ) : J.K :=
  if h : x ∈ E.sub J.k then
    show ↥(E.sub J.k) from ⟨x,h⟩
  else 0

/-- The group of `ℚ`-algebra automorphisms of the chosen field. -/
abbrev Gal := J.K ≃ₐ[ℚ] J.K

end Job

/-- Frobenius angle for calibration (meaningful at good primes). -/
def Model.θ (E : Model) (p : Nat.Primes) : ℝ :=
  Real.arccos (E.tr p / (2 * Real.sqrt p.val))

namespace Base

variable (E : Base)

open Classical in
/-- A Boolean that is true when `rad` is not a square modulo `p`. -/
def flip (p : Nat.Primes) : Bool :=
  decide (¬IsSquare (E.rad : ZMod p.val))

/-- Frobenius angle for analytic argument. -/
def angle (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p

/-- The condition `rad = 1`, so the curve is not twisted. -/
def Untwisted : Prop := E.rad = 1

/-- Match a short integral curve with r independent points; match
only at a cofinite set of primes. -/
structure Matches (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)

end Base

/-- The predicate that `W` is a nonsingular short Weierstrass curve, with `a₁ = a₂ = a₃ = 0`. -/
def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0

/-- Existence theorem (statement). -/
def Existence : Prop :=
  ∀ W : WeierstrassCurve ℤ, Admissible W → ∀ r : ℕ,
    ∀ P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point, LinearIndependent ℤ P →
    ∃ E : Env, E.Matches W r

end OAI.NumberTheory.RankCircuits.EC
