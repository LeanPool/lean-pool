/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Raw
public import Mathlib.Topology.Algebra.Polynomial

/-! # Polynomial algebra on the two-step quotient -/

@[expose] public section
noncomputable section

open Polynomial Finset
open Chowla.PrimeTwist.Spectrum Chowla.Lift.Poly
namespace Chowla.Subdirect

variable {R ι : Type*} [CommRing R] [Fintype ι] {d : ℕ}

/-- A polynomial in the shifted cofactor variable. -/
def shifted (d : ℕ) (b : ℕ) (v : ℕ → R) : R[X] :=
  ∑ j ∈ range (d + 1), C (v j) * (X - C (b : R)) ^ j

theorem shifted_degree (d b : ℕ) (v : ℕ → R) :
    (shifted d b v).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i
      (natDegree_X_sub_C_le (b : R))).trans ?_)
  simpa using Nat.le_of_lt_succ (mem_range.mp hi)

theorem shifted_eval (d b : ℕ) (v : ℕ → R) (ρ : R →+* ℝ) (t : ℝ) :
    (shifted d b v).eval₂ ρ t = coeffEval d (fun n => ρ (v n)) (t - b) := by
  simp only [shifted, coeffEval, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_sub, eval₂_X]
  simp only [map_natCast]

/-- Bracket pairing extended bilinearly to polynomial entries. -/
def cross (B : Bracket ι) (x y : ι → R[X]) : R[X] :=
  ∑ j, (∑ i, C (B.M i j : R) * x i) * y j

theorem cross_degree (B : Bracket ι) (x y : ι → R[X])
    (hx : ∀ i, (x i).natDegree ≤ d) (hy : ∀ i, (y i).natDegree ≤ d) :
    (cross B x y).natDegree ≤ 2 * d := by
  rw [two_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hx i))
      (hy j))

theorem cross_eval (B : Bracket ι) (x y : ι → R[X]) (ρ : R →+* ℝ) (t : ℝ) :
    (cross B x y).eval₂ ρ t =
      B.apply (fun i => (x i).eval₂ ρ t) (fun i => (y i).eval₂ ρ t) := by
  simp only [cross, Bracket.apply, eval₂_finsetSum, eval₂_mul, eval₂_C]
  simp only [map_intCast]

theorem right_eval_eq {P : ℤ[X]} (hP : P.natDegree ≤ d) (t : ℝ) :
    rightEval d P.coeff t = P.eval₂ (Int.castRingHom ℝ) t :=
  (eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hP) t).symm

/-- Two real errors on the left and two rational errors on the right
    are combined in opposite orders. -/
theorem central_identity (B : Bracket ι) (l l' u r r' : ι → ℝ)
    (a b c f g : ℝ) :
    (a + c + B.apply l u + f + B.apply (l + u) r) -
      (b + c + B.apply l' u + g + B.apply (l' + u) r') =
      (f - g - B.apply r' r) + (a - b - B.apply l l') +
      B.apply (l - l') (l' + u + r') + B.apply ((l - l') + (l' + u + r')) (r - r') := by
  have hl (x y z : ι → ℝ) : B.apply (x - y) z = B.apply x z - B.apply y z := by
    simp only [Bracket.apply, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_mul]
  have hr (x y z : ι → ℝ) : B.apply x (y - z) = B.apply x y - B.apply x z := by
    simp only [Bracket.apply, Pi.sub_apply, mul_sub, sum_sub_distrib]
  simp only [hl, hr, B.add_right, B.add_left, B.self]
  ring

theorem continuous_coeffEval (d : ℕ) (x : ℕ → ℝ) :
    Continuous (coeffEval d x) := by
  unfold coeffEval
  fun_prop

theorem continuous_bracket (B : Bracket ι) {x y : ℝ → ι → ℝ}
    (hx : ∀ i, Continuous (fun t => x t i)) (hy : ∀ i, Continuous (fun t => y t i)) :
    Continuous (fun t => B.apply (x t) (y t)) := by
  unfold Bracket.apply
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hx i)).mul (hy j)

/-- Polynomial horizontal and scalar coordinates in a two-step model. -/
structure Factors (ι R : Type*) [CommRing R] (d : ℕ) where
  /-- Horizontal polynomial coordinates. -/
  u : ι → R[X]
  /-- Central polynomial coordinate. -/
  z : R[X]
  hu : ∀ i, (u i).natDegree ≤ d
  hz : z.natDegree ≤ d

namespace Factors

variable (B : Bracket ι) (X Y : Factors ι ℝ d)

/-- The real factor on the left of a comparison is first times inverse second. -/
def smooth : Factors ι ℝ (2 * d) where
  u i := X.u i - Y.u i
  z := X.z - Y.z - cross B X.u Y.u
  hu i := (natDegree_sub_le _ _).trans ((max_le (X.hu i) (Y.hu i)).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    (((natDegree_sub_le _ _).trans (max_le X.hz Y.hz)).trans (by omega))
    (cross_degree B _ _ X.hu Y.hu))

/-- Vector of evaluated horizontal coordinates. -/
def v (t : ℝ) : ι → ℝ := fun i => (X.u i).eval t
/-- Value of the central coordinate at `t`. -/
def w (t : ℝ) : ℝ := X.z.eval t

theorem smooth_v (t : ℝ) : (smooth B X Y).v t = X.v t - Y.v t := by
  funext i
  exact eval_sub _ _ _

theorem smooth_w (t : ℝ) :
    (smooth B X Y).w t = X.w t - Y.w t - B.apply (X.v t) (Y.v t) := by
  simp only [w, smooth, eval_sub]
  rw [show (cross B X.u Y.u).eval t = _ from
    cross_eval B X.u Y.u (RingHom.id ℝ) t]
  rfl

/-- Both the horizontal coordinates and the central coordinate are bounded at `t`. -/
def SmallAt (t K : ℝ) : Prop := (∀ i, |X.v t i| ≤ K) ∧ |X.w t| ≤ K

theorem smooth_small {t K D : ℝ} (hB : B.Bounded D) (hK : 0 ≤ K)
    (hx : X.SmallAt t K) (hy : Y.SmallAt t K) :
    (smooth B X Y).SmallAt t (2 * K + (Fintype.card ι : ℝ) ^ 2 * D * K ^ 2) := by
  have hd := hB.nonneg
  constructor
  · intro i
    rw [smooth_v, Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hx.1 i) (hy.1 i)).trans
      (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity)))
  · rw [smooth_w]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans_eq (two_mul _).symm))
      (hB.eval hK hx.1 hy.1))

variable (P Q : Factors ι ℤ d) (m : ℕ)

/-- The rational factor on the right is inverse second times first. -/
def rational : Factors ι ℤ (2 * d) where
  u i := C (m : ℤ) * (P.u i - Q.u i)
  z := C (m : ℤ) * (P.z - Q.z) - cross B Q.u P.u
  hu i := (natDegree_C_mul_le _ _).trans
    (((natDegree_sub_le _ _).trans (max_le (P.hu i) (Q.hu i))).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (((natDegree_sub_le _ _).trans
      (max_le P.hz Q.hz)).trans (by omega))) (cross_degree B _ _ Q.hu P.hu))

/-- Evaluate the integral horizontal polynomials over the reals and divide by the denominator. -/
def rv (t : ℝ) : ι → ℝ := fun i => (P.u i).eval₂ (Int.castRingHom ℝ) t / m
/-- Evaluate the integral central polynomial over the reals and divide by the denominator. -/
def rwz (t : ℝ) : ℝ := P.z.eval₂ (Int.castRingHom ℝ) t / m

omit [Fintype ι] in
theorem rv_eq (t : ℝ) :
    P.rv m t = rightVector d m (fun n i => (P.u i).coeff n) t := by
  funext i
  simp only [rv, rightVector, right_eval_eq (P.hu i)]

omit [Fintype ι] in
theorem rwz_eq (t : ℝ) :
    P.rwz m t = rightEval d P.z.coeff t / m := by
  rw [rwz, right_eval_eq P.hz]

theorem rational_v (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rv (m ^ 2) t = P.rv m t - Q.rv m t := by
  funext i
  simp only [rv, rational, eval₂_mul, eval₂_sub, eval₂_C, Int.coe_castRingHom,
    Int.cast_natCast, Pi.sub_apply, Nat.cast_pow]
  field_simp

theorem rational_w (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rwz (m ^ 2) t =
      P.rwz m t - Q.rwz m t - B.apply (Q.rv m t) (P.rv m t) := by
  let u (A : Factors ι ℤ d) : ι → ℝ := fun i => (A.u i).eval₂ (Int.castRingHom ℝ) t
  have h (A : Factors ι ℤ d) : A.rv m t = (m : ℝ)⁻¹ • u A := by
    funext i
    simp [rv, u, div_eq_mul_inv, mul_comm]
  rw [h P, h Q, B.smul_left, B.smul_right]
  simp only [rwz, rational, eval₂_sub, eval₂_mul, eval₂_C, Int.coe_castRingHom,
    Int.cast_natCast, Nat.cast_pow, cross_eval]
  unfold u
  field_simp

end Factors

variable {m p q : ℕ} {B : Bracket ι}
  {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ} {K M R₀ : ℝ}

/-- The two projected orbits share the middle coordinates at all rational
    parameters. Continuity then suffices for a comparison at every real time. -/
def Matches (B : Bracket ι) (d m : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (X Y : Factors ι ℝ d) (P Q : Factors ι ℤ d) : Prop :=
  ∀ t : ℚ, ∃ (u : ι → ℝ) (a : ℝ),
    vectorEval (2 * d) vx (q * (t : ℝ)) = X.v t + u + P.rv m t ∧
    vectorEval (2 * d) vy (p * (t : ℝ)) = Y.v t + u + Q.rv m t ∧
    coeffEval (2 * d) zx (q * (t : ℝ)) = X.w t + a + B.apply (X.v t) u + P.rwz m t +
      B.apply (X.v t + u) (P.rv m t) ∧
    coeffEval (2 * d) zy (p * (t : ℝ)) = Y.w t + a + B.apply (Y.v t) u + Q.rwz m t +
      B.apply (Y.v t + u) (Q.rv m t)

theorem coeff_cont (n d : ℕ) (x : ℕ → ℝ) :
    Continuous (fun t : ℝ => coeffEval d x (n * t)) :=
  (continuous_coeffEval d x).comp (continuous_const.mul continuous_id)

omit [Fintype ι] in
theorem vector_cont (n d : ℕ) (x : ℕ → ι → ℝ) :
    Continuous (fun t : ℝ => vectorEval d x (n * t)) :=
  continuous_pi (fun i => coeff_cont n d (fun j => x j i))

omit [Fintype ι] in
theorem v_cont (X : Factors ι ℝ d) : Continuous X.v :=
  continuous_pi (fun i => (X.u i).continuous)

omit [Fintype ι] in
theorem rv_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rv m) :=
  continuous_pi (fun i => ((P.u i).continuous_eval₂ (Int.castRingHom ℝ)).div_const _)

omit [Fintype ι] in
theorem rwz_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rwz m) :=
  (P.z.continuous_eval₂ (Int.castRingHom ℝ)).div_const _

theorem bracket_cont {x y : ℝ → ι → ℝ} (B : Bracket ι) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun t => B.apply (x t) (y t)) :=
  continuous_bracket B (fun i => (continuous_apply i).comp hx)
    (fun i => (continuous_apply i).comp hy)

theorem Matches.raw {X Y : Factors ι ℝ d} {P Q : Factors ι ℤ d}
    (h : Matches B d m vx vy zx zy p q X Y P Q) (hm : 0 < m)
    (hS : ∀ t : ℝ, |t - M| ≤ R₀ → (Factors.smooth B X Y).SmallAt t K) :
    ∃ c D, Nonempty (RawEdge B (2 * d) (m ^ 2) vx vy zx zy p q c D K M R₀) := by
  let U := Factors.smooth B X Y
  let V := Factors.rational B P Q m
  have hr : ∀ t : ℚ, vectorEval (2 * d) vx (q * (t : ℝ)) =
      U.v t + vectorEval (2 * d) vy (p * (t : ℝ)) + V.rv (m ^ 2) t := by
    intro t
    obtain ⟨u, a, hx, hy, _, _⟩ := h t
    rw [hx, hy, show U.v t = _ from Factors.smooth_v B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _]
    abel
  have hz : ∀ t : ℚ, coeffEval (2 * d) zx (q * (t : ℝ)) - coeffEval (2 * d) zy (p * (t : ℝ)) =
      V.rwz (m ^ 2) t + U.w t + B.apply (U.v t) (vectorEval (2 * d) vy (p * (t : ℝ))) +
      B.apply (U.v t + vectorEval (2 * d) vy (p * (t : ℝ))) (V.rv (m ^ 2) t) := by
    intro t
    obtain ⟨u, a, _, hy, hz, hw⟩ := h t
    rw [hz, hw, hy, show U.v t = _ from Factors.smooth_v B X Y _,
      show U.w t = _ from Factors.smooth_w B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _,
      show V.rwz _ t = _ from Factors.rational_w B P Q m hm _]
    exact central_identity B _ _ _ _ _ _ _ _ _ _
  have hv := vector_cont p (2 * d) vy
  have hu := v_cont U
  have h₁ := Rat.denseRange_cast.equalizer (vector_cont q (2 * d) vx)
    ((hu.add hv).add (rv_cont V (m ^ 2))) (funext hr)
  have h₂ := Rat.denseRange_cast.equalizer
    ((coeff_cont q (2 * d) zx).sub (coeff_cont p (2 * d) zy))
    ((((rwz_cont V (m ^ 2)).add U.z.continuous).add (bracket_cont B hu hv)).add
      (bracket_cont B (hu.add hv) (rv_cont V (m ^ 2)))) (funext hz)
  refine ⟨fun n i => (V.u i).coeff n, V.z.coeff, ⟨U.u, U.z, U.hu, U.hz,
    fun t ht => (hS t ht).1, fun t ht => (hS t ht).2, ?_, ?_⟩⟩
  · intro t
    rw [← V.rv_eq]
    exact congrFun h₁ t
  · intro t
    rw [← V.rv_eq, ← V.rwz_eq]
    exact congrFun h₂ t

end Chowla.Subdirect
