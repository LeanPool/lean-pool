/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Polynomial
public import LeanPool.OrdinaryChowla.Subdirect.Projected
public import LeanPool.OrdinaryChowla.Subdirect.Samples
public import LeanPool.OrdinaryChowla.Terminal.Linked
public import LeanPool.OrdinaryChowla.Terminal.Pair

/-! # Projection of a linked comparison to an explicit two-step edge -/

@[expose] public section
noncomputable section

/-! ## Bounds on a shifted cofactor window -/

section

open Real Finset
open Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {r Q H K : ℝ} {s d b m q u h : ℕ}

/-- The comparison center is less than one cofactor length from the
    origin used in the factorization. -/
theorem shifted_near (hQ : 0 < Q) (hq : Q ≤ q) (hb : u ≤ q * b) (hb' : q * b < u + h)
    {t : ℝ} (ht : |t - (u : ℝ) / q| ≤ (h : ℝ) / Q) :
    |t - b| ≤ 2 * ((h : ℝ) / Q) := by
  have hq' := hQ.trans_le hq
  have h₁ : (u : ℝ) / q ≤ b := (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast hb)
  have h₂ : (b : ℝ) ≤ (u : ℝ) / q + h / q := by
    rw [← add_div, le_div_iff₀ hq', mul_comm]
    exact_mod_cast hb'.le
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQ hq
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩

theorem shifted_value_bound {v : ℕ → ℝ} (_hH : 0 < H) (hK : 0 ≤ K)
    (hv : ∀ n, |v n| * H ^ n ≤ K) {z : ℝ} (hz : |z| ≤ 2 * H) :
    |coeffEval s v z| ≤ ((s : ℝ) + 1) * (K * 2 ^ s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s + 1), K * 2 ^ s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n)
        (abs_nonneg _)).trans ?_
      rw [mul_pow, mul_comm ((2 : ℝ) ^ n), ← mul_assoc]
      exact mul_le_mul (hv n) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity) hK
    _ = _ := by simp

/-- Coordinate bound for the slowly varying factor. -/
def slowCost (d : ℕ) (r : ℝ) := (d : ℝ) * (exp r * exp ((r + 2) ^ 106))
/-- Bound for the slow contribution over the entire window. -/
def windowCost (s d : ℕ) (r : ℝ) :=
  ((s : ℝ) + 1) * (slowCost d r * 2 ^ s)

theorem slowCost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ slowCost d r := by
  unfold slowCost
  positivity

theorem windowCost_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ windowCost s d r := by
  unfold windowCost slowCost
  positivity

/-- Common exponential cap for the comparison estimates. -/
def cap (r : ℝ) (a : ℕ) := exp ((r + 2) ^ a)

theorem cap_mono (hr : 0 ≤ r) {a c : ℕ} (hac : a ≤ c) : cap r a ≤ cap r c :=
  exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hac)

theorem cap_small (hr : 0 ≤ r) {a : ℕ} (ha : 1 ≤ a) : exp r ≤ cap r a :=
  exp_le_exp.mpr ((show r ≤ r + 2 by linarith).trans (poly_ge hr ha))

theorem cap_two (hr : 0 ≤ r) (a : ℕ) : 2 ≤ cap r a :=
  (show (2 : ℝ) ≤ (r + 2) ^ a + 1 by
    linarith [one_le_pow₀ (show 1 ≤ r + 2 by linarith) (n := a)]).trans (add_one_le_exp _)

theorem cap_mul (hr : 0 ≤ r) {a : ℕ} {x y : ℝ} (hy₀ : 0 ≤ y)
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x * y ≤ cap r (a + 1) := by
  apply (mul_le_mul hx hy hy₀ (exp_pos _).le).trans
  unfold cap
  rw [← exp_add, exp_le_exp, pow_succ]
  have ht : 0 ≤ (r + 2) ^ a := by positivity
  nlinarith [mul_nonneg ht hr]

theorem cap_add (hr : 0 ≤ r) {a : ℕ} {x y : ℝ}
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x + y ≤ cap r (a + 1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (cap_mul hr (exp_pos _).le (cap_two hr a) le_rfl))

theorem window_bound (hr : 0 ≤ r) (hs : (s : ℝ) ≤ r) (hd : (d : ℝ) ≤ r) :
    windowCost s d r ≤ cap r 110 := by
  have h := add_one_le_exp r
  have h₂ : (2 : ℝ) ^ s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ))
      (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) s).trans
    rw [← exp_natCast_mul, mul_one]
    exact exp_le_exp.mpr hs
  have hw : slowCost d r ≤ cap r 108 :=
    cap_mul hr (by positivity : 0 ≤ exp r * exp ((r + 2) ^ 106))
      ((show (d : ℝ) ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 107)))
      (cap_mul hr (exp_pos _).le (cap_small hr (by decide : 1 ≤ 106)) le_rfl)
  exact cap_mul hr (mul_nonneg (slowCost_nonneg _ _) (by positivity))
    ((show (s : ℝ) + 1 ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 109)))
    (cap_mul hr (by positivity) hw (h₂.trans (cap_small hr (by decide : 1 ≤ 108))))

theorem final_bound (hr : 0 ≤ r) (hs : (s : ℝ) ≤ r) (hd : (d : ℝ) ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    2 * windowCost s d r + (Fintype.card (Fin k) : ℝ) ^ 2 * exp ((r + 2) ^ 101) *
      (windowCost s d r) ^ 2 ≤ exp ((r + 2) ^ 120) := by
  have hK := window_bound hr hs hd
  have hk' : (Fintype.card (Fin k) : ℝ) ≤ cap r 110 := by
    rw [Fintype.card_fin]
    have h₁ := (Nat.cast_le.mpr hk).trans hd
    exact (show (k : ℝ) ≤ exp r by linarith [add_one_le_exp r]).trans
      (cap_small hr (by decide))
  rw [pow_two, pow_two]
  have hx := cap_mul hr (windowCost_nonneg _ _ _) (cap_two hr _) hK
  have h₁ := cap_mul hr (by positivity) hk' hk'
  have h₂ := cap_mul hr (windowCost_nonneg _ _ _) hK hK
  have h₃ := cap_mul hr (exp_pos _).le h₁ (cap_mono hr (by decide : 101 ≤ 111))
  have h₄ := cap_mul hr (mul_nonneg (windowCost_nonneg _ _ _) (windowCost_nonneg _ _ _)) h₃
    (h₂.trans (cap_mono hr (by decide : 111 ≤ 112)))
  exact (cap_add hr (hx.trans (cap_mono hr (by decide : 111 ≤ 113))) h₄).trans
    (cap_mono hr (by decide : 114 ≤ 120))

theorem denom_bound (hr : 0 ≤ r) {D : ℕ}
    (hm : (m : ℝ) ≤ exp r) (hD : (D : ℝ) ≤ exp ((r + 2) ^ 109)) :
    (((m * D) ^ 2 : ℕ) : ℝ) ≤ exp ((r + 2) ^ 120) := by
  push_cast
  rw [pow_two]
  have ht := cap_mul hr (Nat.cast_nonneg D) (hm.trans
    (cap_small hr (by decide : 1 ≤ 109))) hD
  exact (cap_mul hr (by positivity) ht ht).trans (cap_mono hr (by decide : 111 ≤ 120))

end Chowla.Subdirect

end

/-! ## Evaluation at a rational cofactor -/

section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d b q : ℕ} {G : Geometry s d}

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {M : Type*}
  [LieRing M] [LieAlgebra ℚ M] {A : NilpotentLieFiltration L s}

/-- Evaluate the joint path in Lie algebra coordinates at time `t`. -/
def qval (g : PolyGroup A) (t : ℚ) : L := eval (fun _ => t) g.coord.val

theorem qval_mul (g h : PolyGroup A) (t : ℚ) :
    qval (g * h) t = lieBCH s (qval g t) (qval h t) := by
  let f := (evalLie (fun _ : Unit => t) (L := L)).comp (A.adaptedLieSubalgebra wt).incl
  exact map_lieBCH f s g.coord h.coord

theorem qval_pull (g : PolyGroup A) (b q : ℕ) (t : ℚ) :
    qval (pull A (↑(q * b) : ℚ) q g) (t - b) = qval g (q * t) := by
  rw [qval, pull_log, eval_substitute, qval]
  have he (i : Unit) :
      MvPolynomial.aeval (R := ℚ) (fun _ : Unit => t - b) (lin (q * b) q i) = (q : ℚ) * t := by
    simp [lin]
    ring
  push_cast
  simp_rw [he]

theorem qval_degree (g : PolyGroup A) :
    DegreeLE wt s g.coord.val :=
  ((A.polynomialOrbitCoordinates wt).symm g).degreeLE

variable (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- The first projection is unchanged and the second is postcomposed with φ. -/
def select (i : Bool) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] G.L) :=
  (realificationLieHom (transport φ i).toLieHom).comp (realificationLieHom (evaluate G.L i))

/-- Read the selected component of the joint path at the given time. -/
def atTime (i : Bool) (g : JointPath G) (t : ℚ) := select φ i (qval g t)

theorem atTime_mul (i : Bool) (g h : JointPath G) (t : ℚ) :
    atTime φ i (g * h) t = lieBCH s (atTime φ i g t) (atTime φ i h t) := by
  rw [atTime, qval_mul]
  exact map_lieBCH (realLieHomToRat (select φ i)) s _ _

theorem atTime_middle {K : LieSubalgebra ℚ (Bool → G.L)} (hid : Identifies K φ)
    {g : JointPath G} (hg : Inside (square G) K g) (t : ℚ) :
    atTime φ false g t = atTime φ true g t := by
  have hx : qval g t ∈ realificationLieSubalgebra K := by
    rw [qval, Chowla.OrbitNet.univariate_sum _ (qval_degree g), map_sum]
    apply (realificationLieSubalgebra K).toSubmodule.sum_mem
    intro j _
    rw [eval_monomial, ← Rat.cast_smul_eq_qsmul ℝ]
    exact (realificationLieSubalgebra K).smul_mem _ (hg _)
  have hi (x : ℝ ⊗[ℚ] G.L) :
      realificationLieHom (transport φ false).toLieHom x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t x => rfl
    | add x y hx hy => rw [map_add, hx, hy]
  exact (hi _).trans (hid _ hx)

theorem atTime_aligned {g : JointPath G} {i : Bool} {T : Nil G}
    (ha : Aligned G g i b q T) (t : ℚ) :
    atTime φ i g (t - b) =
      realificationLieHom (transport φ i).toLieHom
        (eval (fun _ => q * t) T.orbit.log) := by
  have he := congrArg (eval (fun _ : Unit => t - b)) ha
  rw [eval_map] at he
  exact congrArg (realificationLieHom (transport φ i).toLieHom)
    (he.trans (qval_pull (traj G.model T) b q t))

end Chowla.Subdirect

end

/-! ## Polynomial left and right factors of a linked comparison -/

section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d b m : ℕ} {G : Geometry s d} {H r : ℝ}
  (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- Each row is evaluated on the untransformed endpoint. Its rational
matrix already incorporates the selected automorphism. -/
def observation (i : Bool) (j : Option (Fin F.k)) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ[ℝ] ℝ :=
  (realForm (F.probe (transport φ i) j)).comp (realificationLieHom (evaluate G.L i)).toLinearMap

/-- Scalar observation of a specified coefficient of the joint polynomial. -/
def values (i : Bool) (g : JointPath G) (j : Option (Fin F.k)) (n : ℕ) :=
  observation F φ i j (coefficients g.coord.val (Finsupp.single () n))

/-- Horizontal and central polynomial factors after shifting the coefficient arrays. -/
def block {ι R : Type*} [CommRing R] (s b : ℕ) (v : Option ι → ℕ → R) : Factors ι R s where
  u j := shifted s b (v (some j))
  z := shifted s b (v none)
  hu _ := shifted_degree _ _ _
  hz := shifted_degree _ _ _

theorem eval_some (i : Bool) (g : JointPath G) (j : Fin F.k) (t : ℚ) :
    coeffEval s (values F φ i g (some j)) t = F.realHorizontal (atTime φ i g t) j := by
  exact (coeffEval_apply (observation F φ i (some j)) _ (qval_degree g) t).trans
    (F.real_probe_some (transport φ i) j (realificationLieHom (evaluate G.L i) (qval g t)))

theorem eval_none (i : Bool) (g : JointPath G) (t : ℚ) :
    coeffEval s (values F φ i g none) t = F.realScalar (atTime φ i g t) := by
  exact (coeffEval_apply (observation F φ i none) _ (qval_degree g) t).trans
    (F.real_probe_none (transport φ i) (realificationLieHom (evaluate G.L i) (qval g t)))

/-- Shifted polynomial block encoding the slow factor. -/
def slow (i : Bool) (g : JointPath G) (b : ℕ) :=
  block s b (values F φ i g)

theorem slow_v (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).v t = F.realHorizontal (atTime φ i g (t - b)) := by
  funext j
  refine (shifted_eval s b (values F φ i g (some j)) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub, Rat.cast_natCast, RingHom.id_apply] using eval_some F φ i g j (t - b)

theorem slow_w (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).w t = F.realScalar (atTime φ i g (t - b)) := by
  refine (shifted_eval s b (values F φ i g none) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub, Rat.cast_natCast, RingHom.id_apply] using eval_none F φ i g (t - b)

variable {F φ}

theorem slow_bounded {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 0 ≤ r) (hd : (d : ℝ) ≤ r) (hF : F.Bounds G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r + 2) ^ 8)
    (i : Bool) {t : ℝ} (ht : |t - b| ≤ 2 * H) :
    (slow F φ i g b).SmallAt t (windowCost s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H ^ n ≤ slowCost d r :=
    realForm_scaled _ (F.probe_bound _ hr hd hF (transport_bound hr hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ windowCost s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (slowCost_nonneg _ _) (h j) ht
  exact ⟨fun j => hv (some j), hv none⟩

theorem integer_eval {v : ℕ → ℝ} {z : ℕ → ℤ} (hz : ∀ n, v n = (z n : ℝ) / m) (t : ℚ) :
    (shifted s b z).eval₂ (Int.castRingHom ℝ) (t : ℝ) / m = coeffEval s v ((t - b : ℚ) : ℝ) := by
  rw [shifted_eval, Rat.cast_sub, Rat.cast_natCast, coeffEval, coeffEval, Finset.sum_div]
  simp only [hz, div_mul_eq_mul_div, Int.coe_castRingHom]

variable (F φ)

/-- Shift by an integer before multiplying the rational factors. This
preserves the common denominator of the projected coefficients. -/
theorem right_factors (b : ℕ) (i : Bool) {g : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m g) :
    ∃ P : Factors (Fin F.k) ℤ s, ∀ t : ℚ,
      P.rv (m * F.common φ G.model.basis) t = F.realHorizontal (atTime φ i g (t - b)) ∧
      P.rwz (m * F.common φ G.model.basis) t = F.realScalar (atTime φ i g (t - b)) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      ∃ a : ℤ, values F φ i g j n = (a : ℝ) / (m * F.common φ G.model.basis : ℕ) :=
    F.probe_grid φ i j hm (fun a => proj_grid hm hV i a n)
  choose z hz using h
  refine ⟨block s b z, fun t => ⟨?_, ?_⟩⟩
  · funext j
    exact (integer_eval (s := s) (b := b) (hz (some j)) t).trans
      (eval_some F φ i g j (t - b))
  · exact (integer_eval (s := s) (b := b) (hz none) t).trans
      (eval_none F φ i g (t - b))

end Chowla.Subdirect

end

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Chowla.Direct Chowla.StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Chowla.Subdirect

variable {s d b m q : ℕ} {G : Geometry s d} {E g R : JointPath G}
  {F : Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L} {T : Nil G} {i : Bool}

/-- Read a factorized orbit from one endpoint at a rational cofactor.
The shift b sits inside the affine pullback. The resulting endpoint
therefore uses the original time q t in both projected coordinates. -/
theorem endpoint (hs : 2 ≤ s) (ha : Aligned G (E * g * R) i b q T)
    {P : Factors (Fin F.k) ℤ s}
    (hP : ∀ t : ℚ, P.rv m t = F.realHorizontal (atTime φ i R (t - b)) ∧
      P.rwz m t = F.realScalar (atTime φ i R (t - b))) (t : ℚ) :
    let X := slow F φ i E b
    let u := F.realHorizontal (atTime φ i g (t - b))
    let a := F.realScalar (atTime φ i g (t - b))
    vectorEval (2 * s) (horiz F (transport φ i) T) (q * (t : ℝ)) = X.v t + u + P.rv m t ∧
    coeffEval (2 * s) (vertical F (transport φ i) T) (q * (t : ℝ)) =
      X.w t + a + F.bracket.apply (X.v t) u + P.rwz m t +
      F.bracket.apply (X.v t + u) (P.rv m t) := by
  have hd : DegreeLE wt (2 * s) T.orbit.log :=
    fun α h => T.orbit.degreeLE α ((show s ≤ 2 * s by omega).trans_lt h)
  have he : realificationLieHom (transport φ i).toLieHom
      (eval (fun _ => q * t) T.orbit.log) =
      lieBCH s (lieBCH s (atTime φ i E (t - b)) (atTime φ i g (t - b)))
        (atTime φ i R (t - b)) := by
    rw [← atTime_aligned φ ha, atTime_mul, atTime_mul]
  dsimp only
  rw [horiz, vertical, show (q : ℝ) * t = ((q * t : ℚ) : ℝ) by simp,
    orbitV_eval _ _ _ hd, orbitZ_eval _ _ _ hd, he]
  simp only [F.realHorizontal_BCH (show 1 ≤ s by omega), F.realScalar_BCH hs,
    (hP t).1, (hP t).2, slow_v, slow_w, and_self]

end Chowla.Subdirect

namespace Chowla.Terminal
open Subdirect

variable {s d h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ}

/-- The automorphism and the single right denominator are the only
    parameters left to select before the graph partition. -/
theorem Linked.raw (hl : Linked G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : F.Bounds G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s : ℝ) ≤ r) (hd : (d : ℝ) ≤ r) : Projected F h u p q A T Q r := by
  obtain ⟨b, hb, hb', _, _, K, g, hsplit, hA, hT, φ, hid, hφ, hψ⟩ := hl
  obtain ⟨E, w, R, m, rfl, hE, hm, hm', hR, hw⟩ := hsplit
  have hr := (Nat.cast_nonneg s).trans hsr
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  refine ⟨φ, hφ, hψ, n ^ 2, pow_pos hn _, denom_bound hr hm' (F.common_bound φ hr hd hF hφ), ?_⟩
  obtain ⟨P, hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P', hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hw] at h₁
    exact ⟨_, _, h₁.1, h₂.1, h₁.2, h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t - b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_bounded hH hE hr hd hF hφ false ht'
  have h₂ := slow_bounded hH hE hr hd hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (windowCost_nonneg s d r) h₁ h₂
  have hbnd := final_bound hr hsr hd F.hk.le
  exact ⟨fun i => (h₃.1 i).trans hbnd, h₃.2.trans hbnd⟩

end Chowla.Terminal
