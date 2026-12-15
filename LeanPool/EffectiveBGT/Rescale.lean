/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Project

/-! # Rescale in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart.Direction
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

open Classical in
theorem norm_pi {x : G} (hx : C.d x ≤ 1 / 10000) : U.norm (U.pi x) ≤ 300000000 * C.d x :=
  (U.norm_upper _).trans (mul_le_mul_of_nonneg_left (U.shortest_rep hx) (by norm_num))

open Classical in
theorem pi_mul {x y : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000)
    (hz : C.d (L.total x y) ≤ 1 / 10000) :
    U.quotient.total (U.pi x) (U.pi y) = U.pi (L.total x y) :=
  U.quotient.total_eq (U.descend hx hy hz (C.binary (by linarith)))

open Classical in
theorem pi_word (w : List G) (le : weightSum C.d w ≤ 1 / 20000) :
    U.quotient.val (w.map U.pi) = U.pi (L.val w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    have p := C.short w (by linarith)
    have q := C.short (x::w) (by rw [weightSum_cons]; linarith)
    rw [weightSum_cons] at q
    change U.quotient.total (U.pi x) (U.quotient.val (w.map U.pi)) =
      U.pi (L.total x (L.val w))
    rw [ih (by linarith)]
    exact U.pi_mul (by linarith) (by linarith) (q.trans (by linarith))

open Classical in
theorem quotient_binary {x y : U.Q} (le : U.norm x + U.norm y ≤ 5) :
    U.quotient.mul x y (U.quotient.total x y) := by
  have b : C.d (U.rep x) + C.d (U.rep y) ≤ 1 / 20000 :=
    by linarith [U.norm_lower x, U.norm_lower y]
  have z := (C.total_le (b.trans (by norm_num))).trans (by linarith : 2 * _ ≤ (1 : ℝ) / 10000)
  have m := U.descend (U.small_rep x) (U.small_rep y) z (C.binary (by linarith))
  rw [U.pi_rep, U.pi_rep] at m
  rwa [U.quotient.total_eq m]

open Classical in
theorem proj_word (w : List G) (le : weightSum C.d w ≤ 1) (i : C.I) :
    |U.proj (L.val w) i - weightSum (fun x => U.proj x i) w| ≤ (weightSum C.d w) ^ 2 / 100 := by
  have e : weightSum (fun x => U.proj x i) w =
      weightSum (fun x => C.v x i) w - U.ratio i * weightSum (fun x => C.v x U.pivot) w := by
    clear le
    induction w with
    | nil => simp
    | cons x w ih => rw [weightSum_cons, weightSum_cons, weightSum_cons, ih, proj]; ring
  have a := C.estimate w le i
  have b := C.estimate w le U.pivot
  rw [e, proj, show ∀ x y z t r : ℝ, x - r * y - (z - r * t) = x - z - r * (y - t) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) b (abs_nonneg _) (by norm_num)
  linarith only [a, p, sq_nonneg (weightSum C.d w)]

open Classical in
theorem rep_error {x : G} (hx : C.d x ≤ 1 / 10000) (i : C.I) :
    |U.proj (U.rep (U.pi x)) i - U.proj x i| ≤ 10 * (C.d x) ^ 2 := by
  let y := U.rep (U.pi x)
  have hy : C.d y ≤ C.d x := U.shortest_rep hx
  have nx := C.nn x
  have ny := C.nn y
  obtain ⟨k, bk, e⟩ := U.rep_related hx
  have kx : C.bill U.u k ≤ 6 * C.d x :=
    (U.related_cost (U.wide_rep _) (hx.trans (by norm_num)) (bk.trans (by norm_num)) e).trans
      (by change 3 * (C.d y + C.d x) ≤ _; linarith)
  have p := C.power_le (bk.trans (by norm_num))
  have a := pow_le_pow_left₀ (C.bill_nn U.u k) kx 2
  have b := pow_le_pow_left₀ (add_nonneg ny (C.nn (L.zpower U.u k)))
    (by linarith : C.d y + C.d (L.zpower U.u k) ≤ 13 * C.d x) 2
  have est (j : C.I) : |C.v x j - C.v y j - k * C.v U.u j| ≤ 3 * (C.d x) ^ 2 := by
    have m := C.pair_error (x := y) (y := L.zpower U.u k) (by linarith) j
    rw [show L.total y (L.zpower U.u k) = x from e] at m
    have n := C.zpower_error U.u k (by linarith [U.small]) (bk.trans (by norm_num)) j
    rw [abs_le] at m n ⊢
    constructor <;> linarith only [a, b, m.1, m.2, n.1, n.2, sq_nonneg (C.d x)]
  rw [abs_sub_comm]
  exact (U.proj_sub x y k est i).trans (by nlinarith [sq_nonneg (C.d x)])

open Classical in
theorem signed_error (x : U.Q) (i : C.I) :
    |U.proj (U.rep (U.flip x)) i + U.proj (U.rep x) i| ≤ 12 * (C.d (U.rep x)) ^ 2 := by
  let z := U.rep x
  have a := U.rep_error (U.inv_small x) i
  rw [C.inv] at a
  have h := U.small_rep x
  have e := U.proj_word [L.inv z, z] (by simp [C.inv, z]; linarith) i
  have pe : U.proj L.e i = 0 := by simp [proj, C.zero_v]
  rw [show L.val [L.inv z, z] = L.e by
    change L.total _ (L.total z L.e) = _
    rw [L.total_eq (L.right _), L.total_eq (L.leftInv _)]] at e
  simp only [pe, weightSum_cons, weightSum_nil, C.inv, add_zero, zero_sub, abs_neg, z] at e
  unfold flip
  rw [abs_le] at a e ⊢
  constructor <;> linarith only [a.1, a.2, e.1, e.2, sq_nonneg (C.d (U.rep x))]

open Classical in
/-- A projected coordinate evaluated at the chosen representative. -/
def raw (i : C.I) (x : U.Q) : ℝ := U.proj (U.rep x) i
open Classical in
/-- A projected coordinate evaluated on the inverse class. -/
def opposite (i : C.I) (x : U.Q) : ℝ := U.raw i (U.flip x)

open Classical in
theorem lift_cost (w : List U.Q) :
    weightSum C.d (w.map U.rep) ≤ weightSum U.norm w / 25000000 := by
  rw [div_eq_inv_mul]
  apply weightSum_map_le
  intro x _
  linarith only [U.norm_lower x]

open Classical in
theorem raw_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.raw i (U.quotient.val w) - weightSum (U.raw i) w| ≤
      41 * (weightSum C.d (w.map U.rep)) ^ 2 := by
  let v := w.map U.rep
  have b := U.lift_cost w
  have c : weightSum C.d v ≤ 1 / 20000 := by unfold v; linarith
  have d := C.short v (c.trans (by norm_num))
  have p := U.rep_error (d.trans (by linarith)) i
  have q := U.proj_word v (c.trans (by norm_num)) i
  have eq : U.quotient.val w = U.pi (L.val v) := by
    rw [← U.pi_word v c]
    simp [v, Function.comp_def, U.pi_rep]
  rw [eq]
  change |U.proj _ i - _| ≤ 41 * (weightSum C.d v) ^ 2
  have e : weightSum (fun x => U.proj x i) v = weightSum (U.raw i) w := by
    simp [weightSum, v, Function.comp_def]
    rfl
  rw [e] at q
  exact (abs_sub_le _ (U.proj (L.val v) i) _).trans
    ((add_le_add p q).trans (by nlinarith [pow_le_pow_left₀ (C.nn _) d 2]))

open Classical in
theorem opposite_error (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : C.I) :
    |U.opposite i (U.quotient.val w) - weightSum (U.opposite i) w| ≤
      110 * (weightSum C.d (w.map U.rep)) ^ 2 := by
  have total (u : List U.Q) :
      |weightSum (U.opposite i) u + weightSum (U.raw i) u| ≤
        12 * (weightSum C.d (u.map U.rep)) ^ 2 := by
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [weightSum_cons, weightSum_cons, List.map_cons, weightSum_cons, add_add_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (U.signed_error x i) ih).trans ?_)
      nlinarith [mul_nonneg (C.nn (U.rep x)) (weightSum_nn C.nn (u.map U.rep))]
  have c : weightSum C.d (w.map U.rep) ≤ 1 / 20000 := by linarith [U.lift_cost w]
  have d := C.short _ (c.trans (by norm_num))
  have eq := U.pi_word _ c
  have projection_rep : U.pi ∘ U.rep = id := funext U.pi_rep
  rw [List.map_map, projection_rep, List.map_id] at eq
  have e : C.d (U.rep (U.quotient.val w)) ≤ 2 * weightSum C.d (w.map U.rep) := by
    rw [eq]
    exact (U.shortest_rep (d.trans (by linarith))).trans d
  have p : |U.opposite i (U.quotient.val w) + U.raw i (U.quotient.val w)| ≤
      12 * (C.d (U.rep (U.quotient.val w))) ^ 2 := U.signed_error _ _
  have q := total w
  have r := U.raw_error w le i
  have b := pow_le_pow_left₀ (C.nn _) e 2
  rw [abs_le] at p q r ⊢
  constructor <;> linarith only [p.1, p.2, q.1, q.2, r.1, r.2, b, sq_nonneg (weightSum C.d (w.map
      U.rep))]

end BGT.Local.Chart.Direction

namespace BGT.Local.Chart.Direction
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

open Classical in
/-- The enlarged vector recording rescaled coordinates for both a class and its inverse. -/
def vector (a : U.Q) (i : Bool × C.I) :=
  100000000 * (if i.1 then U.raw i.2 a else U.opposite i.2 a)

open Classical in
theorem estimate (w : List U.Q) (le : weightSum U.norm w ≤ 1) (i : Bool × C.I) :
    |U.vector (U.quotient.val w) i - weightSum (fun x => U.vector x i) w| ≤
      (weightSum U.norm w) ^ 2 / 1000 := by
  let f := fun a => if i.1 then U.raw i.2 a else U.opposite i.2 a
  have b : |f (U.quotient.val w) - weightSum f w| ≤
      110 * (weightSum C.d (w.map U.rep)) ^ 2 := by
    unfold f
    cases i.1
    · exact U.opposite_error w le i.2
    exact (U.raw_error w le i.2).trans (by nlinarith [sq_nonneg (weightSum C.d (w.map U.rep))])
  have e : weightSum (fun x => U.vector x i) w = 100000000 * weightSum f w :=
    List.sum_map_mul_left w f _
  rw [e, vector, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100000000)]
  refine (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 100000000)).trans ?_
  have p := pow_le_pow_left₀ (weightSum_nn C.nn _) (U.lift_cost w) 2
  linarith only [p, sq_nonneg (weightSum U.norm w)]

open Classical in
theorem bracket (a b : U.Q) (le : U.norm a + U.norm b ≤ 1 / 10) :
    ∃ z, U.quotient.mul (U.quotient.total b a) z (U.quotient.total a b) ∧
      U.norm z ≤ U.norm a * U.norm b := by
  have na := C.nn (U.rep a)
  have nb := C.nn (U.rep b)
  have ax := U.norm_lower a
  have bx := U.norm_lower b
  have tiny : C.d (U.rep a) + C.d (U.rep b) ≤ 1 / 20000 := by linarith
  obtain ⟨z, m, d⟩ := C.bracket (U.rep a) (U.rep b) (by linarith)
  have hz : C.d z ≤ 1 / 10000 := by nlinarith
  have ab := C.total_le (x := U.rep a) (y := U.rep b) (by linarith)
  have ba := C.total_le (x := U.rep b) (y := U.rep a) (by linarith)
  have p : C.d (L.total (U.rep a) (U.rep b)) ≤ 1 / 10000 := by linarith
  have q : C.d (L.total (U.rep b) (U.rep a)) ≤ 1 / 10000 := by linarith
  refine ⟨U.pi z,?_, (U.norm_pi hz).trans ?_⟩
  · have s := U.descend q hz p m
    rw [← U.pi_mul (U.small_rep _) (U.small_rep _) p,
      ← U.pi_mul (U.small_rep _) (U.small_rep _) q, U.pi_rep, U.pi_rep] at s
    exact s
  · have e := mul_le_mul ax bx (by positivity) (U.norm_nn _)
    linarith only [e, d, mul_nonneg na nb]

open Classical in
/-- The rescaled quotient is again a chart with exactly the same
word-error, bracket and power constants. -/
def nextChart : Chart U.quotient where
  finite := U.finiteQ
  cancel := U.cancel
  I := Bool × C.I
  v := U.vector
  d := U.norm
  nn := U.norm_nn
  zero := U.norm_zero
  inv := U.norm_flip
  binary := U.quotient_binary
  estimate := U.estimate
  bracket := U.bracket
  coord := by
    intro x i
    rw [vector, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100000000), norm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    split
    · exact (U.proj_size x _).trans (le_max_left _ _)
    exact (U.proj_size (U.flip x) _).trans (le_max_right _ _)
  sup := by
    intro x c hc b
    rw [norm, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
    apply max_le
    · apply U.size_le (by positivity)
      intro i
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000), mul_comm]
      simpa [vector, raw, abs_mul] using b (true, i)
    apply U.size_le (by positivity)
    intro i
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000), mul_comm]
    simpa [vector, opposite, raw, abs_mul] using b (false, i)

end BGT.Local.Chart.Direction
