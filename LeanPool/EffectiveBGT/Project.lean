/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Removal

/-! # Project in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L}

open Classical in
theorem zpower_error (C : Chart L) (u : G) (k : ℤ)
    (sm : 2 * C.d u ≤ 1) (le : C.bill u k ≤ 1) (i : C.I) :
    |C.v (L.zpower u k) i - k * C.v u i| ≤ (C.bill u k) ^ 2 / 100 := by
  have b := C.estimate (L.block u k) (by rwa [cost_block]) i
  rw [cost_block] at b
  unfold zpower block at *
  rw [weightSum_replicate, Nat.cast_natAbs, Int.cast_abs] at b
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, abs_of_nonneg (by exact_mod_cast hk : (0 : ℝ) ≤ k)] at b
    rw [ite_eq_left hk]
    exact b.trans (by nlinarith [sq_nonneg (C.bill u k)])
  rw [ite_eq_right hk] at b ⊢
  have hi : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  rw [abs_of_nonpos (by linarith : (k : ℝ) ≤ 0)] at b
  have err := mul_le_mul_of_nonneg_left (C.inv_error u sm i) (by linarith : 0 ≤ -(k : ℝ))
  have d : -(k : ℝ) * (C.d u) ^ 2 ≤ (C.bill u k) ^ 2 := by
    rw [bill, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k : ℝ))
  have a2 := mul_le_mul_of_nonneg_left (neg_le_abs (C.v (L.inv u) i + C.v u i))
    (by linarith : 0 ≤ -(k : ℝ))
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1, b.2, a1, a2, err, d, sq_nonneg (C.bill u k)]

namespace Direction
variable (U : C.Direction)

open Classical in
/-- A coordinate that sees at least half the length of the direction
defines a linear projection of norm at most three. -/
theorem pivot_exists : ∃ i, C.d U.u / 2 < |C.v U.u i| := by
  by_contra! no
  linarith [C.sup U.u _ (half_pos U.pos).le no, U.pos]

open Classical in
/-- A coordinate of the chosen direction with nonzero value. -/
def pivot := U.pivot_exists.choose
open Classical in
/-- The ratio between a coordinate of the chosen direction and its pivot coordinate. -/
def ratio (i : C.I) := C.v U.u i / C.v U.u U.pivot
open Classical in
/-- The coordinate projection that removes the contribution along the chosen direction. -/
def proj (x : G) (i : C.I) := C.v x i - U.ratio i * C.v x U.pivot

open Classical in
theorem pivot_bound : C.d U.u / 2 < |C.v U.u U.pivot| := U.pivot_exists.choose_spec

open Classical in
theorem pivot_pos : 0 < |C.v U.u U.pivot| := (half_pos U.pos).trans U.pivot_bound

open Classical in
theorem ratio_le (i : C.I) : |U.ratio i| ≤ 2 := by
  rw [ratio, abs_div, div_le_iff₀ U.pivot_pos]
  linarith [U.pivot_bound, C.coord U.u i]

open Classical in
theorem proj_bound (x : G) (i : C.I) : |U.proj x i| ≤ 3 * C.d x := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have e := mul_le_mul (U.ratio_le i) (C.coord x U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [e, C.coord x i]

open Classical in
theorem proj_sub (x y : G) (k : ℤ) {b : ℝ}
    (bd : ∀ i, |C.v x i - C.v y i - k * C.v U.u i| ≤ b) (i : C.I) :
    |U.proj x i - U.proj y i| ≤ 3 * b := by
  have e : U.ratio i * C.v U.u U.pivot = C.v U.u i :=
    div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)
  have eq : U.proj x i - U.proj y i =
      (C.v x i - C.v y i - k * C.v U.u i) -
      U.ratio i * (C.v x U.pivot - C.v y U.pivot - k * C.v U.u U.pivot) := by
    unfold proj
    linarith only [congrArg (fun z : ℝ => k * z) e]
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have p := mul_le_mul (U.ratio_le i) (bd U.pivot) (abs_nonneg _) (by norm_num)
  linarith only [bd i, p]

open Classical in
theorem rounded (x : G) (hx : x ≠ L.e) :
    ∃ k : ℤ, C.bill U.u k ≤ 3 * C.d x ∧
      ∀ i, |C.v x i - k * C.v U.u i| ≤ |U.proj x i| + C.d x / 2 := by
  let a := C.v x U.pivot / C.v U.u U.pivot
  let k := ⌊a + 1 / 2⌋
  have round : |a - k| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [show (k : ℝ) ≤ a + 1 / 2 from Int.floor_le _],
      by linarith [show a + 1 / 2 < (k : ℝ) + 1 from Int.lt_floor_add_one _]⟩
  have b : |a| * C.d U.u ≤ 2 * C.d x := by
    have p : |a| * |C.v U.u U.pivot| ≤ C.d x := by
      rw [← abs_mul, show a * C.v U.u U.pivot = C.v x U.pivot from
        div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)]
      exact C.coord x _
    linarith only [p, mul_le_mul_of_nonneg_left U.pivot_bound.le (abs_nonneg a)]
  refine ⟨k,?_,?_⟩
  · have e := abs_sub_abs_le_abs_sub (k : ℝ) a
    rw [abs_sub_comm] at e
    unfold bill
    linarith only [mul_le_mul_of_nonneg_right (e.trans round) U.pos.le, b, U.minimal x hx, U.pos]
  intro i
  have eq : C.v x i - k * C.v U.u i = U.proj x i + (a - k) * C.v U.u i := by
    unfold proj ratio a
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_mul round ((C.coord _ _).trans (U.minimal x hx)) (abs_nonneg _) (by
      norm_num)).trans_eq
    (by ring)

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart.Direction
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

open Classical in
/-- If projection nearly erased a shortest lift, rounding the component
in the removed direction would give a strictly shorter lift. -/
theorem proj_lower (a : U.Q) (c : ℝ) (hc : 0 ≤ c)
    (b : ∀ i, |U.proj (U.rep a) i| ≤ c) : C.d (U.rep a) ≤ 4 * c := by
  let x := U.rep a
  have hx : C.d x ≤ 1 / 10000 := U.small_rep _
  have nx := C.nn x
  by_contra! fail
  change 4 * c < C.d x at fail
  have ne : x ≠ L.e := mt (C.zero x).mpr (by linarith)
  obtain ⟨k, bk, round⟩ := U.rounded x ne
  let y := L.zpower U.u (-k)
  let z := L.total x y
  have ny := C.nn y
  have by' : C.d y ≤ 6 * C.d x := (C.power_le (by rw [bill_neg]; linarith)).trans
    (by rw [bill_neg]; linarith)
  have short : C.d z ≤ 9 * C.d x / 10 := by
    apply C.sup _ _ (by positivity)
    intro i
    have e := C.pair_error (x := x) (y := y) (by linarith) i
    have p := C.zpower_error U.u (-k) (by linarith [U.small])
      (by rw [bill_neg]; linarith) i
    rw [Int.cast_neg, bill_neg] at p
    have l := (round i).trans (add_le_add (b i) le_rfl)
    have t := pow_le_pow_left₀ (C.bill_nn U.u k) bk 2
    have u := pow_le_pow_left₀ (add_nonneg nx ny)
      (by linarith : C.d x + C.d y ≤ 7 * C.d x) 2
    have d := mul_le_mul_of_nonneg_left hx nx
    change |C.v y i - _| ≤ _ at p
    change |C.v (L.total x y) i| ≤ _
    rw [abs_le] at e p l ⊢
    constructor <;> linarith only [e.1, e.2, p.1, p.2, l.1, l.2, t, u, d, nx, fail]
  have hz : C.d z ≤ 1 / 10000 := by linarith
  have same := (U.pi_eq hx hz).mpr ⟨-k, by rw [bill_neg]; linarith, rfl⟩
  have m := U.shortest_rep hz
  rw [← same, show U.pi x = a from U.pi_rep a] at m
  change C.d x ≤ C.d z at m
  linarith

open Classical in
/-- The supremum of the absolute projected coordinates of a chosen quotient representative. -/
def size (a : U.Q) := sSup (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0})
open Classical in
theorem size_bdd (a : U.Q) :
    BddAbove (Set.range (fun i => |U.proj (U.rep a) i|) ∪ {0}) := by
  refine ⟨3 * C.d (U.rep a),?_⟩
  rintro _ (⟨i, rfl⟩|rfl)
  · exact U.proj_bound _ _
  exact mul_nonneg (by norm_num) (C.nn _)

open Classical in
theorem size_nn (a : U.Q) : 0 ≤ U.size a := le_csSup (U.size_bdd a) (.inr rfl)
open Classical in
theorem proj_size (a : U.Q) (i : C.I) : |U.proj (U.rep a) i| ≤ U.size a :=
  le_csSup (U.size_bdd a) (.inl ⟨i, rfl⟩)
open Classical in
theorem size_le {a : U.Q} {c : ℝ} (hc : 0 ≤ c) (bd : ∀ i, |U.proj (U.rep a) i| ≤ c) :
    U.size a ≤ c := by
  refine csSup_le ⟨0, Or.inr rfl⟩ ?_
  rintro _ (⟨i, rfl⟩|rfl)
  · exact bd i
  exact hc

open Classical in
/-- The scaled maximum of the projected sizes of a class and its inverse. -/
def norm (a : U.Q) := 100000000 * max (U.size a) (U.size (U.flip a))

open Classical in
theorem norm_nn (a : U.Q) : 0 ≤ U.norm a :=
  mul_nonneg (by norm_num) ((U.size_nn a).trans (le_max_left _ _))
open Classical in
theorem norm_flip (a : U.Q) : U.norm (U.flip a) = U.norm a := by
  rw [norm, norm, U.flip_flip, max_comm]

open Classical in
theorem norm_lower (a : U.Q) : 25000000 * C.d (U.rep a) ≤ U.norm a := by
  have l := U.proj_lower a _ (U.size_nn a) (U.proj_size a)
  unfold norm
  linarith only [l, le_max_left (U.size a) (U.size (U.flip a))]

open Classical in
theorem norm_upper (a : U.Q) : U.norm a ≤ 300000000 * C.d (U.rep a) := by
  have b (x : U.Q) : U.size x ≤ 3 * C.d (U.rep x) :=
    U.size_le (mul_nonneg (by norm_num) (C.nn _)) (U.proj_bound _)
  have c := b (U.flip a)
  rw [U.flip_size] at c
  unfold norm
  linarith only [max_le (b a) c]

open Classical in
theorem norm_zero (a : U.Q) : U.norm a = 0 ↔ a = U.quotient.e := by
  constructor
  · intro e
    have z := (C.zero _).mp (show C.d (U.rep a) = 0 by
      linarith [U.norm_lower a, C.nn (U.rep a)])
    exact (U.pi_rep a).symm.trans (congrArg U.pi z)
  rintro rfl
  change U.norm (U.pi L.e) = 0
  have b := U.norm_upper (U.pi L.e)
  rw [U.rep_e, C.unit, mul_zero] at b
  exact le_antisymm b (U.norm_nn _)

end BGT.Local.Chart.Direction
