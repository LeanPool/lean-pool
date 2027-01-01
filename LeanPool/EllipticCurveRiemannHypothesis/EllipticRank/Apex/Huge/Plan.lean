/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Huge.Fuel

/-! # Plan of specification, boxes and fees -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open ACT

open scoped Classical in
/-- The real number `e.eps ^ 4`. -/
def h := e.eps ^ 4
open scoped Classical in
/-- The real number `e.eps⁻¹ ^ 10`. -/
def P := e.eps⁻¹ ^ 10

open scoped Classical in
/-- The specification `⟨q e, h e, δ e, P e, {none}⟩` on the axes `I e`. -/
def spec : Spec (I e) := ⟨q e, h e, δ e, P e, {none}⟩

open scoped Classical in
/-- The grouping of the problem `A` whose groups are `A.X`, `A.Y`, `A.Z` with identity maps and edge
relation `A.edge`. -/
def simple {ι : Type} [Fintype ι] (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

open scoped Classical in
/-- The face `(δ e)⁻¹ • coord none`. -/
def chi : Face (I e) := (δ e)⁻¹ • coord none

open scoped Classical in
theorem spec_ok : (spec e).Valid where
  q_pos := pow_pos e.s_pos _
  q_le := show q e ≤ _ by lcash [ssmall e] unfold [q]
  h_pos := pow_pos e.eps_pos _
  h_le := show h e ≤ q e by lcash [eps_small e] unfold [h,q]
  δ_pos := δ_pos e
  δ_le := show δ e ≤ q e*h e by lcash [eps_small e] unfold [δ,q,h]
  P_ge := show 1/q e ≤ P e by lcash [eps_small e] unfold [q,P]
  axes_card := by simp [spec]
  axes_none := by simp [spec]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

open scoped Classical in
/-- The simple grouping of the problem `problem e T.fuel Z`. -/
abbrev G := simple (problem e T.fuel Z)

open scoped Classical in
/-- The moment equal to `δ e` at `none` and to `T.c i - T.center k i` at `some i`. -/
def D (k : T.Key) : Mom (I e)
  | none => δ e
  | some i => T.c i - T.center k i

open scoped Classical in
/-- The moment equal to `h e` at `none` and to `(1 - e.s^40) * T.side i` at `some i`. -/
def width : Mom (I e)
  | none => h e
  | some i => (1-e.s^40)*T.side i

open scoped Classical in
/-- The sum over `i` of `tangent (T.center k i) (p (some i))`. -/
def fee (k : T.Key) (p : Mom (I e)) :=
  ∑ i, tangent (T.center k i) (p (some i))

open scoped Classical in
/-- The sum over `i` of `2 * T.center k i * p (some i)`. -/
def dot (k : T.Key) (p : Mom (I e)) :=
  ∑ i, 2*T.center k i * p (some i)

open scoped Classical in
theorem charge (k : T.Key) (p r) :
    T.fee k p + T.dot k r = T.fee k (p+r) := by
  unfold fee dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  unfold tangent
  ring

open scoped Classical in
/-- Block for one tile. `D`: fuel center takes up transverse displacement
from tile to destination. Only vertical axis mutable. -/
def B (k : T.Key) : Block T.G where
  I := Fin (l e)
  R := Fin (T.rows k)
  J := Unit
  x i _ := i
  y r i := (T.rowMap ⟨k,r⟩,i)
  z r _ := T.rowMap ⟨k,r⟩
  t := t e
  C _ := dir (T.center k)
  D := T.D k
  w := T.width
  Rx := T.Rx k
  Ry := T.Ry
  χ := chi e
  fx _ _ := T.fee k
  fy _ _ := T.dot k
  fz _ _ := T.fee k

variable {T} {k : T.Key} {p : Mom (I e)}

open scoped Classical in
theorem xbox (hp : p ∈ (T.B k).bx ()) :
    |p none - 1| ≤ h e / 2 ∧
    ∀ i, |p (some i) - T.center k i| ≤ (1-e.s^40)*T.side i/2 :=
  ⟨hp none, fun _ => hp _⟩

open scoped Classical in
theorem xtrim (hp : p ∈ (T.B k).bx ()) (i) :
    |p (some i) - T.center k i| < T.side i/2 :=
  ((xbox hp).2 i).trans_lt (by
    linarith only [mul_pos (pow_pos e.s_pos 40) (T.side_pos i)])

open scoped Classical in
/-- Tangent scores select tile by nearest center. -/
theorem x_select (hp : p ∈ (T.B k).bx ()) (j : T.Key)
    (g : T.fee k p ≤ T.fee j p) : k = j := by
  have a (i) := tangent_knot (i := k i) (x := p (some i)) (w := 2*U e) (xtrim hp i) (j i)
  funext i
  by_contra ne
  exact g.not_gt (Finset.sum_lt_sum (fun i _ => (a i).1) ⟨i,Finset.mem_univ _,
    (a i).1.lt_of_ne (fun h => ne ((a i).2 h))⟩)

open scoped Classical in
theorem xcover (hp : p ∈ (T.B k).bx ()) : p ∈ (source e).cone := by
  have ph := (xbox hp).1
  refine (source_cone e).mpr ⟨by lcash only [ph,eps_small e] unfold [h], ?_⟩
  intro i
  have g : (1 - p none) * U e ≤ e.s^40 * T.side i / 2 := by
    refine (mul_le_mul_of_nonneg_right (show 1 - p none ≤ h e / 2 by cash only [ph])
      (U_pos e).le).trans ?_
    lcash only [eps_small e, T.side_eps i] unfold [h,U]
  linarith only [g,T.bound k i,(xbox hp).2 i, abs_sub_abs_le_abs_sub (p (some i)) (T.center k i)]

open scoped Classical in
theorem xrad (hp : p ∈ (T.B k).bx ()) : radius p ≤ T.Rx k := by
  refine (near ?_).2
  intro i
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_radius_dir _))
  match i with
  | none => exact (xbox hp).1.trans (by lcash only [eps_small e] unfold [h])
  | some i => exact (xtrim hp i).le.trans (by lcash only [ssmall e,T.side_small i])

open scoped Classical in
theorem yhigh (hp : p ∈ (T.B k).by' (spec e)) :
    |p none - δ e| ≤ h e/8 * δ e := by
  refine (hp none).trans ?_
  rw [Block.wy, ite_eq_left (spec_ok e).axes_none]
  change 6*h e / P e / 2 ≤ _
  lcash only [eps_small e] unfold [P,h,δ]

open scoped Classical in
theorem ylevel (hp : p ∈ (T.B k).by' (spec e)) :
    |p none / δ e - 1| ≤ h e/8 := by
  rw [div_sub_one (δ_pos e).ne', abs_div, abs_of_pos (δ_pos e), div_le_iff₀ (δ_pos e)]
  exact yhigh hp

open scoped Classical in
theorem yclose (hp : p ∈ (T.B k).by' (spec e)) (i) :
    |p (some i) - T.c i| ≤ F e / 4 := by
  have a := hp (some i)
  rw [Block.wy, ite_eq_right (by simp [spec])] at a
  have g : |p (some i) - (T.c i - T.center k i)| ≤ 1 := by
    refine a.trans ?_
    change t e * ((1-e.s^40)*T.side i)/2 ≤ _
    rw [mul_left_comm]
    have : t e * T.side i ≤ 1 := by
      linarith only [T.side_pos i,T.side_upper i,(T.range i).2]
    linarith only [this,mul_nonneg (pow_nonneg e.s_pos.le 40) (mul_pos (t_pos e) (T.side_pos i)).le]
  have f : 1 + U e ≤ F e / 4 := by
    calc
      _ ≤ 2 * U e := by
          have : 1 ≤ U e := by lcash only [ssmall e] unfold [U]
          linarith
      _ ≤ _ := by lcash only [ssmall e] unfold [U,F]
  cash only [g,T.center_le k i,f]

open scoped Classical in
theorem ycover (hp : p ∈ (T.B k).by' (spec e)) : p ∈ T.fuel.cone := by
  have v := ylevel hp
  have r : 1/2 ≤ p none / δ e := by lcash only [v,eps_small e] unfold [h]
  refine T.fuel_cone.mpr ⟨by lcash only [r,δ_pos e], fun i => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (F_pos e).le)
  have b : |(p none / δ e - 1) * T.c i| ≤ F e / 4 := by
    rw [abs_mul]
    refine (mul_le_mul v (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans v)).trans ?_
    lcash only [eps_small e] unfold [h,F]
  cash only [yclose hp i,b]

open scoped Classical in
/-- Despite small vertical, Y-box momenta still close to destination
center at vertical one, *relative to its radius*. -/
theorem yrad (hp : p ∈ (T.B k).by' (spec e)) : radius p ≤ T.Ry := by
  refine (near ?_).2
  intro i
  refine le_trans ?_ T.y_threshold
  change _ ≤ F e
  match i with
  | none =>
      have a := yhigh hp
      have b : h e / 8 * δ e ≤ δ e := by lcash only [eps_small e] unfold [h,δ]
      have c : δ e ≤ 1 := by lcash only [eps_small e] unfold [δ]
      have d : 1 ≤ F e := by lcash only [ssmall e] unfold [F]
      rw [dir_none]
      cash only [a,b,c,d]
  | some i => exact (yclose hp i).trans (by linarith only [F_pos e])

open scoped Classical in
theorem zcover (hp : p ∈ (T.B k).bz (spec e) ()) : p ∈ Z.cone := by
  have hp0 : |p none - 1| ≤ h e := by
    have a := hp none
    rw [Block.wz, ite_eq_left (spec_ok e).axes_none] at a
    change |p none - (1+δ e)| ≤ h e/2 at a
    have b : δ e ≤ h e/2 := by lcash only [eps_small e] unfold [δ,h]
    cash only [a,b,δ_pos e]
  refine (Sector.cone_rect T.eq).mpr ⟨by lcash only [hp0,eps_small e] unfold [h], fun i => ?_⟩
  have a : |p (some i) - T.c i| ≤ (1-e.s^40)*T.w i/2 := by
    have b := hp (some i)
    rw [Block.wz, ite_eq_right (by simp [spec])] at b
    change |p (some i) - (T.center k i + (T.c i - T.center k i))| ≤
      (1+t e)*((1-e.s^40)*T.side i)/2 at b
    rw [add_sub_cancel, mul_left_comm] at b
    exact b.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.side_upper i) (trim40 e).le) zero_le_two
  have b : |(p none-1)*T.c i| ≤ e.s^40*T.w i/4 := by
    rw [abs_mul]
    refine (mul_le_mul hp0 (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans hp0)).trans ?_
    lcash only [eps_small e,(T.range i).1] unfold [h]
  have c : (1-p none)*T.w i ≤ e.s^40/2*T.w i := by
    apply mul_le_mul_of_nonneg_right _ (T.w_pos i).le
    exact (show 1-p none ≤ h e by cash only [hp0]).trans (by lcash only [eps_small e] unfold [h])
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c]

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
