/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Fibers
public import LeanPool.EffectiveBGT.Chain

/-! # Quotient in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
theorem cancellative_four (h : L.Covered K A) {V : Set G} (sub : V ⊆ L.power A 4) :
    L.Cancellative V := by
  constructor
  · intro a ha b _ c _ z hz p q
    have a12 := pad h (sub ha) (n := 12) (by decide) (by decide)
    have z60 := pad h (sub hz) (n := 72) (by decide) (by decide)
    exact L.unique (cancel_shift h a12 z60 p) (cancel_shift h a12 z60 q)
  constructor
  · intro a ha b _ c _ z hz p q
    have r := total_mul h (sub hz) (inverse_power h (sub ha) (by decide)) (by decide)
    exact (L.assoc p (L.rightInv a) r (L.right _)).symm.trans
      (L.assoc q (L.rightInv a) r (L.right _))
  intro a ha b hb x _ y _ m n
  exact L.unique (inv_mul_four h (sub ha) (sub hb) m) n

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)

open Classical in
/-- The attainable chart vectors of elements in the unit inner ball. -/
abbrev Class := {c : R.I → ℝ // ∃ g ∈ R.inner 1, R.v g = c}

open Classical in
/-- A representative of an attainable chart vector. -/
def rep (a : R.Class) : G := a.property.choose

open Classical in
theorem rep_mem (a : R.Class) : R.rep a ∈ R.inner 1 := a.property.choose_spec.1
open Classical in
theorem rep_vec (a : R.Class) : R.v (R.rep a) = a.val := a.property.choose_spec.2

open Classical in
/-- Map an element in the inner ball to its chart vector, with the identity class elsewhere. -/
def pi (x : G) : R.Class :=
  if hx : x ∈ R.inner 1 then ⟨R.v x, x, hx, rfl⟩
  else ⟨R.v L.e, L.e, R.unit h zero_le_one, rfl⟩

open Classical in
theorem pi_val {x : G} (hx : x ∈ R.inner 1) : (R.pi h x).val = R.v x := by
  rw [pi, dite_eq_left hx]

open Classical in
theorem pi_rep (a : R.Class) : R.pi h (R.rep a) = a :=
  Subtype.ext ((R.pi_val h (R.rep_mem a)).trans (R.rep_vec a))

open Classical in
include h in
theorem class_finite : Finite R.Class := by
  have b := R.inner_finite h 1
  have : Fintype (R.inner 1) := b.fintype
  let f : R.Class → ↥(R.inner 1) := fun x => ⟨R.rep x, R.rep_mem x⟩
  refine Finite.of_injective f ?_
  intro x y e
  apply Subtype.ext
  rw [← R.rep_vec x, ← R.rep_vec y, show R.rep x = R.rep y from congrArg Subtype.val e]

open Classical in
/-- The chart-vector product relation defined by multiplying the chosen representatives. -/
def mult (a b c : R.Class) : Prop :=
  R.v (L.total (R.rep a) (R.rep b)) = c.val

open Classical in
/-- The class represented by the inverse of the chosen representative. -/
def flipClass (a : R.Class) : R.Class := R.pi h (L.inv (R.rep a))

open Classical in
theorem flip_pi {x : G} (hx : x ∈ R.inner 1) :
    R.flipClass h (R.pi h x) = R.pi h (L.inv x) := by
  apply Subtype.ext
  rw [flipClass, pi_val h R (R.inverse h (R.rep_mem _)), pi_val h R (R.inverse h hx)]
  exact R.inv_congr h (R.rep_mem _) hx ((R.rep_vec _).trans (R.pi_val h hx))

open Classical in
theorem mult_iff {x y : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1) (c : R.Class) :
    R.mult (R.pi h x) (R.pi h y) c ↔ R.v (L.total x y) = c.val := by
  unfold mult
  rw [R.mul_congr h (R.rep_mem _) (R.rep_mem _) hx hy
    ((R.rep_vec _).trans (R.pi_val h hx)) ((R.rep_vec _).trans (R.pi_val h hy))]

open Classical in
theorem descend {x y z : G} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (hz : z ∈ R.inner 1) (m : L.mul x y z) : R.mult (R.pi h x) (R.pi h y) (R.pi h z) := by
  rw [R.mult_iff h hx hy, L.total_eq m, R.pi_val h hz]

open Classical in
theorem lift {x y : G} {c : R.Class} (hx : x ∈ R.inner 1) (hy : y ∈ R.inner 1)
    (m : R.mult (R.pi h x) (R.pi h y) c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul x y z := by
  have e := (R.mult_iff h hx hy c).mp m
  have hz := R.small_of_vec h (R.mul4 h hx hy) (R.rep_mem c) (e.trans (R.rep_vec c).symm)
  exact ⟨_, hz, Subtype.ext ((R.pi_val h hz).trans e), total_mul h hx.1.1 hy.1.1 (by decide)⟩

open Classical in
theorem lift_rep {a b c : R.Class} (m : R.mult a b c) :
    ∃ z ∈ R.inner 1, R.pi h z = c ∧ L.mul (R.rep a) (R.rep b) z :=
  R.lift h (R.rep_mem a) (R.rep_mem b) (by rwa [R.pi_rep, R.pi_rep])

open Classical in
/-- The local multiplication structure on attainable chart vectors. -/
def quotient : Local R.Class where
  e := R.pi h L.e
  inv := R.flipClass h
  mul := R.mult
  unique := fun m n => Subtype.ext (Eq.trans (Eq.symm m) n)
  assoc := by
    intro a b c ab bc x y p q r s
    obtain ⟨u, hu, eu, mu⟩ := R.lift_rep h p
    obtain ⟨v, hv, ev, mv⟩ := R.lift_rep h q
    obtain ⟨w, _, ew, mw⟩ := R.lift h hu (R.rep_mem c) (c := x) (by rwa [eu, R.pi_rep])
    obtain ⟨t, _, et, mt⟩ := R.lift h (R.rep_mem a) hv (c := y) (by rwa [ev, R.pi_rep])
    exact ew.symm.trans ((congrArg (R.pi h) (L.assoc mu mv mw mt)).trans et)
  left := by
    intro a
    have p := R.descend h (R.unit h zero_le_one) (R.rep_mem a) (R.rep_mem a) (L.left _)
    rwa [R.pi_rep] at p
  right := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.unit h zero_le_one) (R.rep_mem a) (L.right _)
    rwa [R.pi_rep] at p
  leftInv := by
    intro a
    have p := R.descend h (R.inverse h (R.rep_mem a)) (R.rep_mem a) (R.unit h zero_le_one)
      (L.leftInv _)
    rw [R.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := R.descend h (R.rep_mem a) (R.inverse h (R.rep_mem a)) (R.unit h zero_le_one)
      (L.rightInv _)
    rw [R.pi_rep] at p
    exact p

open Classical in
theorem quotient_cancel : (R.quotient h).Cancellative Set.univ := by
  have undo {a b c : R.Class} (p : R.mult a b c) :
      R.mult (R.flipClass h a) c b ∧ R.mult c (R.flipClass h b) a ∧
        R.mult (R.flipClass h b) (R.flipClass h a) (R.flipClass h c) := by
    obtain ⟨z, hz, ez, m⟩ := R.lift_rep h p
    have ha := R.rep_mem a
    have hb := R.rep_mem b
    have ia := R.inverse h ha
    have ib := R.inverse h hb
    have iz := R.inverse h hz
    have s := cancel_shift h (R.near h ha) (pad h hz.1.1 (by decide) (by decide)) m
    have q := total_mul h hz.1.1 ib.1.1 (by decide)
    have e := L.assoc m (L.rightInv _) q (L.right _)
    rw [e] at q
    have u := R.descend h ia hz hb s
    have v := R.descend h hz ib ha q
    have w := R.descend h ib ia iz (inv_mul_four h ha.1.1 hb.1.1 m)
    rw [ez, R.pi_rep] at u v
    rw [← R.flip_pi h hz, ez] at w
    exact ⟨u, v, w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact (R.quotient h).unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact (R.quotient h).unique (undo p).2.2 q

open Classical in
/-- The window, normal subgroup, and quotient product graph required
by Definition 2.9. Classes are represented by their coefficient vectors. -/
def quotientData : L.QuotientData R.Class where
  H := (R.inner_finite h 0).toFinset
  V := R.inner 20
  W := R.inner 1
  groupH := by rw [Set.Finite.coe_toFinset]; exact R.kernel_group h
  inW := by rw [Set.Finite.coe_toFinset]; exact R.mono zero_le_one
  inV := R.mono (by norm_num)
  symV := R.symm h (by norm_num)
  symW := R.symm h zero_le_one
  cancel := cancellative_four h (fun _ hx => hx.1.1)
  normal := by
    intro a ha x hx z _ p
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact R.kernel_normal h ha hx p
  six := by
    have d := R.domain h (by decide : 6 ≤ 200)
    exact ⟨d.1, d.2.trans (R.mono (by norm_num))⟩
  saturated := by rw [Set.Finite.coe_toFinset]; exact R.saturated h
  quotient := R.quotient h
  qcancel := R.quotient_cancel h
  π := R.pi h
  onto := fun a => ⟨_, R.rep_mem a, R.pi_rep h a⟩
  identity := rfl
  inverse := fun _ hx => (R.flip_pi h hx).symm
  fibers := by
    intro x hx y hy
    rw [Subtype.ext_iff, R.pi_val h hx, R.pi_val h hy, R.diff_iff h hx hy]
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun p => ⟨_, p, total_mul h hx.1.1 (R.inverse h hy).1.1 (by decide)⟩,
      fun ⟨_, p, m⟩ => (L.total_eq m).symm ▸ p⟩
  graph := by
    intro a b c
    constructor
    · intro m
      obtain ⟨z, hz, ez, p⟩ := R.lift_rep h m
      exact ⟨_, R.rep_mem a, _, R.rep_mem b, z, hz, R.pi_rep h a, R.pi_rep h b, ez, p⟩
    rintro ⟨x, hx, y, hy, z, hz, rfl, rfl, rfl, m⟩
    exact R.descend h hx hy hz m

end Regular
end BGT.Local.Paths
