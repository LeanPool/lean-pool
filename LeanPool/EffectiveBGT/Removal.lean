/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Central

/-! # Removal in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart.Direction
variable {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)

open Classical in
/-- The equivalence relation identifying points along the chosen direction. -/
def relation : Setoid {x // C.d x ≤ 1 / 10000} where
  r x y := U.Related x.val y.val
  iseqv := ⟨fun x => U.refl x.val, fun {x _} => U.symm (x.property.trans (by norm_num)),
    fun {x y z} => U.trans (x.property.trans (by norm_num)) (y.property.trans (by norm_num))
      (z.property.trans (by norm_num))⟩

open Classical in
/-- The quotient by the equivalence relation of the chosen direction. -/
abbrev Q := Quotient U.relation

open Classical in
/-- The quotient projection on the small ball, with the identity class elsewhere. -/
def pi (x : G) : U.Q :=
  Quotient.mk U.relation (if p : C.d x ≤ 1 / 10000 then ⟨x, p⟩ else ⟨L.e, by rw [C.unit]; norm_num⟩)

open Classical in
theorem pi_eq {x y : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000) :
    U.pi x = U.pi y ↔ U.Related x y := by
  rw [pi, pi, dite_eq_left hx, dite_eq_left hy]
  exact ⟨Quotient.exact, fun r => Quotient.sound (s := U.relation) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) r⟩

open Classical in
theorem representative (a : U.Q) :
    ∃ x, C.d x ≤ 1 / 10000 ∧ U.pi x = a ∧
      ∀ y, C.d y ≤ 1 / 10000 → U.pi y = a → C.d x ≤ C.d y := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun x => C.d x ≤ 1 / 10000 ∧ U.pi x = a)
  have ex : B.Nonempty := by
    obtain ⟨x, e⟩ := Quotient.exists_rep a
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property,?_⟩⟩
    rwa [pi, dite_eq_left x.property]
  obtain ⟨x, hx, b⟩ := Finset.exists_min_image B C.d ex
  exact ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2,
    fun y hy e => b y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, e⟩)⟩

open Classical in
/-- A representative of a class chosen with the required cost bounds. -/
def rep (a : U.Q) := (U.representative a).choose

open Classical in
theorem small_rep (a : U.Q) : C.d (U.rep a) ≤ 1 / 10000 :=
  (U.representative a).choose_spec.1
open Classical in
theorem wide_rep (a : U.Q) : C.d (U.rep a) ≤ 1 / 1000 :=
  (U.small_rep a).trans (by norm_num)
open Classical in
theorem pi_rep (a : U.Q) : U.pi (U.rep a) = a := (U.representative a).choose_spec.2.1
open Classical in
theorem shortest_rep {x : G} (hx : C.d x ≤ 1 / 10000) : C.d (U.rep (U.pi x)) ≤ C.d x :=
  (U.representative _).choose_spec.2.2 x hx rfl
open Classical in
theorem rep_related {x : G} (hx : C.d x ≤ 1 / 10000) : U.Related (U.rep (U.pi x)) x :=
  (U.pi_eq (U.small_rep _) hx).mp (U.pi_rep _)

open Classical in
theorem finiteQ : Finite U.Q := by
  have := C.finite
  exact Finite.of_injective U.rep (Function.LeftInverse.injective U.pi_rep)

open Classical in
theorem rep_e : U.rep (U.pi L.e) = L.e := by
  apply (C.zero _).mp
  exact le_antisymm ((U.shortest_rep (by rw [C.unit]; norm_num : C.d L.e ≤ 1 / 10000)).trans_eq
    C.unit) (C.nn _)

open Classical in
/-- The class obtained from the inverse of a representative. -/
def flip (a : U.Q) := U.pi (L.inv (U.rep a))

open Classical in
theorem inv_small (a : U.Q) : C.d (L.inv (U.rep a)) ≤ 1 / 10000 := by
  rw [C.inv]
  exact U.small_rep a

open Classical in
theorem flip_pi {x : G} (hx : C.d x ≤ 1 / 10000) : U.flip (U.pi x) = U.pi (L.inv x) :=
  (U.pi_eq (U.inv_small _) (by rwa [C.inv])).mpr
    (U.inv_related (U.wide_rep _) (U.rep_related hx))

open Classical in
theorem flip_flip (a : U.Q) : U.flip (U.flip a) = a := by
  unfold flip
  change U.flip (U.pi (L.inv (U.rep a))) = a
  rw [U.flip_pi (U.inv_small a), inverse_of_left (L.rightInv _), U.pi_rep]

open Classical in
theorem flip_size (a : U.Q) : C.d (U.rep (U.flip a)) = C.d (U.rep a) := by
  have b (x : U.Q) : C.d (U.rep (U.flip x)) ≤ C.d (U.rep x) :=
    (U.shortest_rep (U.inv_small x)).trans_eq (C.inv _)
  have e := b (U.flip a)
  rw [U.flip_flip] at e
  exact le_antisymm (b _) e

open Classical in
/-- The local product relation induced by multiplying representatives. -/
def mult (a b c : U.Q) := U.Related (L.total (U.rep a) (U.rep b)) (U.rep c)

open Classical in
theorem mult_iff {x y z : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000)
    (hz : C.d z ≤ 1 / 10000) :
    U.mult (U.pi x) (U.pi y) (U.pi z) ↔ U.Related (L.total x y) z := by
  have hxy := mul_small hx hy
  have hu := mul_small (U.small_rep (U.pi x)) (U.small_rep (U.pi y))
  have p := U.mul_related (U.small_rep _) (U.small_rep _) hx hy
    (U.rep_related hx) (U.rep_related hy)
  have q := U.rep_related hz
  have wz : C.d z ≤ 1 / 1000 := hz.trans (by norm_num)
  exact ⟨fun r => U.trans hxy (U.wide_rep _) wz
    (U.trans hxy hu (U.wide_rep _) (U.symm hu p) r) q,
    fun r => U.trans hu wz (U.wide_rep _) (U.trans hu hxy wz p r) (U.symm (U.wide_rep _) q)⟩

open Classical in
theorem same {a b : U.Q} (r : U.Related (U.rep a) (U.rep b)) : a = b := by
  have e := (U.pi_eq (U.small_rep a) (U.small_rep b)).mpr r
  rwa [U.pi_rep, U.pi_rep] at e

open Classical in
theorem triple (a b c : U.Q) :
    C.d (L.total (L.total (U.rep a) (U.rep b)) (U.rep c)) ≤ 1 / 1000 := by
  have t := C.total_le (x := U.rep a) (y := U.rep b)
    (by linarith [U.small_rep a, U.small_rep b])
  exact (C.total_le (by linarith [U.small_rep a, U.small_rep b, U.small_rep c])).trans
    (by linarith [U.small_rep a, U.small_rep b, U.small_rep c])

open Classical in
/-- The local group operations on the quotient by the chosen direction. -/
def quotient : Local U.Q where
  e := U.pi L.e
  inv := U.flip
  mul := U.mult
  unique := by
    intro a b x y p q
    have d := mul_small (U.small_rep a) (U.small_rep b)
    exact U.same (U.trans (U.wide_rep x) d (U.wide_rep y) (U.symm d p) q)
  assoc := by
    intro a b c ab bc x y p q r s
    have d := mul_small (U.small_rep ab) (U.small_rep c)
    have e := mul_small (U.small_rep a) (U.small_rep bc)
    have t := U.triple a b c
    have i := U.mul_right (mul_small (U.small_rep a) (U.small_rep b)) (U.wide_rep c) p
    have j := U.mul_left (mul_small (U.small_rep b) (U.small_rep c)) (U.wide_rep a) q
    rw [← C.assoc (by linarith [U.small_rep a, U.small_rep b, U.small_rep c])] at j
    exact U.same (U.trans (U.wide_rep x) t (U.wide_rep y)
      (U.symm t (U.trans t d (U.wide_rep x) i r)) (U.trans t e (U.wide_rep y) j s))
  left := by
    intro a
    rw [mult, U.rep_e, L.total_eq (L.left _)]
    exact U.refl _
  right := by
    intro a
    rw [mult, U.rep_e, L.total_eq (L.right _)]
    exact U.refl _
  leftInv := by
    intro a
    have p := (U.mult_iff (U.inv_small a) (U.small_rep a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1 / 10000)).mpr
      (by rw [L.total_eq (L.leftInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p
  rightInv := by
    intro a
    have p := (U.mult_iff (U.small_rep a) (U.inv_small a)
      (by rw [C.unit]; norm_num : C.d L.e ≤ 1 / 10000)).mpr
      (by rw [L.total_eq (L.rightInv _)]; exact U.refl _)
    rw [U.pi_rep] at p
    exact p

open Classical in
theorem descend {x y z : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000)
    (hz : C.d z ≤ 1 / 10000) (m : L.mul x y z) :
    U.quotient.mul (U.pi x) (U.pi y) (U.pi z) :=
  (U.mult_iff hx hy hz).mpr (by rw [L.total_eq m]; exact U.refl z)

open Classical in
theorem cancel : U.quotient.Cancellative Set.univ := by
  have undo {a b c : U.Q} (p : U.mult a b c) :
      U.mult (U.flip a) c b ∧ U.mult c (U.flip b) a ∧ U.mult (U.flip b) (U.flip a) (U.flip c) := by
    have ha := U.small_rep a
    have hb := U.small_rep b
    have hc := U.small_rep c
    have d := mul_small ha hb
    have u := U.mul_left d (U.inv_small a |>.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1 / 1000)) p
    have v := U.mul_right d (U.inv_small b |>.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1 / 1000)) p
    have w := U.inv_related d p
    rw [C.left_undo (by linarith)] at u
    rw [C.assoc (by rw [C.inv]; linarith), L.total_eq (L.rightInv _), L.total_eq (L.right _)] at v
    rw [C.inv_total (by linarith)] at w
    have m := (U.mult_iff (U.inv_small a) hc hb).mpr (U.symm (U.wide_rep b) u)
    have n := (U.mult_iff hc (U.inv_small b) ha).mpr (U.symm (U.wide_rep a) v)
    rw [U.pi_rep, U.pi_rep] at m n
    exact ⟨m, n, (U.mult_iff (U.inv_small _) (U.inv_small _) (U.inv_small _)).mpr w⟩
  refine ⟨?_,?_,?_⟩
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).1 (undo q).1
  · intro a _ b _ c _ z _ p q
    exact U.quotient.unique (undo p).2.1 (undo q).2.1
  intro a _ b _ x _ y _ p q
  exact U.quotient.unique (undo p).2.2 q

end BGT.Local.Chart.Direction
