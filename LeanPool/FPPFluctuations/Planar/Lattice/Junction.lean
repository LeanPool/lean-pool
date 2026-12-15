/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Lattice.Winding

/-!
# Winding obstruction at a lattice junction

Three walks leave a common vertex in different directions and have a common endpoint. Each cyclic
pair defines a closed walk. If the unused neighbour is off that closed walk and has winding number
zero, the local jump relations determine the winding numbers on all four incident squares.
The three determinations contradict cancellation of the signed crossings.
-/

public section

namespace FPPFluctuations.Planar

open SimpleGraph

private theorem junctionNet_append {a b c : ℤ × ℤ} (p : squareLattice.Walk a b)
    (q : squareLattice.Walk b c) (x y : ℤ × ℤ) :
    walkNet (p.append q) x y = walkNet p x y + walkNet q x y := by
  simp [walkNet]

private theorem junctionNet_reverse {a b : ℤ × ℤ} (p : squareLattice.Walk a b)
    (x y : ℤ × ℤ) : walkNet p.reverse x y = -walkNet p x y := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hs : stepNet x y b a = -stepNet x y a b := by
      simp only [stepNet, neg_sub, and_comm]
    simp only [Walk.reverse_cons, junctionNet_append, ih, walkNet_cons,
      walkNet_nil, add_zero, hs]
    omega

private theorem junctionNet_cons {a v b : ℤ × ℤ} (h : squareLattice.Adj a v)
    (p : squareLattice.Walk v b) (ha : a ∉ p.support) (i : Fin 4) :
    walkNet (p.cons h) a (a + unitVec i) = if i = dirIndex (v - a) then 1 else 0 := by
  have he : a + unitVec i = v ↔ i = dirIndex (v - a) := by
    constructor
    · rintro rfl
      rw [add_sub_cancel_left, dirIndex_unitVec]
    · rintro rfl
      rw [unitVec_dirIndex_sub h, add_sub_cancel]
  rw [walkNet_cons, walkNet_eq_zero_of_notMem ha, add_zero]
  have hv : v ≠ a := h.ne.symm
  have he' : v = a + unitVec i ↔ i = dirIndex (v - a) := eq_comm.trans he
  simp only [stepNet, eq_self, true_and, hv, and_false, ite_false, sub_zero, he']

private def junctionOffset (α γ δ : Fin 4) : ℤ :=
  if δ = γ ∨ sbtw γ δ α then 0 else 1

private theorem junctionOffset_sum :
    ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
      (junctionOffset b a c - junctionOffset b a a) +
      (junctionOffset c b a - junctionOffset c b a) +
      (junctionOffset a c b - junctionOffset a c a) ≠ 0 := by
  decide

/-- Two walks with different initial directions give a closed walk whose incident square values
are determined by its value at an untouched neighbour. -/
private theorem junctionWinding {a b x y z : ℤ × ℤ} (hx : squareLattice.Adj a x)
    (hy : squareLattice.Adj a y) (hz : squareLattice.Adj a z)
    (p : squareLattice.Walk x b) (q : squareLattice.Walk y b)
    (hp : a ∉ p.support) (hq : a ∉ q.support) (hxy : x ≠ y)
    (c : squareLattice.Walk a a) (hc : c = (p.cons hx).append (q.cons hy).reverse)
    (hzoff : z ∉ c.support) (hzero : winding c z = 0) (δ : Fin 4) :
    winding c (face a δ) =
      junctionOffset (dirIndex (y - a)) (dirIndex (x - a)) (dirIndex (z - a)) -
      junctionOffset (dirIndex (y - a)) (dirIndex (x - a)) δ := by
  have hnet (i : Fin 4) : walkNet c a (a + unitVec i) =
      (if i = dirIndex (x - a) then 1 else 0) - (if i = dirIndex (y - a) then 1 else 0) := by
    simp only [hc, junctionNet_append, junctionNet_reverse, junctionNet_cons hx p hp,
      junctionNet_cons hy q hq, sub_eq_add_neg]
  have hne : dirIndex (y - a) ≠ dirIndex (x - a) :=
    fun e => hxy (eq_of_dirIndex_sub_eq hx hy e.symm)
  have he : a + unitVec (dirIndex (z - a)) = z := by
    rw [unitVec_dirIndex_sub hz, add_sub_cancel]
  have hface := (isWindingPair_winding c).eq_face_of_untouched
    (b := a) (δ := dirIndex (z - a))
    (fun i => walkNet_eq_zero_of_notMem (he.symm ▸ hzoff : a + unitVec (dirIndex (z - a)) ∉
    c.support) _)
  rw [he, hzero] at hface
  have hturn (i : Fin 4) := (isWindingPair_winding c).face_eq_of_turn hne hnet i
  have hbase := hturn (dirIndex (z - a))
  have hδ := hturn δ
  unfold junctionOffset
  omega

/-- Winding cancellation rules out three such zero values around a junction. -/
theorem latticeJunction_winding_obstruction {a b : ℤ × ℤ} {v : Fin 3 → ℤ × ℤ}
    (h : ∀ i, squareLattice.Adj a (v i)) (p : ∀ i, squareLattice.Walk (v i) b)
    (ha : ∀ i, a ∉ (p i).support) (hv : Function.Injective v)
    (hoff : ∀ i, v (i + 2) ∉ ((p i).cons (h i) |>.append ((p (i + 1)).cons (h (i +
    1))).reverse).support)
    (hzero : ∀ i, winding ((p i).cons (h i) |>.append ((p (i + 1)).cons (h (i + 1))).reverse)
      (v (i + 2)) = 0) : False := by
  let d (i : Fin 3) := dirIndex (v i - a)
  have hd : Function.Injective d := fun {i j} e => hv (eq_of_dirIndex_sub_eq (h i) (h j) e)
  let c (i : Fin 3) := ((p i).cons (h i)).append ((p (i + 1)).cons (h (i + 1))).reverse
  have hnext : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hw (i : Fin 3) : winding (c i) (face a (d 0)) =
      junctionOffset (d (i + 1)) (d i) (d (i + 2)) -
      junctionOffset (d (i + 1)) (d i) (d 0) :=
    junctionWinding (h i) (h (i + 1)) (h (i + 2)) (p i) (p (i + 1)) (ha i) (ha (i + 1))
      (fun e => hnext i (hv e)) (c i) rfl (hoff i)
      (hzero i) (d 0)
  have hsum : winding (c 0) (face a (d 0)) + winding (c 1) (face a (d 0)) +
      winding (c 2) (face a (d 0)) = 0 := by
    simp only [c, winding_eq_crossSum, crossSum_append, crossSum_reverse]
    let f (i : Fin 3) := crossSum ((p i).cons (h i)) (face a (d 0))
    change f 0 + -f 1 + (f 1 + -f 2) + (f 2 + -f 0) = 0
    omega
  rw [hw 0, hw 1, hw 2] at hsum
  exact junctionOffset_sum (d 0) (d 1) (d 2) (fun e => (by decide : (0 : Fin 3) ≠ 1) (hd e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hd e))
    (fun e => (by decide : (2 : Fin 3) ≠ 0) (hd e)) hsum

end FPPFluctuations.Planar
