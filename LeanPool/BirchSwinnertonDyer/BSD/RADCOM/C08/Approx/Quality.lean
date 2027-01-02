/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Test
import Mathlib.Tactic.Linarith

/-!
# Readout quality of the test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset Tag Wing Tile

section
variable {R : Type*} [Ring R] [Lab R]

open scoped Classical in
/-- Charge a decoder change once per group of joint outcomes. -/
private lemma read_group {J : Type} {V : J → Cut R} (dir : Cut.Direct V) {U : Cut R}
    (sub : ∀ i, V i ≤ U) (s : Finset J) (m d n p : R)
    (hit : ∀ i ∈ s, (V i).Fixed p)
    (eig : ∀ i ∈ s, V i ≤ ker (m - n)) :
    (∑ i ∈ s, mass (V i)) ≤
      (out p U - out ((d - n)*p) U) + out (d - m) U := by
  rw [← dir.mass_sup s, out.mul]
  let C := s.sup V
  have cp : C ≤ U.map p := Finset.sup_le fun i hi x hx =>
    Cut.mem_map.mpr ⟨x, sub i hx, hit i hi hx⟩
  have eq : out (d - n) C = out (d - m) C := by
    have k : C ≤ ker (m - n) := Finset.sup_le eig
    refine out.congr (fun x hx => ?_)
    have e := mem_ker.mp (k hx)
    rw [sub_mul, sub_eq_zero] at e
    rw [sub_mul, sub_mul, e]
  have h := out.lipschitz (d - n) cp
  rw [eq] at h
  change mass C ≤ (mass (U.map p) - _) + _
  linarith only [h, out.mono (d - m) (show C ≤ U from Finset.sup_le fun i _ => sub i)]
end

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}

open scoped Classical in
/-- The tuple of measurement outcomes read from the labelling `l` through the solution's rounding of
the keys. -/
def Solution.tuple (S : Solution W η) (l : Tag → L) : g.Tuple
  | some i => S.q (E.k (l (link i)))
  | none => S.q (E.k (l (Tag.side .v)))

open scoped Classical in
/-- The labels whose group value lies within `ε` of the value of the tuple `j`. -/
def Grid.ball (g : Grid K) (k : L → K) (j : g.Tuple) :=
  univ.filter fun l => dist (k l) (g.value j) ≤ g.ε

namespace Stock
variable (P : Stock S) (a : Layout)

open scoped Classical in
/-- The square built from the nice corner and pin positions of the rig at layout `a`. -/
def sq : Square W S.good :=
  ⟨P.all, _, _, P.nice a.v, P.nice a.u, P.pin ∘ a.w, P.pin_inj.comp a.inj,
   fun _ => P.pin_outside _⟩

open scoped Classical in
/-- The joint readout of the square at the index pair `(S.j, S.j)`. -/
def joint := (P.sq a).joint S.j S.j

open scoped Classical in
lemma joint_sub (l) : P.joint a l ≤ P.U := (P.sq a).sub ..

open scoped Classical in
/-- The sum of the pin projectors over labels in the ball around the tuple `j`. -/
def cap (j : g.Tuple) :=
  ∑ b ∈ g.ball E.k j, E.p (P.pin (here a.v)) (P.pin (here a.u)) b

open scoped Classical in
lemma cap_joint [Bi K] {l} (hl : l ∈ (P.sq a).heavy S.j S.j) :
    (P.joint a l).Fixed (P.cap a (S.tuple l)) := by
  have h := (P.sq a).heavy_sync S.hj (G.self _) hl
  simp only [Sync, W.self, inv_one, one_mul, mul_one] at h
  have mem : l (side .u) ∈ g.ball E.k (S.tuple l) :=
    mem_filter.mpr ⟨mem_univ _, g.decode S.close h⟩
  intro v hv
  have p := (P.sq a).pick S.j S.j l (side .u)
  rw [cap, sum_mul, sum_eq_single_of_mem _ mem]
  · exact p.fix hv
  · exact fun b _ ne => p.kill ne hv

open scoped Classical in
/-- The model operator for each key: a rig model at the source and wing, or the connector. -/
def modelDigit : Key → R
  | some i => P.model (a.src i) (a.w i)
  | none => P.connector a.c

open scoped Classical in
lemma modelDigit_joint (l k) {x} (hx : x ∈ P.joint a l) :
    P.modelDigit a k * x = ↑(S.tuple l k).val * x := by
  let n := fun b => (S.q (E.k b)).val
  cases k with
  | none => exact ((P.sq a).pick S.j S.j l (side .v)).act n hx
  | some i =>
    have pick : Pick (P.joint a l) (E.p (P.site (a.src i) S.j) (P.pin (a.w i)))
        (l (link i)) := by
      have h := (P.sq a).pick S.j S.j l (link i)
      cases i <;> exact h
    exact (P.tile (core (a.src i))).act
      ((P.joint_sub a l).trans (P.sub_tile _)) pick n hx

open scoped Classical in
/-- The code element obtained by encoding the model operators. -/
def modelTest := g.encode (P.modelDigit a)

open scoped Classical in
lemma model_joint (l) :
    P.joint a l ≤ ker (P.modelTest a - ↑(g.code (S.tuple l))) := by
  intro x hx
  rw [mem_ker, sub_mul, sub_eq_zero, modelTest, Grid.encode, sum_mul]
  have e : g.code (S.tuple l) = ∑ k, g.wt k * (S.tuple l k).val := rfl
  rw [e, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [Nat.cast_mul, mul_assoc, mul_assoc, P.modelDigit_joint a _ _ hx]

open scoped Classical in
lemma test_error :
    out (P.test a - P.modelTest a) P.U ≤ (4*(20*g.ρ)) * mass P.U := by
  rw [test, modelTest, Grid.encode, Grid.encode, ← sum_sub_distrib]
  apply (out.sum_le ..).trans
  simp only [← mul_sub]
  rw [Fintype.sum_option, digit, modelDigit, sub_self, mul_zero, out.zero, zero_add]
  apply le_trans (b := ∑ _ : Pin, 20*g.ρ * mass P.U)
  · exact sum_le_sum fun i _ => (out.mul_le ..).trans (P.error ..)
  · simp [card_pin, mul_assoc]

open scoped Classical in
/-- The weight of the cap at `j` on `U` minus the weight of the test error applied to that cap. -/
def score (j : g.Tuple) :=
  out (P.cap a j) P.U - out ((P.test a - ↑(g.code j))*P.cap a j) P.U

variable [Bi K]

open scoped Classical in
private lemma fiber (j : g.Tuple) :
    ∑ l ∈ ((P.sq a).heavy S.j S.j).filter (S.tuple · = j), mass (P.joint a l) ≤
      P.score a j + (4*(20*g.ρ)) * mass P.U := by
  unfold score
  apply le_trans _ (add_le_add (le_refl _) (P.test_error a))
  apply read_group ((P.sq a).direct S.j S.j) (P.joint_sub a)
  · intro l hl
    obtain ⟨m,rfl⟩ := mem_filter.mp hl
    exact P.cap_joint a m
  · intro l hl
    obtain ⟨_,rfl⟩ := mem_filter.mp hl
    exact P.model_joint a l

open scoped Classical in
theorem quality [Nonempty L] :
    (1 - g.ε) * mass P.U ≤ ∑ j, P.score a j := by
  have h : (1 - t.ξ) * mass P.U ≤
      ∑ l ∈ (P.sq a).heavy S.j S.j, mass (P.joint a l) :=
    (P.sq a).heavy_bound S.hj S.hj
  rw [← sum_fiberwise _ S.tuple] at h
  have k := h.trans (sum_le_sum fun j _ => P.fiber a j)
  have sz := g.size_tuple
  unfold size at sz
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sz, ← mul_assoc] at k
  have b : t.ξ + (g.n : ℝ)^5 * (4 * (20 * g.ρ)) ≤ g.ε :=
    (add_le_add t.xi_le le_rfl).trans g.budget
  linarith only [k, mul_le_mul_of_nonneg_right b (mass_nn P.U)]

end Stock
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
