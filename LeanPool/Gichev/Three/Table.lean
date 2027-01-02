/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Coords

/-!
# Minimum transverse counts on the two-sphere for all degree pairs
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
open Finset
/-- The transverse minimum on the two-sphere by degree equality and parity. -/
def minimum (n m : ℕ) := if n = m then 2 * n else if Odd n ∧ Odd m then 2 else 0
/-- Some pair of degrees n and m has exactly c common zeros on the sphere, all transverse. -/
def Achieves (n m c : ℕ) :=
  ∃ p q, Harmonic n p ∧ Harmonic m q ∧ Finite (SphereZero p q) ∧
    Nat.card (SphereZero p q) = c ∧ ∀ z : SphereZero p q, TransverseAt p q z.val

lemma assemble {n m c : ℕ} {f g : V}
    (hf : SplitRoots.Represents n f) (hg : SplitRoots.Represents m g)
    (df : Differentiable ℝ (ambient f)) (dg : Differentiable ℝ (ambient g))
    (S : Finset (ℝ × ℝ × ℝ)) (hc : S.card = c)
    (H : ∀ w, w ∈ S ↔ PairSet f g w)
    (reg : ∀ x y t, (x, y, t) ∈ S → Regular f g x y t) : Achieves n m c := by
  obtain ⟨p, hp, a⟩ := witnessed hf
  obtain ⟨q, hq, b⟩ := witnessed hg
  obtain ⟨fin, card⟩ := sites a b H
  refine ⟨_, _, hp, hq, fin, card.trans hc, fun z => tr_at df dg a b z.val (reg _ _ _ ?_)⟩
  exact (H _).mpr ⟨Angular.Cartesian.unit_coordinates _,
     (a _).symm.trans z.property.1, (b _).symm.trans z.property.2⟩

lemma upper_all (n m : ℕ) : Achieves n m (minimum n m) := by
  by_cases he : n = m
  · subst m
    obtain ⟨a, b, S, hc, H, reg⟩ := transverse_equal n
    exact assemble a b (by unfold ambient Z;fun_prop) (by unfold ambient XZ;fun_prop)
      S (by simpa [minimum] using hc) H reg
  obtain ⟨e, h⟩ := explicit_unequal he
  let S : Finset (ℝ × ℝ × ℝ) :=
    if Odd n ∧ Odd m then {(0, 1, 0), (0, -1, 0)} else ∅
  have E (w) : w ∈ S ↔ PairSet (F n e 1) (F m e 0) w := by
    rcases w with ⟨x, y, t⟩
    change _ ↔ Unit3 x y t ∧ F n e 1 x y t = 0 ∧ F m e 0 x y t = 0
    constructor
    · intro a
      by_cases ho : Odd n ∧ Odd m
      · rw [show S = {(0, 1, 0), (0, -1, 0)} by exact ite_eq_left ho,
          Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at a
        rcases a with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩ <;>
          exact ⟨by norm_num [Unit3], (h _ _ _ (by norm_num [Unit3])).1.mpr ⟨ho, rfl, rfl⟩⟩
      simp [S, ho] at a
    rintro ⟨hu, hz⟩
    obtain ⟨ho, rfl, rfl⟩ := (h x y t hu).1.mp hz
    unfold Unit3 at hu
    rcases sq_eq_one_iff.mp (show y ^ 2 = 1 by linarith) with rfl|rfl <;> simp [S, ho]
  apply assemble (is_harmonic _ _ _) (is_harmonic _ _ _) (smooth_F _ _ _) (smooth_F _ _ _)
    S (by by_cases ho : Odd n ∧ Odd m <;> norm_num [minimum, he, S, ho]) E
  intro x y t hx
  obtain ⟨hu, a, b⟩ := (E _).mp hx
  exact (h x y t hu).2 a b

/-- Evaluate a ternary polynomial as a function of three real arguments. -/
def eval3 (p : Form) : V := fun x y t => MvPolynomial.eval ![x, y, t] p
lemma term (p : Form) (z : Sphere) : value p z = ambient (eval3 p) z.val := by
  have E : EuclideanSpace.equiv (Fin 3) ℝ z.val = ![z.val 0, z.val 1, z.val 2] := by
    funext i;fin_cases i <;> rfl
  rw [value, E];rfl

lemma lower_odd {p q : Form} {n m : ℕ} (a : Odd n) (b : Odd m)
    (hp : Harmonic n p) (hq : Harmonic m q) [Finite (SphereZero p q)] :
    2 ≤ Nat.card (SphereZero p q) := by
  classical
  have f : SplitRoots.Represents n (eval3 p) := ⟨p, hp, fun _ _ _ _ => rfl⟩
  have g : SplitRoots.Represents m (eval3 q) := ⟨q, hq, fun _ _ _ _ => rfl⟩
  obtain ⟨x, y, t, hu, hx, hy, hx', hy'⟩ := must_meet a b f g
  obtain ⟨z, hz⟩ := triples hu
  obtain ⟨w, hw⟩ := triples (x:=-x) (y:=-y) (t:=-t) (by simpa [Unit3] using hu)
  simp only [triple, Prod.mk.injEq] at hz hw
  let Z0 : SphereZero p q := ⟨z, by rw [term, ambient, hz.1, hz.2.1, hz.2.2];exact hx,
    by rw [term, ambient, hz.1, hz.2.1, hz.2.2];exact hy⟩
  let W0 : SphereZero p q := ⟨w, by rw [term, ambient, hw.1, hw.2.1, hw.2.2];exact hx',
    by rw [term, ambient, hw.1, hw.2.1, hw.2.2];exact hy'⟩
  have ne : Z0 ≠ W0 := by
    intro he
    have e : z = w := congrArg Subtype.val he
    rw [e] at hz
    have X : x = 0 := by linarith [hz.1, hw.1]
    have Y : y = 0 := by linarith [hz.2.1, hw.2.1]
    have T : t = 0 := by linarith [hz.2.2, hw.2.2]
    norm_num [Unit3, X, Y, T] at hu
  let : Fintype (SphereZero p q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (show ({Z0, W0} : Finset (SphereZero p q)).card = 2 by simp [ne]).symm.le.trans
    (Finset.card_le_univ _)

/-- Exact minimum for transverse intersections, in the same polynomial
and real-sphere definitions as the intrinsic Gichev bound. -/
theorem sphere_table (n m : ℕ) (hn : 0 < n) :
    Achieves n m (minimum n m) ∧
    ∀ p q, Harmonic n p → Harmonic m q → ∀ [Finite (SphereZero p q)],
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by
  refine ⟨upper_all n m, ?_⟩
  intro p q hp hq _ H
  unfold minimum
  split
  · rename_i h;subst m;exact transverse_lower hn hp hq H
  split
  · rename_i h;exact lower_odd h.1 h.2 hp hq
  exact Nat.zero_le _

end SplitRoots
