/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootReference

/-! Local translations inside a finite permutation space. The two
radii record the location of the image of the identity and the region
on which the permutation agrees with that translation. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local

variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
  {m n i j r : ℕ} {p q : Perm (Window L A)} {x : G}

/-- The coordinate of the identity in the finite action window. -/
def origin (h : L.Covered K A) : Window L A :=
  ⟨L.e, Paths.identity_mem h 72 (by decide) (by decide)⟩

/-- The group element to which a permutation sends the identity coordinate. -/
def atId (h : L.Covered K A) (p : Perm (Window L A)) : G := (p (origin h)).val

@[simp] theorem atId_one (h : L.Covered K A) : atId h 1 = L.e := rfl

theorem one_power (h : L.Covered K A) {i : ℕ} (hi : i ≤ 200) : L.e ∈ L.power A i := by
  by_cases z : i = 0
  · subst i
    obtain ⟨v, p⟩ := L.shorter h [] (by simp) (by simp)
    exact ⟨[], ⟨rfl, by simp⟩, p.nil L ▸ p⟩
  exact Paths.identity_mem h _ (by omega) hi

/-- A local left-multiplication action with bounds on the translating element and its domain. -/
structure Acts (h : L.Covered K A) (p : Perm (Window L A)) (m r : ℕ) : Prop where
  loc : atId h p ∈ L.power A m
  app : ∀ z : Window L A, z.val ∈ L.power A r → L.mul (atId h p) z.val (p z).val

namespace Acts
variable {h : L.Covered K A}

theorem one (h : L.Covered K A) (hm : m ≤ 200) (r : ℕ) : Acts h 1 m r :=
  ⟨one_power h hm, fun _ _ => L.left _⟩

theorem point (h : L.Covered K A) (hi : i ≤ 200)
    (act : ∀ z : Window L A, z.val ∈ L.power A i → L.mul x z.val (p z).val) :
    atId h p = x :=
  L.unique (act (origin h) (one_power h hi)) (L.right x)

theorem of_point (h : L.Covered K A) (hi : i ≤ 200) (hx : x ∈ L.power A m)
    (act : ∀ z : Window L A, z.val ∈ L.power A i → L.mul x z.val (p z).val) :
    Acts h p m i := by
  constructor <;> rw [point h hi act]
  · exact hx
  exact act

theorem weaken (hp : Acts h p m i) (hm : m ≤ n) (hn : n ≤ 200) (hj : j ≤ i) (hi : i ≤ 200) :
    Acts h p n j :=
  ⟨pad h hp.loc hm hn, fun z hz => hp.app z (pad h hz hj hi)⟩

theorem on (hp : Acts h p m i) (hj : j ≤ i) (hi : i ≤ 200)
    {z : Window L A} (hz : z.val ∈ L.power A j) :
    L.mul (atId h p) z.val (p z).val := hp.app z (pad h hz hj hi)

theorem image (hp : Acts h p m i) (hj : j ≤ i) (hi : i ≤ 200) (cap : m + j ≤ 200)
    {z : Window L A} (hz : z.val ∈ L.power A j) : (p z).val ∈ L.power A (m + j) :=
  joined h hp.loc hz cap (hp.on hj hi hz)

theorem pair (hp : Acts h p m i) (loc : atId h q ∈ L.power A n) (le : n ≤ i) (hi : i ≤ 200) :
    L.mul (atId h p) (atId h q) (atId h (p * q)) :=
  hp.on le hi (z := q (origin h)) loc

theorem total (hp : Acts h p m i) (loc : atId h q ∈ L.power A n) (le : n ≤ i) (hi : i ≤ 200) :
    atId h (p * q) = L.total (atId h p) (atId h q) := (L.total_eq (hp.pair loc le hi)).symm

theorem mul (hp : Acts h p m i) (hq : Acts h q n j)
    (left : n + r ≤ i) (right : r ≤ j) (hi : i ≤ 200) (hj : j ≤ 200)
    (cap : m + n + r ≤ 200) : Acts h (p * q) (m + n) r := by
  have pq := hp.pair hq.loc (by omega) hi
  have a := joined h hp.loc hq.loc (by omega) pq
  refine ⟨a,?_⟩
  intro z hz
  have b := hq.on right hj hz
  have c := hp.on left hi (hq.image right hj (by omega) hz)
  obtain ⟨w, _, d⟩ := join h a hz cap
  exact L.assoc pq b d c ▸ d

theorem inverse_on (hp : Acts h p m i) (hm : m ≤ 100) (room : m + r ≤ i) (hi : i ≤ 72)
    (z : Window L A) (hz : z.val ∈ L.power A r) :
    L.mul (L.inv (atId h p)) z.val (p⁻¹ z).val := by
  obtain ⟨w, hw, q⟩ := join h (inverse_power h hp.loc hm) hz (by omega)
  let y : Window L A := ⟨w,?_⟩
  · have py := hp.on room (by omega) (z := y) hw
    have e : z = p y := Subtype.ext (L.assoc (L.rightInv _) q (L.left _) py)
    have s : p⁻¹ z = y := by rw [e]; simp
    rw [s]
    exact q
  exact pad h hw (by omega) (by decide)

theorem inv_point (hp : Acts h p m i) (hm : m ≤ 100) (lo : m ≤ i)
    (hi : i ≤ 72) : atId h p⁻¹ = L.inv (atId h p) :=
  point h (i := 0) (by decide) (hp.inverse_on hm (by omega) hi)

theorem inv (hp : Acts h p m i) (hm : m ≤ 100) (room : m + r ≤ i)
    (hi : i ≤ 72) : Acts h p⁻¹ m r :=
  of_point h (by omega) (inverse_power h hp.loc hm) (hp.inverse_on hm room hi)

end Acts

end BGT.Root
