/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.CosetMotion

/-!
# Additive switches from subgroups

A maximal subgroup containing H(u) and avoiding the chosen point is the kernel of a binary
functional. It determines an additive switch that preserves colors.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]

open scoped Classical in
/-- The indicator of the complement of a subgroup. -/
def outside (H : AddSubgroup G) (x : G) : Bool := decide (x ∉ H)

variable (two : ∀ x : G, x + x = 0)
include two

/-- Adjoin one vector in an elementary abelian group. -/
def grow (K : AddSubgroup G) (a : G) : AddSubgroup G where
  carrier := {x | x ∈ K ∨ x + a ∈ K}
  zero_mem' := Or.inl K.zero_mem
  add_mem' := by
    intro x y hx hy
    change x + y ∈ K ∨ x + y + a ∈ K
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (K.add_mem hx hy)
    · exact Or.inr (by rw [add_assoc]; exact K.add_mem hx hy)
    · exact Or.inr (by rw [add_right_comm]; exact K.add_mem hx hy)
    · have key := K.add_mem hx hy
      rw [add_add_add_comm, two, add_zero] at key
      exact Or.inl key
  neg_mem' := by
    intro x hx
    rw [show -x = x from neg_eq_of_add_eq_zero_left (two x)]
    exact hx

lemma hyper (finiteG : Fintype G) (H : AddSubgroup G) {x : G} (ex : x ∉ H) :
    ∃ K : AddSubgroup G, H ≤ K ∧ x ∉ K ∧ ∀ y, y ∈ K ∨ y + x ∈ K := by
  let : Fintype G := finiteG
  let : Finite (AddSubgroup G) :=
    Finite.of_injective (fun K : AddSubgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : AddSubgroup G | H ≤ K ∧ x ∉ K}
  obtain ⟨K, hK, hm⟩ := Set.Finite.exists_maximalFor id s (Set.toFinite s)
    ⟨H, le_rfl, ex⟩
  refine ⟨K, hK.1, hK.2, fun y => ?_⟩
  by_cases cond : y + x ∈ K
  · exact Or.inr cond
  have h : K ≤ grow two K y := fun _ hk => Or.inl hk
  have hs : grow two K y ∈ s := by
    refine ⟨hK.1.trans h, ?_⟩
    rintro (hx | hx)
    · exact hK.2 hx
    · exact cond ((add_comm x y) ▸ hx)
  have hy : y ∈ grow two K y := Or.inr (by rw [two]; exact K.zero_mem)
  exact Or.inl ((show grow two K y ≤ K from hm hs h) hy)

open scoped Classical in
lemma add_outside (K : AddSubgroup G) {x : G} (cover : ∀ y, y ∈ K ∨ y + x ∈ K)
    (u a b : G) : flip u (outside K) (a + b) =
      flip u (outside K) a + flip u (outside K) b := by
  have with_mem (d e : G) (h : e ∈ K) : d + e ∈ K ↔ d ∈ K :=
    ⟨fun k => by simpa only [shift_twice two] using K.add_mem k h,
     fun k => K.add_mem k h⟩
  by_cases ha : a ∈ K
  · have h : a + b ∈ K ↔ b ∈ K := by rw [add_comm, with_mem _ _ ha]
    by_cases hb : b ∈ K <;> simp [flip, outside, ha, h, hb, add_assoc]
  by_cases hb : b ∈ K
  · simp [flip, outside, ha, hb, with_mem _ _ hb, add_right_comm a u b]
  have h := K.add_mem ((cover a).resolve_left ha) ((cover b).resolve_left hb)
  rw [add_add_add_comm, two, add_zero] at h
  simp [flip, outside, ha, hb, h, add_add_add_comm a u b u, two]

/-- A single color-preserving additive bijection agrees with the map on all three points. -/
def fits (A : G → C) (π : G → G) (x y z : G) : Prop :=
  ∃ L : G → G, Preserves A L ∧ (∀ r s, L (r + s) = L r + L s) ∧
    L x = π x ∧ L y = π y ∧ L z = π z

open scoped Classical in
lemma keep_colors (A : G → C) (u : G) {K : AddSubgroup G}
    (hk : spanAt A u ≤ K) : Preserves A (flip u (outside K)) := by
  apply (criterion two _ _ _).mpr
  intro d hd x
  have iff : x + d ∈ K ↔ x ∈ K :=
    ⟨fun h => by simpa only [shift_twice two] using K.add_mem h (hk hd),
     fun h => K.add_mem h (hk hd)⟩
  simp only [outside, iff]

/-- Three nonzero images in the quotient have a common binary
functional of value one unless their sum vanishes. -/
lemma choose_kernel (finiteG : Fintype G) (H : AddSubgroup G) {x y z : G}
    (hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H) (sum : x + y + z ∉ H) :
    ∃ K : AddSubgroup G, H ≤ K ∧ (∀ a, a ∈ K ∨ a + x ∈ K) ∧
        x ∉ K ∧ y ∉ K ∧ z ∉ K := by
  let J := grow two (grow two H (x + y)) (x + z)
  have outsideJ : x ∉ J := by
    rintro ((a | a) | (a | a))
    · exact hx a
    · exact hy (by rwa [← add_assoc, two, zero_add] at a)
    · exact hz (by rwa [← add_assoc, two, zero_add] at a)
    · exact sum (by rwa [← add_assoc x x z, two, zero_add, add_comm] at a)
  obtain ⟨K, ext, nx, cover⟩ := hyper two finiteG J outsideJ
  have my : x + y ∈ K := ext (Or.inl (Or.inr (by rw [two]; exact H.zero_mem)))
  have mz : x + z ∈ K := ext (Or.inr (by rw [two]; exact Or.inl H.zero_mem))
  refine ⟨K, fun _ h => ext (Or.inl (Or.inl h)), cover, nx, ?_, ?_⟩
  · exact fun h => nx (by simpa only [shift_twice two] using K.add_mem my h)
  · exact fun h => nx (by simpa only [shift_twice two] using K.add_mem mz h)

end
end DiscreteTheory.Motion
