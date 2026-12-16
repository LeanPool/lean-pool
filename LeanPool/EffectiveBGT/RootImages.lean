/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootAction

/-! Extension choices and images at the identity. Counting images is
essential since the permutation action need not be free. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

variable {G : Type} {L : Local G} {K : Budget} {A X : Finset G}
  {h : L.Covered K A} {σ : G → Perm (Window L A)} {S T : Finset (Perm (Window L A))}
  {p q : Perm (Window L A)} {x : G}

/-- A lift of the alphabet to permutations that act locally and recover each letter at the
identity. -/
structure Lift (h : L.Covered K A) (σ : G → Perm (Window L A)) : Prop where
  act : ∀ x ∈ A, Acts h (σ x) 1 60
  point : ∀ x ∈ A, atId h (σ x) = x

theorem lift_exists [Finite (Window L A)] (h : L.Covered K A) :
    ∃ σ, Lift h σ := by
  classical
  have ex (x : G) : ∃ p : Perm (Window L A), x ∈ A → Extends x p := by
    by_cases hx : x ∈ A
    · obtain ⟨p, hp⟩ := extend_shift h (pad h (letter hx h) (by decide) (by decide))
      exact ⟨p, fun _ => hp⟩
    exact ⟨1, fun hy => False.elim (hx hy)⟩
  choose σ hs using ex
  exact ⟨σ, fun _ hx => Acts.of_point h (by decide) (letter hx h) (hs _ hx),
    fun _ hx => Acts.point h (by decide : 60 ≤ 200) (hs _ hx)⟩

theorem Lift.inj (l : Lift h σ) (sub : X ⊆ A) :
    Function.Injective (fun x : ↥X => σ x.val (origin h)) := by
  intro x y e
  apply Subtype.ext
  exact (l.point _ (sub x.property)).symm.trans
    ((congrArg Subtype.val e).trans (l.point _ (sub y.property)))

variable [DecidableEq G]

/-- The sites reached from the identity coordinate under the finite set of permutations. -/
def sites (h : L.Covered K A) (T : Finset (Perm (Window L A))) : Finset (Window L A) :=
  T.image fun p => p (origin h)

/-- The group elements reached from the identity coordinate under the finite set of permutations.
-/
def points (h : L.Covered K A) (T : Finset (Perm (Window L A))) : Finset G :=
  T.image (atId h)

theorem mem_sites {z : Window L A} : z ∈ sites h S ↔ ∃ p ∈ S, p (origin h) = z := mem_image

theorem mem_points : x ∈ points h S ↔ ∃ p ∈ S, atId h p = x := mem_image

theorem points_sites (h : L.Covered K A) (S : Finset (Perm (Window L A))) :
    points h S = (sites h S).image Subtype.val := by rw [sites, image_image]; rfl

theorem card_points (h : L.Covered K A) (S : Finset (Perm (Window L A))) :
    (points h S).card = (sites h S).card := by
  rw [points_sites, card_image_of_injective _ Subtype.val_injective]

theorem points_mono (h : L.Covered K A) (sub : S ⊆ T) : points h S ⊆ points h T :=
  image_mono _ sub

theorem points_one (h : L.Covered K A) (u : 1 ∈ S) : L.e ∈ points h S :=
  mem_points.mpr ⟨1, u, rfl⟩

theorem sites_one (h : L.Covered K A) (u : 1 ∈ S) : origin h ∈ sites h S :=
  mem_sites.mpr ⟨1, u, rfl⟩

theorem Lift.ratio [Fintype (Window L A)] (l : Lift h σ) (sub : X ⊆ A) (hp : p ∈ ratios σ X) :
    Acts h p 2 58 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_ratios.mp hp
  exact ((l.act x (sub hx)).inv (by decide) (r := 59) (by decide) (by decide)).mul
    (l.act y (sub hy)) (by decide) (by decide) (by decide) (by decide) (by decide)

omit [DecidableEq G] in
theorem Lift.ratio_value (l : Lift h σ) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    L.mul (L.inv x) y (atId h ((σ x)⁻¹ * σ y)) := by
  have b := l.act x hx
  have m := (b.inv (by decide) (r := 59) (by decide) (by decide)).pair
    (l.act y hy).loc (by decide) (by decide)
  rwa [b.inv_point (by decide) (by decide) (by decide), l.point x hx, l.point y hy] at m

theorem Lift.ratio_size [Fintype (Window L A)] (l : Lift h σ) (ne : X.Nonempty) (sub : X ⊆ A) :
    X.card ≤ (sites h (ratios σ X)).card := by
  obtain ⟨z, hz⟩ := ne
  let f : ↥X → ↥(sites h (ratios σ X)) := fun x =>
    ⟨_, mem_sites.mpr ⟨(σ z)⁻¹ * σ x.val, mem_ratios.mpr ⟨z, hz, _, x.property, rfl⟩, rfl⟩⟩
  have inj : Function.Injective f := by
    intro x y e
    exact l.inj sub ((σ z)⁻¹.injective (congrArg Subtype.val e))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

omit [DecidableEq G] in
theorem window_cap [Fintype (Window L A)] (h : L.Covered K A) {u : ℕ}
    (hu : Size u) (lim : param K ≤ 2 ^ u) :
    Fintype.card (Window L A) ≤ 2 ^ (u ^ 2) * A.card := by
  have b : Fintype.card (Window L A) ≤ (param K) ^ 71 * A.card := by exact_mod_cast window_size h
  apply b.trans
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left lim _).trans
  rw [← pow_mul, sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((by decide : 71 ≤ 10000).trans
      hu.lower))

end BGT.Root
