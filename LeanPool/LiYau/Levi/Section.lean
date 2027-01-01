/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Perfect

/-! # A Levi section for Lie algebras with a bounded flag -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

variable {B : G →L[ℝ] G →L[ℝ] G} {f : G →L[ℝ] E}
variable (sk : ∀ x y, L x y = -L y x) (jac : ∀ x, Rotation.Derivation L (L x))
  (h : CompactType B) (a : Block L S T) (b : Slice S T p s)
  (ab : ∀ v ∈ S, ∀ w ∈ S, L v w ∈ T)

/-- A filtration of the bracket space with the specified ideal remainders. -/
structure Flag (L : E →L[ℝ] E →L[ℝ] E) (Y : Submodule ℝ E) (V : ℕ → Submodule ℝ E)
    (n : ℕ) : Prop where
  skew : ∀ x y, L x y = -L y x
  jacobi : ∀ x, Rotation.Derivation L (L x)
  zero : V 0 = ⊥
  mono : Monotone V
  top : V n = ⊤
  block : ∀ m, Block L (V (m+1)) (V m)
  quotient : Block L ⊤ Y
  lowers : ∀ y ∈ Y, ∀ m, ∀ w ∈ V (m+1), L y w ∈ V m

/-- A candidate Lie algebra section together with its bracket and compatibility data. -/
structure Section (L : E →L[ℝ] E →L[ℝ] E) (Y : Submodule ℝ E)
    (B : G →L[ℝ] G →L[ℝ] G) (q : E →L[ℝ] G) (f : G →L[ℝ] E) : Prop where
  compact : CompactType B
  right : ∀ x, q (f x) = x
  project : ∀ x y, q (L x y) = B (q x) (q y)
  lift : ∀ x y, L (f x) (f y) = f (B x y)
  kills : ∀ y ∈ Y, q y = 0
  radical : ∀ y, q y = 0 → ∀ x, L x y ∈ Y

variable {V : ℕ → Submodule ℝ E} {n : ℕ} {Y : Submodule ℝ E}

theorem Flag.section_exists (c : Flag L Y V n) :
    ∃ (D : Submodule ℝ E) (K : Submodule ℝ D)
      (B : K →L[ℝ] K →L[ℝ] K) (q : E →L[ℝ] K) (g : K →L[ℝ] E), Section L Y B q g := by
  obtain ⟨D,p,b⟩ := slice (show Y ≤ ⊤ from le_top)
  obtain ⟨q,f,B,h,r,j,z,k,l⟩ := perfect_quotient c.skew c.jacobi c.quotient b
  let W := fun m => Y ⊓ V m
  have t : W n = Y := by simp [W,c.top]
  have v (m) (x) (i : x ∈ W (m+1)) (y) (u : y ∈ W (m+1)) : L x y ∈ W m :=
    ⟨c.quotient.lower _ _ u.1,c.lowers _ i.1 _ _ u.2⟩
  obtain ⟨g,e,a⟩ := split c.skew c.jacobi h W (by simp [W,c.zero])
    (fun _ _ i => inf_le_inf_left _ (c.mono i)) (fun m => (c.block m).restrict c.quotient.lower)
    v n (t.symm ▸ l : Lift B L f (W n))
  refine ⟨D,_,B,q,g,h,fun x => ?_,j,e,z,k⟩
  have m := z _ (t ▸ a x : f x - g x ∈ Y)
  rw [map_sub,r,sub_eq_zero] at m
  exact m.symm

end
end LiYau.Levi
