/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Fault

/-! # Splitting extensions with a bounded abelian filtration -/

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

include sk jac h
include a ab in
theorem improve (m : T ≤ S) (l : Lift B L f S) :
    ∃ g, Lift B L g T ∧ ∀ x, f x - g x ∈ S := by
  obtain ⟨D,p,b⟩ := slice m
  let s := D.subtypeL
  obtain ⟨r,e⟩ := second h (lift_rep jac a b ab l) ((a.comp f).slice b) (fault_two sk jac h a b l)
  let d := s.comp r
  have i (x) : d x ∈ S := b.into (r x)
  refine ⟨f-d,fun x y => ?_,fun x => ?_⟩
  · have j := DFunLike.congr_fun (DFunLike.congr_fun e x) y
    change p (L (f x) (d y)) - p (L (f y) (d x)) - r (B x y) = p (fault B L f x y) at j
    have z : fault B L (f-d) x y =
        fault B L f x y - L (f x) (d y) + L (f y) (d x) + L (d x) (d y) + d (B x y) := by
      rw [fault_apply,fault_apply]
      change L (f x - d x) (f y - d y) - (f (B x y) - d (B x y)) = _
      rw [map_sub L]
      change L (f x) (f y - d y) - L (d x) (f y - d y) - _ = _
      rw [map_sub,map_sub,sk (d x) (f y)]
      abel
    rw [z]
    apply b.ker
    · exact S.add_mem (S.add_mem (S.add_mem (S.sub_mem (l x y) (a.upper _ _ (i y)))
        (a.upper _ _ (i x))) (m (ab _ (i x) _ (i y)))) (i _)
    · rw [map_add,map_add,map_add,map_sub,b.kills _ (ab _ (i x) _ (i y)),
        show p (d (B x y)) = _ from b.cancel (r (B x y)),← j]
      abel
  · change f x - (f x - d x) ∈ S
    rw [sub_sub_cancel]
    exact i x

theorem split (Y : ℕ → Submodule ℝ E) (z : Y 0 = ⊥) (u : Monotone Y)
    (k : ∀ n, Block L (Y (n + 1)) (Y n))
    (v : ∀ n, ∀ x ∈ Y (n + 1), ∀ y ∈ Y (n + 1), L x y ∈ Y n)
    (n : ℕ) (l : Lift B L f (Y n)) :
    ∃ g : G →L[ℝ] E, (∀ x y, L (g x) (g y) = g (B x y)) ∧ ∀ x, f x - g x ∈ Y n := by
  induction n generalizing f with
  | zero =>
    refine ⟨f,fun x y => ?_,fun x => by simp⟩
    have e := l x y
    rwa [z,Submodule.mem_bot,fault_apply,sub_eq_zero] at e
  | succ n ih =>
    obtain ⟨g,i,d⟩ := improve sk jac h (k n) (v n) (u (Nat.le_succ n)) l
    obtain ⟨a,b,c⟩ := ih i
    refine ⟨a,b,fun x => ?_⟩
    simpa using (Y (n+1)).add_mem (d x) (u (Nat.le_succ _) (c x))

end
end LiYau.Levi
