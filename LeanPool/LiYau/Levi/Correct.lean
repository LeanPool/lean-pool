/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Section
public import LeanPool.LiYau.Levi.Module

/-! # Equivariant splittings between consecutive bounded layers -/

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

variable {B : G →L[ℝ] G →L[ℝ] G} {M : G →L[ℝ] F →L[ℝ] F}
open ContinuousLinearMap

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {r : E →L[ℝ] D} {t : D →L[ℝ] E}
variable (h : CompactType B) (a : Rep B A)
  (b : Block A S T) (c : Block A T ⊥) (j : Slice S T p s) (k : Slice T ⊥ r t)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem Slice.exact (e : Slice T ⊥ r t) {w : E} (i : w ∈ T) : t (r w) = w :=
  (sub_eq_zero.mp (show w - t (r w) = 0 from e.error _ i)).symm

include h a b c j k

theorem correct :
    ∃ u : F →L[ℝ] E, (∀ v, s v - u v ∈ T) ∧ ∀ x v, A x (u v) = u (action A p s x v) := by
  let M := action A p s
  let N := action A r t
  let f := (compL ℝ F E D r).comp (offDiag A M s)
  have e (x y) : f (B x y) = linearHom M N x (f y) - linearHom M N y (f x) := by
    ext v
    change r (offDiag A M s (B x y) v) = linearHom M N x (f y) v - linearHom M N y (f x) v
    have d (x y v) : N x (f y v) = r (A x (offDiag A M s y v)) :=
      k.project (c.lower x) (j.off_mem b y v)
    rw [a.off (a.slice b j) s x y v,map_sub,map_sub,map_sub,linearHom_apply,
      linearHom_apply,d,d]
    rfl
  have g : Bounded (linearHom M N) := (b.slice j).hom (c.slice k)
  obtain ⟨P,l⟩ := first h ((a.slice b j).linear (a.slice c k)) g e
  refine ⟨s - t.comp P,fun v => ?_,fun x v => ?_⟩
  · change s v - (s v - t (P v)) ∈ T
    rw [sub_sub_cancel]
    exact k.into _
  have y : t (f x v) = offDiag A M s x v := k.exact (j.off_mem b x v)
  have w : t (N x (P v)) = A x (t (P v)) := k.exact (c.upper x _ (k.into _))
  rw [l,linearHom_apply,map_sub,w,offDiag_apply] at y
  change A x (s v - t (P v)) = s (M x v) - t (P (M x v))
  rw [map_sub]
  linear_combination (norm := abel) -y


omit h a b c j k [FiniteDimensional ℝ G] in
theorem word_intertwine (u : F →L[ℝ] E) (i : ∀ x v, A x (u v) = u (M x v))
    (l : List (ℝ × G)) (v : F) : word A l (u v) = u (word M l v) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨z,x⟩ := o
    change exp (z • A x) (word A l (u v)) = u (exp (z • M x) (word M l v))
    rw [ih,exp_map (i x)]

omit c j k in
theorem strengthen (d : T ≤ S) (y : ∀ w ∈ T, ∃ C, ∀ l, ‖word A l w‖ ≤ C) :
    ∀ w ∈ S, ∃ C, ∀ l, ‖word A l w‖ ≤ C := by
  obtain ⟨U,p,j⟩ := slice d
  obtain ⟨V,r,k⟩ := slice (show ⊥ ≤ T from bot_le)
  have c : Block A T ⊥ := by
    refine ⟨b.lower,fun i v hv => by simp [show v = 0 from hv],fun w i => ?_⟩
    obtain ⟨C,c⟩ := y w i
    exact ⟨C,fun l => (Submodule.Quotient.norm_mk_le _ _).trans (c l)⟩
  obtain ⟨u,i,g⟩ := correct h a b c j k
  intro w m
  have v : w - u (p w) ∈ T := by simpa using T.add_mem (j.error _ m) (i (p w))
  obtain ⟨C,f⟩ := y _ v
  obtain ⟨D,_,e⟩ := b.slice j
  refine ⟨C + ‖u‖*(D*‖p w‖),fun l => ?_⟩
  have r := (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((word (action A p U.subtypeL) l).le_opNorm (p w)).trans
      (mul_le_mul_of_nonneg_right (e l) (norm_nonneg _))) (norm_nonneg _))
  rw [← word_intertwine u g] at r
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (by rw [← map_sub];exact f l) r)


omit b c j k in
theorem bounded_of_flag (V : ℕ → Submodule ℝ E) {n : ℕ} (z : V 0 = ⊥) (u : Monotone V)
    (l : V n = ⊤) (m : ∀ i, Block A (V (i + 1)) (V i)) : Bounded A := by
  have p (i) : ∀ w ∈ V i, ∃ C, ∀ xs, ‖word A xs w‖ ≤ C := by
    induction i with
    | zero =>
      rw [z]
      intro w j
      rw [Submodule.mem_bot] at j
      exact ⟨0,fun _ => by simp [j]⟩
    | succ i ih => exact strengthen h a (m i) (u (Nat.le_succ i)) ih
  exact bounded_of_pointwise (fun w => p n w (by rw [l];trivial))

omit h a b c j k in
theorem Section.bounded {f : G →L[ℝ] E} {q : E →L[ℝ] G} {Y : Submodule ℝ E}
    {V : ℕ → Submodule ℝ E} {n : ℕ} (d : Section L Y B q f) (z : Flag L Y V n) :
    Bounded (L.comp f) := by
  have e : Rep B (L.comp f) := by
    intro x y w
    change L (f (B x y)) w = L (f x) (L (f y) w) - L (f y) (L (f x) w)
    rw [← d.lift,z.jacobi _ _ _,add_sub_cancel_right]
  exact bounded_of_flag d.compact e V z.zero z.mono z.top (fun i => (z.block i).comp f)

end
end LiYau.Levi
