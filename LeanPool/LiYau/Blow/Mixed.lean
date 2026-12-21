/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Limit

/-! # Generation by two subspaces with triangular bracket actions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
open LiYau.Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L R : E →L[ℝ] E →L[ℝ] E} {t r s : ℝ} {N : ℕ}
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)

omit [FiniteDimensional ℝ E] in
theorem mixed_action (jac : ∀ i, Rotation.Derivation L (L i))
    (D : ℕ → Submodule ℝ E) (d : ∀ n < N, ∀ i, ∀ w ∈ D n, L i w ∈ D (n + 1))
    (k m : ℕ) (u : k + m < N) (w : E) (j : w ∈ D m) :
    tower L k ≤ (D (k+m+1)).comap (L.flip w).toLinearMap := by
  induction k generalizing m w with
  | zero =>
    rw [zero_add]
    exact fun i _ => d m (by omega) i w j
  | succ k ih =>
    rw [tower]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,b,rfl⟩
    have e : L x w ∈ D (k+m+1) := ih m (by omega) w j b
    have a : L x (L i w) ∈ D (k+(m+1)+1) := ih (m+1) (by omega) _ (d m (by omega) i w j) b
    have f := d _ (by omega : k+m+1 < N) i _ e
    rw [jac i x w] at f
    change L (L i x) w ∈ D (k+1+m+1)
    rw [show k+1+m+1=k+m+1+1 by omega]
    rw [show k+(m+1)+1=k+m+1+1 by omega] at a
    simpa using (D _).sub_mem f a

variable (W : Weights (layers L N)) (nil : tower L (N + 1) = ⊥)
include nil

theorem descend (n : ℕ) (u : n < N) (i : E) {w : E} (j : w ∈ tower L n) :
    W.normalized (N-(n+1)) 0 (L i w) = down W i 0 (W.normalized (N-n) 0 w) := by
  have f : w ∈ layers L N (N-(n+1)+1) := by unfold layers; rwa [show N-(N-(n+1)+1)=n by omega]
  rw [← down_limit W nil i (by omega : N-(n+1) < N) f,show N-(n+1)+1=N-n by omega]

theorem mixed_generates (sk : ∀ v w, L v w = -L w v) (jac : ∀ i, Rotation.Derivation L (L i))
    {U Y P Q : Submodule ℝ E} (cover : U ⊔ Y = ⊤)
    (a : ∀ v ∈ U, W.normalized N 0 v ∈ P) (b : ∀ v ∈ Y, W.normalized N 0 v ∈ Q)
    (c : ∀ v ∈ U, ∀ w ∈ P, down W v 0 w ∈ P)
    (d : ∀ v, ∀ w ∈ Q, down W v 0 w ∈ Q) :
    P ⊔ Q = ⊤ := by
  let D (n : ℕ) := tower L n ⊓ Q.comap (W.normalized (N-n) 0).toLinearMap
  have step (n) (u : n < N) (i : E) (w : E) (j : w ∈ D n) : L i w ∈ D (n+1) := by
    refine ⟨tower_step _ _ j.1,?_⟩
    change W.normalized (N-(n+1)) 0 (L i w) ∈ Q
    rw [descend W nil _ u _ j.1]
    exact d _ _ j.2
  have l (n : ℕ) (u : n ≤ N) :
      tower L n ≤ (P ⊔ Q).comap (W.normalized (N-n) 0).toLinearMap := by
    induction n with
    | zero =>
      intro w _
      rw [Nat.sub_zero]
      obtain ⟨x,i,y,j,rfl⟩ := Submodule.mem_sup.mp (show w ∈ U ⊔ Y by rw [cover]; trivial)
      change W.normalized N 0 (x+y) ∈ P ⊔ Q
      rw [map_add]
      exact Submodule.add_mem_sup (a x i) (b y j)
    | succ n ih =>
      rw [tower]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,w,j,rfl⟩
      change W.normalized (N-(n+1)) 0 (L i w) ∈ P ⊔ Q
      obtain ⟨x,i,y,k,rfl⟩ := Submodule.mem_sup.mp (show i ∈ U ⊔ Y by rw [cover]; trivial)
      rw [map_add]
      change W.normalized (N-(n+1)) 0 (L x w + L y w) ∈ P ⊔ Q
      rw [map_add]
      apply Submodule.add_mem
      · rw [descend W nil _ (by omega) _ j]
        obtain ⟨p,h,q,g,e⟩ := Submodule.mem_sup.mp
          (show W.normalized (N-n) 0 w ∈ P ⊔ Q from ih (by omega) j)
        rw [← e,map_add]
        exact Submodule.add_mem_sup (c x i _ h) (d x _ g)
      · have m : y ∈ D 0 := ⟨by rw [tower];trivial, b y k⟩
        have g : L w y ∈ D (n+1) := mixed_action jac D step n 0 (by omega) y m j
        rw [sk y w,map_neg]
        exact Submodule.mem_sup_right (Q.neg_mem g.2)
  apply top_unique
  rw [← W.B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have q : W.normalized (N-(N-W.level i)) 0 (W.B i) ∈ P ⊔ Q :=
    l _ (Nat.sub_le _ _) (W.mem i)
  rwa [Nat.sub_sub_self (level_le W i),W.normalized_basis] at q

end Blow
end
end LiYau.Horizontal
