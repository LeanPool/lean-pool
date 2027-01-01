/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Projection
public import LeanPool.LiYau.Blow.Rank
public import LeanPool.LiYau.Levi.Normal

/-! # Generation modulo the central complement -/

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

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {q : E →L[ℝ] D} {f : D →L[ℝ] E}
variable (W : Weights (layers L N))

variable {P Q : (E →L[ℝ] E) → Prop}

theorem partial_frame (p : AdditiveClass P) (a : AdditiveClass Q)
    (j : D →L[ℝ] E) (h : (directions p ⊔ LinearMap.range j.toLinearMap) ⊔ directions a = ⊤) :
    ∃ (A B : Op) (C : E →L[ℝ] D), Q A ∧ P B ∧ A+B+j.comp C = 1 := by
  let Z (M : Op) := ∃ (B : Op) (C : E →L[ℝ] D), P B ∧ M = B + j.comp C
  have b : AdditiveClass Z := by
    refine ⟨⟨0,0,p.zero,by simp⟩,?_⟩
    rintro _ _ ⟨B,C,c,rfl⟩ ⟨D,F,d,rfl⟩
    exact ⟨_,C+F,p.add c d,by rw [add_add_add_comm];ext;simp⟩
  have k : directions p ⊔ LinearMap.range j.toLinearMap ≤ directions b := by
    apply sup_le
    · exact fun x i l => ⟨_,0,i l,by simp⟩
    rintro _ ⟨v,rfl⟩ l
    refine ⟨0,l.smulRight v,p.zero,?_⟩
    ext x
    simp
  obtain ⟨A,_,u,⟨B,C,i,rfl⟩,e⟩ := decompose b a (top_unique (h ▸
    (sup_le_sup_right k (directions a) : directions p ⊔ LinearMap.range j.toLinearMap ⊔
      directions a ≤ directions b ⊔ directions a)))
  exact ⟨A,B,C,u,i,by rwa [add_assoc]⟩

open LiYau.Levi
variable {U Y : Submodule ℝ E}

theorem central_frame (p : AdditiveClass P) (a : AdditiveClass Q)
    (nil : tower L (N + 1) = ⊥) (sk : ∀ v w, L v w = -L w v) (jac : ∀ i,
      Rotation.Derivation L (L i))
    (cover : enlarged q f U ⊔ Y = ⊤) (z : ∀ x, L (f x) = 0)
    (m : ∀ x ∈ U, W.normalized N 0 x ∈ directions p)
    (b : ∀ x ∈ Y, W.normalized N 0 x ∈ directions a)
    (c : ∀ v ∈ U, ∀ w ∈ directions p, down W v 0 w ∈ directions p)
    (d : ∀ v ∈ U, ∀ w ∈ directions a, down W v 0 w ∈ directions a)
    (e : ∀ v ∈ Y, ∀ w ∈ directions a, down W v 0 w ∈ directions a) :
    ∃ (A B : Op) (C : E →L[ℝ] D), Q A ∧ P B ∧ A+B+(W.normalized N 0).comp (f.comp C) = 1 := by
  apply partial_frame p a ((W.normalized N 0).comp f)
  have l (v : E) : down W v 0 = down W (normal q f v) 0 := by
    have g : down W (f (q v)) 0 = 0 := by simp [down,z]
    rw [← add_zero (down W (normal q f v) 0),← g,← down_add,normal_apply,sub_add_cancel]
  apply mixed_generates W nil sk jac cover
  · intro v i
    refine Submodule.mem_sup.mpr ⟨_,m (normal q f v) i,_,⟨q v,rfl⟩,?_⟩
    change W.normalized N 0 (normal q f v) + W.normalized N 0 (f (q v)) = _
    rw [← map_add,normal_apply,sub_add_cancel]
  · exact b
  · intro v i w j
    obtain ⟨x,g,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp j
    change down W v 0 (x+W.normalized N 0 (f y)) ∈ _
    rw [map_add,down_central W nil sk (z y),add_zero,l]
    exact Submodule.mem_sup_left (c _ i _ g)
  intro v w j
  obtain ⟨x,i,y,k,rfl⟩ := Submodule.mem_sup.mp (show v ∈ enlarged q f U ⊔ Y by rw [cover]; trivial)
  rw [down_add,l x]
  exact (directions a).add_mem (d _ i _ j) (e _ k _ j)

end Blow
end
end LiYau.Horizontal
