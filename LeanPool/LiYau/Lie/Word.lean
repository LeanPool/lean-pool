/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Arc

/-! # A simultaneous endpoint family with prescribed coordinate arcs -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A smooth arc at the identity with travel time uniformly below the prescribed budget near
zero. -/
def ArcBudget (V : ι → GroupLieAlgebra I X) (γ : ℝ → X) (r : ℝ) : Prop :=
  γ 0 = 1 ∧ ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ 0 ∧ ∀ᶠ t in 𝓝 0, ∃ s < r, Travel V 1 (γ t) s

theorem path_product (h : Travel V 1 x r) (j : Travel V 1 y s) :
    Travel V 1 (x*y) (r+s) := h.join (by simpa using j.shift x)

theorem path_word (S : Finset κ) (g : κ → ℝ → X) (p : 0 < r)
    (h : ∀ i, ArcBudget V (g i) r) :
    ∃ P : (κ → ℝ) → X, P 0 = 1 ∧ ContMDiffAt 𝓘(ℝ,κ → ℝ) I 1 P 0 ∧
      (∀ i ∈ S, ∀ t : ℝ, P (Pi.single i t) = g i t) ∧
      (∀ w, (∀ i ∈ S, w i = 0) → P w = 1) ∧
      ∀ᶠ w in 𝓝 0, ∃ s < (S.card+1:ℝ)*r, Travel V 1 (P w) s := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,rfl,contMDiffAt_const,by simp,by simp,
      Eventually.of_forall fun _ => ⟨0,by simpa using p,Travel.refl _ _⟩⟩
  | @insert i S hi ih =>
    obtain ⟨P,u,c,l,b,k⟩ := ih
    obtain ⟨a,d,j⟩ := h i
    have q : ContMDiffAt 𝓘(ℝ,κ → ℝ) 𝓘(ℝ,ℝ) 1 (fun w : κ → ℝ => w i) 0 :=
      (contDiff_apply ℝ (fun _ : κ => ℝ) i).contDiffAt.contMDiffAt
    refine ⟨fun w => P w * g i (w i),by simp [u,a],c.mul (d.comp (f:=fun w : κ →
      ℝ => w i) 0 q),?_,?_,?_⟩
    · intro m hm t
      dsimp only
      rcases Finset.mem_insert.mp hm with rfl|z
      · rw [b (Pi.single m t) (fun n hn => Pi.single_eq_of_ne
          (show n ≠ m by rintro rfl; contradiction) _),
          Pi.single_eq_same,one_mul]
      rw [l m z,Pi.single_eq_of_ne (show i ≠ m by rintro rfl; contradiction),a,mul_one]
    · intro w hw
      dsimp only
      rw [b w (fun m z => hw m (Finset.mem_insert_of_mem z)),hw i
        (Finset.mem_insert_self ..),a,one_mul]
    filter_upwards [k,q.continuousAt.eventually j] with w hw i'
    obtain ⟨s,l₁,t⟩ := hw
    obtain ⟨v,l₂,y⟩ := i'
    exact ⟨_,by rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one];linarith,
      path_product t y⟩

end Horizontal
end
end LiYau
