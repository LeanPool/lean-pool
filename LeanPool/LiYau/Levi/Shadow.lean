/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Normal

/-! # A nilpotent model for the solvable radical with a central complement -/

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

variable {f : G →L[ℝ] E} {q : E →L[ℝ] G} {Y : Submodule ℝ E}
    {V : ℕ → Submodule ℝ E} {n : ℕ}
variable (d : Section L Y B q f) (z : Flag L Y V n)

variable {U : Submodule ℝ E}

/-- Intersect lower stages of the flag with the kernel of q. -/
def extended (q : E →L[ℝ] G) (V : ℕ → Submodule ℝ E) (n i : ℕ) : Submodule ℝ E :=
  if i ≤ n then LinearMap.ker q.toLinearMap ⊓ V i else ⊤

include d z
omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E] in
theorem extended_ideal (v : E) (j : v ∈ Y) (i : ℕ) (w : E)
    (e : w ∈ extended q V n (i + 1)) : model L q f v w ∈ extended q V n i := by
  unfold extended at *
  split_ifs at * <;> try trivial
  all_goals refine ⟨d.kills _ (model_range d _ _),?_⟩
  · rw [model_apply,normal_fix (d.kills _ j),normal_fix (show q w = 0 from e.1)]
    exact z.lowers _ j _ _ e.2
  · rw [show i = n by omega,z.top]
    trivial

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E] in
theorem extended_step {v : E} (j : normal q f v ∈ central L q f)
    {D : E →L[ℝ] E} (r : ∀ w, D w ∈ Y)
    (l : ∀ i, ∀ w ∈ V (i + 1), (L (normal q f v) - D) w ∈ V i)
    (i : ℕ) (w : E) (e : w ∈ extended q V n (i + 1)) :
    (model L q f v-D) w ∈ extended q V n i := by
  have a : (model L q f v-D) w ∈ Y := Y.sub_mem (model_range d v w) (r w)
  unfold extended at *
  split_ifs at * <;> try trivial
  all_goals refine ⟨d.kills _ a,?_⟩
  · rw [model_cartan d z j]
    exact l _ _ e.2
  · rw [show i = n by omega,z.top]
    trivial

theorem normal_shadow
    (spl : ∀ v, ∃ S D, Split (L v) S D ∧
      (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖exp (t • S)‖ ≤ B) ∧
      ∀ i, ∀ w ∈ V (i+1), D w ∈ V i) :
    ∃ U R, U ≤ central L q f ∧ (∀ x, q x = 0 → x ∈ U ⊔ Y) ∧
      (∀ v ∈ U, ∀ w ∈ U, L v w ∈ U) ∧
      Modification (model L q f) R (enlarged q f U) Y ∧ (∀ x, R (f x) = 0) ∧
      ∀ xs : List E, xs.length = n+1+1 → (xs.map (shadow (model L q f) R)).prod = 0 := by
  obtain ⟨U,u,c,k⟩ := central_cartan d z
  let W := enlarged q f U
  let b := Module.finBasis ℝ W
  let M := model L q f
  have t := enlarged_cover d c
  have y (i) : normal q f (b i) ∈ central L q f := u (b i).property
  choose S D e p j using fun i => spl (normal q f (b i))
  have g (i) : Split (M (b i)) (S i) (D i) := by
    unfold M
    rw [model_cartan d z (y i)]
    exact e i
  have h (i) (v) (l : v ∈ W) : S i v = 0 := by
    obtain ⟨m,r⟩ := enlarged_action d z u (fun x a w b => (k x a w b).2) (b i).property l
    exact (g i).kernel _ r
  have a (i) := ((g i).derivation (model_jacobi d z (b i))).1
  have v (i l) : Commute (S i) (S l) :=
    (g l).centralizer ((a i).commutes (h i _ (b l).property))
  have m (i) (w) : S i w ∈ Y := by
    obtain ⟨x,l,y,r,rfl⟩ := Submodule.mem_sup.mp (show w ∈ W ⊔ Y by rw [t];trivial)
    rw [map_add,h i x l,zero_add]
    exact ((g i).stable (U:=Y) (fun _ _ => model_range d _ _)).1 y r
  have o (i) := extended_step d z (y i) (m i) (fun l w r => by
    rw [(e i).sum,add_sub_cancel_left]
    exact j i l w r)
  obtain ⟨R,H,b₀⟩ := assemble t b (model_range d) (extended q V n) (extended_ideal d z)
    S p v a h m o
  let Q := R.comp (normal q f)
  have w : Modification M Q W Y := by
    obtain ⟨C,j,g⟩ := H.bounded
    exact ⟨t,H.derived,fun v i => by
      change R (normal q f v) = 0
      rw [normal_fix (d.kills _ i),H.kills _ i],
      fun v => H.fixed _,fun v => H.image _,fun v => H.deriv _,
      fun v y => H.commute _ _,C,j,fun v => g _⟩
  have l (v) : M (normal q f v) = M v := by
    unfold M
    rw [normal_apply,map_sub,model_forget d,sub_zero]
  refine ⟨U,Q,u,c,fun x i y l => (k x i y l).1,w,
    fun x => by simp [Q,normal_zero d],
    w.nil (extended q V n) (by simp [extended,z.zero]) (m:=n+1) (by simp [extended]) ?_⟩
  intro v i y a
  have r := b₀ (normal q f v) i y a
  rw [show model L q f (normal q f v) = _ from l v] at r
  exact r

end
end LiYau.Levi
