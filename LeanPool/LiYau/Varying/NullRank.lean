/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.NullFields

/-! # Spanning the full vertical fiber with projected brackets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable {β : Type*} (w : β → Word ι)
  (c : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × (E × F) => ((Y z.1 i).val z.2 : E × F)))
  (e : ContDiff ℝ ∞ Φ.uncurry)

theorem augment_rank
    (r : Submodule.span ℝ (range (fun j => coordinateWord V (w j) x)) = ⊤)
    (b : BracketRank U 0) (p : P) (m : Φ p 0 = x) (n : ℕ)
    (g : ScaledMap (Y p) U Prod.fst 1) :
    BracketRank (augment w c e V n p) 0 := by
  let Z := augment w c e V n p
  let S := Submodule.span ℝ (range (fun v => coordinateWord Z v 0))
  have a (v : Word ι) : coordinateWord (Y p) v 0 ∈ S := by
    have j := Word.locality (V:=Y p) (W:=Z) (x:=0) Sum.inl
      (fun _ => EventuallyEq.rfl) v
    exact Submodule.subset_span ⟨_,j.eq_of_nhds.symm⟩
  let R : F →ₗ[ℝ] (D) := LinearMap.inr ℝ E F
  have t : ⊤ ≤ S.comap R := by
    rw [← r]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h : nullValue w V Y Φ n p j 0 ∈ S :=
      Submodule.subset_span ⟨.leaf (.inr j),rfl⟩
    rw [nullValue,m] at h
    exact (S.sub_mem_iff_right (S.smul_mem _ (a (w j)))).mp h
  have v (y : F) : ((0:E),y) ∈ S := t (show y ∈ (⊤ : Submodule ℝ F) from Submodule.mem_top)
  let T : E →ₗ[ℝ] (D) := LinearMap.inl ℝ E F
  have u : ⊤ ≤ S.comap T := by
    have j : Submodule.span ℝ (range (fun i => coordinateWord U i 0)) = ⊤ :=
      bracketRank_iff.mp b
    rw [← j]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have q := scale_word g i 0
    rw [one_pow,one_smul,hasFDerivAt_fst.fderiv] at q
    change (coordinateWord (Y p) i 0).1 = coordinateWord U i 0 at q
    change (coordinateWord U i 0,0) ∈ S
    rw [← q]
    convert S.sub_mem (a i) (v (coordinateWord (Y p) i 0).2) using 1
    ext <;> simp
  apply bracketRank_iff.mpr
  change S = ⊤
  apply top_unique
  rintro ⟨z,y⟩ _
  have j : (z,0) ∈ S := u (show z ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
  simpa using S.add_mem j (v y)
end
end LiYau.Varying
