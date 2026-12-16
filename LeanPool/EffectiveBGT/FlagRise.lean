/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagRoots

/-! A central series with a chosen small letter on each active
factor. We may spend any number of the available letters. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup
open scoped Pointwise

variable {W H Q : Type} [Group W] [Group H] [CommGroup Q]
  [DecidableEq W] [DecidableEq H] [DecidableEq Q]
  {π : W →* H} {f : W → Q} {S T E D : Finset W} {F G : Subgroup W} {n i c d : ℕ}

open Classical in
/-- The lower bound on the projected mass of a product with `D` inserted between two subsets of
`F`. -/
def Stretch (π : W →* H) (F : Subgroup W) (c : ℕ) (D : Finset W) :=
  ∀ X Y : Finset W, (X : Set W) ⊆ F → (Y : Set W) ⊆ F →
    c * mass π X * mass π Y ≤ (mass π (X * D * Y)) ^ 2

open Classical in
/-- The availability of stretching sets in all powers of `T` up to `n` in a fixed layer. -/
def Rise (π : W →* H) (T : Finset W) (F : Subgroup W) (n : ℕ) :=
  ∀ i ≤ n, ∃ D : Finset W, D ⊆ T ^ i ∧ D.Nonempty ∧ (D : Set W) ⊆ F ∧ Stretch π F (4 ^ i) D

open Classical in
theorem Rise.mono (h : Rise π T F n) (l : i ≤ n) : Rise π T F i :=
  fun _ b => h _ (b.trans l)

open Classical in
theorem rise_base (π : W →* H) (T : Finset W) : Rise π T π.ker 0 := by
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi, pow_zero, pow_zero]
  refine ⟨1, Subset.refl _, ⟨1, mem_one.mpr rfl⟩, by simp,?_⟩
  intro X Y hx hy
  let S := X ∪ Y
  exact start (π := π) (S := S) (n := 1) le_rfl X Y
    ⟨hx, by rw [pow_one]; exact subset_union_left⟩
    ⟨hy, by rw [pow_one]; exact subset_union_right⟩

open Classical in
theorem Layer.stretch (p : Layer π F G f) (tf : Aperiodic Q)
    (e : (E : Set W) ⊆ F) (t : (D : Set W) ⊆ G) (ec : E.Nonempty) (dc : D.Nonempty)
    (cp : 0 < c) (size : d ≤ 2) (step : 2 ≤ d → (E.image f).Nontrivial)
    (h : Stretch π G c D) : Stretch π F (d ^ 2 * c) (E * D) := by
  intro X Y hx hy
  let A := insert 1 ((E ∪ D) ∪ (X ∪ Y))
  let S := A ∪ A⁻¹
  have one : 1 ∈ S := mem_union_left _ (mem_insert_self ..)
  have sym : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    rcases mem_union.mp hs with a|b
    · exact mem_union_right _ (inv_mem_inv a)
    exact mem_union_left _ (mem_inv'.mp b)
  have l : Short S F 1 E :=
    ⟨e, by rw [pow_one]; intro x h; simp [S, A, h]⟩
  have u : Short S G 1 D :=
    ⟨t, by rw [pow_one]; intro x h; simp [S, A, h]⟩
  apply p.product one sym l u ec dc cp size step (fun Z _ => tf.clear _)
    (fun V W a b => h V W a.inside b.inside)
  · exact ⟨hx, by rw [pow_one]; intro x h; simp [S, A, h]⟩
  exact ⟨hy, by rw [pow_one]; intro x h; simp [S, A, h]⟩

open Classical in
omit [DecidableEq Q] in
theorem Layer.inactive (p : Layer π F G f) (tf : Aperiodic Q)
    (h : Rise π T G n) : Rise π T F n := by
  intro i hi
  obtain ⟨D, s, b, l, q⟩ := h _ hi
  refine ⟨D, s, b, fun _ e => p.down (l e),?_⟩
  simpa only [one_pow, one_mul] using p.stretch tf (E := 1) (by simp) l
    ⟨1, mem_one.mpr rfl⟩ b (by positivity) (show 1 ≤ 2 by decide) (fun d => by omega) q

open Classical in
omit [DecidableEq Q] in
theorem Layer.active (p : Layer π F G f) (tf : Aperiodic Q) (one : 1 ∈ T)
    {x : W} (hx : x ∈ T) (l : x ∈ F) (ne : x ∉ G)
    (h : Rise π T G n) : Rise π T F (n + 1) := by
  intro i hi
  by_cases a : i ≤ n
  · exact p.inactive tf h _ a
  rw [show i=n + 1 by omega, pow_succ', pow_succ']
  obtain ⟨D, s, b, t, q⟩ := h n le_rfl
  let E : Finset W := {x, 1}
  have e : (E : Set W) ⊆ F := by
    intro u hu
    rcases mem_insert.mp (show u ∈ E from hu) with rfl|b
    · exact l
    exact (mem_singleton.mp b).symm ▸ one_mem _
  have sub : E ⊆ T := by
    intro u hu
    rcases mem_insert.mp (show u ∈ E from hu) with rfl|b
    · exact hx
    exact (mem_singleton.mp b).symm ▸ one
  have m : (E.image f).Nontrivial := by
    refine ⟨f x, mem_image_of_mem f (by simp [E] : x ∈ E), f 1, mem_image_of_mem f (by simp [E] :
        1 ∈ E),?_⟩
    rw [(p.ker F.one_mem).mpr G.one_mem]
    exact (p.ker l).not.mpr ne
  have ec : E.Nonempty := ⟨x, by simp [E]⟩
  refine ⟨E * D, mul_subset_mul sub s, ec.mul b,?_, p.stretch tf e t ec b (by positivity)
    (le_refl 2) (fun _ => m) q⟩
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp (show z ∈ E * D from hz)
  exact F.mul_mem (e hu) (p.down (t hv))

open Classical in
theorem Rise.growth (h : Rise π T ⊤ n) (i : ℕ) (le : i ≤ n) (X : Finset W) :
    2 ^ i * mass π X ≤ mass π (X * T ^ i * X) := by
  obtain ⟨D, s, _, _, q⟩ := h i le
  have b := q X X (fun _ _ => mem_top _) (fun _ _ => mem_top _)
  apply le_trans _ (mass_mono π (mul_subset_mul (mul_subset_mul (Subset.refl _) s) (Subset.refl _)))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm i, pow_mul, sq (mass π X), ← mul_assoc]
  exact b

end BGT.Layers
