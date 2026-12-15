/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Plane
public import LeanPool.RareDistances.RichRotCount

/-!
Geometric lemmas for the proof of `rich_rotations_circle` (see `RichRotations.lean`): the
action `z ↦ a * z + b`, the fourth-moment count (Step 1), the passage to the rotation
`y ↦ α * y + β` (Step 3), the rigidity of its conjugates (Step 4) and the circle (Step 5).
-/

@[expose] public section

open Finset

namespace RareDistances.RichRot

open scoped Classical in
/-- The action of the pair `g = (a, b)` on the plane: `z ↦ a * z + b`. -/
def act (g : ℂ × ℂ) (z : ℂ) : ℂ := g.1 * z + g.2

open scoped Classical in
lemma act_injective {g : ℂ × ℂ} (hg : g.1 ≠ 0) : Function.Injective (act g) := by
  intro x y h
  simp only [act] at h
  exact mul_left_cancel₀ hg (add_right_cancel h)

open scoped Classical in
/-- The points of `P` that `g` maps into `P`. -/
noncomputable def Dom (P : Finset ℂ) (g : ℂ × ℂ) : Finset ℂ := P.filter fun y => act g y ∈ P

open scoped Classical in
/-- The image under `g` of the points of `P` that both `g` and `h` map into `P`. -/
noncomputable def Eh (P : Finset ℂ) (g h : ℂ × ℂ) : Finset ℂ :=
  (Dom P g ∩ Dom P h).image (act g)

open scoped Classical in
lemma Eh_subset (P : Finset ℂ) (g h : ℂ × ℂ) : Eh P g h ⊆ P := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact (mem_filter.1 (mem_inter.1 hy).1).2

open scoped Classical in
/-- The set counted in the hypothesis of the theorem is no larger than `Dom P g`. -/
lemma card_filter_le_card_Dom (P : Finset ℂ) (g : ℂ × ℂ) :
    #(P.filter fun z => ∃ w ∈ P, g.1 * w + g.2 = z) ≤ #(Dom P g) := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := Dom P g) (f := act g))
  intro z hz
  obtain ⟨hzP, w, hw, rfl⟩ := mem_filter.1 hz
  exact mem_image.2 ⟨w, mem_filter.2 ⟨hw, hzP⟩, rfl⟩

open scoped Classical in
/-- **Step 1.** Two applications of the collision inequality. -/
lemma step1 (P : Finset ℂ) (S : Finset (ℂ × ℂ)) (hS : ∀ g ∈ S, g.1 ≠ 0) :
    (∑ g ∈ S, (#(Dom P g) : ℝ)) ^ 4 ≤
      (#P : ℝ) ^ 3 * #S * ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ g ∈ S, (#(Dom P g) : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ g ∈ S, ∑ h ∈ S, (#(Dom P g ∩ Dom P h) : ℝ) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ,
    W = ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := ⟨_, rfl⟩
  rw [← hA, ← hW]
  have hAB : A ^ 2 ≤ #P * B := by
    have h := sq_sum_card_le S P (Dom P) (fun g _ => Finset.filter_subset _ _)
    rw [hA, hB]
    exact_mod_cast h
  have hBW : B ^ 2 ≤ #S * (#P * W) := by
    have hB' : B = ∑ h ∈ S, ∑ g ∈ S, (#(Eh P g h) : ℝ) := by
      rw [hB, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g hg => ?_
      rw [Eh, Finset.card_image_of_injective _ (act_injective (hS g hg))]
    have hW' : W = ∑ h ∈ S, ∑ g ∈ S, ∑ g' ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := by
      rw [hW]
      calc ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ)
          = ∑ g ∈ S, ∑ h ∈ S, ∑ g' ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) :=
            Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ h ∈ S, ∑ g ∈ S, ∑ g' ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := Finset.sum_comm
    calc B ^ 2 = (∑ h ∈ S, ∑ g ∈ S, (#(Eh P g h) : ℝ)) ^ 2 := by rw [hB']
      _ ≤ #S * ∑ h ∈ S, (∑ g ∈ S, (#(Eh P g h) : ℝ)) ^ 2 := sq_sum_le_card_mul _ _
      _ ≤ #S * ∑ h ∈ S, (#P * ∑ g ∈ S, ∑ g' ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (Nat.cast_nonneg _)
          have h := sq_sum_card_le S P (fun g => Eh P g h) (fun g _ => Eh_subset P g h)
          exact_mod_cast h
      _ = #S * (#P * W) := by rw [← Finset.mul_sum, hW']
  have hP0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hA2 : (0 : ℝ) ≤ A ^ 2 := sq_nonneg _
  calc A ^ 4 = (A ^ 2) ^ 2 := by ring
    _ ≤ (#P * B) ^ 2 := pow_le_pow_left₀ hA2 hAB 2
    _ = (#P : ℝ) ^ 2 * B ^ 2 := by ring
    _ ≤ (#P : ℝ) ^ 2 * (#S * (#P * W)) := mul_le_mul_of_nonneg_left hBW (sq_nonneg _)
    _ = (#P : ℝ) ^ 3 * #S * W := by ring

open scoped Classical in
/-- The points `y` of `P` such that `y`, `α y + β` and their images under `h` are in `P`. -/
noncomputable def F (P : Finset ℂ) (α β : ℂ) (h : ℂ × ℂ) : Finset ℂ :=
  P.filter fun y => act h y ∈ P ∧ α * y + β ∈ P ∧ act h (α * y + β) ∈ P

open scoped Classical in
/-- **Step 3**, first half: the coincidences `g y = g' y'` are described by
`y' = α y + β`. -/
lemma card_Eh_inter_le (P : Finset ℂ) (g g' h : ℂ × ℂ) (hg' : g'.1 ≠ 0) :
    #(Eh P g h ∩ Eh P g' h) ≤ #(F P (g.1 / g'.1) ((g.2 - g'.2) / g'.1) h) := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := act g))
  intro x hx
  simp only [Eh, Dom, mem_inter, mem_image, mem_filter] at hx
  obtain ⟨⟨y, ⟨⟨hy, -⟩, -, hhy⟩, rfl⟩, ⟨y', ⟨⟨hy', -⟩, -, hhy'⟩, hyy'⟩⟩ := hx
  have key : g.1 / g'.1 * y + (g.2 - g'.2) / g'.1 = y' := by
    simp only [act] at hyy'
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hg']
    linear_combination -hyy'
  refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, hhy, ?_, ?_⟩, rfl⟩
  · rw [key]; exact hy'
  · rw [key]; exact hhy'

open scoped Classical in
/-- **Step 3**, second half: by the hypothesis on translations, `α = 1` is impossible
as soon as some `F P α β h` has three points. -/
lemma card_F_one_le (P : Finset ℂ)
    (hT : ∀ v : ℂ, v ≠ 0 → #((P ×ˢ P).filter fun q => q.2 - q.1 = v) ≤ 2)
    {β : ℂ} (hβ : β ≠ 0) (h : ℂ × ℂ) : #(F P 1 β h) ≤ 2 := by
  refine le_trans ?_ (hT β hβ)
  refine Finset.card_le_card_of_injOn (fun y => (y, 1 * y + β)) ?_ ?_
  · intro y hy
    have hy' := mem_filter.1 (mem_coe.1 hy)
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hy'.1, hy'.2.2.1⟩, ?_⟩)
    simp only
    ring
  · intro y _ y' _ hyy'
    exact (Prod.mk.inj hyy').1

open scoped Classical in
/-- **Step 4**, the rotated copies: for `u` in the image of `F P α β h` under `h`, the
rotation by `α` about `h w` maps `u` into `P`, where `w` is the fixed point of
`y ↦ α y + β`. -/
lemma mem_image_F (P : Finset ℂ) {α β w : ℂ} (hw : α * w + β = w) (h : ℂ × ℂ) (u : ℂ)
    (hu : u ∈ (F P α β h).image (act h)) :
    u ∈ P ∧ α * (u - act h w) + act h w ∈ P := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
  have hy' := mem_filter.1 hy
  refine ⟨hy'.2.1, ?_⟩
  have e : α * (act h y - act h w) + act h w = act h (α * y + β) := by
    simp only [act]
    linear_combination (-h.1) * hw
  rw [e]
  exact hy'.2.2.2

open scoped Classical in
/-- **Step 4**, rigidity: two sets that rotations by the same `α ≠ 0, 1` about different
centres map into `P` meet in at most two points. -/
lemma card_inter_le_two (P : Finset ℂ)
    (hT : ∀ v : ℂ, v ≠ 0 → #((P ×ˢ P).filter fun q => q.2 - q.1 = v) ≤ 2)
    {α : ℂ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (E E' : Finset ℂ) (ω ω' : ℂ)
    (hE : ∀ u ∈ E, α * (u - ω) + ω ∈ P) (hE' : ∀ u ∈ E', α * (u - ω') + ω' ∈ P)
    (hne : ω ≠ ω') : #(E ∩ E') ≤ 2 := by
  have hv : (1 - α) * (ω' - ω) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hα1)) (sub_ne_zero.2 (Ne.symm hne))
  refine le_trans ?_ (hT _ hv)
  refine Finset.card_le_card_of_injOn (fun u => (α * (u - ω) + ω, α * (u - ω') + ω')) ?_ ?_
  · intro u hu
    have hu' := mem_inter.1 (mem_coe.1 hu)
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hE u hu'.1, hE' u hu'.2⟩, ?_⟩)
    simp only
    ring
  · intro u _ u' _ huu'
    have h1 := (Prod.mk.inj huu').1
    have h2 := mul_left_cancel₀ hα0 (add_right_cancel h1)
    exact sub_left_injective h2

open scoped Classical in
/-- **Step 5.** If every `h ∈ H'` maps `w` to `w'`, then some circle about `w'` contains
at least the average of `#(Dom P h) - 1` over `P`. -/
lemma step5 (P : Finset ℂ) (H' : Finset (ℂ × ℂ)) (w w' : ℂ)
    (hnorm : ∀ h ∈ H', ‖h.1‖ = 1) (hw : ∀ h ∈ H', act h w = w') (hP : P.Nonempty) :
    ∃ y₀ ∈ P, ∑ h ∈ H', ((#(Dom P h) : ℝ) - 1) ≤
      #P * #(P.filter fun p => dist p w' = dist y₀ w) := by
  have hdc := sum_card_eq_sum_card_filter H' P (fun h => (Dom P h).erase w)
    (fun h _ => (Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  have hfib : ∀ y ∈ P, #(H'.filter fun h => y ∈ (Dom P h).erase w) ≤
      #(P.filter fun p => dist p w' = dist y w) := by
    intro y _
    refine Finset.card_le_card_of_injOn (fun h => act h y) ?_ ?_
    · intro h hh
      obtain ⟨hhH, hmem⟩ := mem_filter.1 (mem_coe.1 hh)
      obtain ⟨-, hdom⟩ := mem_erase.1 hmem
      refine mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 hdom).2, ?_⟩)
      rw [← hw h hhH]
      simp only [act, dist_eq_norm]
      rw [show h.1 * y + h.2 - (h.1 * w + h.2) = h.1 * (y - w) by ring, norm_mul,
        hnorm h hhH, one_mul]
    · intro h hh h' hh' heq
      obtain ⟨hhH, hmem⟩ := mem_filter.1 (mem_coe.1 hh)
      obtain ⟨hhH', -⟩ := mem_filter.1 (mem_coe.1 hh')
      have hyw : y - w ≠ 0 := sub_ne_zero.2 (mem_erase.1 hmem).1
      have e1 : act h w = act h' w := (hw h hhH).trans (hw h' hhH').symm
      simp only [act] at heq e1
      have h1 : h.1 = h'.1 := by
        have h0 : (h.1 - h'.1) * (y - w) = 0 := by linear_combination heq - e1
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact sub_eq_zero.1 h0
        · exact absurd h0 hyw
      have h2 : h.2 = h'.2 := by
        rw [h1] at e1
        exact add_left_cancel e1
      exact Prod.ext h1 h2
  obtain ⟨y₀, hy₀, hle⟩ := exists_sum_le_card_mul hP
    (fun y => (#(P.filter fun p => dist p w' = dist y w) : ℝ))
  refine ⟨y₀, hy₀, le_trans ?_ hle⟩
  calc ∑ h ∈ H', ((#(Dom P h) : ℝ) - 1) ≤ ∑ h ∈ H', (#((Dom P h).erase w) : ℝ) := by
        refine Finset.sum_le_sum fun h _ => ?_
        have h1 := Finset.pred_card_le_card_erase (s := Dom P h) (a := w)
        have h2 : #(Dom P h) ≤ #((Dom P h).erase w) + 1 := by omega
        have h3 : (#(Dom P h) : ℝ) ≤ #((Dom P h).erase w) + 1 := by exact_mod_cast h2
        linarith
    _ = ∑ y ∈ P, (#(H'.filter fun h => y ∈ (Dom P h).erase w) : ℝ) := by exact_mod_cast hdc
    _ ≤ ∑ y ∈ P, (#(P.filter fun p => dist p w' = dist y w) : ℝ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        exact_mod_cast hfib y hy

end RareDistances.RichRot
