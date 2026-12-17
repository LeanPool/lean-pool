/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTripleMenu

/-! # Cubic Triple Count -/

@[expose] public section

namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Count literal distinct shell-site subsets, not ordered tickets with repetitions.
Every actual zero triple embeds into the decoded image of the anchor/scale/menu codes. -/
theorem shell_triple_count (R : ℕ) :
    relationCount (fun i : ↥(sites R) => siteM i.val) 0 3 ≤
      (sites R).card * ((Nat.log 2 (6*R)+1) * primitiveMenu.card) := by
  classical
  let good := (univ : Finset (Finset ↥(sites R))).filter
    (fun s => s.card = 3 ∧ ∑ i ∈ s, siteM i.val = 0)
  let codes := sites R ×ˢ range (Nat.log 2 (6*R)+1) ×ˢ primitiveMenu
  let decode := fun z : Site × ℕ × (Site × Site) =>
    ({(2^z.2.1:ℕ) • z.2.2.1 + z.1, (2^z.2.1:ℕ) • z.2.2.2 + z.1,z.1} : Finset Site)
  let emb : ↥(sites R) ↪ Site := ⟨Subtype.val,Subtype.val_injective⟩
  have cover : Set.MapsTo (Finset.map emb) (↑good) (↑(codes.image decode)) := by
    intro S hs
    obtain ⟨hcard,hzero⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hcard
    have hsum : siteM p.val + siteM q.val + siteM r.val = 0 := by
      simpa [hpq, hpr, hqr, ← add_assoc] using hzero
    obtain ⟨n, hn, v, hv, hp, hq⟩ :=
      shell_triple_code p.property r.property hsum (fun e => hpr (Subtype.ext e))
    refine Finset.mem_image.mpr
      ⟨(r.val, n, v), Finset.mem_product.mpr ⟨r.property, Finset.mem_product.mpr ⟨hn, hv⟩⟩, ?_⟩
    simp only [decode,Finset.map_insert,Finset.map_singleton,emb,Function.Embedding.coeFn_mk]
    rw [← hp,← hq]
  calc
    _ = good.card := rfl
    _ ≤ (codes.image decode).card := card_le_card_of_injOn _ cover (map_injective emb).injOn
    _ ≤ codes.card := card_image_le
    _ = _ := by simp [codes,card_product]

/-- Elementary six-face area bound with boundary edge and corner duplication
only on the upper-bound side. -/
theorem shell_anchor_area (R : ℕ) : (sites R).card ≤ 6*(2*R+1)^2 := by
  classical
  let line := Finset.Icc (-(R:ℤ)) (R:ℤ)
  let ends := ({-(R:ℤ),(R:ℤ)} : Finset ℤ)
  let F₁ := ends ×ˢ line ×ˢ line
  let F₂ := line ×ˢ ends ×ˢ line
  let F₃ := line ×ˢ line ×ˢ ends
  have ins (x:ℤ) (hx:x.natAbs=R) : x∈ends := by simp [ends]; omega
  have cover : sites R ⊆ (F₁ ∪ F₂) ∪ F₃ := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_product] at ha
    simp only [F₁,F₂,F₃,Finset.mem_union,Finset.mem_product]
    rcases hb with h|h|h
    · exact Or.inl (Or.inl ⟨ins _ h,ha.2⟩)
    · exact Or.inl (Or.inr ⟨ha.1,ins _ h,ha.2.2⟩)
    · exact Or.inr ⟨ha.1,ha.2.1,ins _ h⟩
  have hl : line.card = 2*R+1 := by simp [line,Int.card_Icc]; omega
  have he : ends.card ≤ 2 := Finset.card_le_two
  have hc := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le F₁ F₂) F₃.card))
  simp only [F₁,F₂,F₃,card_product,hl] at hc
  calc
    _ ≤ _ := hc
    _ = 3 * (ends.card*(2*R+1)^2) := by ring
    _ ≤ 3*(2*(2*R+1)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ = _ := by ring

end
end U1.Chi.Descent
