/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Pattern
public import Mathlib.Tactic.FinCases

/-! A single four - edge. Once the three shared vertices have distinct images,
each of the three private pairs independently orders the two remaining colours. -/

@[expose] public section

namespace Apex

/-- The four-vertex host with a single edge. -/
def single : Host 4 := {Finset.univ}

private abbrev Centres := Fin 4 × Fin 4 × Fin 4
private abbrev Pairs := Pair 4 × Pair 4 × Pair 4

private def fill (x y : Fin 4) : Finset (Pair 4) :=
  Finset.univ.filter fun p => ({x, y, p.1, p.2} : Finset (Fin 4)) = Finset.univ

private theorem fill_card (x y : Fin 4) : (fill x y).card = if x = y then 0 else 2 := by
  revert x y
  decide +kernel

private def completions (c : Centres) : Finset Pairs :=
  fill c.1 c.2.1 ×ˢ (fill c.1 c.2.2 ×ˢ fill c.2.1 c.2.2)

private def encode (f : Fin 9 → Fin 4) : Σ _ : Centres, Pairs :=
  ⟨(f 0, f 1, f 2), (f 3, f 4), (f 5, f 6), (f 7, f 8)⟩

private def decode (p : Σ _ : Centres, Pairs) (i : Fin 9) : Fin 4 :=
  match i with
  | 0 => p.1.1
  | 1 => p.1.2.1
  | 2 => p.1.2.2
  | 3 => p.2.1.1
  | 4 => p.2.1.2
  | 5 => p.2.2.1.1
  | 6 => p.2.2.1.2
  | 7 => p.2.2.2.1
  | _ => p.2.2.2.2

private theorem valid (f : Fin 9 → Fin 4) :
    encode f ∈ Finset.univ.sigma completions ↔ Hom single f := by
  simp [encode, completions, fill, Hom, triangle, single]

private theorem filter_count {X Y : Type} [Fintype X] (P : X → Prop) [DecidablePred P]
    (F : Finset Y) (f : X → Y) (g : Y → X)
    (hg : Function.LeftInverse g f) (hf : Function.RightInverse g f)
    (hv : ∀ x, f x ∈ F ↔ P x) : (Finset.univ.filter P).card = F.card := by
  refine Finset.card_bij (fun x _ => f x) ?_ (fun _ _ _ _ h => hg.injective h) ?_
  · exact fun x hx => (hv x).mpr (Finset.mem_filter.mp hx).2
  · intro y hy
    refine ⟨g y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv _).mp ?_⟩, hf y⟩
    rwa [hf y]

open scoped Classical in
theorem single_count : homCount single = 192 := by
  have hg : Function.LeftInverse decode encode := by
    intro f
    funext i
    fin_cases i <;> rfl
  have hf : Function.RightInverse decode encode := fun _ => rfl
  rw [homCount, filter_count _ _ _ _ hg hf valid, Finset.card_sigma]
  simp only [completions, Finset.card_product, fill_card]
  decide +kernel

theorem single_gap :
    Uniform 4 single ∧ density single = 3 / 32 ∧ triangleDensity single = 3 / 4096 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Uniform, single]
  · norm_num [density, single]
  · norm_num [triangleDensity, single_count]

open scoped Classical in
theorem partite : Partite := by
  have hp : 0 < homCount single := by rw [single_count]; decide
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hp
  exact ⟨f, fun e he => Finset.mem_singleton.mp ((Finset.mem_filter.mp hf).2 e he)⟩

end Apex
