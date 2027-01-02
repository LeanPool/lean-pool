/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Branch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Shell
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Buy
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Folio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.CopyGroup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.ExtendAPI

/-! # Consequences of `AskCopyAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open Witt

variable {p : Nat.Primes} {D D' : Type} [AddCommGroup D] [AddCommGroup D']

/-- Move demands in presence of the other record. -/
lemma ask_shift
    {S : Scene} (F : Frame S)
    [Finite D] (hd : Primary p D)
    {α : Type} [Finite α] [Nonempty α] {Ω} (sh : Shell p Ω)
    (x y : F.M) (f : α → D) {l : Folio p D F.M}
    (ok : l.OK) (w : l.On Ω)
    (ok' : (l.plus (arrow Ω (y - x))).OK) :
    stamp S p (F.site x) f + ask F y f l =
      ask F x f (l.shift (arrow Ω (y-x))) := by
  rw [Folio.shift, ask_append, ← askCopy _ hd sh]
  have aux (a b : F.M) (r : Row p D) {h g} (i : Licit h) (j : Licit g)
      (m : ∀ᵐ u ∂Λ F.M, g u ≤ ((h u)⁺ - ⟪b-a,u⟫)⁺) :
      digit F b (r.val ∘ f) r.k g ≤
        digit F a (r.val ∘ f) r.k h + stamp S p (F.site b) f :=
    ((digitLaw F).move _ _ _ _ i j m).trans (add_le_add_right
      (stamp_le _ _ _ (g:=f) (f:=r.val ∘ f) (fun _ _ => congrArg _)) _)
  apply le_antisymm
  · refine add_le_token (by buy) ((ask_le_iff ..).mpr ⟨by buy, ?_⟩)
    rintro ⟨r,h⟩ hm
    have hm' : (r,h + arrow Ω (y-x)) ∈ l.plus (arrow Ω (y-x)) :=
      List.mem_map.mpr ⟨_,hm,rfl⟩
    apply (aux x y r (ok' _ hm') (ok _ hm) ?_).trans
    · buy [digit_le_ask F x f hm']
    · filter_upwards [w _ hm] with u hu
      by_cases e : u ∈ Ω
      · simp only [Pi.add_apply,arrow,Set.indicator_of_mem e]
        exact (le_sub_iff_add_le.mpr (le_posPart _)).trans (le_posPart _)
      · exact (hu e).trans (posPart_nonneg _)
  · refine add_le_token ((ask_le_iff ..).mpr ⟨by buy, ?_⟩) (by buy [stamp_le_ask F y f l])
    intro r hm'
    obtain ⟨⟨r,h⟩,hm,rfl⟩ := List.mem_map.mp hm'
    apply (aux y x r (ok _ hm) (ok' _ hm') ?_).trans
    · buy [digit_le_ask F y f hm]
    · filter_upwards [w _ hm] with u hu
      simp only [Pi.add_apply,arrow]
      by_cases e : u ∈ Ω
      · rw [Set.indicator_of_mem e, ← neg_sub y x,inner_neg_left]
        rw [sub_neg_eq_add]
        exact (add_le_add_left (le_posPart _) _).trans (le_posPart _)
      · rw [Set.indicator_of_notMem e,add_zero]
        exact (hu e).trans (posPart_nonneg _)

end OAI.NumberTheory.BSD.RADCOM.Dusk
