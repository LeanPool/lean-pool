/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5FreezeCard
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Slot
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Freeze

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:250-254
- step: reduction of two candidates over the tiled order to a frozen record of size ζ and a valid
  configuration of the tiled form (base positions, colours, slots v × ℚ).
- excerpt: aec.tex 4734 "Let T be the union of the supporting positions of the two candidates and
  the chosen old supports of c. Put ζ = max σ, τ, |J₀|, |E|, ℵ₀."; 4744 "The vector and frozen
  record determine the parameter order and both candidate support patterns up to the specified
  order identifications."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses
  `infra_12_5_freeze_card`, `infra_12_5_slot`, `infra_12_5_freeze`; the retained tuple c is part of
  both candidate lists.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_reduce {lab : Type u} {arity : lab →
  ℕ} {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
    [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)]
    {α : Type u} {ζ : Cardinal.{u}} (hζ : aleph0 ≤ ζ) (hα : #α ≤ ζ) (hJ₀ : #J₀ ≤ ζ)
    (e : TiledOrder J₀ H ↪o L) (z z' : α → SupportTerm lab arity L) :
    ∃ (F : CFrozen lab arity ζ (m + 1)) (ιT : ↥F.F.T ↪o L) (ε : α ≃ ↥F.F.A),
      (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) ∧
      (∀ (x : TiledOrder J₀ H) (t : ↥F.F.T) (ht : t ∈ F.F.base), e x = ιT t →
        TiledTesting.tileCol x = F.col ⟨t, ht⟩) ∧
      (∀ (c : LowerSet ↥F.F.T) (col : Fin (m + 1)), ∃ o : Ordinal.{u},
        Nonempty ({x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
          TiledTesting.tileCol x = col} ≃o (o.ToType ×ₗ ULift.{u} ℚ))) ∧
      (∀ a, SupportTerm.along ιT (F.F.z (ε a)) = z a) ∧
      ∀ a, SupportTerm.along ιT (F.F.z' (ε a)) = z' a := by
  classical
  let S : Set L := tupleSupport z ∪ tupleSupport z'
  have hS : #S ≤ ζ := (mk_union_le _ _).trans (add_le_of_le hζ
    ((mk_tupleSupport_le hα z).trans (max_le hζ le_rfl))
    ((mk_tupleSupport_le hα z').trans (max_le hζ le_rfl)))
  have hX : #(TiledTesting.frozenSet e S) ≤ ζ :=
    (infra_12_5_freeze_card e S).trans (max_le (max_le hS hJ₀) hζ)
  obtain ⟨F, ιT, ε, hrange, hbase, hcol, hz, hz'⟩ :=
    infra_12_5_freeze hζ hα e TiledTesting.tileCol z z' (TiledTesting.frozenSet e S)
      (fun x hx => Or.inl hx) hX
  exact ⟨F, ιT, ε, hbase, hcol, fun c col => infra_12_5_slot e S ιT hrange c col, hz, hz'⟩

end
end AEC
