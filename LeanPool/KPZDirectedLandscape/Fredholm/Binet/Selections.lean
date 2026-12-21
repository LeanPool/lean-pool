/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-! Injective column selections indexed by their image and the permutation of its sorted order. -/

namespace KPZDirectedLandscape.Fredholm.Binet

open Function

abbrev SelectedSet (k r : ℕ) :=
  ↥((Finset.univ : Finset (Fin r)).powersetCard k)

/-- The increasing enumeration of a selected set of inner indices. -/
def sortedSelection {k r : ℕ} (s : SelectedSet k r) : Fin k ↪o Fin r :=
  s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2

private def selectionOfPair {k r : ℕ}
    (p : SelectedSet k r × Equiv.Perm (Fin k)) :
    {u : Fin k → Fin r // Injective u} :=
  ⟨sortedSelection p.1 ∘ p.2, (sortedSelection p.1).injective.comp p.2.injective⟩

private theorem image_selectionOfPair {k r : ℕ}
    (p : SelectedSet k r × Equiv.Perm (Fin k)) :
    Finset.univ.image (selectionOfPair p).val = p.1.val := by
  apply Finset.coe_injective
  change (↑(Finset.univ.image (sortedSelection p.1 ∘ p.2)) : Set (Fin r)) = _
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
    Set.range_eq_univ.mpr p.2.surjective, Set.image_univ]
  exact Finset.range_orderEmbOfFin _ _

private theorem selectionOfPair_injective {k r : ℕ} :
    Injective (selectionOfPair (k := k) (r := r)) := by
  rintro ⟨s, σ⟩ ⟨t, τ⟩ h
  have hst : s = t := Subtype.ext <| by
    rw [← image_selectionOfPair (s, σ), h, image_selectionOfPair]
  subst t
  congr 1
  apply Equiv.ext
  intro i
  exact (sortedSelection s).injective (congrArg (fun u => u.val i) h)

private theorem selectionOfPair_surjective {k r : ℕ} :
    Surjective (selectionOfPair (k := k) (r := r)) := by
  intro u
  let s : SelectedSet k r :=
    ⟨Finset.univ.image u.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ u.property).trans (by simp)⟩⟩
  let toImage : Fin k → (s.val : Finset (Fin r)) :=
    fun i => ⟨u.val i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hToImage : Bijective toImage := by
    constructor
    · intro i j h
      exact u.property (congrArg Subtype.val h)
    · intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩
  let e := (s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).2).toEquiv
  let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective toImage hToImage).trans e.symm
  refine ⟨(s, σ), Subtype.ext (funext fun i => ?_)⟩
  change s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 (σ i) = u.val i
  rw [← Finset.coe_orderIsoOfFin_apply]
  change (↑(e (e.symm (toImage i))) : Fin r) = u.val i
  rw [Equiv.apply_symm_apply]

/-- Each ordered injective selection is a sorted selection followed by a permutation. -/
noncomputable def selectionEquiv (k r : ℕ) :
    SelectedSet k r × Equiv.Perm (Fin k) ≃ {u : Fin k → Fin r // Injective u} :=
  Equiv.ofBijective selectionOfPair ⟨selectionOfPair_injective, selectionOfPair_surjective⟩

theorem selectionEquiv_apply {k r : ℕ} (s : SelectedSet k r) (σ : Equiv.Perm (Fin k))
    (i : Fin k) : (selectionEquiv k r (s, σ)).val i = sortedSelection s (σ i) :=
  rfl

end KPZDirectedLandscape.Fredholm.Binet
