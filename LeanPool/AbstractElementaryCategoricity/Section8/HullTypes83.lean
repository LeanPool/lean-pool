/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.HullExtract83
public import Mathlib.ModelTheory.Semantics

/-!
# Lemma 8.3: type colors for samples in an expanded language

The coloring layer of the hull extraction in Lemma 8.3, independent of the particular pair
samples.  A sample is an ordered injective sequence in a structure for an arbitrary
(expanded) first-order language `L`; a finite index set is colored by the complete type
(the set of true `L`-formulas) of the increasing tuple it enumerates.  The palette at each
arity is the set-sized `Set (L.Formula (Fin m))`.  The family is closed under thinning, the
color of a sub-tuple is the restriction (`relabel`) of the color of the tuple, and so the
generic tower (`coherent_colors`, `coherent_colors_compat`) gives coherent colors at all
arities with arbitrarily large homogeneous samples.  The labelled atomic diagram of the term
hull of a tuple, and the inclusions among the hulls of its subsets, are read off this type
(atomic formulas in the terms of `L`).
-/

@[expose] public section

namespace AEC
namespace Hull83

universe u

open FirstOrder FirstOrder.Language Cardinal

variable {L : Language.{u, u}}

/-- The palette at arity `m`: sets of `L`-formulas in `m` variables. -/
abbrev TpColor (L : Language.{u, u}) (m : ℕ) : Type u := Set (L.Formula (Fin m))

/-- The type of a tuple. -/
def tpCode {M : Type u} [L.Structure M] {ι : Type} (v : ι → M) : Set (L.Formula ι) :=
  {φ | φ.Realize v}

/-- Restriction of a type along an increasing map of positions. -/
def tpRes {m m' : ℕ} (f : Fin m' ↪o Fin m) (c : TpColor L m) : TpColor L m' :=
  {φ | φ.relabel f ∈ c}


/-- Samples admitted by a property `P` of `L`-structures: an injective sequence in an
admitted structure, colored by types. -/
def TpSample (P : ∀ (M : Type u) [L.Structure M], Prop) (S : ColorSample (TpColor L)) :
    Prop :=
  ∃ (M : Type u) (_ : L.Structure M), P M ∧ ∃ base : S.α → M, Function.Injective base ∧
    ∀ (m : ℕ) (s : Finset S.α) (h : s.card = m),
      S.col m s = tpCode (fun i => base (s.orderEmbOfFin h i))

/-- The increasing enumeration of an embedded finite set. -/
theorem orderEmbOfFin_map {α β : Type u} [LinearOrder α] [LinearOrder β] (e : β ↪o α)
    {m : ℕ} (s : Finset β) (h : s.card = m) (h' : (s.map e.toEmbedding).card = m) :
    (s.map e.toEmbedding).orderEmbOfFin h' = (s.orderEmbOfFin h).trans e :=
  (Finset.orderEmbOfFin_unique' h' (fun x => Finset.mem_map.mpr
    ⟨_, Finset.orderEmbOfFin_mem s h x, rfl⟩)).symm


/-! ### Bundled samples

In the pair samples each index carries a bundle of `r` entries (one increasing sequence per
order sort, and the retraction indices).  A finite index set is colored by the type of the
bundles it enumerates, in the variables `Fin m × Fin r`. -/

/-- The bundled palette at arity `m`. -/
abbrev TpColorB (L : Language.{u, u}) (r m : ℕ) : Type u := Set (L.Formula (Fin m × Fin r))

/-- Restriction of a bundled type along an increasing map of positions. -/
def tpResB (r : ℕ) {m m' : ℕ} (f : Fin m' ↪o Fin m) (c : TpColorB L r m) : TpColorB L r m' :=
  {φ | φ.relabel (Prod.map f id) ∈ c}

theorem tpResB_tpCode {M : Type u} [L.Structure M] {r m m' : ℕ} (f : Fin m' ↪o Fin m)
    (v : Fin m × Fin r → M) : tpResB r f (tpCode (L := L) v) = tpCode (v ∘ Prod.map f id) := by
  ext φ
  exact Formula.realize_relabel

/-- The bundles of an increasing enumeration. -/
def bundleOf {α : Type u} [LinearOrder α] {M : Type u} {r : ℕ} (base : α → Fin r → M) {m : ℕ}
    (s : Finset α) (h : s.card = m) : Fin m × Fin r → M :=
  fun p => base (s.orderEmbOfFin h p.1) p.2

/-- Bundled samples: every sort sequence of the bundle is injective. -/
def TpSampleB (P : ∀ (M : Type u) [L.Structure M], Prop) (r : ℕ)
    (S : ColorSample (TpColorB L r)) : Prop :=
  ∃ (M : Type u) (_ : L.Structure M), P M ∧ ∃ base : S.α → Fin r → M,
    (∀ i, Function.Injective fun a => base a i) ∧
    ∀ (m : ℕ) (s : Finset S.α) (h : s.card = m), S.col m s = tpCode (bundleOf base s h)


theorem tpSampleB_compat {P : ∀ (M : Type u) [L.Structure M], Prop} {r : ℕ}
    (S : ColorSample (TpColorB L r)) (hS : TpSampleB P r S) {m m' : ℕ}
    (f : Fin m' ↪o Fin m) (s : Finset S.α) (hs : s.card = m) :
    S.col m' (Finset.univ.map (f.trans (s.orderEmbOfFin hs)).toEmbedding) =
      tpResB r f (S.col m s) := by
  obtain ⟨M, inst, hP, base, hinj, hcol⟩ := hS
  have hc : (Finset.univ.map (f.trans (s.orderEmbOfFin hs)).toEmbedding).card = m' := by simp
  rw [hcol m' _ hc, hcol m s hs, tpResB_tpCode]
  have : (Finset.univ.map (f.trans (s.orderEmbOfFin hs)).toEmbedding).orderEmbOfFin hc =
      f.trans (s.orderEmbOfFin hs) :=
    (Finset.orderEmbOfFin_unique' hc (fun x => Finset.mem_map.mpr
      ⟨x, Finset.mem_univ _, rfl⟩)).symm
  unfold bundleOf
  rw [this]
  rfl


theorem tpSampleB_mono {P Q : ∀ (M : Type u) [L.Structure M], Prop} {r : ℕ}
    (hPQ : ∀ (M : Type u) [L.Structure M], P M → Q M) {S : ColorSample (TpColorB L r)}
    (hS : TpSampleB P r S) : TpSampleB Q r S := by
  obtain ⟨M, inst, hP, base, hinj, hcol⟩ := hS
  exact ⟨M, inst, hPQ M hP, base, hinj, hcol⟩

/-- Bundled samples whose ambient structure meets a demand `sat` at least the sample size
(the order saturation of the ambient chart orders). -/
def TpSampleD (P : ∀ (M : Type u) [L.Structure M], Prop)
    (sat : ∀ (M : Type u) [L.Structure M], Cardinal.{u}) (r : ℕ)
    (S : ColorSample (TpColorB L r)) : Prop :=
  TpSampleB (fun M _ => P M ∧ #S.α ≤ sat M) r S


end Hull83
end AEC
