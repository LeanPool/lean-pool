/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
# Hole tip `infra_14_2_su_union` (Lemma 14.2, the limit of the countable closure)

aec.tex 5312 (Lemma 14.2, proof): "Take the unions of the chosen models through the countable
process. Coherence makes all successive and vertex inclusions strong, and the AEC chain axioms
give strong limit models U_{t,-} ≤_K X_{t,-} and U_{t,+} ≤_K X_{t,+}."

One vertex at a time: an increasing `ω`-sequence of strong submodels of `M` (increasing as
subsets of `M`) has a strong union in `M` whose image is the union of the images.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finitely many sets of size at most an infinite `χ` have a sigma of size at most `χ`. -/
theorem su_card_sigma {ι : Type} [Finite ι] {β : ι → Type u} (S : ∀ j, Set (β j))
    {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) (h : ∀ j, #(S j) ≤ χ) : #(Σ j, S j) ≤ χ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have h1 : Cardinal.lift.{u} #ι ≤ χ :=
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite ι)).le.trans hχ
  have h2 : iSup (fun j => #(S j)) ≤ χ := ciSup_le' h
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hχ).le

/-- Two sets of size at most an infinite `χ` have a union of size at most `χ`. -/
theorem su_card_union {α : Type u} {a b : Set α} {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ)
    (ha : #a ≤ χ) (hb : #b ≤ χ) : #(↥(a ∪ b)) ≤ χ :=
  (mk_union_le a b).trans ((add_le_add ha hb).trans (add_eq_self hχ).le)

theorem infra_14_2_su_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
    (N : ℕ → Model K.τ) (f : ∀ k, Language.Embedding K.τ (N k).carrier M.carrier)
    (hf : ∀ k, K.Strong (f k))
    (hmono : ∀ k, Set.range (f k) ⊆ Set.range (f (k + 1))) :
    ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ k, Set.range (f k) := by
  classical
  have hNmem : ∀ k, K.Mem (N k) := fun k => K.strong_mem_dom (f k) (hf k)
  have hmono' : ∀ k l, k ≤ l → Set.range (f k) ⊆ Set.range (f l) := by
    intro k l hkl
    induction hkl with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have himg : ∀ k l, k ≤ l → ∀ x, ∃ y, f l y = f k x := fun k l hkl x =>
    hmono' k l hkl ⟨x, rfl⟩
  let step (k l : ℕ) (h : k ≤ l) := factorEmbedding (f k) (f l) (himg k l h)
  let C : OrdinalChain K.τ :=
    { δ := Ordinal.omega0
      nonzero := Ordinal.omega0_ne_zero
      obj := fun i hi => N (natOfOmega i hi)
      map := fun i j hi hj hij => step _ _ (Nat.le_of_lt (natLtOfOrdinalLt hi hj hij)) }
  have hcomp : OrdinalChain.mapCompProp K.τ C := by
    intro i j k hi hj hk hij hjk
    ext x
    apply (f (natOfOmega k hk)).injective
    simp only [C, step, Language.Embedding.comp_apply]
    rw [factorEmbedding_apply, factorEmbedding_apply, factorEmbedding_apply]
  have hstr : ∀ i j (hi : i < C.δ) (hj : j < C.δ) (hij : i < j), K.Strong (C.map i j hi hj hij) :=
    fun i j hi hj hij => strong_factorEmbedding _ _ (hf _) (hf _) _
  obtain ⟨U, hUmem, hUstr⟩ := K.chain_union C hcomp (fun i hi => hNmem _) hstr
  let g (i : Ordinal.{u}) (hi : i < Ordinal.omega0) :
      Language.Embedding K.τ (C.obj i hi).carrier M.carrier := f (natOfOmega i hi)
  have hcompat : ∀ (i j : Ordinal.{u}) (hi : i < Ordinal.omega0) (hj : j < Ordinal.omega0)
      (hij : i < j), (g j hj).comp (C.map i j hi hj hij) = g i hi := by
    intro i j hi hj hij
    simp [g, C, step, factorEmbedding_comp]
  obtain ⟨F, hFS, hF⟩ := K.chain_upper C U M g hcomp (fun i hi => hNmem _) hstr hUstr hM
    (fun i hi => hf _) hcompat
  refine ⟨U.obj, F, hUmem, hFS, ?_⟩
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, hi, y, rfl⟩ := U.covers u
    have h1 := congrArg (fun e => e y) (hF i hi)
    simp only [Language.Embedding.comp_apply] at h1
    exact Set.mem_iUnion.2 ⟨natOfOmega i hi, y, h1.symm⟩
  · intro hx
    obtain ⟨k, y, rfl⟩ := Set.mem_iUnion.1 hx
    have hi : (k : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 k
    have hk : natOfOmega (k : Ordinal.{u}) hi = k := natOfOmega_nat k
    obtain ⟨y', hy'⟩ := himg k (natOfOmega (k : Ordinal.{u}) hi) hk.ge y
    refine ⟨U.incl (k : Ordinal.{u}) hi y', ?_⟩
    have h1 := congrArg (fun e => e y') (hF (k : Ordinal.{u}) hi)
    simp only [Language.Embedding.comp_apply] at h1
    rw [h1]
    exact hy'

end
end AEC
