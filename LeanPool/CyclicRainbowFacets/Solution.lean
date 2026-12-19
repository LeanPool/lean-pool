/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module
public import LeanPool.CyclicRainbowFacets.Defs
public import LeanPool.CyclicRainbowFacets.KSSGeom
public import LeanPool.CyclicRainbowFacets.KSSCnt
public import LeanPool.CyclicRainbowFacets.KSSMain
/-! # Unique rainbow facets of cyclic polytopes -/

@[expose] public section

namespace KSS2301

/-- Conjecture 5.2 of Kaiser, Stehlík and Škrekovski holds: geometric cyclic facets satisfy Gale's
evenness criterion (`gale_of_cyclic`), the combinatorial theorem `main_comb` produces a colouring
whose only rainbow Gale facets are `τ` and `σ`, and a permutation of the palette makes it a Sperner
labelling for the prescribed enumeration `v` of `τ`. -/
theorem cyclicSperner : CyclicSpernerConjecture := by
  intro d n hd hn t ht τ σ hτ hσ hne v hv himg
  have gτ := gale_of_isGaleFacet τ (gale_of_cyclic (d + 1) (by omega) t ht τ hτ)
  have gσ := gale_of_isGaleFacet σ (gale_of_cyclic (d + 1) (by omega) t ht σ hσ)
  have hne' : τ.map Fin.valEmbedding ≠ σ.map Fin.valEmbedding :=
    fun h => hne (Finset.map_injective _ h).symm
  obtain ⟨c, hlt, hRτ, hRσ, huniq⟩ := main_comb n (d + 1) _ _ gτ gσ hne'
  have hmem : ∀ (F : Finset (Fin n)) (i : Fin n), i ∈ F →
      (i : ℕ) ∈ F.map Fin.valEmbedding := by
    intro F i hi
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨col', hcol'⟩ : ∃ col' : Fin n → Fin (d + 1), ∀ i, (col' i : ℕ) = c i :=
    ⟨fun i => ⟨c i, hlt i i.isLt⟩, fun _ => rfl⟩
  have hvτ : ∀ k, v k ∈ τ := by
    intro k
    rw [← himg]
    exact Finset.mem_image_of_mem v (Finset.mem_univ k)
  have hinj : Function.Injective (fun k => col' (v k)) := by
    intro a b hab
    apply hv
    apply Fin.ext
    apply hRτ _ (hmem τ _ (hvτ a)) _ (hmem τ _ (hvτ b))
    rw [← hcol', ← hcol']
    exact congrArg Fin.val hab
  have hbij : Function.Bijective (fun k => col' (v k)) :=
    Finite.injective_iff_bijective.mp hinj
  refine ⟨fun i => (Equiv.ofBijective _ hbij).symm (col' i), ?_, ?_, ?_⟩
  · intro k
    exact (Equiv.ofBijective _ hbij).symm_apply_apply k
  · refine ⟨hσ.1, ?_⟩
    intro x hx y hy hxy
    have h1 : col' x = col' y := (Equiv.ofBijective _ hbij).symm.injective hxy
    apply Fin.ext
    apply hRσ _ (hmem σ _ hx) _ (hmem σ _ hy)
    rw [← hcol', ← hcol', h1]
  · intro ρ hρ hρτ hρσ hrb
    have gρ := gale_of_isGaleFacet ρ (gale_of_cyclic (d + 1) (by omega) t ht ρ hρ)
    have hRρ : Rb c (ρ.map Fin.valEmbedding) := by
      intro x hx y hy hxy
      rw [Finset.mem_map] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have h1 : col' i = col' j := Fin.ext (by rw [hcol', hcol']; exact hxy)
      have h2 : i = j := hrb.2 hi hj (by
        change (Equiv.ofBijective _ hbij).symm (col' i) = (Equiv.ofBijective _ hbij).symm (col' j)
        rw [h1])
      rw [h2]
    rcases huniq _ gρ hRρ with h | h
    · exact hρτ (Finset.map_injective _ h)
    · exact hρσ (Finset.map_injective _ h)

/-- Conjecture 5.2 is true. -/
def answer : Bool := true

theorem main_target :
    if answer then CyclicSpernerConjecture else ¬ CyclicSpernerConjecture := by
  change if true = true then CyclicSpernerConjecture else ¬ CyclicSpernerConjecture
  simp only [ite_true]
  exact cyclicSperner

end KSS2301

end
