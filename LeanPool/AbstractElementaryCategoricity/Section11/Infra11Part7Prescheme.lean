/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode
public import LeanPool.AbstractElementaryCategoricity.Section11.GLPreScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Comp
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Coherence

/-!
- result: Proposition 11.7, object and arrow construction (Stage B1)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "The structural conditions are Lemma 11.5. ... By the assumed categoricity, every
  object at an input level is isomorphic to its presentation."
-/

@[expose] public section

namespace AEC
section

universe u
open FirstOrder Cardinal

theorem infra_11_7_prescheme (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u}) (hT : EligibleSubclass E T)
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ P : GLPreScheme D n L, EligibleSubclass T P.eligible := by
  obtain ⟨a, ha⟩ := GLObjectCode.exists_objects hD hD0 hls hL
  obtain ⟨b, hb⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨c, hc⟩ := infra_11_5_coherence K D hD hls hL
  let cutoff := a ⊔ b ⊔ c ⊔ ℵ₀
  let U := eligibleTail T cutoff
  have hU : EligibleSubclass T U :=
    (show EligibleSubclass T T from ⟨Set.Subset.rfl, hT.2⟩).tail cutoff
  have hinf (μ) (hμ : μ ∈ U) : ℵ₀ ≤ μ := le_sup_right.trans hμ.2
  have hab (μ) (hμ : μ ∈ U) : a ≤ μ ∧ b ≤ μ ∧ c ≤ μ := by
    have h := hμ.2
    change a ⊔ b ⊔ c ⊔ ℵ₀ ≤ μ at h
    simp only [sup_le_iff] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  choose Obj face point hnonempty hface hrealize using
    fun μ (hμ : μ ∈ U) => ha μ (hab μ hμ).1 (hinf μ hμ) (hcat μ hμ.1)
  exact ⟨{
    eligible := U
    eligible_unbounded := hU.2.1
    eligible_infinite := hinf
    Object := Obj
    face := fun {μ} hμ => face μ hμ
    point := fun {μ} hμ => point μ hμ
    nonempty := hnonempty
    uniform := fun {μ} hμ X => (hface μ hμ X).1
    vertex_card := fun {μ} hμ X => (hface μ hμ X).2
    realize := hrealize
    composition := fun μ hμ => hb μ (hab μ hμ).2.1
    coherence := fun μ hμ => hc μ (hab μ hμ).2.2 }, hU⟩

end
end AEC
