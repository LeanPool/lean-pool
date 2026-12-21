/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3RetIso
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3RetTransport
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c) successor stage: over a branch world C receiving an arrow from X⁻ (taking f to f_η), a
  return isomorphism X⁻ ≃ C taking f to f_η, and the minus and plus extensions transported along
  it: children of C with opposite comparisons to f_η and the given identification of their proper
  upper vertices.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η.
  Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in
  the working scheme is implemented by an isomorphism. Transport the minus and plus extensions
  along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1}
  over C_η, with opposite comparisons to f_η and with the given identification between their proper
  upper vertices."; 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists:
  categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along
  that identification."
- note: assembly proved (Dec 15) from `infra_12_3_ret_iso` (return isomorphism) and
  `infra_12_3_ret_transport` (transport of the children). REPAIR OF STUB DECOMPOSITION (Dec 15,
  restated): now takes the working scheme W, its package and the G_L base Gb of
  `infra_12_3_up_scale` (the return isomorphism is homogeneity in that scheme, 4708), and asks the
  level µ to be eligible for W; its use in `infra_12_3_act_upper` passes them. Originally a piece
  of `infra_12_3_act_upper` (split (a)–(h) of its file note). The reference step R_i → R_{i+1}
  (4706) is the minus child of this transport over R_i, so it needs no separate node.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_return (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (_hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (_hL : Admissible m L)
    (_hQ : Q ⊆ L) (_hup : UpwardClosed L Q)
    (W : WorkingScheme K (glShape m)) (_hpack : IsWorkingPackage W) (Gb : GLSchemeBase W D m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, μ ∈ W.eligible →
      ∀ {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D), X.UniformAt μ →
        ∀ (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f),
          #α < μ → ReturnTransport D SD Q μ PX f ch0 := by
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨Set.univ, hUniv, fun μ _ hμ α β X PX hX f ch0 hα C PC hC g hg => ?_⟩
  obtain ⟨ψ, hψb, hψf⟩ := infra_12_3_ret_iso hD hls0 W Gb hμ PX PC hX hC g hg f hα
  exact infra_12_3_ret_transport K hD hls0 SD (W.eligible_infinite μ hμ) hC f ch0 g ψ hψb hψf

end
end AEC
