/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledSystem
import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part6Rank

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: the tiled orders present objects of G_L at µ.
- excerpt: 4406 'Let I_s be the indicated suborder and set X_s = E(I_s) ... All I_s have size µ,
  since they contain all buffers. The models have size µ and are strongly included according to
  their labels. ... coherence gives the required strong inclusion of M_0.'; 4408 'Choose a relative
  basis H_s of P(X_s) over the union of its proper lower P-sets for every active s. We first prove
  that the indexed family of these choices is independent ... This proves the decomposition without
  first assuming the system axioms.'; 4410 'Theorem 10.5 preserves and reflects the independence
  relation.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in
  `Proposition116Clauses.lean`, not a repair.
- note: INTERPRETATION (Dec 15): the threshold µ₀ also covers the fixed-diagram bound, so the tiled
  roots carry ∆ (aec.tex 4388 "Choose a fixed initial order carrying the whole enumeration of M₀";
  4015).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Every tiled datum at a sufficiently large `µ` presents a pointed system uniform at `µ`. -/
theorem infra_11_6_presents (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Presents T n L μ := by
  /- aec.tex 4406-4410, via `TiledSystem.lean`: the vertices `X_s = E(I_s)` with their
     intrinsic point matroids (Theorem 10.5), the pieces `H_s` chosen as bases over the relative
     spans before any system is assembled, joint independence and disjointness by the finite move
     (`TiledSys.transfer`), spanning by induction on labels, and uniform rank from
     `infra_11_6_rank` applied to the assembled presentation. -/
  intro T
  obtain ⟨μr, hr⟩ := infra_11_6_rank K D hD hD0 hls0 hL T
  -- INTERPRETATION (Dec 15): the threshold also covers the stable-diagram bound of the fixed
  -- diagram ∆ (aec.tex 4015 "a sufficiently large well-ordered presentation").
  refine ⟨max (max μr D.diagramBound) (max D.lam0 #T.J₀), ?_⟩
  intro μ hμ hinf σ d hd
  obtain ⟨hμrb, hμ'⟩ := max_le_iff.mp hμ
  obtain ⟨hμr, hbig⟩ := max_le_iff.mp hμrb
  obtain ⟨hlam, hJ⟩ := max_le_iff.mp hμ'
  let X := TiledSys.tsys d hD hls0 hL μ
  let PX : X.IsPointed D := TiledSys.tsysP d hD hls0 hL hd hinf hbig
  let pres : TiledPresentation T d PX := TiledSys.tsysPres d hD hls0 hL hd hinf hbig
  refine ⟨X, PX, ⟨rfl, fun s hs => ?_⟩, TiledSys.tobj_card_eq d hL hd hinf hJ (hls0.trans hlam),
    ⟨pres⟩⟩
  exact hr μ hμr hinf σ d hd X PX ⟨pres⟩ s hs _ (TiledSys.tsys_isRelBasis d hD hls0 hL hd hinf
    hbig s)

end
end AEC
