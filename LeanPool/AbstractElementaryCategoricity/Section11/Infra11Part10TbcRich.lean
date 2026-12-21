/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-643
- step: rich extensions of arbitrary systems at categorical levels.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and
  make a rich extension, transporting it over X using categoricity."; 4399 Proposition 11.6(3) "A
  presentation has an extension by an arrow gaining µ independent complementary coordinates at
  every active label simultaneously."; 4388 "let µ be sufficiently large for the pointed
  pregeometry and the no-proper-pair conclusion".
- note: interpretation, not a repair (Dec 8): "present any system ... transporting it over X using
  categoricity": a tiled datum at `µ` (tiles and buffers from Proposition 11.6(4)) presents an
  object `P` of `G_L` at `µ` (Proposition 11.6); `G_L` categoricity gives a vertex-bijective arrow
  `X → P`, so `X` itself (with its own pieces) is presented by the same tiled datum; Proposition
  11.6(3), which holds for any chosen old pieces (4420 "The preceding arrow assertion allows any
  old pieces to extend"), gives the rich extension of `X`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- At sufficiently large levels where `G_L` is categorical, every system has a rich extension. -/
theorem infra_11_10_tbc_rich (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ → GLCategoricalAt D n L μ →
      RichExtensionsAt D n L μ := by
  obtain ⟨T, μ0, hcl, -⟩ := proposition_11_6 K D hD hD0 hls0 hL
  refine ⟨μ0, fun μ hμ h0 hcat X PX hX => ?_⟩
  obtain ⟨hpres, -, hrich, hstrips⟩ := hcl μ hμ h0
  -- A tiled datum at `µ`: every tile and buffer a dense endpoint-free order of size `µ`.
  obtain ⟨Tl, inst, hd, hmin, hmax, hcard, -⟩ := hstrips
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨f, hf⟩
  let d : TiledOrders T.J₀ σ := ⟨fun _ => Tl, fun _ => Tl, fun _ => inst, fun _ => inst⟩
  have hdμ : d.IsAt μ := ⟨fun _ => ⟨hd, hmin, hmax, hcard⟩, fun _ => ⟨hd, hmin, hmax, hcard⟩⟩
  -- "present any system": the presentation `P` is an object of `G_L` at `µ`.
  obtain ⟨P, PP, hP, -, ⟨pP⟩⟩ := hpres σ d hdμ
  -- "transporting it over X using categoricity": a vertex-bijective arrow `X → P`.
  obtain ⟨φ, hφ⟩ := hcat X P PX PP hX hP
  let e : ∀ s, (X.vertex s).carrier ≃[K.τ] (P.vertex s).carrier := fun s =>
    { Equiv.ofBijective (φ.onVertex s) (hφ s) with
      map_fun' := fun g x => (φ.onVertex s).map_fun g x
      map_rel' := fun r x => (φ.onVertex s).map_rel r x }
  let pX : TiledPresentation T d PX :=
    { iso := fun s => (pP.iso s).comp (e s)
      comm := by
        intro s t h x
        have hc := DFunLike.congr_fun (φ.comm h) x
        simp only [Language.Embedding.comp_apply] at hc
        change pP.iso t (φ.onVertex t (X.le h x)) = T.E.map (d.incl h) (pP.iso s (φ.onVertex s x))
        rw [hc, pP.comm]
      pointed := by
        intro s a
        have hc := DFunLike.congr_fun (φ.pointed s) a
        simp only [Language.Embedding.comp_apply] at hc
        change pP.iso s (φ.onVertex s (PX.copy s a)) = _
        rw [hc, pP.pointed] }
  -- Proposition 11.6(3) for the presentation `X` (any old pieces).
  obtain ⟨d', -, Y, PY, -, g, -, hY, hg, hgr, -⟩ := hrich σ d hdμ X PX pX
  exact ⟨Y, PY, g, hY, hg, hgr⟩

end
end AEC
