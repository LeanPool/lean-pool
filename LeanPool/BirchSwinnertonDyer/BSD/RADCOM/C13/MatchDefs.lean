/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.MixedDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Mask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Defs

/-! # Matched translations of pencils on mixed domains -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Match
open Sheet

variable {T : Tower} {W : Coh} {α I : Type}

/-- Conditions on marker set `m`, auxiliary set `u` and width matrix `D`: disjointness, colour `.E`,
and `D` vanishing on `m`. -/
structure Frame (m u : Finset ℕ) (D : HMat ℕ) : Prop where
  disjoint : Disjoint m u
  color (i) : i ∈ m ∪ u → color i = .E
  width : D.Width (m ∪ u)
  marker : D.onSet m = 0
  markerless : m = ∅ → D = 0

/-- Hypotheses on a pencil with variables `m ∪ u`: mixed domain, `Bun`, and rank growing as `c * q ^
m.card` on the marker diagonal. -/
structure Input (m u : Finset ℕ) (F : Pen T W.C) : Prop extends F.Ex where
  supp : F.supp = m ∪ u
  dom : F.dom = mixedDom m u 0
  bun : F.Bun
  rank : ∃ c : ℝ, ∀ q : ℚ, 0 < q →
    W.r (F.obj (q • HMat.diagId m)) = c * (q : ℝ)^m.card

/-- The shadow at place `v` of height `h` of the arrow `M Q` from `F.obj Q` to `F.obj (Q + D)`. -/
abbrev shadow (F : Pen T W.C) (D : HMat ℕ) (M : HMat ℕ → W.G.Arr)
    (v : W.Place) (h : ℝ) (Q : HMat ℕ) : W.C.Arr :=
  v.shadow h (F.obj Q) (F.obj (Q + D)) (M Q)

/-- The arrows `M i Q` from `F i` at `Q` to `Q + D` are spectral isomorphisms at the places `v` and
natural in the pencil morphisms. -/
structure Matches (m u : Finset ℕ) (D : HMat ℕ)
    (v : α → W.Place) (p : W.IsoSatParams)
    (F : I → Pen T W.C) (M : I → HMat ℕ → W.G.Arr) : Prop where
  specIso (i) {Q} : Q ∈ (F i).dom →
    W.SpecIso v ((F i).obj Q) ((F i).obj (Q + D)) (M i Q)
  natural (i j) {f Q} :
    Q ∈ (F i).dom →
    (F i).gen.Hom (F j).gen f →
    f Q ∈ p.ga → f (Q + D) ∈ p.ga →
    M j Q ⊚ f Q = f (Q + D) ⊚ M i Q
  natural_red (i j) (k : α) {h f Q} : 0 ≤ h →
    Q ∈ (F i).dom →
    ((F i).red (v k) h).Hom ((F j).red (v k) h) f →
    f Q ∈ p.ca → f (Q + D) ∈ p.ca →
    shadow (F j) D (M j) (v k) h Q ⊚ f Q =
      f (Q + D) ⊚ shadow (F i) D (M i) (v k) h Q
  shift (i j) {d f Q} :
    Q ∈ (F i).dom → Q + d ∈ (F j).dom →
    (F i).gen.Hom ((F j).gen.shift d) f →
    f Q ∈ p.ga → f (Q + D) ∈ p.ga →
    M j (Q + d) ⊚ f Q = f (Q + D) ⊚ M i Q
  shift_red (i j) (k : α) {h d f Q} : 0 ≤ h →
    Q ∈ (F i).dom → Q + d ∈ (F j).dom →
    ((F i).red (v k) h).Hom (((F j).red (v k) h).shift d) f →
    f Q ∈ p.ca → f (Q + D) ∈ p.ca →
    shadow (F j) D (M j) (v k) h (Q + d) ⊚ f Q =
      f (Q + D) ⊚ shadow (F i) D (M i) (v k) h Q
  map (i) {t X Q} : Q ∈ mixedDom m u t → mixedDom m u t ⊆ (F i).dom →
    ((F i).gen.over (mixedDom m u t)).LexCut X →
    X Q ∈ p.gc → X (Q + D) ∈ p.gc →
    (M i Q).map (X Q) = X (Q + D)

/-- Proposition class: for a frame, extended places and suitable input pencils, there exist arrows
`M` satisfying `Matches`. -/
class Service : Prop where
  compare {T : Tower} [T.Laws] {W : Coh} [W.Strict]
    {α I : Type} {m u : Finset ℕ} {D : HMat ℕ} :
    Frame m u D →
    ∀ {v : α → W.Place}, (∀ k, (v k).Extended) → W.IsoSat v →
    ∀ (p : W.IsoSatParams) (F : I → Pen T W.C), (∀ i, Input m u (F i)) →
    ∃ M, Matches m u D v p F M

end OAI.NumberTheory.BSD.RADCOM.C13.Match
