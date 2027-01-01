/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cert

/-! # Certificates for activation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Hop
open Wind

variable {ι : Type} [Fintype ι]

open scoped Classical in
/-- Diagonal edge matches with Y reuse subject to a mass bound; `K`
picks the activated sub-sector on X in each match. -/
structure Cert (A : Problem ι) where
  /-- The real parameter `q` of the certificate. -/
  q : ℝ
  /-- The real parameter `δ` of the certificate. -/
  δ : ℝ
  /-- The finite type indexing the diagonal edge matches. -/
  I : Type
  [finite : Finite I]
  /-- The `x` input of each match. -/
  x : I → A.X
  /-- The `y` input of each match, which may be reused subject to a mass bound. -/
  y : I → A.Y
  /-- The `z` index of each match. -/
  z : I → A.Z
  /-- The activated sub-sector on `X` picked in each match. -/
  K : I → Sector ι

open scoped Classical in
attribute [instance] Cert.finite

variable {A : Problem ι}

open scoped Classical in
/-- The claim `(1 - 10^4 * C.q) * Real.log 2 * ∑ᶠ i, (C.K i).mass` of the certificate `C`. -/
def Cert.claim (C : Cert A) : ℝ :=
  (1 - 10^4 * C.q) * Real.log 2 * ∑ᶠ i, (C.K i).mass

open scoped Classical in
/-- The proposition that the certificate `C` has `0 < δ ≤ q ≤ 1/10^6`, range bounds, matching and
diagonal edge conditions, containment of sectors and a mixing condition. -/
structure Cert.Valid (C : Cert A) (M : ℝ) : Prop where
  δ_pos : 0 < C.δ
  δ_le : C.δ ≤ C.q
  q_le : C.q ≤ 1 / 10^6
  range : A.Range ((1-C.q)*C.δ) ((1+C.q)*C.δ)
  match_edge (i) : A.edge (C.x i) (C.y i) (C.z i)
  diagonal (i j y) : A.edge (C.x i) y (C.z j) → i = j ∧ C.y i = y
  subset (i) : C.K i ≤ A.sx (C.x i)
  mix (i) : ∀ u ∈ C.K i, ∀ v ∈ A.sy (C.y i),
    (1-C.δ) • u + C.δ • v ∈ interior (A.sz (C.z i) : Set (Slope ι))
  load (y) : M * (∑ᶠ i : {i // C.y i = y}, (C.K i.val).mass) ≤ C.q * (A.sy y).mass / C.δ

open scoped Classical in
/-- Scalar activation certificate (units and multiplicity as for ACT). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ C : Cert A, C.Valid M ∧ claim ≤ C.claim

end Hop
end OAI.NumberTheory.EllipticRank.Apex
