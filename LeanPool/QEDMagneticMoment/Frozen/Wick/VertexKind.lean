/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

@[expose] public section

namespace QED.Wick

/-- (V₀) The interaction vertices of spinor electrodynamics with counterterms, (62.2)–(62.3)
(decision D-19): `gauge` is `e Ψ_bar slash(A) Ψ`; `gaugeCt` is `(Z₁ - 1) e Ψ_bar slash(A) Ψ`;
`fermionCt` is
`i (Z₂ - 1) Ψ_bar ∂_slash Ψ - (Z_m - 1) m Ψ_bar Ψ`; and `photonCt` is `-¼ (Z₃ - 1) F^{μν} F_{μν}`.
-/
inductive VertexKind where
  | gauge
  | gaugeCt
  | fermionCt
  | photonCt
  deriving DecidableEq

end QED.Wick

end
