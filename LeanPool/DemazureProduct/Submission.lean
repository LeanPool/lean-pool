/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DemazureProduct.Avoiding321
public import LeanPool.DemazureProduct.SkewShapes.ShapeConstruction
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_shape_σ :
    ∀ {p : LeanPool.DemazureProduct.SkewShapes.LatticePath} {τ : LeanPool.DemazureProduct.AspPerm}
      (hc : p.Compatible τ), τ.χ = 0 → (p.shape τ hc).σ = τ :=
  _root_.LeanPool.DemazureProduct.SkewShapes.LatticePath.shape_σ

public theorem problem_dprod_le_iff_isolated :
    ∀ {τ : LeanPool.DemazureProduct.AspPerm},
      LeanPool.DemazureProduct.is321a τ.func →
        ∀ {β : LeanPool.DemazureProduct.AspPerm},
          β ≤L τ →
            ∀ {α : LeanPool.DemazureProduct.AspPerm},
              α ≤R τ →
                τ.χ = α.χ + β.χ →
                  (α ⋆ β ≤ τ ↔
                    LeanPool.DemazureProduct.ASP321a.isolated
                      (τ.sr α '' LeanPool.DemazureProduct.invSet α.func ∩
                        LeanPool.DemazureProduct.invSet β.func)) :=
  _root_.LeanPool.DemazureProduct.ASP321a.dprod_le_iff_isolated
