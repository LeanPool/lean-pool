/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9CubeLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainPoints
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainAxis

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:492-494
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ ...
- note: the marked constructions `C_n` at `λ` (`CubeLevel`), read off the named chain
  (`NamedChainAt`). Each field is proved from the chain:
  * `extend`: Theorem 9.8 at `λ` (`NamedChainAt.extend`);
  * `restrict`: Theorem 9.3, retained axes (`infra_9_3_retained_objects`);
  * `rootCopy`: the named copy of `M₀`, carried along the lower layers (`rootCopyAt`);
  * `points`: the induction on `n` (`NamedChainAt.points`);
  * `axis_mark`, `axis_distinct`: the nonalgebraic component (`chain_axis`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace NamedChainAt

variable [CategoricalUnbounded K] {D : MinimalData K} {lam : Cardinal.{u}}

/-- **The marked constructions at `λ`, read off the named chain (Theorem 10.9).** -/
def toCubeLevel (N : NamedChainAt K D lam) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    CubeLevel K D lam where
  Obj := N.Obj
  faces X := N.faces X
  nonempty n := (N.ch.marked n).nonempty lam (N.mem n)
  card_top := card_top (N := N)
  Kind := N.ch.Kind
  idx X := N.idx X
  occ X i := N.occ X i
  kind X i := N.kind X i
  mark_ext := mark_ext (N := N)
  extend := extend (N := N)
  restrict X u := by
    obtain ⟨_, Y, ι, h1, h2⟩ := infra_9_3_retained_objects N.ch u X
    exact ⟨Y, ι, h1, h2⟩
  nameKind a := Sum.inl (N.nameLabel a)
  rootCopy X := N.rootCopyAt _ X
  rootCopy_strong X := N.rootCopyAt_strong _ X
  rootCopy_delta X := N.rootCopyAt_delta _ X
  rootCopy_mark X a := by
    obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark _ X a
    exact ⟨i, hk, congrArg CubeScheme.occOf hd⟩
  points X := N.points hD hls0 _ X
  axisKind := N.axisKind
  axis_mark := N.axis_mark
  axis_distinct := axis_distinct (N := N)

end NamedChainAt

end
end AEC
