/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections, using the increasing identifications of finite index sets.
- excerpt: For the finite subsets s of any ordinal I, take a tagged copy of the top vertex of
  $ J_{|s|}. $ If s ⊆ t, use the top component of $ e_{|t|,u} $ followed by the inclusion of that
  face into the top, where u records the positions of s in the increasing list of t. The preceding
  commutation gives a directed system of strong maps. All its roots are copies of the same actual
  $ J_{0}, $ and no vertex has more P-points than that root.
- note: the interface between the cube construction and the colimit in the proof of Theorem 10.9.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The coherent finite systems of Theorem 10.9** (text.md 152–158), read at the top vertices.

`obj n` is the top vertex of the chosen `J_n ∈ C_n`, a pointed model. A strictly increasing
`u : Fin m ↪o Fin n` records the positions of an `m`-element face among `n` axes; `map u` is the top
component of `e_{n,u} : J_m ≅ P_u J_n` followed by the inclusion of that face into the top.

* `map_trans`: the maps `e_{n,s}` commute with all further face projections.
* `map_refl`: the full face map is the identity.
* `points`: the P-points of the top of `J_n` are those of its root (the empty face, a copy of
  `J_0`).
* `marks`: the marks of a two-axis object are distinct. The mark of `J_1` is sent by the two faces
  of `J_2` to its old and its new mark. -/
structure PointedFaceSystem (K : AbstractElementaryClass.{u}) (D : MinimalData K) where
  /-- The pointed model at each finite dimension of the face system. -/
  obj : ℕ → PointedModel K D
  /-- The map of pointed models corresponding to an inclusion of finite ordinal coordinate sets. -/
  map : ∀ {m n : ℕ}, (Fin m ↪o Fin n) →
    Language.Embedding K.τ (obj m).M.carrier (obj n).M.carrier
  strong : ∀ {m n : ℕ} (u : Fin m ↪o Fin n), K.Strong (map u)
  map_copy : ∀ {m n : ℕ} (u : Fin m ↪o Fin n), (map u).comp (obj m).copy = (obj n).copy
  map_refl : ∀ (n : ℕ) (u : Fin n ↪o Fin n) (x : (obj n).M.carrier), map u x = x
  map_trans : ∀ {l m n : ℕ} (u : Fin l ↪o Fin m) (v : Fin m ↪o Fin n)
    (x : (obj l).M.carrier), map (u.trans v) x = map v (map u x)
  points : ∀ (n : ℕ) (u : Fin 0 ↪o Fin n) (y : (obj n).M.carrier),
    InPointSet D (obj n).M (obj n).copy y → ∃ x, map u x = y
  marks : ∃ x : (obj 1).M.carrier, ∀ u v : Fin 1 ↪o Fin 2, u ≠ v → map u x ≠ map v x

end
end AEC
