/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
# The condition-(C) extension step over designated sorts (Theorem 9.6, text.md:163-169)

Generic in a working scheme `W`. A family of parameters `pJ : P → Occurrence J` exhausts the
occurrences of `J` at a set `𝒱` of designated vertices (for a cube, the proper faces), and
`pK : P → Occurrence Kf` is a candidate image of it. Condition (C) for bounded lists `d` in `J`
and `d'` in `Kf` says that `(d, u)` and `(d', pK u)` have equal diagrams for every bounded
parameter list `u`. The step extends `d` by an arbitrary bounded list, after enlarging `Kf` at the
same level.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Condition (C)** (text.md:165): the lists `d` in `J` and `d'` in `Kf` have equal diagrams
jointly with every bounded list of parameters and its candidate image. -/
def DesignatedC {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (J Kf : W.Object μ hμ)
    {P : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)) {α : Type u}
    (d : α → Occurrence K S (W.asSystem hμ J))
    (d' : α → Occurrence K S (W.asSystem hμ Kf)) : Prop :=
  ∀ {β : Type u} (u : β → P), #β < μ →
    W.DiagramEq (X := J) (Y := Kf) (Sum.elim d (fun i => pJ (u i)))
      (Sum.elim d' (fun i => pK (u i)))

/-- **The extension step for condition (C), at one level** (text.md:167-169). If `(d, d')`
satisfies (C) and `c` is a bounded list of `J`, there are a same-level extension `k : Kf → K'`
and a list `c'` of `K'` such that `(d ⊕ c, k d' ⊕ c')` satisfies (C) for the candidate images
composed with `k`. The parameters `pJ` exhaust the occurrences of `J` at the designated
vertices `𝒱`. -/
def DesignatedStepAt {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (𝒱 : Set S.Vertex) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) : Prop :=
  ∀ (J Kf : W.Object μ hμ) {P : Type u}
    (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)),
    (∀ p, (pJ p).1 ∈ 𝒱) →
    (∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o) →
    ∀ {α γ : Type u} (d : α → Occurrence K S (W.asSystem hμ J))
      (d' : α → Occurrence K S (W.asSystem hμ Kf))
      (c : γ → Occurrence K S (W.asSystem hμ J)), #α < μ → #γ < μ →
      DesignatedC W J Kf pJ pK d d' →
      ∃ (K' : W.Object μ hμ)
        (k : SystemArrow K S (W.asSystem hμ Kf) (W.asSystem hμ K'))
        (c' : γ → Occurrence K S (W.asSystem hμ K')),
        W.permitted (X := Kf) (Y := K') k ∧
        DesignatedC W J K' pJ (fun p => k.mapOcc (pK p)) (Sum.elim d c)
          (Sum.elim (fun i => k.mapOcc (d' i)) c')

end
end AEC
