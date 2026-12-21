/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10SepBridge

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:606-610
- step: At a positive number of axes suppose two finite jointly fresh tuples $ b^{0}, b^{1} $ have
  different types over X.
- excerpt: aec.tex 4488 "At a positive number of axes suppose two finite jointly fresh tuples b^0,
  b^1 have different types over X. Bounded testing gives a bounded tuple f from X such that D(f,
  b^0) ≠ D(f, b^1)."
- note: restated Dec 8 (interpretation, not a repair): bounded testing is Theorem 6.6 in the
  working scheme `G_L` (`GLSchemeBase`), at its sufficiently closed levels; the diagrams are the
  scheme's `D`-diagrams of `f ⌢ b^i`. Different types are pointed types of `G_L` at the level
  (`SamePointedGeometricType`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Bounded testing in `G_L` (Theorem 6.6, aec.tex 2643 "an amalgam over A identifying v_0 and
v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most
g(|v_i| + ℵ₀)"). On a class of sufficiently closed levels of the scheme, different types of two
finite tuples over `X` are told apart by a bounded query `f` from `X`. The supply of levels is
Convention 5.3 (aec.tex 2130 "The input eligible class S must contain a fixed definable unbounded
subclass T closed under suprema of strictly increasing countable sequences"; 2802 "We retain the
eligible-subclass hypothesis of Convention 5.3"). Proof: same-level Theorem 6.6
(`infra_79s_testing_level`, beside `infra_79s_id_testing`) gives an amalgam at `μ`, which is a
common type in `G_L` (`infra_11_10_sep_bridge`). -/
theorem infra_11_10_separating (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (_hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (_hL : Admissible n L) (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5)
    (Gb : GLSchemeBase W D n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
      ∀ μ ∈ T, ∀ hμ : μ ∈ W.eligible, ∃ τ0 : Cardinal.{u}, τ0 < μ ∧
      ∀ (X Y0 Y1 : W.Object μ hμ)
        (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
        (hf0 : W.permitted (X := X) (Y := Y0) sf0)
        (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
        (hf1 : W.permitted (X := X) (Y := Y1) sf1)
        (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1)),
        g0.IsPointed (Gb.P X) (Gb.P Y0) → g1.IsPointed (Gb.P X) (Gb.P Y1) →
        SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0) →
        SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1) →
        ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
          (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
          (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier),
          ¬ SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 →
          ∃ (β : Type u) (f : β → Occurrence K S (W.asSystem hμ X)), #β ≤ τ0 ∧
            ¬ W.DiagramEq (X := Y0) (Y := Y1)
              (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
              (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f) := by
  classical
  obtain ⟨T5, hT5⟩ := hT5
  obtain ⟨tail⟩ := infra_72_testing_tail W hpack T5 hT5
  refine ⟨tail.T, tail.subclass.trans hT5, ?_⟩
  intro μ hμT hμ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  refine ⟨tail.g ℵ₀, (tail.mem hμT).2.2 ℵ₀ le_rfl hμ0, ?_⟩
  intro X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hag0 hag1 k labs hlabs b0 b1 hne
  by_contra hall
  push Not at hall
  apply hne
  have halign : ∀ {idx ι : Type u} (xs : idx ⊕ ι → Occurrence K S (W.asSystem hμ Y0)),
      alignJoint (Equiv.refl idx) xs = xs := by
    intro idx ι xs
    funext t
    rcases t with i | j <;> rfl
  obtain ⟨top, t0, t1, ht0, ht1, hcomm, hid⟩ := infra_79s_testing_level hpack tail hμT
    (asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0))
    (asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) (Equiv.refl _) rfl rfl le_rfl hμ0
    (mk_le_aleph0 (α := ULift.{u} (Fin k)))
    (fun {β} Z hZ => by
      have h := hall β Z hZ
      rw [← halign (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) Z)] at h
      exact h)
  exact infra_11_10_sep_bridge Gb X Y0 Y1 top sf0 sf1 g0 g1 hag0 hag1 t0 t1 ht0 ht1 hcomm
    labs hlabs b0 b1 hid

end
end AEC
