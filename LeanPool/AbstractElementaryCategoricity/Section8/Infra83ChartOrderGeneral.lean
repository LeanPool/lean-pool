/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import Mathlib.Tactic.FinCases

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: in an expanded sample the chart orders are linear orders on the chart sorts.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The chart sorts of the evaluation (3346 "sorts for the orders and charts"): kind `0` is the
chart `J`, kind `1` the chart `Z`, kind `2` the `W` part of the chart `J + W`. -/
def SampleLangData83G.InK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x : M) : Prop :=
  Language.Structure.RelMap (D.isChart t) ![x] ∧
    (t = 2 → ¬ Language.Structure.RelMap (D.isChart 0) ![x])

/-- The chart order of kind `t` (3346 "sorts for the orders"). -/
def SampleLangData83G.LtK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x y : M) : Prop :=
  Language.Structure.RelMap (D.chartLt t) ![x, y]

/-- A relation read off an order through an injective map is a strict total order. -/
theorem sto_of_chart {M T : Type u} [LinearOrder T] (c : T → M) (_hc : Function.Injective c)
    (p : M → Prop) (hp : ∀ x, p x → x ∈ Set.range c) (r : M → M → Prop)
    (hr : ∀ a b, r (c a) (c b) ↔ a < b) :
    IsStrictTotalOrder {x : M // p x} (fun a b => r a.val b.val) := by
  classical
  let φ : {x : M // p x} → T := fun x => (hp x.val x.property).choose
  have hφ : ∀ x, c (φ x) = x.val := fun x => (hp x.val x.property).choose_spec
  have key : ∀ a b : {x : M // p x}, r a.val b.val ↔ φ a < φ b := fun a b => by
    rw [← hr, hφ, hφ]
  have inj : Function.Injective φ := fun a b h => Subtype.ext (by rw [← hφ a, ← hφ b, h])
  exact { trichotomous := fun a b h1 h2 => inj (le_antisymm
            (not_lt.1 fun h => h2 ((key b a).2 h)) (not_lt.1 fun h => h1 ((key a b).2 h)))
          irrefl := fun a h => lt_irrefl _ ((key a a).1 h)
          trans := fun a b d h1 h2 => (key a d).2 (((key a b).1 h1).trans ((key b d).1 h2)) }

/-- English (Lemma 8.3 proof, 3346): "Expand a sample by sorts for the orders and charts". In an
admissible structure (an expanded sample, `SL.expands`) each chart order is a strict linear order
on its chart sort: the chart sorts are the images of `J`, `Z` and `J + W` with their orders
(`SampleLangData83G.Expands`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first leaf of the evaluation template
(`infra_83_eval_template_general`); the chart orders `J_H, Z_H, W_H` are read off these sorts. -/
theorem infra_83_chart_order_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (M : Type u) [SL.L.Structure M] (hM : SL.Adm M) (t : Fin 3) :
    IsStrictTotalOrder {x : M // SL.InK t x} (fun a b => SL.LtK t a.val b.val) := by
  obtain ⟨μ, -, Sm, occ, -, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, -, c0, c1, c2, l0, l1,
    l2, -⟩, -⟩ :=
    SL.expands M hM
  fin_cases t
  · exact sto_of_chart cJ iJ _ (fun x hx => (c0 x).1 hx.1) _ l0
  · exact sto_of_chart cZ iZ _ (fun x hx => (c1 x).1 hx.1) _ l1
  · exact sto_of_chart cL iL _ (fun x hx => (c2 x).1 hx.1) _ l2

end
end AEC
