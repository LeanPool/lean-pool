/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10Zero
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10Separating
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10Tree
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10OrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10StrongPart
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbcRich

/-!
# Hole tip `infra_11_10_remaining`

Claim 11.10, assembled. Zero axes is `infra_11_10_zero`. At a positive number of axes the claim
is proved in the working scheme `G_L` of Proposition 11.7 (`GLSchemeBase`, aec.tex 4482 "Refine
the levels using Proposition 11.7"): different types are separated by a bounded tuple `f`
(`infra_11_10_separating`, Theorem 6.6 in `G_L`). A tree of extensions then puts `2^ε` images of
`f` into different diagrams over at most `χ` reserved parameters (`infra_11_10_tree`). Lemma 6.1
for the scheme allows only `χ` diagrams (`infra_11_10_orbit_bound`), a contradiction
(`orbitFamily_overflow`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_10_assemble`.

**Restated Dec 8 (interpretation, not a repair).** The positive-axis case is stated for the
scheme `G_L` of Proposition 11.7 (`GLSchemeBase`: `GLSchemeData` without Claim 11.10 itself),
at the levels of an eligible subclass of its levels (aec.tex 4466 "at all sufficiently closed
uniform levels µ"), with the first assertion of Theorem 11.9 for the present shape as hypothesis
(4553 "a fixed shape L whose first assertion has now been established"; 4500 "The first assertion
for the present shape extends these maps"). Zero axes are the base change of Proposition 10.7 at
its levels. -/
theorem infra_11_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    (∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      ∀ μ ∈ T, GLCategoricalAt D n L μ → n = 0 → FreshUniqueness K D (n := n) (L := L) μ) ∧
    ∀ (S : SystemShape.{u}) (W : WorkingScheme K S), IsWorkingPackage W →
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) →
      ∀ _Gb : GLSchemeBase W D n L, n ≠ 0 →
      ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
        ∀ μ ∈ T, GLCategoricalAt D n L μ → ClassifyExtend D n L μ →
          ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ →
          FreshUniqueness K D (n := n) (L := L) μ := by
  refine ⟨infra_11_10_zero K D hD hD0 hls0 hL, fun S W hpack hT5 Gb hn => ?_⟩
  classical
  obtain ⟨Pd⟩ := hpack.presentations.exists_data
  obtain ⟨T1, hT1, hsep⟩ := infra_11_10_separating K W hpack D hD hL hT5 Gb
  obtain ⟨μ0, hμ0⟩ := infra_11_10_tbc_rich K D hD hD0 hls0 hL
  have hT2 := hT1.tail (max (max (Order.succ ℵ₀) (Order.succ #(Σ v, Pd.fs.Lab v))) μ0)
  refine ⟨_, (infra_11_10_strong_part hT2).trans hT2, ?_⟩
  rintro μ ⟨⟨hμT1, hμlo'⟩, hSL⟩ hcat hext hamal0
  have hμlo := (le_max_left _ _).trans hμlo'
  have hμ : μ ∈ W.eligible := hT1.1 hμT1
  have hμω : ℵ₀ < μ := Order.succ_le_iff.mp ((le_max_left _ _).trans hμlo)
  have hlabμ : #(Σ v, Pd.fs.Lab v) < μ := Order.succ_le_iff.mp ((le_max_right _ _).trans hμlo)
  obtain ⟨τ0, hτ0, hsepμ⟩ := hsep μ hμT1 hμ
  intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0X f1X hf0X hf1X k labs hlabs b0X b1X hfr0X hfr1X
  by_contra hsameX
  -- the systems are isomorphic to faces of objects of `G_L` (aec.tex 4332; 4428 "every object at an
  -- input level is isomorphic to its presentation"), the arrows are scheme arrows (4338)
  obtain ⟨Xw, φX, hφXp, hφXb, hφXo⟩ := Gb.realize μ hμ X PX hX
  obtain ⟨Y0w, φ0, hφ0p, hφ0b, hφ0o⟩ := Gb.realize μ hμ Y0 P0 hY0
  obtain ⟨Y1w, φ1, hφ1p, hφ1b, hφ1o⟩ := Gb.realize μ hμ Y1 P1 hY1
  obtain ⟨f0, hc0⟩ := f0X.exists_conj φX hφXb hφXo φ0
  obtain ⟨f1, hc1⟩ := f1X.exists_conj φX hφXb hφXo φ1
  have hf0 := GeometricArrow.isPointed_conj hf0X hφXp hφ0p hc0
  have hf1 := GeometricArrow.isPointed_conj hf1X hφXp hφ1p hc1
  let b0 : ∀ i, ((Gb.G Y0w).vertex (labs i)).carrier := fun i => φ0.onVertex (labs i) (b0X i)
  let b1 : ∀ i, ((Gb.G Y1w).vertex (labs i)).carrier := fun i => φ1.onVertex (labs i) (b1X i)
  have hfr0 : JointlyFreshIndexed f0 labs hlabs b0 :=
    GeometricArrow.jointlyFreshIndexed_conj hφXo hφ0o hc0 hfr0X
  have hfr1 : JointlyFreshIndexed f1 labs hlabs b1 :=
    GeometricArrow.jointlyFreshIndexed_conj hφXo hφ1o hc1 hfr1X
  have hsame : ¬ SamePointedGeometricType D μ (Gb.P Y0w) (Gb.P Y1w) f0 f1 labs b0 b1 :=
    fun h => hsameX (GeometricArrow.samePointedGeometricType_of_conj hφ0p hφ0b hφ0o hφ1p hφ1b
      hφ1o hc0 hc1 h)
  obtain ⟨sf0, hag0⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y0w (f0.toPointedSystemMap hf0)
  obtain ⟨sf1, hag1⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y1w (f1.toPointedSystemMap hf1)
  have hpf0 := (Gb.permitted_iff μ μ hμ hμ Xw Y0w sf0).2 ⟨_, hag0⟩
  have hpf1 := (Gb.permitted_iff μ μ hμ hμ Xw Y1w sf1).2 ⟨_, hag1⟩
  -- bounded testing (aec.tex 4488)
  obtain ⟨β, g, hβ, hdiff⟩ :=
    hsepμ Xw Y0w Y1w sf0 hpf0 sf1 hpf1 f0 f1 hf0 hf1 hag0 hag1 k labs hlabs b0 b1 hsame
  -- the scale of the tree (aec.tex 4490)
  have hσμ : max #β ℵ₀ < μ := max_lt (hβ.trans_lt hτ0) hμω
  obtain ⟨sc, hscσ, hscχ⟩ :=
    exists_treeScale_of_strongLimit hSL (max #β ℵ₀) (le_max_right _ _) hσμ
      (#(Σ v, Pd.fs.Lab v) + max #β ℵ₀) (add_lt_of_lt hμω.le hlabμ hσμ)
  have hβσ : #β ≤ sc.σ := by rw [hscσ]; exact le_max_left _ _
  have hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ := by rw [hscσ]; exact hscχ
  -- the tree (aec.tex 4494-4502) against the orbit bound of Lemma 6.1 (4502)
  obtain ⟨F, hcard, hsepF⟩ :=
    infra_11_10_tree K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0
      (hμ0 μ ((le_max_right _ _).trans hμlo') (W.eligible_infinite μ hμ) hcat) Xw Y0w Y1w sf0
        hpf0 sf1 hpf1 f0 f1
      hf0 hf1 hag0 hag1 labs hlabs b0 b1 hfr0 hfr1 g hdiff sc hβσ
  exact orbitFamily_overflow F hcard hsepF (infra_11_10_orbit_bound W Pd hμ hlab hβσ F)

end
end AEC
