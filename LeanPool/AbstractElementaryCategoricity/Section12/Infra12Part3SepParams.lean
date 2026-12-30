/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g2) the parameters: the splitting tests (one for each node of length below ε and each
  index of β) number at most χ ("there were at most χ splitting nodes and each test had length at
  most σ").
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full
  isomorphism j_η: C_η ≃ R_ε. Let A be the list of all reference images of the splitting tests. Its
  length is at most χ, since there were at most χ splitting nodes and each test had length at most
  σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the
  same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow
  preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ε.
  Consequently the 2^ε lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of
  leaves, count of parameters, first splitting node, transfer of a difference along strong maps,
  reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the
  assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_sep_params {μ : Cardinal.{u}} (sc : TreeScale μ) {β : Type u}
    (hβ : #β ≤ sc.σ) :
    #(Σ i : Set.Iio sc.ε.ord, (Set.Iio i.val → Bool) × β) ≤ Cardinal.lift.{u + 1} sc.χ := by
  have hσχ : sc.σ ≤ sc.χ := by
    have h2 : (2 : Cardinal.{u}) ^ sc.σ ≤ sc.χ ^ sc.σ :=
      Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans sc.chi_inf)
    exact ((Cardinal.cantor sc.σ).trans_le (h2.trans_eq sc.chi_pow)).le
  have hfib : ∀ i : Set.Iio sc.ε.ord,
      #((Set.Iio i.val → Bool) × β) ≤ Cardinal.lift.{u + 1} sc.χ := by
    intro i
    have hi : i.val.card < sc.ε := Cardinal.lt_ord.mp i.property
    have h2 : #(Set.Iio i.val → Bool) ≤ Cardinal.lift.{u + 1} sc.χ := by
      rw [Cardinal.mk_arrow, Ordinal.cardinalMk_Iio, Cardinal.mk_bool]
      simp only [Cardinal.lift_uzero, Cardinal.lift_ofNat]
      rw [← Cardinal.lift_ofNat.{u + 1, u} 2, ← Cardinal.lift_power]
      exact Cardinal.lift_le.mpr (sc.short _ hi)
    have h3 : Cardinal.lift.{u + 1} #β ≤ Cardinal.lift.{u + 1} sc.χ :=
      Cardinal.lift_le.mpr (hβ.trans hσχ)
    calc #((Set.Iio i.val → Bool) × β) = #(Set.Iio i.val → Bool) * Cardinal.lift.{u + 1} #β := by
          simp [Cardinal.mk_prod]
      _         ≤ Cardinal.lift.{u + 1} sc.χ * Cardinal.lift.{u + 1} sc.χ := mul_le_mul' h2 h3
      _ = Cardinal.lift.{u + 1} sc.χ := by
        rw [← Cardinal.lift_mul, Cardinal.mul_eq_self sc.chi_inf]
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun i : Set.Iio sc.ε.ord => #((Set.Iio i.val → Bool) × β))
      ≤ Cardinal.sum (fun _ : Set.Iio sc.ε.ord => Cardinal.lift.{u + 1} sc.χ) :=
        Cardinal.sum_le_sum _ _ hfib
    _ = #(Set.Iio sc.ε.ord) * Cardinal.lift.{u + 1} sc.χ := by
        rw [Cardinal.sum_const', ]
    _ ≤ Cardinal.lift.{u + 1} sc.χ := by
        rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, ← Cardinal.lift_mul]
        exact Cardinal.lift_le.mpr ((mul_le_mul' sc.eps_le le_rfl).trans
          (Cardinal.mul_eq_self sc.chi_inf).le)

end
end AEC
