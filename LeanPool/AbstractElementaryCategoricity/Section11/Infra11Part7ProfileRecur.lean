/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.Lemma310
public import LeanPool.AbstractElementaryCategoricity.Section2.SmallModel
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular

/-!
- result: Proposition 11.7, repeated profiles (Stage B6, the cardinal pigeonhole)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "This is again a bounded palette. If reversal fails unboundedly often, choose repeated
  profiles at eligible levels a < µ exactly as in Theorem 3.11, with a^θ ≤ µ and the required
  large cofinalities for the orders."

The choice in Theorem 3.11 (`AEC/Section3/text.md:178`–`184`) uses nothing about models: a
palette of set size, a profile attached to each pair (level, ordinal), and an unbounded class
of levels. It is stated here in that generality, so that it applies to system profiles. The
class `S` is only assumed unbounded; no closure of `S` is used.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- The palette value `F` is the profile of cofinally many additively indecomposable ordinals
`δ < κ⁺` of cardinality `κ` and cofinality `τ` (Lemma 3.10). -/
def ProfileRecurs {Pal : Type u} (prof : Cardinal.{u} → Ordinal.{u} → Pal)
    (κ τ : Cardinal.{u}) (F : Pal) : Prop :=
  ∀ η : Ordinal.{u}, η < (Order.succ κ).ord →
    ∃ δ : Ordinal.{u}, η ≤ δ ∧ δ < (Order.succ κ).ord ∧
      AdditivelyIndecomposable δ ∧ δ.card = κ ∧ Ordinal.cof δ = τ ∧ prof κ δ = F

/-- `AEC/Section3/text.md:184`: "One profile occurs cofinally often among them: otherwise the
supremum of at most `P < κ⁺` bounded fibers would be below the regular cardinal `κ⁺`." -/
theorem exists_profileRecurs {Pal : Type u} (prof : Cardinal.{u} → Ordinal.{u} → Pal)
    (κ τ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hτ : ℵ₀ ≤ τ) (hreg : Cardinal.IsRegular τ)
    (hle : τ ≤ κ) (hP : #Pal < κ) : ∃ F, ProfileRecurs prof κ τ F := by
  classical
  by_contra hno
  have hno' : ∀ F : Pal, ∃ η : Ordinal.{u}, η < (Order.succ κ).ord ∧
      ∀ δ : Ordinal.{u}, η ≤ δ → δ < (Order.succ κ).ord →
        AdditivelyIndecomposable δ → δ.card = κ → Ordinal.cof δ = τ → prof κ δ ≠ F := by
    intro F
    by_contra hF
    apply hno
    refine ⟨F, fun η hη => ?_⟩
    by_contra hη'
    exact hF ⟨η, hη, fun δ h1 h2 h3 h4 h5 h6 => hη' ⟨δ, h1, h2, h3, h4, h5, h6⟩⟩
  choose η hη hbad using hno'
  have hcof : Ordinal.cof (Order.succ κ).ord = Order.succ κ := (isRegular_succ hκ).cof_ord
  have hsup : (⨆ F, η F) < (Order.succ κ).ord := by
    apply Ordinal.iSup_lt_of_lt_cof _ hη
    rw [hcof]
    exact hP.trans (Order.lt_succ κ)
  obtain ⟨δ, hδge, hδlt, hind, hcard, hcofδ⟩ :=
    indecomposable_cofinal κ τ hκ hτ hreg hle _ hsup
  exact hbad (prof κ δ) δ ((Ordinal.le_iSup η _).trans hδge) hδlt hind hcard hcofδ rfl

/-- `AEC/Section3/text.md:182`: "first bound the set of preceding cardinals and their powers,
then choose ... a failing cardinal beyond all of them. This is a set-sized recursion." -/
theorem exists_dominating_sequence {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ)
    (g : Cardinal.{u} → Cardinal.{u}) (m : Cardinal.{u}) :
    ∃ seq : I → Cardinal.{u}, (∀ i, seq i ∈ S) ∧
      ∀ i, max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.val)) < seq i := by
  classical
  let step : ∀ i : I, (∀ j, j < i → Cardinal.{u}) → Cardinal.{u} := fun i rec =>
    Classical.choose (hS (max m (Cardinal.sum fun j : {j : I // j < i} =>
      g (rec j.val j.property))))
  let seq : I → Cardinal.{u} := WellFounded.fix (wellFounded_lt (α := I)) step
  have hseq : ∀ i, seq i = step i (fun j _ => seq j) := fun i => WellFounded.fix_eq _ _ i
  refine ⟨seq, fun i => ?_, fun i => ?_⟩
  · rw [hseq]
    exact (Classical.choose_spec
      (hS (max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.val))))).1
  · exact lt_of_lt_of_eq (Classical.choose_spec
      (hS (max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.val))))).2 (hseq i).symm

/-- A `P⁺`-indexed family of values in a palette of size at most `P` repeats a value. -/
theorem exists_pair_eq_of_mk_le {Pal : Type u} {P : Cardinal.{u}} (hP : ℵ₀ ≤ P)
    (hPal : #Pal ≤ P) (f : Below (Order.succ P) → Pal) : ∃ i j, i < j ∧ f i = f j := by
  classical
  let Idx := Below (Order.succ P)
  have hIdx : #Idx = Order.succ P := mk_ord_toType _
  have hIdxinf : ℵ₀ ≤ #Idx := by
    rw [hIdx]; exact hP.trans (Order.le_succ P)
  have hcod : #Pal < (#Idx).ord.cof := by
    rw [hIdx, (isRegular_succ hP).cof_ord]
    exact lt_of_le_of_lt hPal (Order.lt_succ P)
  obtain ⟨Φ, hfiber⟩ := infinite_pigeonhole f hIdxinf hcod
  have h2 : (2 : Cardinal.{u}) ≤ #(f ⁻¹' {Φ}) := by
    rw [hfiber, hIdx]
    exact (le_of_lt (Nat.cast_lt.mpr (by decide : 2 < 3))).trans
      ((natCast_le_aleph0 (n := 3)).trans (hP.trans (Order.le_succ P)))
  have hnontriv : Nontrivial (f ⁻¹' {Φ}) :=
    Cardinal.one_lt_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two h2)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (f ⁻¹' {Φ})
  have hfx : f x.val = Φ := x.property
  have hfy : f y.val = Φ := y.property
  have hne : x.val ≠ y.val := fun heq => hxy (Subtype.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x.val, y.val, hlt, hfx.trans hfy.symm⟩
  · exact ⟨y.val, x.val, hgt, hfy.trans hfx.symm⟩

/-- **Repeated profiles** (`AEC/Section11/text.md:118`, `AEC/Section3/text.md:178`–`184`).
For any set-sized palette and any unbounded class `S` of levels there are levels `a < μ` in
`S`, above a prescribed bound `m`, with `a^θ ≤ μ`, and regular cofinalities `τ_a > θ`,
`τ_μ > a`, such that one palette value is the profile of cofinally many of the ordinals of
Lemma 3.10 at both levels. -/
theorem exists_common_recurring_profile {Pal : Type u}
    (prof : Cardinal.{u} → Ordinal.{u} → Pal) (θ m : Cardinal.{u})
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) :
    ∃ a ∈ S, ∃ μ ∈ S, ∃ (τa τμ : Cardinal.{u}) (F : Pal),
      m < a ∧ a < μ ∧ a ^ θ ≤ μ ∧ θ < τa ∧ a < τμ ∧
      ProfileRecurs prof a τa F ∧ ProfileRecurs prof μ τμ F := by
  classical
  let P : Cardinal.{u} := max ℵ₀ #Pal
  let g : Cardinal.{u} → Cardinal.{u} := fun κ => max κ (κ ^ θ)
  let m' : Cardinal.{u} := max (max m P) θ
  obtain ⟨seq, hmem, hlt⟩ :=
    exists_dominating_sequence (I := Below (Order.succ P)) S hS g m'
  let B : Below (Order.succ P) → Cardinal.{u} := fun i =>
    max m' (Cardinal.sum fun j : {j : Below (Order.succ P) // j < i} => g (seq j.val))
  have hm'B : ∀ i, m' ≤ B i := fun i => le_max_left _ _
  have hPB : ∀ i, P ≤ B i := fun i =>
    ((le_max_right m P).trans (le_max_left _ θ)).trans (hm'B i)
  have hinfB : ∀ i, ℵ₀ ≤ B i := fun i => (le_max_left ℵ₀ #Pal).trans (hPB i)
  have hrec : ∀ i, ∃ F, ProfileRecurs prof (seq i) (Order.succ (B i)) F := fun i =>
    exists_profileRecurs prof (seq i) (Order.succ (B i))
      ((hinfB i).trans (hlt i).le) ((hinfB i).trans (Order.le_succ _))
      (isRegular_succ (hinfB i)) (Order.succ_le_of_lt (hlt i))
      (((le_max_right ℵ₀ #Pal).trans (hPB i)).trans_lt (hlt i))
  choose F hF using hrec
  obtain ⟨i, j, hij, hFij⟩ :=
    exists_pair_eq_of_mk_le (P := P) (le_max_left _ _) (le_max_right _ _) F
  have hgle : g (seq i) ≤ B j :=
    (Cardinal.le_sum (fun k : {k : Below (Order.succ P) // k < j} => g (seq k.val))
      ⟨i, hij⟩).trans (le_max_right _ _)
  refine ⟨seq i, hmem i, seq j, hmem j, Order.succ (B i), Order.succ (B j), F i,
    ?_, ?_, ?_, ?_, ?_, hF i, hFij ▸ hF j⟩
  · exact (((le_max_left m P).trans (le_max_left _ θ)).trans (hm'B i)).trans_lt (hlt i)
  · exact ((le_max_left _ _).trans hgle).trans_lt (hlt j)
  · exact ((le_max_right _ _).trans hgle).trans (hlt j).le
  · exact ((le_max_right _ θ).trans (hm'B i)).trans_lt (Order.lt_succ _)
  · exact ((le_max_left _ _).trans hgle).trans_lt (Order.lt_succ _)

end
end AEC
