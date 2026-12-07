/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/InequalitiesProofs.lean, used under the Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisInequality
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisLocal
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Inequalities

/-!
# Proofs of correlation inequalities for Bernoulli bond percolation

Proofs of the statements of `AhlbergHoffman.Strict.Percolation.Harris.Inequalities`.

* `harris_fkg_holds : harrisFkg` — the Harris–FKG inequality `P_p(A) P_p(B) ≤ P_p(A ∩ B)` for
  increasing measurable events under Bernoulli bond percolation `bondPercolation G p =
  setBer(G.edgeSet, p)` on an arbitrary simple graph (Grimmett, *Percolation* (1999), Thm. (2.4)(b);
  Harris (1960), Lemma 4.1). It is the general product-space Harris inequality
  `AhlbergHoffman.Strict.Percolation.infinitePi_harris` (file `HarrisInequality.lean`, following
Grimmett's proof)
  transported along the measurable order-embedding `q ↦ {e | q e} : (Sym2 V → Prop) → Set (Sym2 V)`
  through which Mathlib defines `ProbabilityTheory.setBernoulli`
(`ProbabilityTheory.setBernoulli_apply'`).
* `harris_fkg_lower` — the same inequality for decreasing (`IsLowerSet`) events, by passing to
  complements (Grimmett (1999), remark after Thm. (2.4)).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open MeasureTheory LatticeModels ProbabilityTheory unitInterval
open scoped LatticeModels

variable {V : Type*}

/-- **Harris–FKG inequality for events** (Harris, *Proc. Camb. Phil.
Soc.* 56 (1960), Lemma 4.1; Grimmett, *Percolation* (2nd ed., 1999), Thm. (2.4)(b), pp. 34–36).
Under Bernoulli bond percolation `P_p` on any simple graph `G` (any vertex type `V`), increasing
measurable events are positively correlated: `P_p(A) P_p(B) ≤ P_p(A ∩ B)`. Proof: `setBer(E, p)` is
the image of the product measure `⨂_e (p δ_{e ∈ E} + (1 - p) δ_False)` on `Sym2 V → Prop` under the
monotone measurable map `q ↦ {e | q e}`, so this is `infinitePi_harris` applied to the preimages.
[cite: GrimmettPercolation1999, Thm. 2.4] [cite: HarrisPCPS1960, Lemma 4.1] -/
theorem harris_fkg_holds : harrisFkg (V := V) := by
  intro G p A B hA hB hAm hBm
  let : LinearOrder Prop := Prop.linearOrder
  have hφ : Monotone (fun q : Sym2 V → Prop => {i | q i}) := fun q q' h i hi => h i hi
  have hφm : Measurable (fun q : Sym2 V → Prop => {i | q i}) := MeasurableEquiv.setOfPred.measurable
  have key : ∀ S : Set (BondConfig V), (bondPercolation G p).real S =
      (Measure.infinitePi fun i : Sym2 V =>
        toNNReal p • Measure.dirac (i ∈ G.edgeSet) + toNNReal (σ p) • Measure.dirac False).real
        ((fun q : Sym2 V → Prop => {i | q i}) ⁻¹' S) := fun S => by
    simp only [measureReal_def, bondPercolation, setBernoulli_apply', bernoulliMeasure_def]
  rw [key, key, key, Set.preimage_inter]
  exact infinitePi_harris _ (hA.preimage hφ) (hB.preimage hφ) (hφm hAm) (hφm hBm)

/-- **Harris–FKG for decreasing events** (Grimmett, *Percolation* (2nd ed., 1999), Thm. (2.4) and
the remark following it, p. 34: the inequality for decreasing events follows from the increasing
case since complements of decreasing events are increasing). Under Bernoulli bond percolation
`P_p` on any simple graph, decreasing measurable events are positively correlated:
`P_p(A) P_p(B) ≤ P_p(A ∩ B)`. Proof: apply `harris_fkg_holds` to `Aᶜ, Bᶜ` and use
`P(Aᶜ ∩ Bᶜ) = 1 - P(A) - P(B) + P(A ∩ B)`. [cite: GrimmettPercolation1999, Thm. 2.4] -/
theorem harris_fkg_lower (G : SimpleGraph V) (p : unitInterval) {A B : Set (BondConfig V)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    (bondPercolation G p).real A * (bondPercolation G p).real B ≤
      (bondPercolation G p).real (A ∩ B) := by
  have h := harris_fkg_holds G p hA.compl hB.compl hAm.compl hBm.compl
  rw [← Set.compl_union, probReal_compl_eq_one_sub hAm, probReal_compl_eq_one_sub hBm,
    probReal_compl_eq_one_sub (hAm.union hBm)] at h
  have hu := measureReal_union_add_inter hBm (μ := bondPercolation G p) (s := A)
  nlinarith [hu, h]

open Finset Function

/-! ### The BK inequality on the weighted discrete cube -/

section Cube

variable {α : Type*} [Fintype α] [DecidableEq α]

section Coupling

/-! The coupled events `E_S` of the BK coupling proof on two copies `(x, y)` of the cube `α → Bool`
 (Grimmett, *Probability on Graphs* (2018), proof of Thm. 4.17, events `Â_j ∘ B̂`; Grimmett,
 *Percolation* (1999), proof of Thm. (2.12), events `A' ∘ B'_k`): `A` is witnessed by `K` inside
 `x`, `B` is witnessed by `L`, read in `y` on the coordinates of `S` and in `x` off `S`, and the two
 witnesses are disjoint off `S`.
-/

variable {A B : Set (α → Bool)} {E : Finset α → Set ((α → Bool) × (α → Bool))}
  (hE : ∀ (S : Finset α) (xy : (α → Bool) × (α → Bool)), xy ∈ E S ↔
    ∃ K L : α → Bool, K ≤ xy.1 ∧ (∀ i ∈ S, L i ≤ xy.2 i) ∧ (∀ i ∉ S, L i ≤ xy.1 i) ∧
      (∀ i, K i = true → L i = true → i ∈ S) ∧ K ∈ A ∧ L ∈ B)
  {S : Finset α} {k : α}

include hE

end Coupling

end Cube

/-! ### The BK inequality for Bernoulli bond percolation -/

/-! ### Reimer's inequality — butterfly lemma, flip lemma, folding, proof

This section is definition-free: the auxiliary vectors of the linear-algebra proof of Reimer's
butterfly lemma and the maps of the folding argument are section variables constrained by
defining equations (hypotheses `hfV`, `hgV`, …), instantiated by `rfl` in the final theorems, in
the manner of the coupled events `E S` of the BK proof above. -/

section ReimerButterflyLA

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! #### The linear algebra of butterflies

For a butterfly `(x, S)` on the cube `α → Bool` (Reimer 2000; Borgs–Chayes–Randall 1999, §4):
red wing `[x]_S = {z | z = x on S}`, flipped yellow wing `{z | z = flip x off S}`. Vectors over `ℤ`:
`f_{x,S}(z) = [z ∈ [x]_S] 2^{d(z,x)}` (`fV S x z`),
`g_{x,S}(z) = [z = flip x off S] 2^{#{i∈S | zᵢ=xᵢ}}
(-1)^{#{i∈S | zᵢ≠xᵢ}}` (`gV S x z`), the kernel `K = [[2,-1],[-1,2]]^{⊗α}` (`kK`), the constant
`c_S = 3^{|α|-|S|}` (`cC S`) and the Walsh characters `χ_C` (`ch C`), all given by one-coordinate
product formulas. -/

variable {fV gV : Finset α → (α → Bool) → (α → Bool) → ℤ} {kK : (α → Bool) → (α → Bool) → ℤ}
  {cC : Finset α → ℤ} {ch : Finset α → (α → Bool) → ℤ}
  (hfV : ∀ S x z, fV S x z = ∏ i, (if z i = x i then (1 : ℤ) else if i ∈ S then 0 else 2))
  (hgV : ∀ S x z, gV S x z =
    ∏ i, (if i ∈ S then (if z i = x i then (2 : ℤ) else -1) else (if z i = x i then 0 else 1)))
  (hkK : ∀ z w, kK z w = ∏ i, (if z i = w i then (2 : ℤ) else -1))
  (hcC : ∀ S, cC S = ∏ i, (if i ∈ S then (1 : ℤ) else 3))
  (hch : ∀ C z, ch C z = ∏ i ∈ C, (if z i then (-1 : ℤ) else 1))

end ReimerButterflyLA

section ReimerFolding

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! #### Folding: from the flip lemma to the weighted cube

`flp Δ y = y^Δ` is `y` flipped on `Δ`; `rp Δ y` resets the coordinates in `Δ` to `false` (a fibre
representative); for fixed `Δ, u`, `ext v` extends a pattern `v : Δ → Bool` by `u` off `Δ`. -/

variable {flp : Finset α → (α → Bool) → α → Bool}
  (hflp : ∀ Δ y i, flp Δ y i = if i ∈ Δ then !y i else y i)
  {rp : Finset α → (α → Bool) → α → Bool}
  (hrp : ∀ Δ y i, rp Δ y i = if i ∈ Δ then false else y i)

section Fibre

variable (Δ : Finset α) (u : α → Bool) {ext : (Δ → Bool) → α → Bool}
  (hext : ∀ v i, ext v i = if h : i ∈ Δ then v ⟨i, h⟩ else u i)

end Fibre

end ReimerFolding

end AhlbergHoffman.Strict.Percolation
