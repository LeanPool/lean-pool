/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Artin.Complex
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.GalLocal
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Thesis.L
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Spec
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Relative

/-! # Meromorphic continuation of complex Artin L-functions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith CFT NumberField

namespace Artin

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K)) [ComplexAt K]

open scoped Classical in
theorem complexL_spec (L) : A.IsComplexL S L ↔ L = A.complexL S :=
  ComplexAt.spec ..

open scoped Classical in
theorem isComplexL : A.IsComplexL S (A.complexL S) :=
  (A.complexL_spec ..).mpr rfl

open scoped Classical in
theorem complexL_meromorphicNFOn : MeromorphicNFOn (A.complexL S) Set.univ :=
  (A.isComplexL S).nf

open scoped Classical in
theorem complexL_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (A.eulerDen v s)⁻¹) (A.complexL S s) :=
  (A.isComplexL S).euler _ hs

open scoped Classical in
theorem complexL_ne_zero {s : ℂ} (hs : 1 < s.re) : A.complexL S s ≠ 0 :=
  ComplexAt.ne _ _ _ hs

open scoped Classical in
theorem eulerDen_ne_zero (v : FinPlace K) {s : ℂ} (hs : s.re ≠ 0) :
    A.eulerDen v s ≠ 0 :=
  ComplexAt.den_ne _ _ _ hs

end

open scoped Classical in
/-- Local polynomial and analytic comparison laws for Artin representations at one field. -/
class ComplexMoreAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  congr (A B : Artin qbar (GK K)) (S) :
    A.character = B.character → A.complexL S = B.complexL S
  ind {F : IntermediateField ℚ ℂ} [NumberField F] (h : F ≤ K) (A : Artin qbar (GK K)) (S) :
    (A.ind h).complexL S = A.complexL (overPlaces (inc h) S)
  char {χ : GalChar K} {ψ : Hecke K} (S) :
    Match χ ψ → χ.toArtin.complexL S = ψ.L S
  eulerDen_char (χ : GalChar K) (v) (s) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)
  rank_char (χ : GalChar K) (v) :
    χ.toArtin.localRank v = if χ.Split v then 1 else 0
  order [IsTotallyReal K] (A : Artin qbar (GK K)) (S) :
    A.IsOdd → meromorphicOrderAt (A.complexL S) 0 = ↑((∑ v ∈ S, A.localRank v : ℕ) : ℤ)

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

open scoped Classical in
/-- If an induced character is a sum of characters then L(0) is a product;
also split-place counts sum correctly. -/
structure IndCharConsequences
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) : Prop where
  card (S : Finset (FinPlace K)) :
    ∑ i, (S.filter (χ i).Split).card = ((overPlaces (inc h) S).filter θ.Split).card
  prod_L (S : Finset (FinPlace K)) (ψ : ι → Hecke K) (φ : Hecke L) :
    (∀ i, Match (χ i) (ψ i)) → Match θ φ →
      ∏ i, (ψ i).L S 0 = φ.L (overPlaces (inc h) S) 0

open scoped Classical in
/-- The complete Artin comparison laws for all embedded number fields. -/
class ComplexSpec : Prop extends ComplexTheory where
  more (K : IntermediateField ℚ ℂ) [NumberField K] : ComplexMoreAt K
  /-- Making a character identity. -/
  character_ind_sum
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) :
    (∀ i, (χ i).baseChange h = θ) →
    Function.Injective χ →
    (letI := incAlg h; Fintype.card ι = Module.finrank K L) →
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar)
  /-- Using a character identity. -/
  ind_summary
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    [IsTotallyReal K] [IsTotallyReal L]
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) :
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar) →
    (∀ i, (χ i).IsOdd) → θ.IsOdd →
    IndCharConsequences h χ θ

lemma ComplexTheory.assemblyStep (spec : ComplexSpec) : ComplexTheory := spec.toComplexTheory

variable [ComplexMoreAt K] (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open scoped Classical in
theorem complexL_congr (h : A.character = B.character) : A.complexL S = B.complexL S :=
  ComplexMoreAt.congr _ _ _ h

open scoped Classical in
theorem complexL_ind (h : L ≤ K) (T : Finset (FinPlace L)) :
    (A.ind h).complexL T = A.complexL (overPlaces (inc h) T) :=
  ComplexMoreAt.ind ..

open scoped Classical in
theorem IsOdd.order_complexL [IsTotallyReal K] {V : Artin qbar (GK K)} (h : V.IsOdd) :
    meromorphicOrderAt (V.complexL S) 0 = ↑((∑ v ∈ S, V.localRank v : ℕ) : ℤ) :=
  ComplexMoreAt.order _ _ h

open scoped Classical in
theorem IsOdd.complexL_empty_zero_ne [ComplexAt K] [IsTotallyReal K]
    {V : Artin qbar (GK K)} (h : V.IsOdd) :
    V.complexL ∅ 0 ≠ 0 := by
  apply (V.complexL_meromorphicNFOn ∅ (Set.mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp
  simp [h.order_complexL]

end Artin

namespace Arith.CFT

variable {K : IntermediateField ℚ ℂ} [NumberField K] [Artin.ComplexMoreAt K]

open scoped Classical in
theorem Match.complexL {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ)
    (S : Finset (FinPlace K)) : χ.toArtin.complexL S = ψ.L S :=
  Artin.ComplexMoreAt.char _ h

namespace Char

variable (χ : GalChar K)

open scoped Classical in
theorem eulerDen_toArtin (v : FinPlace K) (s : ℂ) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) :=
  Artin.ComplexMoreAt.eulerDen_char ..

open scoped Classical in
theorem localRank_toArtin (v : FinPlace K) :
    χ.toArtin.localRank v = if χ.Split v then 1 else 0 :=
  Artin.ComplexMoreAt.rank_char ..

open scoped Classical in
theorem r_toArtin (p : ℕ) :
    χ.toArtin.r p = ((pPlaces K p).filter χ.Split).card := by
  simp only [Artin.r, localRank_toArtin, Finset.sum_boole, Nat.cast_id]

end Char

end Arith.CFT

end OAI.NumberTheory.Transcendence
