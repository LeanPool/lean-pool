/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Statement
import Mathlib.Tactic.SplitIfs

/-!
# Layer 2: from PCR refutations to semantic refutations

Paper: Lemma 2.2. The Boolean zero set of a configuration is a
union of cells of the dictionary of its distinct monomials; each rule preserves the
zero set or (download of a Tseitin clause at `u`) contains `S ∩ H_u`.
-/

@[expose] public section

namespace TseitinPCRSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F]

/-- The Boolean point of an assignment: `x_e ↦ x e`, `xbar_e ↦ 1 − x e` (as `0/1 ∈ F`). -/
def boolPoint (x : Assignment G) : PCRVar G → F
  | Sum.inl e => if x e = 1 then 1 else 0
  | Sum.inr e => if x e = 1 then 0 else 1

/-- Common zeros of a configuration among the Boolean points. -/
def zeroSet (C : Finset (Poly G F)) : Set (Assignment G) :=
  {x | ∀ p ∈ C, MvPolynomial.eval (boolPoint G F x) p = 0}

/-- A PCR monomial (exponent vector) read as a conjunction of literals. -/
def monoOfExp (d : PCRVar G →₀ ℕ) : Monomial G :=
  d.support.image (Sum.elim (fun e => (e, 1)) (fun e => (e, 0)))

/-- The dictionary of a configuration. -/
def dictOf (C : Finset (Poly G F)) : Finset (Monomial G) :=
  (C.biUnion fun p => p.support).image (monoOfExp G)

omit [DecidableEq F] [DecidableRel G.Adj] [Fintype V] in
theorem card_dictOf_le (C : Finset (Poly G F)) : (dictOf G F C).card ≤ monomialSpace G F C :=
  Finset.card_image_le

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem zeroSet_empty : zeroSet G F ∅ = Set.univ := by
  ext x
  simp [zeroSet]

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem zeroSet_of_one_mem {C : Finset (Poly G F)} (h : (1 : Poly G F) ∈ C) :
    zeroSet G F C = ∅ := by
  ext x
  simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  have := hx 1 h
  simp at this

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

/-- The literal of a PCR variable holds at `x`. -/
def LitHolds (x : Assignment G) : PCRVar G → Prop
  | Sum.inl e => x e = 1
  | Sum.inr e => x e = 0

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem boolPoint_eq_ite (x : Assignment G) (i : PCRVar G) [Decidable (LitHolds G x i)] :
    boolPoint G F x i = if LitHolds G x i then 1 else 0 := by
  rcases i with e | e
  · simp only [boolPoint, LitHolds]
    by_cases h : x e = 1 <;> simp [h]
  · simp only [boolPoint, LitHolds]
    rcases zmod2_eq_zero_or_one (x e) with h | h <;> simp [h]

omit [DecidableRel G.Adj] [Fintype V] in
theorem monoHolds_monoOfExp_iff (d : PCRVar G →₀ ℕ) (x : Assignment G) :
    MonoHolds G (monoOfExp G d) x ↔ ∀ i ∈ d.support, LitHolds G x i := by
  unfold MonoHolds monoOfExp
  rw [Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rcases i with e | e <;> rfl

open Classical in
variable [Finite V] in
omit [DecidableEq F] [DecidableRel G.Adj] [Fintype V] in
theorem prod_boolPoint (d : PCRVar G →₀ ℕ) (x : Assignment G) :
    ∏ i ∈ d.support, boolPoint G F x i ^ d i =
      if MonoHolds G (monoOfExp G d) x then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite V
  have hfac : ∀ i ∈ d.support, boolPoint G F x i ^ d i = if LitHolds G x i then 1 else 0 := by
    intro i hi
    have hpos : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [boolPoint_eq_ite]
    split_ifs <;> simp [hpos]
  rw [Finset.prod_congr rfl hfac, Finset.prod_boole]
  simp only [monoHolds_monoOfExp_iff]
  split_ifs <;> rfl

open Classical in
variable [Finite V] in
omit [DecidableEq F] [DecidableRel G.Adj] [Fintype V] in
/-- A monomial evaluates at a Boolean point to `1` if its literals hold and `0` otherwise. -/
theorem eval_monomial_boolPoint (d : PCRVar G →₀ ℕ) (x : Assignment G) :
    MvPolynomial.eval (boolPoint G F x) (MvPolynomial.monomial d 1) =
      if MonoHolds G (monoOfExp G d) x then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite V
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, prod_boolPoint]

variable [Finite V] in
omit [DecidableEq F] [DecidableRel G.Adj] [Fintype V] in
/-- The zero set is a union of cells of the dictionary. -/
theorem zeroSet_isCellUnion (C : Finset (Poly G F)) :
    IsCellUnion G (dictOf G F C) (zeroSet G F C) := by
  let _ := Fintype.ofFinite V
  classical
  intro x y hxy hx p hp
  have hval : MvPolynomial.eval (boolPoint G F y) p = MvPolynomial.eval (boolPoint G F x) p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [prod_boolPoint, prod_boolPoint]
    have hmem : monoOfExp G d ∈ dictOf G F C :=
      Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p, hp, hd⟩)
    simp only [hxy _ hmem]
  rw [hval]
  exact hx p hp

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem eval_litPoly (x : Assignment G) (e : Edge G) (b : ZMod 2) (hne : x e ≠ b) :
    MvPolynomial.eval (boolPoint G F x) (litPoly G F e b) = 0 := by
  unfold litPoly
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · have h1 : x e = 1 := (zmod2_eq_zero_or_one (x e)).resolve_left hne
    simp [boolPoint, h1]
  · simp [boolPoint, hne]

omit [DecidableEq F] in
/-- A clause polynomial vanishes on `H_u`. -/
theorem eval_clausePoly_of_parity (χ : V → ZMod 2) (u : V) (α : Assignment G)
    (hα : ∑ e ∈ incidentEdges G u, α e ≠ χ u) (x : Assignment G) (hx : x ∈ parityAt G χ u) :
    MvPolynomial.eval (boolPoint G F x) (clausePoly G F u α) = 0 := by
  classical
  have hex : ∃ e ∈ incidentEdges G u, x e ≠ α e := by
    by_contra hcon
    push Not at hcon
    apply hα
    rw [← Finset.sum_congr rfl hcon]
    exact hx
  obtain ⟨e, he, hne⟩ := hex
  unfold clausePoly
  rw [map_prod]
  exact Finset.prod_eq_zero he (eval_litPoly G F x e (α e) hne)

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem boolPoint_sq_sub (x : Assignment G) (i : PCRVar G) :
    boolPoint G F x i ^ 2 - boolPoint G F x i = 0 := by
  rcases i with e | e <;> simp only [boolPoint] <;> split_ifs <;> simp

omit [DecidableEq F] [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem boolPoint_compl (x : Assignment G) (e : Edge G) :
    boolPoint G F x (Sum.inl e) + boolPoint G F x (Sum.inr e) - 1 = 0 := by
  simp only [boolPoint]
  split_ifs <;> simp

/-- Each PCR step is a legal semantic step. -/
theorem zeroSet_step (χ : V → ZMod 2) {C C' : Finset (Poly G F)}
    (hstep : PCRStep G F (tseitinAxioms G F χ) C C') :
    zeroSet G F C ⊆ zeroSet G F C' ∨ ∃ u, zeroSet G F C ∩ parityAt G χ u ⊆ zeroSet G F C' := by
  cases hstep with
  | download p hp =>
    rcases hp with (⟨u, α, hα, rfl⟩ | ⟨i, rfl⟩) | ⟨e, rfl⟩
    · refine Or.inr ⟨u, fun x hx => ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact eval_clausePoly_of_parity G F χ u α hα x hx.2
      · exact hx.1 q hq
    · refine Or.inl fun x hx => ?_
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using boolPoint_sq_sub G F x i
      · exact hx q hq
    · refine Or.inl fun x hx => ?_
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using boolPoint_compl G F x e
      · exact hx q hq
  | lincomb p q hp hq a b =>
    refine Or.inl fun x hx => ?_
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval, hx p hp, hx q hq]
      simp
    · exact hx r hr
  | mulVar p hp i =>
    refine Or.inl fun x hx => ?_
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_mul, hx p hp, mul_zero]
    · exact hx r hr
  | erase p =>
    refine Or.inl fun x hx => ?_
    intro r hr
    exact hx r (Finset.mem_of_mem_erase hr)

/-- The semantic refutation of a PCR refutation. -/
noncomputable def toSemantic (χ : V → ZMod 2) (s : ℕ)
    (R : PCRRefutation G F (tseitinAxioms G F χ) s) : SemanticRefutation G χ s where
  len := R.len
  S t := zeroSet G F (R.C t)
  dict t := dictOf G F (R.C t)
  start := by rw [R.start]; exact zeroSet_empty G F
  finish := zeroSet_of_one_mem G F R.finish
  step t ht := zeroSet_step G F χ (R.step t ht)
  dict_card t ht := (card_dictOf_le G F _).trans (R.space t ht)
  cellUnion t _ := zeroSet_isCellUnion G F _

/-- Layer 2 from layer 1. -/
theorem pcr_main_of_semantic (h : SemanticMainStatement G) : PCRMainStatement G F := by
  intro χ hh K s hconn hodd hpos hexp hK R
  exact h χ hh K s hconn hodd hpos hexp hK (toSemantic G F χ s R)

end TseitinPCRSpace
