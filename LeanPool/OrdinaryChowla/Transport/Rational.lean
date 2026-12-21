/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Flag
public import LeanPool.OrdinaryChowla.Progressions.Linear.AdaptedBasisGeometry
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedMultidegree
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.SquarefreeBracketHeight

/-! # Bounded rational coordinates for a two-level flag -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

/-- Vectors whose coordinates all have rational height at most `H`. -/
def boundedSet (e : Basis ι ℚ L) (H : ℕ) := {x : L | ∀ i, RationalHeightLE (e.repr x i) H}

/-- The submodule is spanned by its vectors of bounded coordinate height. -/
def Spanned (e : Basis ι ℚ L) (H : ℕ) (U : Submodule ℚ L) : Prop :=
  Submodule.span ℚ (boundedSet e H ∩ (U : Set L)) = U

variable {e : Basis ι ℚ L} {H : ℕ} {U V : Submodule ℚ L}

lemma Spanned.of_family {κ : Type*} (v : κ → L) (hv : Submodule.span ℚ (Set.range v) = U)
    (hb : ∀ i j, RationalHeightLE (e.repr (v i) j) H) : Spanned e H U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  apply le_trans hv.ge
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨hb i, hv ▸ Submodule.subset_span (Set.mem_range_self i)⟩

lemma Spanned.sup (hu : Spanned e H U) (hv : Spanned e H V) :
    Spanned e H (U ⊔ V) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (sup_le ?_ ?_)
  · exact hu.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (U : Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_left : U ≤ U ⊔ V))))
  · exact hv.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (V : Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_right : V ≤ U ⊔ V))))

lemma span_boundedSet (e : Basis ι ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (boundedSet e H) = ⊤ := by
  classical
  apply top_unique
  rw [← e.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩ j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.flag [Finite ι] (hu : Spanned e H U) (hv : Spanned e H V)
    (hH : 1 ≤ H) (h : V ≤ U) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      (∀ j i, RationalHeightLE (e.repr (b j) i) H) ∧
      U = Submodule.span ℚ (b '' {i | 0 < w i}) ∧
      V = Submodule.span ℚ (b '' {i | 1 < w i}) := by
  let _ := Fintype.ofFinite ι
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let W (i : Fin 2) := if i.val = 0 then U else V
  have hw : Antitone W := by
    intro i j hij
    unfold W
    split_ifs <;> first | exact le_rfl | exact h | omega
  have hs (i) : Spanned e H (W i) := by
    unfold W
    split <;> assumption
  obtain ⟨b, w, _, _, hb, hf⟩ := exists_sorted_flag_basis_from_spanning_set
    W hw (boundedSet e H) (span_boundedSet e hH) hs
  exact ⟨b, w, hb, hf 0, hf 1⟩

lemma baseChange_sup (U V : Submodule ℚ L) :
    (U ⊔ V).baseChange ℝ = U.baseChange ℝ ⊔ V.baseChange ℝ := by
  have h : Submodule.span ℚ ((U : Set L) ∪ (V : Set L)) = U ⊔ V := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  conv_lhs => rw [← h, Submodule.baseChange_span, Set.image_union, Submodule.span_union]
  simp only [← Submodule.baseChange_span, Submodule.span_eq]

/-- Target on the realification obtained by extending each submodule. -/
def Target.real (A : Target F) : Target F.realification where
  space j := ((A.space j).baseChange ℝ).restrictScalars ℚ
  le j := Submodule.baseChange_mono ℝ (A.le j)
  mono _ _ h := Submodule.baseChange_mono ℝ (A.mono h)
  bracket {i j} _ _ ha hb := lie_mem_real_baseChange (A.space i) (A.space j)
    (A.space (i + j)) (fun _ hx _ hy => A.bracket hx hy) ha hb

theorem Target.real_cut (A : Target F) (t k j : ℕ) :
    A.real.cut t k j = ((A.cut t k j).baseChange ℝ).restrictScalars ℚ := by
  rw [cut, cut, baseChange_sup, Submodule.restrictScalars_sup]
  rfl

theorem real_flag {κ : Type*} (b : Basis κ ℚ L) (S : Set κ)
    (h : U = Submodule.span ℚ (b '' S)) :
    U.baseChange ℝ = Submodule.span ℝ ((b.baseChange ℝ) '' S) := by
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext i
  exact (Basis.baseChange_apply ℝ b i).symm

end Chowla.Transport
