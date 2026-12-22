/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.LabelledDensity
public import LeanPool.ErdosNesetril.Certificate.Gram

/-! The density calculation for two flags after separating their shared
inactive attachments. The active cross adjacencies are summed over exactly,
and the images of new active positions may coincide. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- A flag's active positions, with the shared positions indexed by A and
its new positions indexed by B. Leaf counts exclude attachments lying
entirely within the type. -/
structure ActiveFlag (A B : Type*) where
  /-- Adjacency on the active positions of the root and extension. -/
  adj : A ⊕ B → A ⊕ B → Bool
  /-- The distinguished edge on the active positions. -/
  mark : (A ⊕ B) × (A ⊕ B)
  /-- The number of leaves recorded at each active position. -/
  leaves : A ⊕ B → Nat

variable {A B C V : Type*}

/-- Embed the root and left extension into the combined vertex type. -/
def leftIn : A ⊕ B → A ⊕ (B ⊕ C)
  | .inl a => .inl a
  | .inr b => .inr (.inl b)

/-- Embed the root and right extension into the combined vertex type. -/
def rightIn : A ⊕ C → A ⊕ (B ⊕ C)
  | .inl a => .inl a
  | .inr c => .inr (.inr c)

/-- The active adjacency of a gluing for a specified cross signature. -/
def glueAdj (F : ActiveFlag A B) (G : ActiveFlag A C) (cross : B → C → Bool) :
    A ⊕ (B ⊕ C) → A ⊕ (B ⊕ C) → Bool
  | .inl a, .inl a' => F.adj (.inl a) (.inl a')
  | .inl a, .inr (.inl b) => F.adj (.inl a) (.inr b)
  | .inr (.inl b), .inl a => F.adj (.inr b) (.inl a)
  | .inr (.inl b), .inr (.inl b') => F.adj (.inr b) (.inr b')
  | .inl a, .inr (.inr c) => G.adj (.inl a) (.inr c)
  | .inr (.inr c), .inl a => G.adj (.inr c) (.inl a)
  | .inr (.inr c), .inr (.inr c') => G.adj (.inr c) (.inr c')
  | .inr (.inl b), .inr (.inr c) => cross b c
  | .inr (.inr c), .inr (.inl b) => cross b c

/-- The attachments of the common type appear once in the glued pattern. -/
def glueLeaves (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C) :
    A ⊕ (B ⊕ C) → Nat
  | .inl a => shared a + F.leaves (.inl a) + G.leaves (.inl a)
  | .inr (.inl b) => F.leaves (.inr b)
  | .inr (.inr c) => G.leaves (.inr c)

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Test adjacency between the selected left and right extension vertices. -/
def crossSignature (π : A ⊕ (B ⊕ C) → V) (b : B) (c : C) : Bool :=
  decide (H.Adj (π (.inr (.inl b))) (π (.inr (.inr c))))

private theorem respects_glue (F : ActiveFlag A B) (G : ActiveFlag A C)
    (agree : ∀ a a', F.adj (.inl a) (.inl a') = G.adj (.inl a) (.inl a'))
    (cross : B → C → Bool) (π : A ⊕ (B ⊕ C) → V) :
    RespectsAdjacency H (glueAdj F G cross) π ↔
      RespectsAdjacency H F.adj (π ∘ leftIn) ∧
      RespectsAdjacency H G.adj (π ∘ rightIn) ∧ crossSignature H π = cross := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | b) (a' | b') hne
      · exact h (.inl a) (.inl a') (by simpa using hne)
      · exact h (.inl a) (.inr (.inl b')) (by simp)
      · exact h (.inr (.inl b)) (.inl a') (by simp)
      · exact h (.inr (.inl b)) (.inr (.inl b')) (by simpa using hne)
    · rintro (a | c) (a' | c') hne
      · simpa [glueAdj, rightIn, agree] using h (.inl a) (.inl a') (by simpa using hne)
      · exact h (.inl a) (.inr (.inr c')) (by simp)
      · exact h (.inr (.inr c)) (.inl a') (by simp)
      · exact h (.inr (.inr c)) (.inr (.inr c')) (by simpa using hne)
    · funext b c
      exact Bool.eq_iff_iff.mpr (by
        simpa [crossSignature, glueAdj] using
          (h (.inr (.inl b)) (.inr (.inr c)) (by simp)).symm)
  · rintro ⟨hF, hG, rfl⟩ (a | (b | c)) (a' | (b' | c')) hne
    · exact hF (.inl a) (.inl a') (by simpa using hne)
    · exact hF (.inl a) (.inr b') (by simp)
    · exact hG (.inl a) (.inr c') (by simp)
    · exact hF (.inr b) (.inl a') (by simp)
    · exact hF (.inr b) (.inr b') (by simpa using hne)
    · simp [glueAdj, crossSignature]
    · exact hG (.inr c) (.inl a') (by simp)
    · simp [glueAdj, crossSignature, H.adj_comm]
    · exact hG (.inr c) (.inr c') (by simpa using hne)

section Density

variable [Fintype A] [Fintype B] [Fintype C] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (w : Edge H → ℝ) (D : ℕ)

/-- The factor from attachments wholly within the type. -/
noncomputable def rootFactor (shared : A → Nat) (ρ : A → V) : ℝ :=
  ∏ a, deficit H D (ρ a) ^ shared a

/-- The contribution of one extension of the active root map. -/
noncomputable def extensionFactor (F : ActiveFlag A B) (ρ : A → V) (π : B → V) : ℝ :=
  let assignment := Sum.elim ρ π
  if RespectsAdjacency H F.adj assignment then
    markWeight H w F.mark assignment * ∏ v, deficit H D (assignment v) ^ F.leaves v
  else 0

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem mapWeight_glue (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C)
    (ρ : A → V) (π : B → V) (η : C → V) :
    mapWeight H w D (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
        (glueLeaves shared F G) (Sum.elim ρ (Sum.elim π η)) =
      rootFactor H D shared ρ *
        (markWeight H w F.mark (Sum.elim ρ π) *
          ∏ v, deficit H D (Sum.elim ρ π v) ^ F.leaves v) *
        (markWeight H w G.mark (Sum.elim ρ η) *
          ∏ v, deficit H D (Sum.elim ρ η v) ^ G.leaves v) := by
  have hl : Sum.elim ρ (Sum.elim π η) ∘ leftIn = Sum.elim ρ π := by
    funext v
    cases v <;> rfl
  have hr : Sum.elim ρ (Sum.elim π η) ∘ rightIn = Sum.elim ρ η := by
    funext v
    cases v <;> rfl
  have hw₁ : markWeight H w (Prod.map leftIn leftIn F.mark) (Sum.elim ρ (Sum.elim π η)) =
      markWeight H w F.mark (Sum.elim ρ π) := by
    rw [← hl]
    rfl
  have hw₂ : markWeight H w (Prod.map rightIn rightIn G.mark) (Sum.elim ρ (Sum.elim π η)) =
      markWeight H w G.mark (Sum.elim ρ η) := by
    rw [← hr]
    rfl
  simp only [mapWeight, rootFactor, hw₁, hw₂, Fintype.prod_sum_type, glueLeaves, Sum.elim_inl,
    Sum.elim_inr, pow_add, Finset.prod_mul_distrib]
  ring

/-- For two flags with the same active type, summing the unnormalized
gluing densities factors over a common assignment to that type. -/
theorem sum_numerator_glue (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C)
    (agree : ∀ a a', F.adj (.inl a) (.inl a') = G.adj (.inl a) (.inl a')) :
    (∑ cross : B → C → Bool, numerator H w D (glueAdj F G cross)
        (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark) (glueLeaves shared F G)) =
      ∑ ρ : A → V, rootFactor H D shared ρ *
        (∑ π : B → V, extensionFactor H w D F ρ π) *
        (∑ η : C → V, extensionFactor H w D G ρ η) := by
  classical
  unfold numerator
  rw [Finset.sum_comm]
  let sumEquiv : ((A ⊕ (B ⊕ C)) → V) ≃ (A → V) × ((B → V) × (C → V)) :=
    (Equiv.sumArrowEquivProdArrow A (B ⊕ C) V).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow B C V))
  let product (p : (A → V) × ((B → V) × (C → V))) :=
    rootFactor H D shared p.1 *
      extensionFactor H w D F p.1 p.2.1 * extensionFactor H w D G p.1 p.2.2
  have hprod :
      (∑ ρ : A → V, rootFactor H D shared ρ *
        (∑ π : B → V, extensionFactor H w D F ρ π) *
        (∑ η : C → V, extensionFactor H w D G ρ η)) = ∑ p, product p := by
    rw [Fintype.sum_prod_type product]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Fintype.sum_prod_type (fun q : (B → V) × (C → V) => product (ρ, q))]
    simp only [product, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hprod]
  apply Fintype.sum_equiv sumEquiv
  intro assignment
  obtain ⟨⟨ρ, π, η⟩, rfl⟩ := sumEquiv.symm.surjective assignment
  simp only [sumEquiv.apply_symm_apply]
  change (∑ cross : B → C → Bool, if RespectsAdjacency H (glueAdj F G cross)
      (Sum.elim ρ (Sum.elim π η)) then
        mapWeight H w D (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
          (glueLeaves shared F G) (Sum.elim ρ (Sum.elim π η)) else 0) =
    rootFactor H D shared ρ * extensionFactor H w D F ρ π * extensionFactor H w D G ρ η
  have hl : Sum.elim ρ (Sum.elim π η) ∘ leftIn = Sum.elim ρ π := by
    funext v
    cases v <;> rfl
  have hr : Sum.elim ρ (Sum.elim π η) ∘ rightIn = Sum.elim ρ η := by
    funext v
    cases v <;> rfl
  simp only [respects_glue H F G agree, hl, hr, extensionFactor]
  by_cases hF : RespectsAdjacency H F.adj (Sum.elim ρ π) <;>
    by_cases hG : RespectsAdjacency H G.adj (Sum.elim ρ η) <;>
    simp [hF, hG, Finset.sum_ite_eq, mapWeight_glue H w D]

/-- Sum the densities of all active cross completions of two flags. -/
noncomputable def gluingDensity (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C) : ℝ :=
  ∑ cross : B → C → Bool, density H w D (glueAdj F G cross)
    (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark) (glueLeaves shared F G)

/-- A complete duplicate-free list of cross signatures computes the
finite sum defining the gluing density. -/
theorem gluingDensity_eq_list (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C)
    (xs : List (B → C → Bool)) (hnd : xs.Nodup) (hall : ∀ f, f ∈ xs) :
    gluingDensity H w D shared F G =
      (xs.map fun cross => density H w D (glueAdj F G cross)
        (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark) (glueLeaves shared F
          G)).sum := by
  classical
  have he : xs.toFinset = Finset.univ := by
    ext x
    simp [hall]
  rw [gluingDensity, ← he, List.sum_toFinset _ hnd]

/-- The weighted measure of an active root assignment in the gluing matrix. -/
noncomputable def rootMeasure (shared : A → Nat) (ρ : A → V) : ℝ :=
  (D : ℝ) ^ 2 * rootFactor H D shared ρ / (2 * W₂ H w * (D : ℝ) ^ Fintype.card A)

/-- An extension weight normalized by the number of new active positions. -/
noncomputable def extensionWeight (F : ActiveFlag A B) (ρ : A → V) : ℝ :=
  (∑ π : B → V, extensionFactor H w D F ρ π) / (D : ℝ) ^ Fintype.card B

/-- Normalizing the product identity gives the entry of a Gram matrix. -/
theorem gluingDensity_eq_sum (shared : A → Nat) (F : ActiveFlag A B) (G : ActiveFlag A C)
    (agree : ∀ a a', F.adj (.inl a) (.inl a') = G.adj (.inl a) (.inl a'))
    (hn : 2 ≤ Fintype.card A + (Fintype.card B + Fintype.card C))
    (hD : 0 < D) (hw : w ≠ 0) :
    gluingDensity H w D shared F G =
      ∑ ρ, rootMeasure H w D shared ρ *
        (extensionWeight H w D F ρ * extensionWeight H w D G ρ) := by
  simp only [gluingDensity, density, ← Finset.sum_div]
  rw [sum_numerator_glue H w D shared F G agree, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [Fintype.card_sum, rootMeasure, extensionWeight]
  have hpower :
      (D : ℝ) ^ (Fintype.card A + (Fintype.card B + Fintype.card C) - 2) * (D : ℝ) ^ 2 =
        (D : ℝ) ^ Fintype.card A * (D : ℝ) ^ Fintype.card B * (D : ℝ) ^ Fintype.card C := by
    simp only [← pow_add]
    rw [Nat.sub_add_cancel hn, Nat.add_assoc]
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  have hs : W₂ H w ≠ 0 := ne_of_gt (W₂_pos hw)
  have hden :
      2 * W₂ H w * (D : ℝ) ^ Fintype.card A *
        ((D : ℝ) ^ Fintype.card B * (D : ℝ) ^ Fintype.card C) =
      (2 * (D : ℝ) ^ (Fintype.card A + (Fintype.card B + Fintype.card C) - 2) * W₂ H w) *
        (D : ℝ) ^ 2 := by
    calc
      _ = 2 * W₂ H w *
          ((D : ℝ) ^ Fintype.card A * (D : ℝ) ^ Fintype.card B * (D : ℝ) ^ Fintype.card C) := by
            ring
      _ = _ := by rw [← hpower]; ring
  rw [div_mul_div_comm, div_mul_div_comm, hden]
  field_simp [hd, hs]


end Density

section Family

variable {I : Type*} [Fintype I] [Fintype A] [DecidableEq A] [Fintype V]
  (B : I → Type*) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

omit [Fintype I] in
/-- The matrix of active completions for an arbitrary family of flags over a
common active type is positive semidefinite. -/
theorem gluingDensity_posSemidef [Finite I] (w : Edge H → ℝ) (D : ℕ) (shared : A → Nat)
    (flags : ∀ i, ActiveFlag A (B i))
    (agree : ∀ i j a b, (flags i).adj (.inl a) (.inl b) = (flags j).adj (.inl a) (.inl b))
    (hn : ∀ i j, 2 ≤ Fintype.card A + (Fintype.card (B i) + Fintype.card (B j)))
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    (Matrix.of fun i j => gluingDensity H w D shared (flags i) (flags j)).PosSemidef := by
  have hmatrix :
      (Matrix.of fun i j => gluingDensity H w D shared (flags i) (flags j)) =
        gram (rootMeasure H w D shared) (fun i => extensionWeight H w D (flags i)) := by
    ext i j
    exact gluingDensity_eq_sum H w D shared (flags i) (flags j)
      (agree i j) (hn i j) hD hw
  rw [hmatrix]
  apply gram_posSemidef
  intro ρ
  unfold rootMeasure rootFactor
  refine div_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun a _ => ?_)) ?_
  · exact pow_nonneg (degreeDeficit_nonneg hmax (ρ a)) _
  · have hW := W₂_pos hw
    positivity

end Family

end EN.Certificate
