/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.ExtendPattern
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith

/-! The fixed patterns used in Lemma 6.2. Vertices of the path are labelled
b, c, a, d in that order, so extending a tuple adds one new position at the end. -/

@[expose] public section

/- EN.Stability.PathPatterns -/
section


namespace EN

namespace Stability

/-- The two positions of the repeated mark. -/
def edgeAdj (i j : Fin 2) : Bool := i != j

/-- The signature of the first end of the path on the marked edge. -/
def leftSignature (i : Fin 2) : Bool := i == 0

/-- The active graph on the three positions b, c, a. -/
def pathThreeAdj := extendAdj edgeAdj leftSignature

/-- The signature of the second end of the path on the positions b, c, a. -/
def rightSignature (i : Fin 3) : Bool := i == 1

/-- The active graph on the four positions b, c, a, d. -/
def pathFourAdj := extendAdj pathThreeAdj rightSignature

/-- The middle edge bc is the repeated mark of the path. -/
def pathMark : Fin 4 × Fin 4 := (0, 1)

/-- The signature encoded by the indicated mask in the order b, c, a, d. -/
def pathSignature (mask : Fin 16) (i : Fin 4) : Bool := mask.val.testBit i.val

/-- The canonical representative of the path K_P. -/
def pathPatternData : LabelledPattern 4 := ⟨13, (0, 1), (0, 1), fun _ => 0⟩

/-- The canonical representative of the path K_P. -/
def pathPattern : Pattern := ⟨⟨2, pathPatternData⟩, by decide⟩

/-- The canonical representative of the cycle K_C. -/
def cyclePatternData : LabelledPattern 5 := ⟨220, (0, 3), (0, 3), fun _ => 0⟩

/-- The canonical representative of the cycle K_C. -/
def cyclePattern : Pattern := ⟨⟨3, cyclePatternData⟩, by decide +kernel⟩

/-- The canonical representative of the path with an inactive leaf at a. -/
def pathLeafData : LabelledPattern 4 :=
  ⟨13, (0, 1), (0, 1), fun i => if i = 3 then 1 else 0⟩

/-- The canonical representative of the path with an inactive leaf at a. -/
def pathLeaf : Pattern := ⟨⟨2, pathLeafData⟩, by decide⟩

/-- The seven active extensions bounded by the error mass in Lemma 6.2,
indexed by their signatures in the order b, c, a, d. -/
def exceptionalSignatures : Finset (Fin 16) := {4, 5, 7, 10, 13, 14, 15}

/-- Canonical representatives for the five isomorphism classes of the
exceptional signatures. The values at other indices are unused. -/
def exceptionalPatternData (mask : Fin 16) : LabelledPattern 5 :=
  match mask.val with
  | 4 => ⟨58, (0, 2), (0, 2), fun _ => 0⟩
  | 5 | 10 => ⟨185, (0, 1), (0, 1), fun _ => 0⟩
  | 7 => ⟨187, (0, 1), (0, 1), fun _ => 0⟩
  | 13 | 14 => ⟨221, (0, 3), (0, 3), fun _ => 0⟩
  | _ => ⟨223, (1, 2), (1, 2), fun _ => 0⟩

/-- The image of the four old labels and the new last label in a canonical
representative of an exceptional signature. -/
def exceptionalRelabel (mask : Fin 16) : Fin 5 → Fin 5 :=
  match mask.val with
  | 4 => ![2, 0, 1, 4, 3]
  | 5 => ![1, 0, 2, 4, 3]
  | 7 => ![1, 0, 3, 4, 2]
  | 10 => ![0, 1, 4, 2, 3]
  | 13 => ![0, 3, 4, 2, 1]
  | 14 => ![3, 0, 2, 4, 1]
  | _ => ![1, 2, 4, 3, 0]

theorem exceptional_valid (mask : Fin 16) :
    mask ∈ exceptionalSignatures → (exceptionalPatternData mask).valid := by
  intro h
  simp only [exceptionalSignatures, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h <;> subst mask <;> decide +kernel

/-- The representative of an exceptional active extension. -/
def exceptionalPattern (mask : Fin 16) (h : mask ∈ exceptionalSignatures) : Pattern :=
  ⟨⟨3, exceptionalPatternData mask⟩, exceptional_valid mask h⟩

/-- Adjacency in the cycle on five cyclically indexed parts. -/
def cycleAdj (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

instance (i j : Fin 5) : Decidable (cycleAdj i j) := by
  unfold cycleAdj
  infer_instance

private theorem cycle_no_triangle (i j k : Fin 5) :
    cycleAdj i j → cycleAdj j k → ¬cycleAdj i k := by
  revert i j k
  decide

private theorem next_forward (i j k : Fin 5) :
    i + 1 = j → cycleAdj j k → i ≠ k → j + 1 = k := by
  revert i j k
  decide

private theorem next_backward (i j k : Fin 5) :
    j + 1 = i → cycleAdj j k → i ≠ k → k + 1 = j := by
  revert i j k
  decide

private theorem close_forward (i j k l m : Fin 5) (h₁ : i + 1 = j) (h₂ : j + 1 = k)
    (h₃ : k + 1 = l) (h₄ : l + 1 = m) : cycleAdj i m := by
  subst j k l m
  revert i
  decide

private theorem close_backward (i j k l m : Fin 5) (h₁ : j + 1 = i) (h₂ : k + 1 = j)
    (h₃ : l + 1 = k) (h₄ : m + 1 = l) : cycleAdj i m := by
  subst i j k l
  revert m
  decide

private theorem exceptional_triangle (mask : Fin 16) :
    mask ∈ exceptionalSignatures → mask ≠ 4 →
      ∃ i j k, (exceptionalPatternData mask).adjacent i j = true ∧
        (exceptionalPatternData mask).adjacent j k = true ∧
        (exceptionalPatternData mask).adjacent i k = true := by
  revert mask
  decide

theorem exceptional_outside (mask : Fin 16) (h : mask ∈ exceptionalSignatures) :
    exceptionalPattern mask h ∉ P5 := by
  rintro ⟨_, φ, hφ⟩
  change ∀ i j : Fin 5,
    (exceptionalPatternData mask).adjacent i j = true ↔ cycleAdj (φ i) (φ j) at hφ
  by_cases hp : mask = 4
  · subst mask
    have h₁ := (hφ 4 0).mp (by decide)
    have h₂ := (hφ 0 2).mp (by decide)
    have h₃ := (hφ 2 1).mp (by decide)
    have h₄ := (hφ 1 3).mp (by decide)
    have hd₁ : φ 4 ≠ φ 2 := fun e =>
      (by decide : (exceptionalPatternData 4).adjacent 4 1 ≠ true)
        ((hφ 4 1).mpr (e ▸ h₃))
    have hd₂ : φ 0 ≠ φ 1 := fun e =>
      (by decide : (exceptionalPatternData 4).adjacent 0 3 ≠ true)
        ((hφ 0 3).mpr (e ▸ h₄))
    have hd₃ : φ 2 ≠ φ 3 := fun e =>
      (by decide : (exceptionalPatternData 4).adjacent 0 3 ≠ true)
        ((hφ 0 3).mpr (e ▸ h₂))
    apply (by decide : (exceptionalPatternData 4).adjacent 4 3 ≠ true)
    apply (hφ 4 3).mpr
    rcases h₁ with h₁ | h₁
    · have s₂ := next_forward _ _ _ h₁ h₂ hd₁
      have s₃ := next_forward _ _ _ s₂ h₃ hd₂
      exact close_forward _ _ _ _ _ h₁ s₂ s₃ (next_forward _ _ _ s₃ h₄ hd₃)
    · have s₂ := next_backward _ _ _ h₁ h₂ hd₁
      have s₃ := next_backward _ _ _ s₂ h₃ hd₂
      exact close_backward _ _ _ _ _ h₁ s₂ s₃ (next_backward _ _ _ s₃ h₄ hd₃)
  · obtain ⟨i, j, k, hij, hjk, hik⟩ := exceptional_triangle mask h hp
    exact cycle_no_triangle _ _ _ ((hφ i j).mp hij) ((hφ j k).mp hjk) ((hφ i k).mp hik)

theorem pathLeaf_outside : pathLeaf ∉ P5 := by decide

theorem exceptional_relabel_spec (mask : Fin 16) (h : mask ∈ exceptionalSignatures) :
    Function.Bijective (exceptionalRelabel mask) ∧
      (∀ i j, extendAdj pathFourAdj (pathSignature mask) i j =
        (exceptionalPatternData mask).adjacent
          (exceptionalRelabel mask i) (exceptionalRelabel mask j)) ∧
      ((exceptionalRelabel mask 0, exceptionalRelabel mask 1) =
        (exceptionalPatternData mask).firstMark ∨
       (exceptionalRelabel mask 1, exceptionalRelabel mask 0) =
        (exceptionalPatternData mask).firstMark) ∧
      (∀ i, (exceptionalPatternData mask).leaves i = 0) ∧
      (exceptionalPatternData mask).secondMark = (exceptionalPatternData mask).firstMark := by
  revert h mask
  decide

section Densities

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The density of the extension of the marked path by an active position. -/
noncomputable def pathExtensionDensity (sig : Fin 4 → Bool) : ℝ :=
  doubleMarkedDensity H w D (extendAdj pathFourAdj sig)
    (pathMark.1.castSucc, pathMark.2.castSucc) (fun _ => 0)

/-- The two labellings of the central marked path give the same density. -/
theorem pathDensity_eq :
    doubleMarkedDensity H w D pathFourAdj pathMark (fun _ => 0) = tK pathPattern H w D := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  rw [tK_eq_doubleMarkedDensity H w D pathPattern (by rfl)]
  exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _
    (show ∀ i j, _ from by decide) (show ∀ i, _ from by decide)
    (show _ ∨ _ from Or.inl rfl)

/-- Closing the path by a fifth active position gives the cycle K_C. -/
theorem cycleDensity_eq : pathExtensionDensity H w D (pathSignature 12) =
    tK cyclePattern H w D := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 3, 4, 2, 1] (by decide)
  rw [tK_eq_doubleMarkedDensity H w D cyclePattern (by rfl)]
  exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _
    (show ∀ i j, _ from by decide) (show ∀ i, _ from by decide)
    (show _ ∨ _ from Or.inl rfl)

/-- Attaching an inactive leaf at a gives the corresponding canonical pattern. -/
theorem pathLeafDensity_eq :
    doubleMarkedDensity H w D pathFourAdj pathMark (fun i => if i = 2 then 1 else 0) =
      tK pathLeaf H w D := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  rw [tK_eq_doubleMarkedDensity H w D pathLeaf (by rfl)]
  exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _
    (show ∀ i j, _ from by decide) (show ∀ i, _ from by decide)
    (show _ ∨ _ from Or.inl rfl)

/-- Each exceptional active extension of the path is bounded by ε. -/
theorem pathExtensionDensity_le_bad (mask : Fin 16) (hm : mask ∈ exceptionalSignatures)
    (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    pathExtensionDensity H w D (pathSignature mask) ≤ badPatternMass H w D := by
  let K := exceptionalPattern mask hm
  obtain ⟨hbij, hadj, hmark, hleaves, hrepeat⟩ := exceptional_relabel_spec mask hm
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective (exceptionalRelabel mask) hbij
  have heq : pathExtensionDensity H w D (pathSignature mask) = tK K H w D := by
    have hrep : K.data.secondMark = K.data.firstMark := hrepeat
    rw [tK_eq_doubleMarkedDensity H w D K hrep]
    exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _
      hadj (fun i => by
        change 0 = ((exceptionalPatternData mask).leaves (σ i)).val
        rw [hleaves]
        rfl) hmark
  rw [heq]
  exact tK_le_badPatternMass K (exceptional_outside mask hm) hD hw

end Densities

end Stability

end EN
end

/- EN.Stability.PathMoments -/
section
/- The weighted first and second moments of the number of path extensions. -/

namespace EN.Stability

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ)

/-- Read the underlying unordered edge of an oriented edge. -/
def dartEdge (d : H.Dart) : Edge H := ⟨d.edge, d.edge_mem⟩

omit [DecidableEq V] in
theorem sum_dartWeight (f : Edge H → ℝ) :
    (∑ d : H.Dart, f (dartEdge H d)) = 2 * ∑ e, f e := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (dartEdge H), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ d : H.Dart with dartEdge H d = e, f (dartEdge H d)) =
        ∑ _d : H.Dart with dartEdge H _d = e, f e := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2]
    _ = 2 * f e := by
      have hf : Finset.univ.filter (fun d : H.Dart => dartEdge H d = e) =
          Finset.univ.filter (fun d : H.Dart => d.edge = e.val) := by
        ext d
        simp [dartEdge, Subtype.ext_iff]
      rw [Finset.sum_const, hf, H.dart_edge_fiber_card e e.property]
      simp [two_mul]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem respects_edgeAdj (π : Fin 2 → V) :
    RespectsAdjacency H edgeAdj π ↔ H.Adj (π 0) (π 1) := by
  constructor
  · intro h
    exact (h 0 1 (by decide)).mp (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · simpa [edgeAdj] using h
    · simpa [edgeAdj] using h.symm
    · contradiction

omit [DecidableEq V] in
theorem sum_markedMaps_over_darts (F : (Fin 2 → V) → ℝ) :
    (∑ π : Fin 2 → V, if RespectsAdjacency H edgeAdj π then F π else 0) =
      ∑ d : H.Dart, F ![d.fst, d.snd] := by
  let asDart : {p : V × V // H.Adj p.1 p.2} ≃ H.Dart :=
    { toFun := fun p => ⟨p.val, p.property⟩
      invFun := fun d => ⟨d.toProd, d.adj⟩
      left_inv := fun d => by cases d; rfl
      right_inv := fun d => by cases d; rfl }
  let en : {π : Fin 2 → V // RespectsAdjacency H edgeAdj π} ≃ H.Dart :=
    ((finTwoArrowEquiv V).subtypeEquiv (respects_edgeAdj H)).trans asDart
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Fintype.sum_equiv en
  intro π
  congr 1
  apply (finTwoArrowEquiv V).injective
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem weightAt_dart (d : H.Dart) : weightAt H w d.fst d.snd = w (dartEdge H d) := by
  unfold weightAt
  exact dite_eq_left d.adj

omit [DecidableEq V] in
private theorem markedMapSum_edge :
    markedMapSum H w edgeAdj (0, 1) = 2 * W₂ H w := by
  classical
  unfold markedMapSum
  rw [sum_markedMaps_over_darts]
  simpa [W₂] using sum_dartWeight H (fun e => w e ^ 2)

omit [DecidableEq V] in
/-- The weighted triple count is at most 2 D W₂. -/
theorem markedMapSum_pathThree_le (D : ℕ) (hD : H.maxDegree ≤ D) :
    markedMapSum H w pathThreeAdj (0, 1) ≤ 2 * D * W₂ H w := by
  classical
  have hneigh (π : Fin 2 → V) := H.degree_le_maxDegree (π 0) |>.trans hD
  have hsingle : leftSignature 0 = true := by decide
  have hone : (∑ sig : Fin 2 → Bool with sig 0 = true,
      markedMapSum H w (extendAdj edgeAdj sig) ((0 : Fin 2).castSucc, (1 : Fin 2).castSucc)) =
    ∑ π : Fin 2 → V, if RespectsAdjacency H edgeAdj π then
      weightAt H w (π 0) (π 1) ^ 2 * (H.degree (π 0) : ℝ) else 0 :=
    sum_markedMapSum_extendAdj H w edgeAdj (0, 1) 0
  have hle :
      markedMapSum H w pathThreeAdj (0, 1) ≤
        ∑ π : Fin 2 → V, if RespectsAdjacency H edgeAdj π then
          weightAt H w (π 0) (π 1) ^ 2 * (H.degree (π 0) : ℝ) else 0 := by
    rw [← hone]
    apply Finset.single_le_sum
      (f := fun sig =>
        markedMapSum H w (extendAdj edgeAdj sig) ((0 : Fin 2).castSucc, (1 : Fin 2).castSucc))
    · intro sig _
      unfold markedMapSum
      exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsingle⟩
  calc
    _ ≤ (∑ π : Fin 2 → V, if RespectsAdjacency H edgeAdj π then
          weightAt H w (π 0) (π 1) ^ 2 else 0) * D := by
        refine hle.trans ?_
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro π _
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hneigh π) (sq_nonneg _)
        · simp
    _ = _ := by
      change markedMapSum H w edgeAdj (0, 1) * D = _
      rw [markedMapSum_edge]
      ring

/-- The weight of the marked edge, set to zero on triples that are not paths. -/
noncomputable def tripleWeight (π : Fin 3 → V) : ℝ :=
  if RespectsAdjacency H pathThreeAdj π then weightAt H w (π 0) (π 1) else 0

/-- The number of choices that extend a triple to the marked four-position path. -/
noncomputable def pathExtensions (π : Fin 3 → V) : ℝ :=
  ∑ z : V, if activeSignature H π z = rightSignature then 1 else 0

omit [DecidableEq V] in
private theorem pathFirstMoment :
    markedMapSum H w pathFourAdj pathMark =
      ∑ π : Fin 3 → V, tripleWeight H w π ^ 2 * pathExtensions H π := by
  change markedMapSum H w (extendAdj pathThreeAdj rightSignature)
      ((0 : Fin 3).castSucc, (1 : Fin 3).castSucc) = _
  rw [markedMapSum_extendAdj H w pathThreeAdj (0, 1) rightSignature]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : RespectsAdjacency H pathThreeAdj π
  · simp only [tripleWeight, pathExtensions, Finset.mul_sum, hπ, true_and, ite_true]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  · simp [tripleWeight, hπ]

omit [Fintype V] [DecidableEq V] in
private theorem signature_snoc (π : Fin 3 → V) (d z : V) :
    activeSignature H (Fin.snoc π d) z =
      Fin.snoc (activeSignature H π z) (decide (H.Adj d z)) := by
  funext i
  induction i using Fin.lastCases <;>
    simp only [activeSignature, Fin.snoc_last, Fin.snoc_castSucc]

omit [DecidableEq V] in
private theorem pathSecondMoment :
    markedMapSum H w (extendAdj pathFourAdj (pathSignature 2))
        (pathMark.1.castSucc, pathMark.2.castSucc) +
      markedMapSum H w (extendAdj pathFourAdj (pathSignature 10))
        (pathMark.1.castSucc, pathMark.2.castSucc) =
      ∑ π : Fin 3 → V, tripleWeight H w π ^ 2 * pathExtensions H π ^ 2 := by
  simp only [markedMapSum_extendAdj, ← Finset.sum_add_distrib]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [pathMark]
  change (∑ d : V, ∑ z : V,
      ((if RespectsAdjacency H pathFourAdj (Fin.snoc π d) ∧
          activeSignature H (Fin.snoc π d) z = pathSignature 2 then
            weightAt H w (π 0) (π 1) ^ 2 else 0) +
        (if RespectsAdjacency H pathFourAdj (Fin.snoc π d) ∧
          activeSignature H (Fin.snoc π d) z = pathSignature 10 then
            weightAt H w (π 0) (π 1) ^ 2 else 0))) = _
  have hsig0 : pathSignature 2 = Fin.snoc rightSignature false := by decide
  have hsig1 : pathSignature 10 = Fin.snoc rightSignature true := by decide
  simp only [pathFourAdj, respectsAdjacency_extendAdj, signature_snoc, hsig0, hsig1,
    Fin.snoc_inj]
  by_cases hp : RespectsAdjacency H pathThreeAdj π
  · simp only [tripleWeight, pathExtensions, hp, true_and, ite_true, pow_two]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hd : activeSignature H π d = rightSignature <;>
      by_cases hz : activeSignature H π z = rightSignature <;>
      by_cases hdz : H.Adj d z <;>
      simp [hd, hz, hdz]
  · simp [tripleWeight, hp]

omit [DecidableEq V] in
/-- Cauchy--Schwarz on the triple weights and their extension counts. -/
theorem markedMapSum_pathFour_sq_le (D : ℕ) (hD : H.maxDegree ≤ D) :
    markedMapSum H w pathFourAdj pathMark ^ 2 ≤
      (2 * D * W₂ H w) *
        (markedMapSum H w (extendAdj pathFourAdj (pathSignature 2))
            (pathMark.1.castSucc, pathMark.2.castSucc) +
          markedMapSum H w (extendAdj pathFourAdj (pathSignature 10))
            (pathMark.1.castSucc, pathMark.2.castSucc)) := by
  classical
  rw [pathFirstMoment, pathSecondMoment]
  have htotal : (∑ π : Fin 3 → V, tripleWeight H w π ^ 2) ≤ 2 * D * W₂ H w := by
    have h := markedMapSum_pathThree_le H w D hD
    simpa only [markedMapSum, tripleWeight, ite_pow, zero_pow (by decide : 2 ≠ 0)] using h
  have hnonneg :
      0 ≤ ∑ π : Fin 3 → V, tripleWeight H w π ^ 2 * pathExtensions H π ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (∑ π : Fin 3 → V, tripleWeight H w π ^ 2) *
        (∑ π : Fin 3 → V, tripleWeight H w π ^ 2 * pathExtensions H π ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin 3 → V)) (tripleWeight H w)
        (fun π => tripleWeight H w π * pathExtensions H π)
      simp only [mul_pow] at h
      simpa only [pow_two, mul_assoc] using h
    _ ≤ _ := mul_le_mul_of_nonneg_right htotal hnonneg

end EN.Stability
end
