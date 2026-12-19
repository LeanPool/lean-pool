/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.BlockTables
public import LeanPool.ErdosNesetril.Certificate.VerifyDegree
public import LeanPool.ErdosNesetril.Certificate.Pentagon

/-! Claim 3.5 with the coefficient tables interpreted by Lemma 3.4.
The computation checks the rational residual on every canonical pattern. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The set of active mask numbers realizable by the pentagon at the specified size. -/
def pentagonKeys (n : Fin 6) : Std.HashSet ℕ :=
  Std.HashSet.ofList (((pentagonMaskTable (n.val + 2)).sort (· ≤ ·)).map Fin.val)

private theorem mem_pentagonKeys (n : Fin 6) (m : ActiveMask n) :
    m.val ∈ pentagonKeys n ↔ m ∈ pentagonMaskTable (n.val + 2) := by
  simp only [pentagonKeys, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map,
    Finset.mem_sort]
  exact ⟨fun ⟨v, hv, he⟩ => Fin.ext he ▸ hv, fun h => ⟨m, h, rfl⟩⟩

/-- The pentagon mask sets indexed by active size. -/
def pentagonTables : Array (Std.HashSet ℕ) := Array.ofFn pentagonKeys

/-- Check that a pattern has zero leaves and an active mask in the pentagon catalogue. -/
def pentagonPattern (tables : Array (Std.HashSet ℕ)) (K : Pattern) : Bool :=
  decide (∀ i, K.data.leaves i = 0) &&
    (tables[K.val.1.val]?.any (fun keys => keys.contains K.data.mask.val))

private theorem pentagonPattern_iff (K : Pattern) :
    pentagonPattern pentagonTables K = true ↔ K ∈ P5 := by
  rw [mem_P5_iff_mask]
  simp [pentagonPattern, pentagonTables, K.val.1.isLt,
    Std.HashSet.contains_iff_mem,
    mem_pentagonKeys]

/-- The sparse tables entering the exact identity. -/
structure CheckedTables where
  /-- The sparse exact coefficients of the loss objective. -/
  objective : CoefficientTable
  /-- The sparse coefficient table for each checked block. -/
  squares : List CoefficientTable

/-- Compute the exact objective and square coefficient tables after checking the degree rows. -/
def computeTables (cert : CertificateInput) : Option CheckedTables := do
  let caches := allMaskCaches
  let objective ← checkedObjective
  if cert.identities.all (checkDegreeRow caches) then
    let squares ← cert.blocks.toList.mapM (checkedBlock caches)
    return ⟨objective, squares⟩
  else none

/-- The scaled degree identities subtracted from the objective. -/
def degreeTerms (cert : CertificateInput) : List (ℚ × CoefficientTable) :=
  cert.identities.toList.map (fun row => (-row.weight, rowTable row.terms))

/-- The square coefficient tables added in the residual calculation. -/
def squareEvaluationTerms (tables : CheckedTables) : List (ℚ × CoefficientTable) :=
  tables.squares.map (fun table => (1, table))

/-- The objective coefficients after subtracting degree rows and adding the square tables. -/
def residualTable (cert : CertificateInput) (tables : CheckedTables) : CoefficientTable :=
  (degreeTerms cert ++ squareEvaluationTerms tables).foldl
    (fun out (scale, m) => addScaledTable out scale m) tables.objective

theorem coefficient_foldScaled (m : CoefficientTable) (ts : List (ℚ × CoefficientTable))
    (K : Pattern) :
    coefficient (ts.foldl (fun out (q, n) => addScaledTable out q n) m) K =
      coefficient m K + (ts.map fun (q, n) => q * coefficient n K).sum := by
  induction ts generalizing m with
  | nil => simp
  | cons a ts ih =>
    rw [List.foldl_cons, ih, coefficient_addScaledTable]
    simp [add_assoc]

/-- The exact coefficient identity of Claim 3.5, with the residual
computed by adding the verified degree and square contributions. -/
theorem residual_identity (cert : CertificateInput) (tables : CheckedTables) (K : Pattern) :
    coefficient tables.objective K =
      (cert.identities.toList.map fun row => row.weight * coefficient (rowTable row.terms) K).sum -
      (tables.squares.map fun table => coefficient table K).sum +
        coefficient (residualTable cert tables) K := by
  rw [residualTable, coefficient_foldScaled]
  simp only [List.map_append, List.sum_append, degreeTerms, squareEvaluationTerms, List.map_map,
    Function.comp_def, one_mul]
  have h (l : List WeightedRow) :
      (l.map fun row => -(row.weight * coefficient (rowTable row.terms) K)).sum =
        -(l.map fun row => row.weight * coefficient (rowTable row.terms) K).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, neg_add_rev]
      abel
  simp only [neg_mul, h]
  ring

/-- The fixed positive rational margin required away from the pentagon patterns. -/
def strictSlack : ℚ := mkRat 2998718 10000000000

/-- Check zero residual on the pentagon and the required negative bounds elsewhere. -/
def residualOK (cert : CertificateInput) (tables : Array (Std.HashSet ℕ))
    (r : CoefficientTable) (K : Pattern) : Bool :=
  if pentagonPattern tables K then coefficient r K == 0
  else decide (coefficient r K ≤ -strictSlack ∧ coefficient r K ≤ -cert.slack)

/-- Check every coefficient. The maximum residual off the pentagon
patterns equals the exact slack supplied in the certificate. -/
def checkCertified (cert : CertificateInput) : Bool :=
  match computeTables cert with
  | none => false
  | some tables =>
    let r := residualTable cert tables
    let pentagons := pentagonTables
    let patterns := verifiedPatterns
    let inside := pentagonPattern pentagons
    patterns.length == 47903 && patterns.countP inside == 259 &&
      cert.blocks.size == 351 && patterns.all (residualOK cert pentagons r) &&
      patterns.any (fun K => !inside K && coefficient r K == -cert.slack)

/-- The coefficientwise residual conclusions of Claim 3.5. The maximum
outside the pentagon patterns is attained, so the supplied slack is exact. -/
theorem certifiedResidual_exact (cert : CertificateInput) (hcert : checkCertified cert = true) :
    ∃ tables, computeTables cert = some tables ∧
      (∀ K ∈ P5, coefficient (residualTable cert tables) K = 0) ∧
      (∀ K ∉ P5, coefficient (residualTable cert tables) K ≤ -strictSlack ∧
        coefficient (residualTable cert tables) K ≤ -cert.slack) ∧
      (∃ K ∉ P5, coefficient (residualTable cert tables) K = -cert.slack) := by
  unfold checkCertified at hcert
  cases ht : computeTables cert with
  | none => simp [ht] at hcert
  | some tables =>
    simp only [ht] at hcert
    obtain ⟨hall, hpeak⟩ := Bool.and_eq_true_iff.mp hcert
    have hall := (Bool.and_eq_true_iff.mp hall).2
    refine ⟨tables, rfl, ?_, ?_, ?_⟩
    · intro K hK
      have h := List.all_eq_true.mp hall K (mem_verifiedPatterns K)
      simpa [residualOK, (pentagonPattern_iff K).mpr hK] using h
    · intro K hK
      have hh : pentagonPattern pentagonTables K = false :=
        Bool.eq_false_iff.mpr (fun h => hK ((pentagonPattern_iff K).mp h))
      have h := List.all_eq_true.mp hall K (mem_verifiedPatterns K)
      simpa [residualOK, hh] using h
    · obtain ⟨K, _, h⟩ := List.any_eq_true.mp hpeak
      obtain ⟨hK, he⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨K, fun hk => by simp [(pentagonPattern_iff K).mpr hk] at hK, eq_of_beq he⟩

private theorem degree_evaluate_zero (cert : CertificateInput)
    (hd : cert.identities.all (checkDegreeRow allMaskCaches) = true)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((degreeTerms cert).map fun (q, m) => (q : ℝ) * evaluate m (fun K => tK K H w D)).sum = 0 := by
  simp only [degreeTerms, List.map_map]
  have hm : cert.identities.toList.map
      ((fun a : ℚ × CoefficientTable => (a.1 : ℝ) * evaluate a.2 (fun K => tK K H w D)) ∘
        fun row => (-row.weight, rowTable row.terms)) =
      cert.identities.toList.map (fun _ => (0 : ℝ)) := by
    apply List.map_congr_left
    intro row hr
    have ha : cert.identities.toList.all (checkDegreeRow allMaskCaches) = true := by simpa using hd
    have hc := List.all_eq_true.mp ha row hr
    change ((-row.weight : ℚ) : ℝ) * evaluate (rowTable row.terms) (fun K => tK K H w D) = 0
    rw [checkDegreeRow_zero row hc H w D hD, mul_zero]
  rw [hm]
  simp

private theorem squares_evaluate_nonneg (cert : CertificateInput) (tables : CheckedTables)
    (hs : cert.blocks.toList.mapM (checkedBlock allMaskCaches) = some tables.squares)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ ((squareEvaluationTerms tables).map fun (q, m) => (q : ℝ) * evaluate m (fun K => tK K H
      w D)).sum := by
  have hnonneg (bs : List CertificateBlock) (ms : List CoefficientTable)
      (ht : List.Forall₂ (fun b m => checkedBlock allMaskCaches b = some m) bs ms) :
      0 ≤ (ms.map fun m => evaluate m (fun K => tK K H w D)).sum := by
    induction ht with
    | nil => simp
    | cons he _ ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (checkedBlock_nonneg H w D _ _ he hD hmax hw) ih
  have h := hnonneg _ _ (RootedFlag.mapM_witness _ _ _ hs)
  simpa only [squareEvaluationTerms, List.map_map, Function.comp_def, Prod.fst, Prod.snd,
    Rat.cast_one,
    one_mul] using h

private theorem computeTables_sound (cert : CertificateInput) (tables : CheckedTables)
    (h : computeTables cert = some tables) :
    checkedObjective = some tables.objective ∧
      cert.identities.all (checkDegreeRow allMaskCaches) = true ∧
      cert.blocks.toList.mapM (checkedBlock allMaskCaches) = some tables.squares := by
  unfold computeTables at h
  dsimp only at h
  cases ho : checkedObjective with
  | none => simp [ho] at h
  | some objective =>
    rw [ho] at h
    change (if cert.identities.all (checkDegreeRow allMaskCaches) then _ else _) = some tables at h
    split at h <;> try contradiction
    next hd =>
      cases hs : cert.blocks.toList.mapM (checkedBlock allMaskCaches) with
      | none => simp [hs] at h
      | some squares =>
        rw [hs] at h
        have he : (⟨objective, squares⟩ : CheckedTables) = tables := Option.some.inj h
        subst tables
        exact ⟨rfl, hd, rfl⟩

private theorem residual_evaluate {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0)
    (cert : CertificateInput) (tables : CheckedTables) (ht : computeTables cert = some tables) :
    objectiveExpansion H w D ≤ evaluate (residualTable cert tables) (fun K => tK K H w D) := by
  obtain ⟨ho, hd, hs⟩ := computeTables_sound cert tables ht
  rw [residualTable, evaluate_foldScaled, List.map_append, List.sum_append,
    degree_evaluate_zero cert hd H w D hD, zero_add]
  have hobj : evaluate tables.objective (fun K => tK K H w D) = objectiveExpansion H w D :=
    checkedObjective_value H w D _ ho hw
  rw [hobj]
  exact le_add_of_nonneg_right (squares_evaluate_nonneg cert tables hs H w D hD hmax hw)

theorem strictSlack_ge_c₀ : c₀ ≤ strictSlack := by
  norm_num [c₀, strictSlack, Rat.mkRat_eq_div]

private theorem residual_evaluate_bound {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hmax : H.maxDegree ≤ D) (hw₀ : ∀ e, 0 ≤ w e)
    (cert : CertificateInput) (r : CoefficientTable)
    (hr : verifiedPatterns.all (residualOK cert pentagonTables r) = true) :
    evaluate r (fun K => tK K H w D) ≤ -(c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K H w D := by
  rw [evaluate, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun K _ => ?_
  have he := List.all_eq_true.mp hr K (mem_verifiedPatterns K)
  by_cases hK : K ∈ P5
  · have h := (pentagonPattern_iff K).mpr hK
    have hz : coefficient r K = 0 := by
      simpa [residualOK, h] using he
    simp [hK, hz]
  · have h : pentagonPattern pentagonTables K = false :=
      Bool.eq_false_iff.mpr (fun he => hK ((pentagonPattern_iff K).mp he))
    have hl : coefficient r K ≤ -strictSlack := by
      have hh : coefficient r K ≤ -strictSlack ∧ coefficient r K ≤ -cert.slack := by
        simpa [residualOK, h] using he
      exact hh.1
    have hle : (coefficient r K : ℝ) ≤ -(c₀ : ℝ) := by
      exact_mod_cast hl.trans (neg_le_neg strictSlack_ge_c₀)
    simpa [hK] using mul_le_mul_of_nonneg_right hle (tK_nonneg K hmax hw₀)

/-- Proposition 3.6 follows from a successful exact check of the certificate. -/
theorem mainInequality_of_check (cert : CertificateInput) (hcert : checkCertified cert = true) :
    MainInequality := by
  unfold checkCertified at hcert
  cases ht : computeTables cert with
  | none => simp [ht] at hcert
  | some tables =>
    simp only [ht] at hcert
    have hres : verifiedPatterns.all (residualOK cert pentagonTables (residualTable cert
      tables)) = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcert).1).2
    intro V _ _ H _ D hD hmax w hw₀ hw
    have ho := objectiveExpansion_eq H w D
    have hb := (residual_evaluate H w D hD hmax hw cert tables ht).trans
      (residual_evaluate_bound H w D hmax hw₀ cert _ hres)
    apply loss_le_of_objective H D w (fun K => (coefficient tables.objective K : ℝ)) hD hw
    · exact ho.symm.trans (checkedObjective_value H w D _ (computeTables_sound _ _ ht).1 hw).symm
    · rwa [show (∑ K : Pattern, (coefficient tables.objective K : ℝ) * tK K H w D) =
        objectiveExpansion H w D from
        checkedObjective_value H w D _ (computeTables_sound _ _ ht).1 hw]

end EN.Certificate
