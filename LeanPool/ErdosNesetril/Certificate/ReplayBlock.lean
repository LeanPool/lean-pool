/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluing
public import LeanPool.ErdosNesetril.Certificate.ReplaySparse
public import LeanPool.ErdosNesetril.Certificate.SquareMatrix

/-! Kernel replay of a certificate block, with separate claims for rational
coefficients and the gluing of each pair of flags. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Decode the two flags using their certificate indices, then compute the
numeric gluing inputs. -/
def replayBlockInputs (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size) : Option (List (Fin 6 × ReplayLabel)) := do
  let f ← decodeFlag root block.flags[i.val]
  let g ← decodeFlag root block.flags[j.val]
  f.replayGluingInputs g

theorem replayBlockInputs_eq (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (f : RootedFlag root.graph root.status (Fin block.flags[i.val].extensionSize))
    (g : RootedFlag root.graph root.status (Fin block.flags[j.val].extensionSize))
    (hf : decodeFlag root block.flags[i.val] = some f)
    (hg : decodeFlag root block.flags[j.val] = some g) :
    replayBlockInputs block root i j = f.replayGluingInputs g := by
  simp [replayBlockInputs, hf, hg]

/-- Read one matrix entry directly from the weighted outer products. -/
def replaySquareCoefficient (block : CertificateBlock) (i j : ℕ) : ℚ :=
  (block.squares.toList.map fun sq =>
    (sq.vectors.toList.map fun v => sq.weight * (sparseCoefficient i v.toList : ℤ) *
      (sparseCoefficient j v.toList : ℤ)).sum).sum

theorem replaySquareCoefficient_eq (block : CertificateBlock) (i j : ℕ) :
    replaySquareCoefficient block i j = (squareTable block).getD (i, j) 0 :=
  (squareTable_coefficient block i j).symm

/-- Interpret a list of serialized gluing completions, keeping multiplicity. -/
def gluingKeysTable (keys : List PatternKey) : CoefficientTable :=
  (keys.map fun k => (k, 1)).foldl addSparseTerm ∅

theorem evaluate_gluingKeysTable (ps : List Pattern) (t : Pattern → ℝ) :
    evaluate (gluingKeysTable (ps.map serialize)) t = (ps.map t).sum := by
  change (∑ K : Pattern, ((gluingKeysTable (ps.map serialize)).getD (serialize K) 0 : ℝ) * t K) = _
  have h : gluingKeysTable (ps.map serialize) = accumulatePatterns (ps.map fun k => (k, 1)) := by
    simp [gluingKeysTable, accumulatePatterns, List.map_map, Function.comp_def]
  rw [h, dot_accumulatePatterns]
  simp [List.map_map, Function.comp_def]

/-- Add the verified gluing tables, weighted by the verified matrix entries. -/
def replayBlockTable {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) : CoefficientTable :=
  ((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => (q i j, gluingKeysTable (keys i j))).foldl
      (fun out (q, table) => addScaledTable out q table) ∅

/-- The same block as a list of uncollected rational terms. -/
def replayBlockTerms {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) : List (PatternKey × ℚ) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (keys i j).map fun key => (key, q i j)

private theorem getD_foldScaled (out : CoefficientTable) (ts : List (ℚ × CoefficientTable))
    (p : PatternKey) :
    (ts.foldl (fun out (q, table) => addScaledTable out q table) out).getD p 0 =
      out.getD p 0 + (ts.map fun (q, table) => q * table.getD p 0).sum := by
  induction ts generalizing out with
  | nil => simp
  | cons a ts ih =>
    rw [List.foldl_cons, ih]
    simp only [addScaledTable, getD_foldSparse, sparseCoefficient_scale, sparseCoefficient_toList,
      List.map_cons, List.sum_cons, add_assoc]

private theorem sparseCoefficient_map_const (p : PatternKey) (q : ℚ) (keys : List PatternKey) :
    sparseCoefficient p (keys.map fun key => (key, q)) =
      q * sparseCoefficient p (keys.map fun key => (key, 1)) := by
  simpa [List.map_map, Function.comp_def] using
    sparseCoefficient_scale p q (keys.map fun key => (key, 1))

private theorem sum_map_flatMap {A B R : Type*} [AddMonoid R]
    (l : List A) (g : A → List B) (f : B → R) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem coefficient_replayBlockTerms {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (p : PatternKey) :
    sparseCoefficient p (replayBlockTerms q keys) = (replayBlockTable q keys).getD p 0 := by
  simp only [replayBlockTerms, replayBlockTable, getD_foldScaled, Std.HashMap.getD_empty,
    zero_add, sparseCoefficient_flatMap, sum_map_flatMap, List.map_map,
    Function.comp_def, gluingKeysTable, getD_sparseSum]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  apply List.map_congr_left
  intro j _
  exact sparseCoefficient_map_const p (q i j) (keys i j)

private theorem sum_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  classical
  have h : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [← h]
  exact (List.sum_toFinset f (List.nodup_finRange n)).symm

theorem evaluate_replayBlockTable {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (t : Pattern → ℝ) :
    evaluate (replayBlockTable q keys) t =
      ∑ i, ∑ j, (q i j : ℝ) * evaluate (gluingKeysTable (keys i j)) t := by
  simp only [replayBlockTable, evaluate_foldScaled, evaluate_empty, zero_add,
    sum_map_flatMap, List.map_map, Function.comp_def, sum_finRange]

/-- The replayed block evaluates to a nonnegative quadratic form in the
weighted densities of flags. -/
theorem replayBlock_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (block : CertificateBlock) (root : TypeKey) [Nonempty (Fin root.size)]
    (flags : (i : Fin block.flags.size) →
      RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize))
    (q : Fin block.flags.size → Fin block.flags.size → ℚ)
    (keys : Fin block.flags.size → Fin block.flags.size → List PatternKey)
    (hq : ∀ i j, q i j = replaySquareCoefficient block i.val j.val)
    (hkeys : ∀ i j, (flags i).replayGluing (flags j) = some (keys i j))
    (hweights : ∀ s ∈ block.squares.toList, 0 ≤ s.weight)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayBlockTable q keys) (fun K => tK K H w D) := by
  rw [evaluate_replayBlockTable]
  have hentry (i j : Fin block.flags.size) :
      evaluate (gluingKeysTable (keys i j)) (fun K => tK K H w D) =
        RootedFlag.labelledGluingDensity H w D (flags i) (flags j) := by
    obtain ⟨ps, hps, hvalue⟩ := RootedFlag.replayGluing_density H w D _ _ _ (hkeys i j)
    rw [← hps, evaluate_gluingKeysTable, hvalue]
  simp_rw [hq, replaySquareCoefficient_eq, hentry]
  exact squareTable_nonneg block _ (RootedFlag.densityMatrix_posSemidef _ H w D flags hD hmax hw)
    hweights

end EN.Certificate
