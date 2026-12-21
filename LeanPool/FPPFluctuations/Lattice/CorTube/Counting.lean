/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.IntSparseCount.Dividers
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

/-! Counting lists of boxed displacements and rounded costs with a common total budget. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Lists with a prescribed number of pieces and a bound on the sum of their recorded costs. -/
def CorTubeRecord (k : ℤ) (m T q : ℕ) :=
  (Fin q → corBox k 0 m) × {t : Fin q → ℕ // (∑ i, t i) ≤ T}

noncomputable instance (k : ℤ) (m T q : ℕ) : Fintype (CorTubeRecord k m T q) := by
  classical
  haveI := (corBox_finite k 0 m).fintype
  let f (t : {t : Fin q → ℕ // (∑ i, t i) ≤ T}) (i : Fin q) : Fin (T + 1) :=
    ⟨t.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (t.val j))
      (Finset.mem_univ i)).trans t.property)⟩
  letI := Fintype.ofInjective f (fun a b h => Subtype.ext (funext fun i =>
    congrArg (fun g : Fin q → Fin (T + 1) => (g i).val) h))
  unfold CorTubeRecord
  infer_instance

private theorem corTube_dividers_set_injective (q D : ℕ) :
    Function.Injective (fun a : {a : Fin q → ℕ // (∑ i, a i) ≤ D} =>
      Finset.image (intSparseDividers a) Finset.univ) := by
  intro a b hab
  apply intSparse_dividers_injective q D
  let S := Finset.image (intSparseDividers a) Finset.univ
  have hcard : S.card = q := by
    simp [S, Finset.card_image_of_injective _ (intSparseDividers a).injective]
  have ha (i : Fin q) : intSparseDividers a i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hb (i : Fin q) : intSparseDividers b i ∈ S := by
    change S = Finset.image (intSparseDividers b) Finset.univ at hab
    rw [hab]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (Finset.orderEmbOfFin_unique' hcard ha).trans
    (Finset.orderEmbOfFin_unique' hcard hb).symm

private theorem corTube_sum_div_le {q T m : ℕ} (hm : 0 < m)
    (t : Fin q → ℕ) (ht : (∑ i, t i) ≤ T) : (∑ i, t i / m) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm, Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (t i) m).trans ht

private def corTube_record_code (k : ℤ) {m T q : ℕ} (hm : 0 < m)
    (a : CorTubeRecord k m T q) :
    (Fin q → corBox k 0 m) × (Fin q → Fin m) × Finset (Fin (T / m + q)) :=
  (a.1, fun i => ⟨a.2.val i % m, Nat.mod_lt _ hm⟩,
    Finset.image (intSparseDividers
      ⟨fun i => a.2.val i / m, corTube_sum_div_le hm a.2.val a.2.property⟩) Finset.univ)

private theorem corTube_record_code_injective (k : ℤ) {m T q : ℕ} (hm : 0 < m) :
    Function.Injective (corTube_record_code k (T := T) (q := q) hm) := by
  intro a b hab
  have hdisp := congrArg Prod.fst hab
  have hmod (i : Fin q) := congrArg (fun w : (Fin q → corBox k 0 m) ×
    (Fin q → Fin m) × Finset (Fin (T / m + q)) => (w.2.1 i).val) hab
  have hdiv := corTube_dividers_set_injective q (T / m) (congrArg (fun w => w.2.2) hab)
  change a.1 = b.1 at hdisp
  apply Prod.ext hdisp
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : {a : Fin q → ℕ // (∑ i, a i) ≤ T / m} => w.val i) hdiv
  change a.2.val i / m = b.2.val i / m at he
  have hh : a.2.val i % m = b.2.val i % m := hmod i
  calc a.2.val i = a.2.val i % m + m * (a.2.val i / m) := (Nat.mod_add_div _ _).symm
    _ = b.2.val i % m + m * (b.2.val i / m) := by rw [he, hh]
    _ = b.2.val i := Nat.mod_add_div _ _

/-- Divide each cost by the box radius. The remainders give at most `m^q` choices and the
quotients are a weak composition with a budget of `T/m`. -/
theorem corTube_card_record_le (k : ℤ) {m T q : ℕ} (hm : 0 < m) :
    Fintype.card (CorTubeRecord k m T q) ≤ (2 * (2 * m + 1) ^ 2 * m) ^ q * 2 ^ (T / m) := by
  classical
  let := (corBox_finite k 0 m).fintype
  have hcard : Fintype.card (corBox k 0 m) ≤ (2 * m + 1) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact corBox_ncard_le k 0 m
  have h := Fintype.card_le_of_injective _ (corTube_record_code_injective k (T := T) (q := q) hm)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset] at h
  refine h.trans ?_
  calc
    Fintype.card (corBox k 0 m) ^ q * (m ^ q * 2 ^ (T / m + q)) ≤
        ((2 * m + 1) ^ 2) ^ q * (m ^ q * 2 ^ (T / m + q)) := by gcongr
    _ = _ := by simp only [mul_pow, pow_add]; ring

end FPPLattice
