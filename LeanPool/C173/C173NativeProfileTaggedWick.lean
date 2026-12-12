/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call41NativeStaticSelection
public import LeanPool.C173.C173Call41LiteralK4
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! # Tag-preserving native four-center Rook–Shrikhande Wick selection -/
@[expose] public section
noncomputable section
namespace C173.Call47

open Call05 Call35
open Call41 (literalClass literalScale literalK4)

/-- Erase a transformed-flag label only for the finite graph feasibility
test. The original row continues to carry every scalar and flag. -/
def nativeProfileCenterAtom {n : ℕ} (a : Atom (Fin n × Bool)) : Atom (Fin n) :=
  match a with
  | .mean i => .mean i.1
  | .pair c i j => .pair c i.1 j.1

/-- Covariance factor for arbitrary tagged scalar weights after imposing
the literal original-site identity, adjacency or free constraint. -/
def nativeProfileTaggedCov {n : ℕ} (adj : ℕ → ℕ → Bool) (f : Fin n → ℕ)
    (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (c : Color) (a b : Fin n × Bool) : ℝ :=
  match c with
  | .identity => if f a.1 = f b.1 then w c a b else 0
  | .adjacency => if adj (f a.1) (f b.1) then w c a b else 0
  | .free => w c a b

/-- The original transformed flags alter scalar weights but not the
finite site constraints. Erasure is only on the feasibility branch. -/
theorem nativeProfile_tagged_row_factor {n : ℕ} (adj : ℕ → ℕ → Bool) (f : Fin n → ℕ)
    (μ : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (r : Row (Fin n × Bool)) :
    rowValue μ (nativeProfileTaggedCov adj f w) r =
      if (r.map nativeProfileCenterAtom).all (feasibleAtom adj f)
      then rowValue μ w r else 0 := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    cases h with
    | mean i =>
      simp only [rowValue,ih,List.map_cons,List.all_cons,nativeProfileCenterAtom,
        feasibleAtom,Bool.true_and]
      cases hR : (List.map nativeProfileCenterAtom r).all (feasibleAtom adj f) <;> simp
    | pair k i j =>
      cases k with
      | identity =>
        by_cases hI : f i.1 = f j.1 <;>
          cases hR : (List.map nativeProfileCenterAtom r).all (feasibleAtom adj f) <;>
          simp [rowValue,ih,nativeProfileCenterAtom,feasibleAtom,nativeProfileTaggedCov,hI,hR]
      | adjacency =>
        cases hA : adj (f i.1) (f j.1) <;>
          cases hR : (List.map nativeProfileCenterAtom r).all (feasibleAtom adj f) <;>
          simp [rowValue,ih,nativeProfileCenterAtom,feasibleAtom,nativeProfileTaggedCov,hA,hR]
      | free =>
        cases hR : (List.map nativeProfileCenterAtom r).all (feasibleAtom adj f) <;>
          simp [rowValue,ih,nativeProfileCenterAtom,feasibleAtom,nativeProfileTaggedCov,hR]

private theorem tagged_site_sum {n : ℕ} (adj : ℕ → ℕ → Bool) (sites : List (Fin n → ℕ))
    (μ : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (r : Row (Fin n × Bool)) :
    sumRows (fun f ↦ rowValue μ (nativeProfileTaggedCov adj f w) r) sites =
      (feasibleCount adj sites (r.map nativeProfileCenterAtom) : ℝ) * rowValue μ w r := by
  induction sites with
  | nil => simp [sumRows,feasibleCount]
  | cons f fs ih =>
    change rowValue μ (nativeProfileTaggedCov adj f w) r +
      sumRows (fun f ↦ rowValue μ (nativeProfileTaggedCov adj f w) r) fs = _
    rw [nativeProfile_tagged_row_factor,ih]
    cases h : (r.map nativeProfileCenterAtom).all (feasibleAtom adj f)
    · have e : feasibleCount adj (f::fs) (r.map nativeProfileCenterAtom) =
        feasibleCount adj fs (r.map nativeProfileCenterAtom) := by
        simp only [feasibleCount,List.filter_cons,h,Bool.false_eq_true,reduceIte]
      simp only [e,Bool.false_eq_true,reduceIte,zero_add]
    · have e : feasibleCount adj (f::fs) (r.map nativeProfileCenterAtom) =
        feasibleCount adj fs (r.map nativeProfileCenterAtom)+1 := by
        simp only [feasibleCount,List.filter_cons,h,reduceIte,List.length_cons]
      rw [e,Nat.cast_add,Nat.cast_one]
      simp only [reduceIte]
      ring

/-- The actual finite Wick polynomial with its arbitrary date/flag
weights; only the site indicator depends on the chosen frozen graph. -/
def nativeProfileTaggedWick {n : ℕ} (adj : ℕ → ℕ → Bool)
    (μ : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (xs : List (Fin n × Bool)) : ℝ :=
  sumRows (fun f ↦ Call17.wickFuel μ (fun a b ↦
    nativeProfileTaggedCov adj f w .identity a b +
    nativeProfileTaggedCov adj f w .adjacency a b +
    nativeProfileTaggedCov adj f w .free a b) xs.length xs) (nativeSites n)

private theorem tagged_graph_readback {n : ℕ} (hn : n ≤ 4)
    (adj : ℕ → ℕ → Bool) (hG : goodAdj adj = true)
    (μ : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (xs : List (Fin n × Bool)) :
    nativeProfileTaggedWick adj μ w xs =
      Call32.weightedRows adj ((coloredRows xs.length xs).map fun r ↦
        (literalClass (r.map nativeProfileCenterAtom) hn,
          literalScale (R := ℝ) (r.map nativeProfileCenterAtom) hn * rowValue μ w r)) := by
  let rs := coloredRows xs.length xs
  let cls (r : Row (Fin n × Bool)) := literalClass (r.map nativeProfileCenterAtom) hn
  let sc (r : Row (Fin n × Bool)) : ℝ := literalScale (R := ℝ) (r.map nativeProfileCenterAtom) hn
  calc
    _ = sumRows (fun f ↦ sumRows (rowValue μ (nativeProfileTaggedCov adj f w)) rs)
        (nativeSites n) := by
      unfold nativeProfileTaggedWick sumRows
      apply congrArg List.sum
      apply List.map_congr_left
      intro f _
      exact (coloredRows_value μ (nativeProfileTaggedCov adj f w) xs.length xs).symm
    _ = sumRows (fun r ↦ sumRows (fun f ↦ rowValue μ (nativeProfileTaggedCov adj f w) r)
        (nativeSites n)) rs := sumRows_swap _ _ _
    _ = Call32.weightedRows adj (rs.map fun r ↦ (cls r,sc r * rowValue μ w r)) := by
      unfold sumRows Call32.weightedRows
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      change sumRows (fun f ↦ rowValue μ (nativeProfileTaggedCov adj f w) r) (nativeSites n) =
        (OfNat.ofNat (α := ℝ) (Call32.patternCount adj (cls r))) * (sc r * rowValue μ w r)
      rw [tagged_site_sum]
      have he := Call41.literal_classReadback (R := ℝ) adj hG
        (r.map nativeProfileCenterAtom) hn
      change OfNat.ofNat (α := ℝ)
        (feasibleCount adj (nativeSites n) (r.map nativeProfileCenterAtom)) =
          OfNat.ofNat (α := ℝ) (Call32.patternCount adj (cls r)) * sc r at he
      rw [Lean.Grind.Semiring.ofNat_eq_natCast] at he
      rw [he]
      exact mul_assoc _ _ _

/-- Exact graph contrast of the time- and transform-tagged native Wick
polynomial. The old literal count acts only on original center names;
all actual label-dependent weights survive symbolically. -/
theorem nativeProfile_tagged_native_selection {n : ℕ} (hn : n ≤ 4)
    (μ : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (xs : List (Fin n × Bool)) :
    nativeProfileTaggedWick rookAdj μ w xs - nativeProfileTaggedWick shrikhandeAdj μ w xs =
      192 * Call32.selectedWeights ((coloredRows xs.length xs).map fun r ↦
        (literalClass (r.map nativeProfileCenterAtom) hn,
          literalScale (R := ℝ) (r.map nativeProfileCenterAtom) hn * rowValue μ w r)) := by
  rw [tagged_graph_readback hn rookAdj spectral_inputs.1,
    tagged_graph_readback hn shrikhandeAdj spectral_inputs.2]
  exact Call32.weighted_native_selection _

/-- In four literal centers, the selected tagged scalar sum has no
padding. Every row is still weighted at its original flag and date. -/
theorem nativeProfile_tagged_selected_eq_literal
    (μ : Fin 4 × Bool → ℝ) (w : Color → (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ)
    (rs : List (Row (Fin 4 × Bool))) :
    Call32.selectedWeights (rs.map fun r ↦
      (literalClass (r.map nativeProfileCenterAtom) (by decide),
        literalScale (R := ℝ) (r.map nativeProfileCenterAtom) (by decide) * rowValue μ w r)) =
      ((rs.filter (fun r ↦ @decide (literalK4 (r.map nativeProfileCenterAtom))
        (Classical.propDecidable _))).map (rowValue μ w)).sum := by
  classical
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [Call32.selectedWeights,List.map_cons,List.sum_cons] at ih ⊢
    let s := r.map nativeProfileCenterAtom
    by_cases hk : literalK4 s
    · have hp := (Call41.picks_literalK4_iff s).2 hk
      have hn : ¬ Call41.hasLoop s (by decide) := by
        intro hl
        rw [literalClass,ite_eq_left hl] at hp
        cases hp
      have hm : Call41.rowMask s (by decide) = Call32.fullMask := by
        rw [literalClass,ite_eq_right hn] at hp
        exact of_decide_eq_true hp
      have hs : literalScale (R := ℝ) s (by decide) = 1 := by
        rw [literalScale,Call41.fullMask_padding_one s (by decide) hm]
        exact inv_one
      change (if Call32.picksK4 (literalClass s (by decide)) = true then
        literalScale (R := ℝ) s (by decide) * rowValue μ w r else 0) + _ = _
      rw [ite_eq_left hp,hs,one_mul,ih]
      simp only [List.filter_cons,show literalK4 (r.map nativeProfileCenterAtom) from hk,
        decide_true,reduceIte,List.map_cons,List.sum_cons]
    · have hp : Call32.picksK4 (literalClass s (by decide)) = false :=
        Bool.eq_false_iff.2 (fun h ↦ hk ((Call41.picks_literalK4_iff s).1 h))
      change (if Call32.picksK4 (literalClass s (by decide)) = true then
        literalScale (R := ℝ) s (by decide) * rowValue μ w r else 0) + _ = _
      rw [hp]
      simp only [Bool.false_eq_true,reduceIte,zero_add,ih,List.filter_cons,
        show ¬ literalK4 (r.map nativeProfileCenterAtom) from hk,decide_false]

/-- Exact native four-center contrast as the scalar sum over only the
literal K4 rows, without any site-count or weighting premise. -/
theorem nativeProfile_tagged_literal_K4
    (μ : Fin 4 × Bool → ℝ) (w : Color → (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ)
    (xs : List (Fin 4 × Bool)) :
    nativeProfileTaggedWick rookAdj μ w xs - nativeProfileTaggedWick shrikhandeAdj μ w xs =
      192 * (((coloredRows xs.length xs).filter (fun r ↦
        @decide (literalK4 (r.map nativeProfileCenterAtom)) (Classical.propDecidable _))).map
          (rowValue μ w)).sum := by
  rw [nativeProfile_tagged_native_selection (by decide),nativeProfile_tagged_selected_eq_literal]

end C173.Call47
