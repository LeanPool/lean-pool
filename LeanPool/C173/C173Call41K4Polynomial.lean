/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41K4Coverage

/-! Exact algebraic integration of each literal signature with its count. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom Row coloredRows quarticCenters rowValue scalarCov staticK4Signatures)
open Lean.Grind

/-- The compact numerical signature vector in the frozen order. This uses
the proved repeated-occurrence readback, not the earlier pruned count. -/
def literalK4SignatureCounts : List Nat :=
  staticK4Signatures.map fun p ↦ countRows stepK4 acceptK4 16 (quarticCenters 4) ⟨initialEdges,some p⟩

/-- Monomial carried by a literal K4 signature. -/
def signatureWeight {R : Type} [CommRing R] (m b c : R) (s : Nat × Nat × Nat) : R :=
  m^s.1 * b^s.2.1 * c^s.2.2

private theorem row_weight_of_no_identity {R : Type} [CommRing R] (m u b c : R)
    (r : Row (Fin 4)) (h : ∀ i j, Atom.pair .identity i j ∉ r) :
    rowValue (fun _ ↦ m) (scalarCov u b c) r = signatureWeight m b c (rowSignature r) := by
  induction r with
  | nil => simp only [rowValue, rowSignature, signatureWeight]; grind
  | cons a r ih =>
    have hh := ih (fun i j e ↦ h i j (List.mem_cons_of_mem _ e))
    cases a with
    | mean i => simp only [rowValue, hh, rowSignature, signatureWeight]; grind
    | pair k i j =>
      cases k with
      | identity => exact (h i j List.mem_cons_self).elim
      | adjacency =>
        simp only [rowValue, scalarCov, hh, rowSignature, signatureWeight]
        rw [Nat.add_comm 1]
        grind
      | free =>
        simp only [rowValue, scalarCov, hh, rowSignature, signatureWeight]
        rw [Nat.add_comm 1]
        grind

private theorem sum_map_add {R : Type} [CommRing R] (ks : List K) (f g : K → R) :
    (ks.map (fun k ↦ f k + g k)).sum = (ks.map f).sum + (ks.map g).sum := by
  induction ks with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem unique_bucket {R : Type} [CommRing R] [DecidableEq K] (ks : List K)
    (hn : ks.Nodup) (w : K → R) (k : K) :
    (ks.map (fun j ↦ if j = k then w j else 0)).sum = (if k ∈ ks then w k else 0) := by
  induction ks with
  | nil => simp
  | cons j js ih =>
    have hn' := List.nodup_cons.1 hn
    simp only [List.map_cons, List.sum_cons, ih hn'.2, List.mem_cons]
    by_cases he : j = k
    · subst j
      simp [hn'.1]; grind
    · simp [he, Ne.symm he]; grind

private theorem sum_filter_as_buckets {R : Type} [CommRing R] [DecidableEq K]
    (p : A → Bool) (key : A → K) (w : K → R)
    (xs : List A) (ks : List K) (hn : ks.Nodup) (h : ∀ x ∈ xs, p x = true → key x ∈ ks) :
    ((xs.filter p).map (fun x ↦ w (key x))).sum =
      (ks.map (fun k ↦ (OfNat.ofNat (α:=R) (xs.countP (fun x ↦ p x && decide (k = key x)))) * w k)).sum := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, List.countP_nil]
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have ht := ih (List.nodup_cons.1 hn).2 (by simp)
      simp only [List.map_cons, List.sum_cons, ht]
      grind
  | cons x xs ih =>
    have ht := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    have headBucket :
        (ks.map (fun k ↦ (if p x && decide (k = key x) then w k else 0))).sum =
          (if p x then w (key x) else 0) := by
      by_cases hx : p x = true
      · simp only [hx, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        rw [unique_bucket ks hn w (key x), ite_eq_left (h x List.mem_cons_self hx)]
      · have hx' : p x = false := Bool.eq_false_iff.2 hx
        simp only [hx', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        clear h ih ht
        induction ks with
        | nil => rfl
        | cons k ks ih =>
          rw [List.map_cons, List.sum_cons, ih (List.nodup_cons.1 hn).2]
          grind
    have hterm (k : K) :
        OfNat.ofNat (α:=R) ((x :: xs).countP (fun z ↦ p z && decide (k = key z))) * w k =
          (if p x && decide (k = key x) then w k else 0) +
          OfNat.ofNat (α:=R) (xs.countP (fun z ↦ p z && decide (k = key z))) * w k := by
      have hcount := List.countP_cons (p := fun z ↦ p z && decide (k = key z)) (a:=x) (l:=xs)
      by_cases hk : (p x && decide (k = key x)) = true
      · have hi : (if (p x && decide (k = key x)) = true then (1 : Nat) else 0) = 1 :=
          ite_eq_left hk
        rw [hcount, hi, ite_eq_left hk, Semiring.ofNat_add]
        grind
      · have hi : (if (p x && decide (k = key x)) = true then (1 : Nat) else 0) = 0 :=
          ite_eq_right hk
        rw [hcount, hi, ite_eq_right hk, Nat.add_zero]
        grind
    have hem := congrArg List.sum (List.map_congr_left (l:=ks) (fun k _ ↦ hterm k))
    rw [hem, sum_map_add, headBucket, ← ht]
    cases hx : p x <;> simp only [List.filter_cons, hx, ↓reduceIte, List.map_cons,
      List.sum_cons, Bool.false_eq_true] <;> grind

private theorem zip_self_map (ks : List K) (N : K → Nat) :
    (ks.map N).zip ks = ks.map (fun k ↦ (N k,k)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The selected literal K4 polynomial is the exact six-signature sum with
weights read from the checked finite-state count. No other signatures or
identity powers can enter this sum. -/
theorem literal_K4_polynomial_as_signature_sum {R : Type} [CommRing R] (m u b c : R) :
    (((coloredRows 16 (quarticCenters 4)).filter
        (fun r ↦ @decide (literalK4 r) (Classical.propDecidable _))).map
        (rowValue (fun _ ↦ m) (scalarCov u b c))).sum =
      ((literalK4SignatureCounts.zip staticK4Signatures).map fun p ↦
        (OfNat.ofNat (α:=R) p.1) * signatureWeight m b c p.2).sum := by
  let xs := coloredRows 16 (quarticCenters 4)
  let p := fun r ↦ @decide (literalK4 r) (Classical.propDecidable _)
  have hl : ∀ r ∈ xs.filter p,
      rowValue (fun _ ↦ m) (scalarCov u b c) r = signatureWeight m b c (rowSignature r) := by
    intro r hr
    obtain ⟨hr,hk⟩ := List.mem_filter.1 hr
    exact row_weight_of_no_identity _ _ _ _ _ (complete_generated_no_identity hr (@_root_.of_decide_eq_true _ (Classical.propDecidable _) hk))
  change (((xs.filter p).map (rowValue (fun _ ↦ m) (scalarCov u b c))).sum) = _
  rw [congrArg List.sum (List.map_congr_left hl)]
  rw [sum_filter_as_buckets p rowSignature (signatureWeight m b c) xs staticK4Signatures
    (by decide) (fun r hr hk ↦ complete_generated_signature hr (@_root_.of_decide_eq_true _ (Classical.propDecidable _) hk))]
  rw [literalK4SignatureCounts, zip_self_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def]
  rw [compressed_k4_literal_count (some k)]
  have hh : (fun r ↦ p r && decide (k = rowSignature r)) =
    (fun r ↦ @decide (literalK4 r ∧ (some k = none ∨ some k = some (rowSignature r)))
      (Classical.propDecidable _)) := by
    funext r
    apply Bool.eq_iff_iff.2
    change (@decide (literalK4 r) (Classical.propDecidable _) && decide (k = rowSignature r)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some_ne_none, false_or, Option.some.injEq]
  rw [hh]

/-- Exact native static quartic contrast after reading back the numerical
count vector. The only displayed premise is the arithmetic readback for
the occurrence-exact compressed evaluator, not a graph or moment premise. -/
theorem staticWickNative_four_polynomial_of_counts {R : Type} [Field R] [IsCharP R 0] (m u b c : R)
    (h : literalK4SignatureCounts = [331776, 995328, 1990656, 248832, 995328, 995328]) :
    Call35.staticWickNative Call05.rookAdj 4 m u b c -
      Call35.staticWickNative Call05.shrikhandeAdj 4 m u b c =
      192 * (331776*b^6*m^4 + 995328*b^7*m^2 + 1990656*b^6*c*m^2 +
        248832*b^8 + 995328*b^7*c + 995328*b^6*c^2) := by
  rw [staticWickNative_four_literalK4]
  change 192 * (((coloredRows 16 (quarticCenters 4)).filter _).map _).sum = _
  rw [literal_K4_polynomial_as_signature_sum, h]
  simp only [staticK4Signatures, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, signatureWeight]
  grind

end C173.Call41
