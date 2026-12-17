/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactDPFetch

/-! # storage and readout Compact dynamic programming Run -/

@[expose] public section

namespace C200.P6.Denotation
open C200.Coding C200.Coding.InnerBits C200.Coding.Resource C200.Protected.Gates
open U3 Finset

private theorem weightedFold_exact (H : ℕ) (a : A → List Bool) (fetch : A → List Bool × ℕ)
    (xs : List A) :
    xs.foldr
        (fun x rest =>
          let z := fetch x
          let v := cappedAccumulate H (a x) z.1 rest.1
          (v.1, rest.2 + v.2 + z.2 + 2 * H + 1))
        ([], H + 1) =
      let q := boundedDot H a (fun x => (fetch x).1) xs
      (q.1, q.2 + (xs.map (fun x => (fetch x).2 + 2 * H + 1)).sum + H + 1) :=
  by
  induction xs with
  | nil => simp [boundedDot]
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    simp only [cappedAccumulate_exact, List.map_cons, List.sum_cons, boundedDot]
    congr 1
    omega

theorem paidConvolution_exact (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (row : DPSite b → List Bool)
    (bank : Vector (List Bool) (DPSize L k)) :
    paidConvolution L H i blank read j row bank = paidStep L H i blank read j row bank :=
  by
  have one (s : Fin (DPSize L k)) :
    (dpSites b).foldr
        (fun x rest =>
          let z := dpFetch L H i blank read j x bank s
          let v := cappedAccumulate H (row x) z.1 rest.1
          (v.1, rest.2 + v.2 + z.2 + 2 * H + 1))
        ([], H + 1) =
      paidCell L H i blank read j row bank s :=
    by
    rw [weightedFold_exact]
    simp only [dpFetch_exact L H i ix, paidCell, SiteArray.get_build,
      show dpSites b = digitList b from rfl]
  simp only [paidConvolution, paidStep, one]
  rfl

private theorem rowFold_exact (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (row : Fin R → DPSite b → List Bool) (m : ℕ)
    (j : Fin m → Fin R) (initial : Vector (List Bool) (DPSize L k) × ℕ) :
    (List.finRange m).foldl
        (fun prior r =>
          let step := paidConvolution L H i blank read (j r) (row (j r)) prior.1
          (step.1, prior.2 + step.2))
        initial =
      paidBatch L H i blank read row m j initial :=
  by
  induction m with
  | zero => rfl
  | succ m
    ih =>
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons,
      List.foldl_nil]
    have e := ih (j ∘ Fin.castSucc)
    simp only [Function.comp_apply] at e
    erw [e, paidConvolution_exact L H i ix]
    rfl

private theorem zeroLabel (L k : ℕ) (s : Fin (DPSize L k)) :
    (nativeAlphabet L k).label s = 0 ↔ s.val = 0 :=
  by
  let A := nativeAlphabet L k
  have iz : (A.index 0).val = 0 :=
    by
    rw [← native_wire_index L k 0, (flatten_spec L (k + 1) 0).2]
    simp
  constructor
  · intro eq
    have h := label_index_right L k s
    change A.index (A.label s) = s at h
    rw [eq] at h
    exact (congrArg Fin.val h).symm.trans iz
  · intro eq
    have e : s = A.index 0 := Fin.ext (eq.trans iz.symm)
    rw [e]
    exact A.inverse 0

theorem executeDP_exact (L H : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (row : Fin R → DPSite b → List Bool) (steps : ℕ) (fits : steps ≤ L) :
    executeDP L H blank read row steps = paidDP L H blank read row steps := by
  induction steps with
  | zero =>
    simp only [executeDP, paidDP, ← zeroLabel, List.range_zero, List.foldl_nil]
    rfl
  | succ t ih =>
    have it : t ≤ L := (Nat.le_succ _).trans fits
    have prefixEq := ih it
    unfold executeDP at prefixEq ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, prefixEq]
    exact rowFold_exact L H t it blank read row R id _

/-- Equal source boxes can share the computed Gaussian row in the
denotation. Each native padding, fetch and convolution stays billed. -/
theorem sourceDP_exact (L b B : ℕ) (box : Box) (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    sourceDP L blank read (fun x => (rowCircuit (Parameter.boxCells box b B)).rows.get x) =
      paidSource L b B (fun _ => box) blank read :=
  by
  unfold sourceDP paidSource
  dsimp only
  rw [executeDP_exact _ _ _ _ _ _ le_rfl]
  have arr (a : Sites b → List Bool) : (SiteArray.build a).get = a :=
    by
    funext x
    simp only [SiteArray.get_build]
  simp [jointWidth, pad, arr]
  rfl

/-- The original-depth bound applies to the same charge computed here. -/
theorem sourceDP_native_poly (M prec D B : ℕ) (box : Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    let L := geom M D
    let b := 2 * (prec * L)
    (sourceDP L blank read
          (fun x => (rowCircuit (Parameter.boxCells box b B)).rows.get x)).2 ≤
      (routedNativePolynomial M prec k R).eval D :=
  by
  dsimp only
  rw [sourceDP_exact]
  exact paidSource_native_poly M prec D B (fun _ => box) blank read

end C200.P6.Denotation
