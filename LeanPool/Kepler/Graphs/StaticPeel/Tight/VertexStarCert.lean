/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.Tight.StarAgg

/-!
# Vertex Star Cert

Kepler 2.0 `S7` Pure-Kernel Integer Farkas Verifier on `StarData k`
(`Kepler.Text.Tame.Tight.VertexStarCert`).

Provides:
- `StarIneq`: 33 integer-scaled inequality constructors matching `StarData k` verbatim.
- `checkCert`: pure-kernel `Bool` verifier for integer Farkas certificates.
- `checkCert_sound`: soundness lifting `checkCert = true` to real linear bounds on `StarData k`.
- `checkCaseCerts` + `checkCaseCerts_sound_tot` / `checkCaseCerts_sound_tri`:
  one-shot pure-kernel verification of ALL cyclic patterns and ALL `3^{r5}` pentagon
  branch combinations for any `(t, q, r5, r6)` vertex type!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.Tame.Tight


/-! ## §1 Integer-Scaled `StarData` Inequality Grammar -/

/-- Exact integer-scaled inequality identifiers on `StarData k`. -/
inductive StarIneq where
  | y1Lo | y1Hi
  | uLo (i : Nat) | uHi (i : Nat)
  | eLo (i : Nat) | eHi (i : Nat)
  | aNn (i : Nat) | tNn (i : Nat) | rGeA (i : Nat)
  | sumALo | sumAHi | sumRLo | sumRHi
  | triP1 (i : Nat) | triP2 (i : Nat) | tri112 (i : Nat) | tri107 (i : Nat) | triAzLo (i : Nat)
  | nontri106 (i : Nat) | nontriAzLo (i : Nat)
  | quadQ3 (i : Nat) | quadTau (i : Nat)
  | pentTau (i : Nat)
  | pentOppT (i : Nat) | pentOppA (i : Nat)
  | pentApex1 (i : Nat) | pentApex2 (i : Nat) | pentApex3 (i : Nat)
  | pentBaseB (i : Nat) | pentBaseD (i : Nat) | pentBaseA (i : Nat) | pentBaseE (i : Nat)
  | hexTau (i : Nat)
  deriving DecidableEq

noncomputable section

/-- Sparse integer LHS `[(varIdx, coeff)]` for each `StarIneq` on a degree-`k` star.
Variable indexing: `0 = y1`, `1+i = u i`, `1+k+i = e i`, `1+2k+i = a i`,
`1+3k+i = t i`, `1+4k+i = r i`. -/
noncomputable def rowTerms (k : Nat) : StarIneq → List (Nat × Int)
  | .y1Lo => [(0, 1)]
  | .y1Hi => [(0, -100)]
  | .uLo i => [(1 + i, 1)]
  | .uHi i => [(1 + i, -100)]
  | .eLo i => [(1 + k + i, 1)]
  | .eHi i => [(1 + k + i, -100)]
  | .aNn i => [(1 + 2 * k + i, 1)]
  | .tNn i => [(1 + 3 * k + i, 1)]
  | .rGeA i => [(1 + 4 * k + i, 1), (1 + 2 * k + i, -1)]
  | .sumALo => (List.range k).map (fun i => (1 + 2 * k + i, 1000000))
  | .sumAHi => (List.range k).map (fun i => (1 + 2 * k + i, -1000000))
  | .sumRLo => (0, -2120329) :: (List.range k).map (fun i => (1 + 4 * k + i, 1000000))
  | .sumRHi => (0, 2120330) :: (List.range k).map (fun i => (1 + 4 * k + i, -1000000))
  | .triP1 i => [(1 + 3 * k + i, 1000), (1 + 2 * k + i, 626)]
  | .triP2 i => [(1 + 3 * k + i, 1000), (1 + 2 * k + i, -259)]
  | .tri112 i =>
      let j := (i + 1) % k
      [(1 + 3 * k + i, 1000), (0, -180), (1 + i, -180), (1 + j, -180),
       (1 + k + i, -125), (1 + k + j, -125)]
  | .tri107 i =>
      let j := (i + 1) % k
      [(1 + 4 * k + i, 10000), (1 + i, 3639), (1 + j, 3639),
       (1 + k + i, 3639), (1 + k + j, 3639), (0, -6000)]
  | .triAzLo i => [(1 + 2 * k + i, 1000)]
  | .nontri106 i =>
      let j := (i + 1) % k
      [(1 + 2 * k + i, 1000), (1 + i, 402), (1 + j, 402),
       (1 + k + i, 402), (1 + k + j, 402), (0, -315)]
  | .nontriAzLo i => [(1 + 2 * k + i, 100)]
  | .quadQ3 i => [(1 + 3 * k + i, 10000), (1 + 2 * k + i, 7573)]
  | .quadTau i => [(1 + 3 * k + i, 1000)]
  | .pentTau i => [(1 + 3 * k + i, 10000)]
  | .pentOppT i => [(1 + 3 * k + i, 1000)]
  | .pentOppA i =>
      let j := (i + 1) % k
      [(1 + 2 * k + i, 1000), (1 + i, 458), (1 + j, 458),
       (1 + k + i, 458), (1 + k + j, 458), (0, -342)]
  | .pentApex1 i =>
      let j := (i + 1) % k
      [(1 + 2 * k + i, 1000), (1 + i, 414), (1 + j, 414),
       (1 + k + i, 414), (1 + k + j, 414), (0, -315)]
  | .pentApex2 i =>
      let j := (i + 1) % k
      [(1 + 3 * k + i, 10000), (1 + i, -1150), (1 + j, -1150),
       (1 + k + i, -2650), (1 + k + j, -2650), (0, -1600)]
  | .pentApex3 i =>
      let j := (i + 1) % k
      [(1 + 3 * k + i, 91300000), (1 + 2 * k + i, -6000000),
       (1 + i, -11827300), (1 + j, -11827300),
       (1 + k + i, -25522300), (1 + k + j, -25522300), (0, -10240000)]
  | .pentBaseB i =>
      let j := (i + 1) % k
      [(1 + 3 * k + i, 100000), (1 + 2 * k + i, 42800), (1 + i, 5700), (1 + j, 5700),
       (1 + k + i, -9300), (1 + k + j, -9300), (0, -29500)]
  | .pentBaseD i =>
      let j := (i + 1) % k
      [(1 + 3 * k + i, 100000), (1 + 2 * k + i, 28600),
       (1 + k + i, -15000), (1 + k + j, -15000), (0, -25000)]
  | .pentBaseA i => [(1 + 3 * k + i, 100000), (1 + 2 * k + i, 62600)]
  | .pentBaseE i => [(1 + 3 * k + i, 100000), (1 + 2 * k + i, 15600)]
  | .hexTau i => [(1 + 3 * k + i, 1000)]

/-- Exact integer RHS for each `StarIneq`. -/
noncomputable def rowRhs : StarIneq → Int
  | .y1Lo => 2
  | .y1Hi => -252
  | .uLo _ => 2
  | .uHi _ => -252
  | .eLo _ => 2
  | .eHi _ => -252
  | .aNn _ => 0
  | .tNn _ => 0
  | .rGeA _ => 0
  | .sumALo => 6283185
  | .sumAHi => -6283186
  | .sumRLo => 2042527
  | .sumRHi => -2042526
  | .triP1 _ => 770
  | .triP2 _ => -320
  | .tri112 _ => -1581
  | .tri107 _ => 29420
  | .triAzLo _ => 852
  | .nontri106 _ => 4215
  | .nontriAzLo _ => 115
  | .quadQ3 _ => 14330
  | .quadTau _ => 206
  | .pentTau _ => 4819
  | .pentOppT _ => 580
  | .pentOppA _ => 4890
  | .pentApex1 _ => 4311
  | .pentApex2 _ => -13611
  | .pentApex3 _ => -135931230
  | .pentBaseB _ => 61913
  | .pentBaseD _ => -3728
  | .pentBaseA _ => 156929
  | .pentBaseE _ => 85402
  | .hexTau _ => 712

/-- Guard checking that `iq` is valid for face-length pattern `pat` and pentagon branch list `brs`.
-/
noncomputable def validIneq (pat : List Nat) (brs : List Nat) : StarIneq → Bool
  | .y1Lo | .y1Hi | .sumALo | .sumAHi | .sumRLo | .sumRHi => true
  | .uLo i | .uHi i | .eLo i | .eHi i | .aNn i | .tNn i | .rGeA i => decide (i < pat.length)
  | .triP1 i | .triP2 i | .tri112 i | .tri107 i | .triAzLo i =>
      decide (i < pat.length) && pat.getD i 0 == 3
  | .nontri106 i | .nontriAzLo i =>
      decide (i < pat.length) && decide (3 < pat.getD i 0)
  | .quadQ3 i | .quadTau i =>
      decide (i < pat.length) && pat.getD i 0 == 4
  | .pentTau i =>
      decide (i < pat.length) && pat.getD i 0 == 5
  | .pentOppT i | .pentOppA i =>
      decide (i < pat.length) && pat.getD i 0 == 5 && brs.getD i 9 == 0
  | .pentApex1 i | .pentApex2 i | .pentApex3 i =>
      decide (i < pat.length) && pat.getD i 0 == 5 && brs.getD i 9 == 1
  | .pentBaseB i | .pentBaseD i | .pentBaseA i | .pentBaseE i =>
      decide (i < pat.length) && pat.getD i 0 == 5 && brs.getD i 9 == 2
  | .hexTau i =>
      decide (i < pat.length) && pat.getD i 0 == 6

/-! ## §2 Pure-Kernel Farkas Checker & Pattern/Branch Exhaustion -/

/-- Add all terms of an integer row with the specified variable index. -/
noncomputable def termCoeff (ts : List (Nat × Int)) (v : Nat) : Int :=
  ts.foldr (fun p acc => if p.1 == v then p.2 + acc else acc) 0

/-- Coefficient at the specified variable in the certificate's weighted row sum. -/
noncomputable def certCoeff (k : Nat) (cert : List (StarIneq × Nat)) (v : Nat) : Int :=
  cert.foldr (fun p acc => (p.2 : Int) * termCoeff (rowTerms k p.1) v + acc) 0

/-- Right-hand side of the certificate's weighted row sum. -/
noncomputable def certRhs (cert : List (StarIneq × Nat)) : Int :=
  cert.foldr (fun p acc => (p.2 : Int) * rowRhs p.1 + acc) 0

/-- Pure-kernel Farkas check for a single `(pat, brs)` branch. -/
noncomputable def checkCert (pat brs : List Nat) (target : List (Nat × Int))
    (rhsNum rhsDen : Int) (M : Nat) (cert : List (StarIneq × Nat)) : Bool :=
  let k := pat.length
  let nvars := 1 + 5 * k
  decide (0 < M) &&
  decide (0 < rhsDen) &&
  cert.all (fun p => validIneq pat brs p.1) &&
  (List.range nvars).all (fun v => certCoeff k cert v == (M : Int) * termCoeff target v) &&
  decide ((M : Int) * rhsNum ≤ certRhs cert * rhsDen)

/-- Target list for total star tau `∑ t_i` (`mode = 0`) or triangle-only tau (`mode = 1`). -/
noncomputable def targetOf (pat : List Nat) (triOnly : Bool) : List (Nat × Int) :=
  let k := pat.length
  if triOnly then
    ((List.range k).filter (fun i => pat.getD i 0 == 3)).map (fun i => (1 + 3 * k + i, 1))
  else
    (List.range k).map (fun i => (1 + 3 * k + i, 1))

/-- All `3^{r5}` pentagon branch vectors (`0,1,2` at `fl == 5`, `9` elsewhere). -/
noncomputable def allBranches : List Nat → List (List Nat)
  | [] => [[]]
  | fl :: rest =>
      let tails := allBranches rest
      if fl == 5 then
        tails.map (0 :: ·) ++ tails.map (1 :: ·) ++ tails.map (2 :: ·)
      else
        tails.map (9 :: ·)

/-- Cyclic left rotation of a list by `s` steps. -/
noncomputable def rotateList (l : List Nat) (s : Nat) : List Nat :=
  let k := l.length
  if k = 0 then [] else (List.range k).map (fun i => l.getD ((i + s) % k) 0)

/-- All lists of length `k` with entries in `{3,4,5,6}` and exact counts `(t, q, r5, r6)`. -/
noncomputable def allPatsWithCounts : Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | 0, 0, 0, 0, 0 => [[]]
  | 0, _, _, _, _ => []
  | k + 1, t, q, r5, r6 =>
      (if t > 0 then (allPatsWithCounts k (t - 1) q r5 r6).map (3 :: ·) else []) ++
      (if q > 0 then (allPatsWithCounts k t (q - 1) r5 r6).map (4 :: ·) else []) ++
      (if r5 > 0 then (allPatsWithCounts k t q (r5 - 1) r6).map (5 :: ·) else []) ++
      (if r6 > 0 then (allPatsWithCounts k t q r5 (r6 - 1)).map (6 :: ·) else [])

/-- Certificate bundle for one canonical pattern: `(pat, [(brs, M, cert)])`. -/
abbrev PatBundle := List Nat × List (List Nat × Nat × List (StarIneq × Nat))

/-- Check that one `PatBundle` covers ALL `brs ∈ allBranches pat` with valid certificates. -/
noncomputable def checkPatBundle (triOnly : Bool) (rhsNum rhsDen : Int) (pb : PatBundle) : Bool :=
  let pat := pb.1
  let target := targetOf pat triOnly
  (allBranches pat).all (fun brs =>
    pb.2.any (fun entry => entry.1 == brs && checkCert pat brs target rhsNum rhsDen entry.2.1
      entry.2.2))

/-- Master one-shot case checker: every pattern with counts `(t,q,r5,r6)` rotates into
some bundle in `bundles`, AND every bundle passes `checkPatBundle`. -/
noncomputable def checkCase (k t q r5 r6 : Nat) (triOnly : Bool) (rhsNum rhsDen : Int)
    (bundles : List PatBundle) : Bool :=
  bundles.all (checkPatBundle triOnly rhsNum rhsDen) &&
  (allPatsWithCounts k t q r5 r6).all (fun pat =>
    (List.range k).any (fun s => bundles.any (fun pb => pb.1 == rotateList pat s)))

/-! ## §3 Soundness of `checkCert` and `checkCase` -/

/-- Variable evaluation map `Var → ℝ` from `StarData k`. -/
noncomputable def evalVar {k : Nat} (S : StarData k) (v : Nat) : ℝ :=
  if v = 0 then S.y1
  else if h1 : v - 1 < k then S.u ⟨v - 1, h1⟩
  else if h2 : v - 1 - k < k then S.e ⟨v - 1 - k, h2⟩
  else if h3 : v - 1 - 2 * k < k then S.a ⟨v - 1 - 2 * k, h3⟩
  else if h4 : v - 1 - 3 * k < k then S.t ⟨v - 1 - 3 * k, h4⟩
  else if h5 : v - 1 - 4 * k < k then S.r ⟨v - 1 - 4 * k, h5⟩
  else 0

private theorem evalVar_y1 {k : Nat} (S : StarData k) : evalVar S 0 = S.y1 := by simp [evalVar]

private theorem evalVar_u {k : Nat} (S : StarData k) (i : Fin k) :
    evalVar S (1 + i.val) = S.u i := by
  simp [evalVar, i.isLt]

private theorem evalVar_e {k : Nat} (S : StarData k) (i : Fin k) :
    evalVar S (1 + k + i.val) = S.e i := by
  have h1 : ¬ (1 + k + i.val - 1 < k) := by omega
  have h2 : 1 + k + i.val - 1 - k < k := by omega
  simp only [evalVar, h1, h2, Nat.add_eq_zero_iff, one_ne_zero, false_and,
    ↓reduceIte, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem evalVar_a {k : Nat} (S : StarData k) (i : Fin k) :
    evalVar S (1 + 2 * k + i.val) = S.a i := by
  have h1 : ¬ (1 + 2 * k + i.val - 1 < k) := by omega
  have h2 : ¬ (1 + 2 * k + i.val - 1 - k < k) := by omega
  have h3 : 1 + 2 * k + i.val - 1 - 2 * k < k := by omega
  simp only [evalVar, h1, h2, h3, Nat.add_eq_zero_iff, one_ne_zero, false_and,
    ↓reduceIte, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem evalVar_t {k : Nat} (S : StarData k) (i : Fin k) :
    evalVar S (1 + 3 * k + i.val) = S.t i := by
  have h1 : ¬ (1 + 3 * k + i.val - 1 < k) := by omega
  have h2 : ¬ (1 + 3 * k + i.val - 1 - k < k) := by omega
  have h3 : ¬ (1 + 3 * k + i.val - 1 - 2 * k < k) := by omega
  have h4 : 1 + 3 * k + i.val - 1 - 3 * k < k := by omega
  simp only [evalVar, h1, h2, h3, h4, Nat.add_eq_zero_iff, one_ne_zero, false_and,
    ↓reduceIte, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem evalVar_r {k : Nat} (S : StarData k) (i : Fin k) :
    evalVar S (1 + 4 * k + i.val) = S.r i := by
  have h1 : ¬ (1 + 4 * k + i.val - 1 < k) := by omega
  have h2 : ¬ (1 + 4 * k + i.val - 1 - k < k) := by omega
  have h3 : ¬ (1 + 4 * k + i.val - 1 - 2 * k < k) := by omega
  have h4 : ¬ (1 + 4 * k + i.val - 1 - 3 * k < k) := by omega
  have h5 : 1 + 4 * k + i.val - 1 - 4 * k < k := by omega
  simp only [evalVar, h1, h2, h3, h4, h5, Nat.add_eq_zero_iff, one_ne_zero, false_and,
    ↓reduceIte, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Evaluate an integer row on the real coordinates of a vertex star. -/
noncomputable def evalTerms {k : Nat} (S : StarData k) (ts : List (Nat × Int)) : ℝ :=
  (ts.map (fun p => (p.2 : ℝ) * evalVar S p.1)).sum

/-- Face lengths of the vertex star in cyclic index order. -/
noncomputable def patList {k : Nat} (S : StarData k) : List Nat :=
  (List.finRange k).map S.flen

/-- Pentagon branch choices in the same order as the face lengths. -/
noncomputable def brsList {k : Nat} (brs : Fin k → Nat) : List Nat :=
  (List.finRange k).map brs

private theorem patList_length {k : Nat} (S : StarData k) : (patList S).length = k := by
  simp [patList]

private theorem patList_getD {k : Nat} (S : StarData k) (i : Fin k) :
    (patList S).getD i.val 0 = S.flen i := by
  rw [List.getD_eq_getElem _ _ (by simp [patList, i.isLt])]; simp [patList]

private theorem brsList_getD {k : Nat} (brs : Fin k → Nat) (i : Fin k) :
    (brsList brs).getD i.val 9 = brs i := by
  rw [List.getD_eq_getElem _ _ (by simp [brsList, i.isLt])]; simp [brsList]

/-- The successor of a vertex index in cyclic order around the star. -/
abbrev nextVertexIndex {k : Nat} (S : StarData k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)⟩

/-- Validity of a pentagon branch assignment `brs : Fin k → Nat` for `StarData k`. -/
noncomputable def validBranch {k : Nat} (S : StarData k) (brs : Fin k → Nat) : Prop :=
  ∀ i : Fin k,
    (S.flen i ≠ 5 → brs i = 9) ∧
    (S.flen i = 5 →
      (brs i = 0 ∧ (0.580 : ℝ) ≤ S.t i ∧
        (4.890 : ℝ) ≤ S.a i + 0.458 * (S.u i + S.u (nextVertexIndex S i)
          + S.e i + S.e (nextVertexIndex S i)) - 0.342 * S.y1) ∨
      (brs i = 1 ∧
        (4.311 : ℝ) ≤ S.a i + 0.414 * (S.u i + S.u (nextVertexIndex S i)
          + S.e i + S.e (nextVertexIndex S i)) - 0.315 * S.y1 ∧
        (-1.3611 : ℝ) ≤ S.t i - 0.115 * (S.u i + S.u (nextVertexIndex S i))
          - 0.265 * (S.e i + S.e (nextVertexIndex S i)) - 0.16 *
            S.y1 ∧
        ((3789 : ℝ) / 10000 - (18912 : ℝ) / 10000 + (60 : ℝ) / 913 * (35696 / 100000)) ≤
          S.t i - (60 : ℝ) / 913 * S.a i
            - ((115 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) *
                (S.u i + S.u (nextVertexIndex S i))
            - ((265 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) *
                (S.e i + S.e (nextVertexIndex S i))
            + (-(16 : ℝ) / 100 + (60 : ℝ) / 913 * (728 / 1000)) * S.y1) ∨
      (brs i = 2 ∧
        (0.61913 : ℝ) ≤ S.t i + 0.428 * S.a i + 0.057 * (S.u i + S.u (nextVertexIndex S i))
          - 0.093 * (S.e i + S.e (nextVertexIndex S i)) - 0.295 *
            S.y1 ∧
        (-0.03728 : ℝ) ≤ S.t i + 0.286 * S.a i
          - 0.150 * (S.e i + S.e (nextVertexIndex S i)) - 0.250 *
            S.y1 ∧
        (1.56929 : ℝ) ≤ S.t i + 0.626 * S.a i ∧
        (0.85402 : ℝ) ≤ S.t i + 0.156 * S.a i))

private theorem exists_validBranch {k : Nat} (S : StarData k) :
    ∃ brs : Fin k → Nat, validBranch S brs := by
  have hex : ∀ i : Fin k, ∃ b : Nat,
      (S.flen i ≠ 5 → b = 9) ∧
      (S.flen i = 5 →
        (b = 0 ∧ (0.580 : ℝ) ≤ S.t i ∧
          (4.890 : ℝ) ≤ S.a i + 0.458 * (S.u i + S.u (nextVertexIndex S i)
            + S.e i + S.e (nextVertexIndex S i)) - 0.342 * S.y1) ∨
        (b = 1 ∧
          (4.311 : ℝ) ≤ S.a i + 0.414 * (S.u i + S.u (nextVertexIndex S i)
            + S.e i + S.e (nextVertexIndex S i)) - 0.315 * S.y1 ∧
          (-1.3611 : ℝ) ≤ S.t i - 0.115 * (S.u i + S.u (nextVertexIndex S i))
            - 0.265 * (S.e i + S.e (nextVertexIndex S i)) - 0.16 *
              S.y1 ∧
          ((3789 : ℝ) / 10000 - (18912 : ℝ) / 10000 + (60 : ℝ) / 913 * (35696 / 100000)) ≤
            S.t i - (60 : ℝ) / 913 * S.a i
              - ((115 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) *
                  (S.u i + S.u (nextVertexIndex S i))
              - ((265 : ℝ) / 1000 + (60 : ℝ) / 913 * (2213 / 10000)) *
                  (S.e i + S.e (nextVertexIndex S i))
              + (-(16 : ℝ) / 100 + (60 : ℝ) / 913 * (728 / 1000)) * S.y1) ∨
        (b = 2 ∧
          (0.61913 : ℝ) ≤ S.t i + 0.428 * S.a i + 0.057 * (S.u i + S.u (nextVertexIndex S i))
            - 0.093 * (S.e i + S.e (nextVertexIndex S i)) - 0.295 *
              S.y1 ∧
          (-0.03728 : ℝ) ≤ S.t i + 0.286 * S.a i
            - 0.150 * (S.e i + S.e (nextVertexIndex S i)) - 0.250 *
              S.y1 ∧
          (1.56929 : ℝ) ≤ S.t i + 0.626 * S.a i ∧
          (0.85402 : ℝ) ≤ S.t i + 0.156 * S.a i)) := by
    intro i
    by_cases h5 : S.flen i = 5
    · rcases S.hpent_cut i h5 with hOpp | hApex | hBase
      · exact ⟨0, fun hne => absurd h5 hne, fun _ => Or.inl ⟨rfl, hOpp⟩⟩
      · exact ⟨1, fun hne => absurd h5 hne, fun _ => Or.inr (Or.inl ⟨rfl, hApex⟩)⟩
      · exact ⟨2, fun hne => absurd h5 hne, fun _ => Or.inr (Or.inr ⟨rfl, hBase⟩)⟩
    · exact ⟨9, fun _ => rfl, fun h => absurd h h5⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private theorem evalTerms_sum_range {k : Nat} (S : StarData k) (c : Int) (off : Nat)
    (g : Fin k → ℝ) (hg : ∀ i : Fin k, evalVar S (off + i.val) = g i) :
    evalTerms S ((List.range k).map (fun i => (off + i, c))) = (c : ℝ) * ∑ i : Fin k, g i := by
  unfold evalTerms
  rw [List.map_map]
  have h1 : (((List.range k).map (fun i => (c : ℝ) * evalVar S (off + i))).sum) =
      ∑ i ∈ Finset.range k, (c : ℝ) * evalVar S (off + i) := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1; ext x; simp
  change ((List.range k).map (fun i => (c : ℝ) * evalVar S (off + i))).sum = _
  rw [h1, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => evalVar S (off + i)) k]
  congr 1; exact Finset.sum_congr rfl fun i _ => hg i

private theorem pentOppTRowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentOppT i) = true) :
    (rowRhs (.pentOppT i) : ℝ) ≤ evalTerms S (rowTerms k (.pentOppT i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb0 : brs ⟨i, hv.1.1⟩ = 0 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨_, h1, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1.1⟩, Int.cast_ofNat]; linarith
  · omega
  · omega

private theorem pentOppARowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentOppA i) = true) :
    (rowRhs (.pentOppA i) : ℝ) ≤ evalTerms S (rowTerms k (.pentOppA i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb0 : brs ⟨i, hv.1.1⟩ = 0 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨_, _, h2⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_a S ⟨i, hv.1.1⟩,
      evalVar_u S ⟨i, hv.1.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith
  · omega
  · omega

private theorem pentApex1RowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentApex1 i) = true) :
    (rowRhs (.pentApex1 i) : ℝ) ≤ evalTerms S (rowTerms k (.pentApex1 i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb1 : brs ⟨i, hv.1.1⟩ = 1 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨_, h1, _, _⟩ | ⟨hb, _⟩
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_a S ⟨i, hv.1.1⟩,
      evalVar_u S ⟨i, hv.1.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith
  · omega

private theorem pentApex2RowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentApex2 i) = true) :
    (rowRhs (.pentApex2 i) : ℝ) ≤ evalTerms S (rowTerms k (.pentApex2 i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb1 : brs ⟨i, hv.1.1⟩ = 1 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨_, _, h2, _⟩ | ⟨hb, _⟩
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_t S ⟨i, hv.1.1⟩,
      evalVar_u S ⟨i, hv.1.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith
  · omega

private theorem pentApex3RowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentApex3 i) = true) :
    (rowRhs (.pentApex3 i) : ℝ) ≤ evalTerms S (rowTerms k (.pentApex3 i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb1 : brs ⟨i, hv.1.1⟩ = 1 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨_, _, _, h3⟩ | ⟨hb, _⟩
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_t S ⟨i, hv.1.1⟩, evalVar_a S ⟨i, hv.1.1⟩,
      evalVar_u S ⟨i, hv.1.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith
  · omega

private theorem pentBaseBRowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentBaseB i) = true) :
    (rowRhs (.pentBaseB i) : ℝ) ≤ evalTerms S (rowTerms k (.pentBaseB i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb2 : brs ⟨i, hv.1.1⟩ = 2 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, h1, _, _, _⟩
  · omega
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_t S ⟨i, hv.1.1⟩, evalVar_a S ⟨i, hv.1.1⟩,
      evalVar_u S ⟨i, hv.1.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith

private theorem pentBaseDRowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentBaseD i) = true) :
    (rowRhs (.pentBaseD i) : ℝ) ≤ evalTerms S (rowTerms k (.pentBaseD i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb2 : brs ⟨i, hv.1.1⟩ = 2 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  have hj : (i + 1) % k < k := Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one S.hk)
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, _, h2, _, _⟩
  · omega
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_t S ⟨i, hv.1.1⟩, evalVar_a S ⟨i, hv.1.1⟩,
      evalVar_e S ⟨i, hv.1.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat];
        linarith

private theorem pentBaseARowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentBaseA i) = true) :
    (rowRhs (.pentBaseA i) : ℝ) ≤ evalTerms S (rowTerms k (.pentBaseA i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb2 : brs ⟨i, hv.1.1⟩ = 2 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, _, _, h3, _⟩
  · omega
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1.1⟩, evalVar_a S ⟨i, hv.1.1⟩, Int.cast_ofNat]
    linarith

private theorem pentBaseERowSound {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) {i : Nat}
    (hv : validIneq (patList S) (brsList brs) (.pentBaseE i) = true) :
    (rowRhs (.pentBaseE i) : ℝ) ≤ evalTerms S (rowTerms k (.pentBaseE i)) := by
  simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have hfl : S.flen ⟨i, hv.1.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1.1⟩]; exact hv.1.2
  have hb2 : brs ⟨i, hv.1.1⟩ = 2 := by rw [← brsList_getD brs ⟨i, hv.1.1⟩]; exact hv.2
  rcases (hbr ⟨i, hv.1.1⟩).2 hfl with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, _, _, _, h4⟩
  · omega
  · omega
  · simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1.1⟩, evalVar_a S ⟨i, hv.1.1⟩, Int.cast_ofNat]
    linarith

private theorem row_sound {k : Nat} (S : StarData k) {brs : Fin k → Nat} (hbr : validBranch S brs)
    {iq : StarIneq} (hv : validIneq (patList S) (brsList brs) iq = true) :
    (rowRhs iq : ℝ) ≤ evalTerms S (rowTerms k iq) := by
  have hk := S.hk
  cases iq with
  | y1Lo => simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, Int.cast_ofNat, Int.cast_one, one_mul]; exact S.hy1.1
  | y1Hi => simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, Int.cast_neg, Int.cast_ofNat]; linarith [S.hy1.2]
  | uLo i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_u S ⟨i, hv⟩, Int.cast_ofNat, Int.cast_one, one_mul]
    exact (S.hu ⟨i, hv⟩).1
  | uHi i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_u S ⟨i, hv⟩, Int.cast_neg, Int.cast_ofNat]
    linarith [(S.hu ⟨i, hv⟩).2]
  | eLo i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_e S ⟨i, hv⟩, Int.cast_ofNat, Int.cast_one, one_mul]
    exact (S.he ⟨i, hv⟩).1
  | eHi i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_e S ⟨i, hv⟩, Int.cast_neg, Int.cast_ofNat]
    linarith [(S.he ⟨i, hv⟩).2]
  | aNn i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_a S ⟨i, hv⟩, Int.cast_zero, Int.cast_one, one_mul]
    exact S.ha_nn ⟨i, hv⟩
  | tNn i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv⟩, Int.cast_zero, Int.cast_one, one_mul]
    exact S.ht_nn ⟨i, hv⟩
  | rGeA i =>
    simp only [validIneq, patList_length, decide_eq_true_eq] at hv
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_r S ⟨i, hv⟩, evalVar_a S ⟨i, hv⟩,
      Int.cast_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    linarith [S.hr_ge_a ⟨i, hv⟩]
  | sumALo =>
    simp only [rowRhs, rowTerms]
    rw [evalTerms_sum_range S 1000000 (1 + 2 * k) S.a (evalVar_a S)]
    push_cast; linarith [S.hsum_a_lo]
  | sumAHi =>
    simp only [rowRhs, rowTerms]
    rw [evalTerms_sum_range S (-1000000) (1 + 2 * k) S.a (evalVar_a S)]
    push_cast; linarith [S.hsum_a_hi]
  | sumRLo =>
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.sum_cons, evalVar_y1]
    have hs := evalTerms_sum_range S 1000000 (1 + 4 * k) S.r (evalVar_r S)
    unfold evalTerms at hs; rw [hs]; push_cast; linarith [S.hsum_r_lo]
  | sumRHi =>
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.sum_cons, evalVar_y1]
    have hs := evalTerms_sum_range S (-1000000) (1 + 4 * k) S.r (evalVar_r S)
    unfold evalTerms at hs; rw [hs]; push_cast; linarith [S.hsum_r_hi]
  | triP1 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 3 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, evalVar_a S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.htri_p1 ⟨i, hv.1⟩ hfl]
  | triP2 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 3 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, evalVar_a S ⟨i, hv.1⟩,
      Int.cast_neg, Int.cast_ofNat]
    linarith [S.htri_p2 ⟨i, hv.1⟩ hfl]
  | tri112 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 3 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    have hj : (i + 1) % k < k := Nat.mod_lt _ (by omega)
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_t S ⟨i, hv.1⟩,
      evalVar_u S ⟨i, hv.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat]
    linarith [S.htri_112 ⟨i, hv.1⟩ hfl]
  | tri107 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 3 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    have hj : (i + 1) % k < k := Nat.mod_lt _ (by omega)
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_r S ⟨i, hv.1⟩,
      evalVar_u S ⟨i, hv.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat]
    linarith [S.htri_107 ⟨i, hv.1⟩ hfl]
  | triAzLo i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 3 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_a S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.htri_az_lo ⟨i, hv.1⟩ hfl]
  | nontri106 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hfl : 3 < S.flen ⟨i, hv.1⟩ := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    have hj : (i + 1) % k < k := Nat.mod_lt _ (by omega)
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_y1, evalVar_a S ⟨i, hv.1⟩,
      evalVar_u S ⟨i, hv.1⟩, evalVar_u S ⟨(i + 1) % k, hj⟩,
      evalVar_e S ⟨i, hv.1⟩, evalVar_e S ⟨(i + 1) % k, hj⟩, Int.cast_neg, Int.cast_ofNat]
    linarith [S.hnontri_106 ⟨i, hv.1⟩ hfl]
  | nontriAzLo i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hfl : 3 < S.flen ⟨i, hv.1⟩ := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_a S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.hnontri_az_lo ⟨i, hv.1⟩ hfl]
  | quadQ3 i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 4 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, evalVar_a S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.hquad_q3 ⟨i, hv.1⟩ hfl]
  | quadTau i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 4 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.hquad_tau ⟨i, hv.1⟩ hfl]
  | pentTau i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 5 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.hpent_tau ⟨i, hv.1⟩ hfl]
  | pentOppT _ => exact pentOppTRowSound S hbr hv
  | pentOppA _ => exact pentOppARowSound S hbr hv
  | pentApex1 _ => exact pentApex1RowSound S hbr hv
  | pentApex2 _ => exact pentApex2RowSound S hbr hv
  | pentApex3 _ => exact pentApex3RowSound S hbr hv
  | pentBaseB _ => exact pentBaseBRowSound S hbr hv
  | pentBaseD _ => exact pentBaseDRowSound S hbr hv
  | pentBaseA _ => exact pentBaseARowSound S hbr hv
  | pentBaseE _ => exact pentBaseERowSound S hbr hv
  | hexTau i =>
    simp only [validIneq, patList_length, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hfl : S.flen ⟨i, hv.1⟩ = 6 := by rw [← patList_getD S ⟨i, hv.1⟩]; exact hv.2
    simp only [rowRhs, rowTerms, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, evalVar_t S ⟨i, hv.1⟩, Int.cast_ofNat]
    linarith [S.hhex_tau ⟨i, hv.1⟩ hfl]

private theorem evalTerms_eq_sum_termCoeff {k : Nat} (S : StarData k) (nvars : Nat)
    (ts : List (Nat × Int)) (hlt : ∀ p ∈ ts, p.1 < nvars) :
    evalTerms S ts = ∑ v ∈ Finset.range nvars, (termCoeff ts v : ℝ) * evalVar S v := by
  induction ts with
  | nil => simp [evalTerms, termCoeff]
  | cons p rest ih =>
    have hp : p.1 < nvars := hlt p List.mem_cons_self
    have hr : ∀ q ∈ rest, q.1 < nvars := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    simp only [evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hr]
    have hstep : ∑ v ∈ Finset.range nvars, (termCoeff (p :: rest) v : ℝ) * evalVar S v =
        ∑ v ∈ Finset.range nvars,
          ((if p.1 = v then (p.2 : ℝ) * evalVar S v else 0) + (termCoeff rest v : ℝ) * evalVar S v)
            := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [termCoeff, List.foldr_cons]
      by_cases heq : p.1 = v
      · simp [heq, add_mul]
      · simp [heq]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq (Finset.range nvars) p.1]
    simp [hp]

private theorem rowTerms_lt {k : Nat} (hk : 1 ≤ k) {pat brs : List Nat} (hlen : pat.length = k)
    {iq : StarIneq} (hv : validIneq pat brs iq = true) :
    ∀ p ∈ rowTerms k iq, p.1 < 1 + 5 * k := by
  have hmod : ∀ i : Nat, (i + 1) % k < k := fun i => Nat.mod_lt _ (by omega)
  cases iq <;> simp only [validIneq, hlen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    <;>
    simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
  all_goals
    intro p hp
    solve
    | (rcases hp with ⟨j, hj, rfl⟩; dsimp only; omega)
    | (rcases hp with rfl | ⟨j, hj, rfl⟩ <;> (dsimp only; omega))
    | (rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       (dsimp only; first | omega | (rename_i i; have := hmod i; omega)))

private theorem cert_sum_ge {k : Nat} (S : StarData k) {brs : Fin k → Nat} (hbr : validBranch S brs)
    (cert : List (StarIneq × Nat))
    (hval : ∀ p ∈ cert, validIneq (patList S) (brsList brs) p.1 = true) :
    (certRhs cert : ℝ) ≤
      ∑ v ∈ Finset.range (1 + 5 * k), (certCoeff k cert v : ℝ) * evalVar S v := by
  induction cert with
  | nil => simp [certRhs, certCoeff]
  | cons p rest ih =>
    have hp := hval p List.mem_cons_self
    have hr : ∀ q ∈ rest, validIneq (patList S) (brsList brs) q.1 = true :=
      fun q hq => hval q (List.mem_cons_of_mem _ hq)
    have hrow := row_sound S hbr hp
    have hlt := rowTerms_lt S.hk (patList_length S) hp
    rw [evalTerms_eq_sum_termCoeff S (1 + 5 * k) (rowTerms k p.1) hlt] at hrow
    have hmul : (p.2 : ℝ) * (rowRhs p.1 : ℝ) ≤
        (p.2 : ℝ) * ∑ v ∈ Finset.range (1 + 5 * k), (termCoeff (rowTerms k p.1) v : ℝ) * evalVar S v
          :=
      mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg p.2)
    have hstep : ∑ v ∈ Finset.range (1 + 5 * k), (certCoeff k (p :: rest) v : ℝ) * evalVar S v =
        (p.2 : ℝ) * (∑ v ∈ Finset.range (1 + 5 * k), (termCoeff (rowTerms k p.1) v : ℝ) * evalVar S
          v) +
        ∑ v ∈ Finset.range (1 + 5 * k), (certCoeff k rest v : ℝ) * evalVar S v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [certCoeff, List.foldr_cons]; push_cast; ring
    have hrhs_step : (certRhs (p :: rest) : ℝ) = (p.2 : ℝ) * (rowRhs p.1 : ℝ) + (certRhs rest : ℝ)
      := by
      simp only [certRhs, List.foldr_cons]; push_cast; rfl
    rw [hrhs_step, hstep]
    linarith [ih hr]

/-- **Core Soundness of `checkCert`**: if `checkCert = true`, the exact rational bound
`rhsNum / rhsDen ≤ evalTerms S target` holds on `S`. -/
theorem checkCert_sound {k : Nat} (S : StarData k) {brs : Fin k → Nat} (hbr : validBranch S brs)
    {target : List (Nat × Int)} (htgt : ∀ p ∈ target, p.1 < 1 + 5 * k)
    {rhsNum rhsDen : Int} {M : Nat} {cert : List (StarIneq × Nat)}
    (hchk : checkCert (patList S) (brsList brs) target rhsNum rhsDen M cert = true) :
    (rhsNum : ℝ) / (rhsDen : ℝ) ≤ evalTerms S target := by
  simp only [checkCert, patList_length, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hM, hD⟩, hval⟩, hlhs⟩, hrhs⟩ := hchk
  have hge := cert_sum_ge S hbr cert hval
  have heq : ∑ v ∈ Finset.range (1 + 5 * k), (certCoeff k cert v : ℝ) * evalVar S v =
      (M : ℝ) * evalTerms S target := by
    rw [evalTerms_eq_sum_termCoeff S (1 + 5 * k) target htgt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v < 1 + 5 * k := Finset.mem_range.mp hv
    have hc := hlhs v hv'
    rw [hc]; push_cast; ring
  rw [heq] at hge
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hDpos : (0 : ℝ) < (rhsDen : ℝ) := Int.cast_pos.mpr hD
  have hrhsR : (M : ℝ) * (rhsNum : ℝ) ≤ (certRhs cert : ℝ) * (rhsDen : ℝ) := by
    exact_mod_cast hrhs
  rw [div_le_iff₀ hDpos]
  have hmul : (certRhs cert : ℝ) * (rhsDen : ℝ) ≤ (M : ℝ) * evalTerms S target * (rhsDen : ℝ) :=
    mul_le_mul_of_nonneg_right hge (le_of_lt hDpos)
  nlinarith

/-! ## §4 Connecting `allBranches`, `allPatsWithCounts`, and `StarData.rotate` -/

private theorem mem_allBranches_of_valid {k : Nat} (S : StarData k) {brs : Fin k → Nat}
    (hbr : validBranch S brs) : brsList brs ∈ allBranches (patList S) := by
  suffices ∀ (ps bs : List Nat), ps.length = bs.length →
      (∀ i (hi : i < ps.length),
        (ps[i] ≠ 5 → bs.getD i 9 = 9) ∧ (ps[i] = 5 →
          bs.getD i 9 = 0 ∨ bs.getD i 9 = 1 ∨ bs.getD i 9 = 2)) →
      bs ∈ allBranches ps by
    refine this (patList S) (brsList brs) (by simp [patList, brsList]) ?_
    intro i hi
    have hik : i < k := by simpa [patList_length] using hi
    have hpi : (patList S)[i] = S.flen ⟨i, hik⟩ := by
      have h1 := patList_getD S ⟨i, hik⟩
      rwa [List.getD_eq_getElem _ _ hi] at h1
    rw [hpi, brsList_getD brs ⟨i, hik⟩]
    refine ⟨(hbr ⟨i, hik⟩).1, fun h5 => ?_⟩
    rcases (hbr ⟨i, hik⟩).2 h5 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  intro ps
  induction ps with
  | nil =>
    intro bs hlen _; cases bs with
    | nil => simp [allBranches]
    | cons _ _ => simp at hlen
  | cons fl rest ih =>
    intro bs hlen hspec
    cases bs with
    | nil => simp at hlen
    | cons b brest =>
      have hlen' : rest.length = brest.length := by simpa using hlen
      have htail : brest ∈ allBranches rest := ih brest hlen' (fun i hi => by
        have h := hspec (i + 1) (by simp; omega)
        simpa [List.getD_cons_succ] using h)
      have hhead := hspec 0 (by simp)
      simp only [List.getElem_cons_zero, List.getD_cons_zero] at hhead
      unfold allBranches
      by_cases h5 : fl = 5
      · simp only [h5, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
        rcases hhead.2 h5 with rfl | rfl | rfl
        · left; left; exact ⟨brest, htail, rfl⟩
        · left; right; exact ⟨brest, htail, rfl⟩
        · right; exact ⟨brest, htail, rfl⟩
      · have h5b : (fl == 5) = false := beq_false_of_ne h5
        simp only [h5b, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        exact ⟨brest, htail, by rw [hhead.1 h5]⟩

private theorem mem_allPatsWithCounts (l : List Nat) (h36 : ∀ x ∈ l, x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6)
  :
    l ∈ allPatsWithCounts l.length (l.count 3) (l.count 4) (l.count 5) (l.count 6) := by
  induction l with
  | nil => simp [allPatsWithCounts]
  | cons a rest ih =>
    have hrest := ih (fun x hx => h36 x (List.mem_cons_of_mem _ hx))
    rcases h36 a List.mem_cons_self with rfl | rfl | rfl | rfl
    · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
        show (3 == 4) = false by decide, show (3 == 5) = false by decide, show (3 == 6) = false by
          decide,
        Bool.false_eq_true, allPatsWithCounts, Nat.add_sub_cancel, List.mem_append]
      left; left; left
      rw [ite_eq_left (by omega)]
      exact List.mem_map_of_mem hrest
    · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
        show (4 == 3) = false by decide, show (4 == 5) = false by decide, show (4 == 6) = false by
          decide,
        Bool.false_eq_true, allPatsWithCounts, Nat.add_sub_cancel, List.mem_append]
      left; left; right
      rw [ite_eq_left (by omega)]
      exact List.mem_map_of_mem hrest
    · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
        show (5 == 3) = false by decide, show (5 == 4) = false by decide, show (5 == 6) = false by
          decide,
        Bool.false_eq_true, allPatsWithCounts, Nat.add_sub_cancel, List.mem_append]
      left; right
      rw [ite_eq_left (by omega)]
      exact List.mem_map_of_mem hrest
    · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
        show (6 == 3) = false by decide, show (6 == 4) = false by decide, show (6 == 5) = false by
          decide,
        Bool.false_eq_true, allPatsWithCounts, Nat.add_sub_cancel, List.mem_append]
      right
      rw [ite_eq_left (by omega)]
      exact List.mem_map_of_mem hrest

private theorem patList_count_eq {k : Nat} (S : StarData k) (m : Nat) :
    (patList S).count m = (Finset.univ.filter (fun i : Fin k => S.flen i = m)).card := by
  unfold patList
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  have hnod : ((List.finRange k).filter (fun i => (S.flen i == m))).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange k)
  change ((List.finRange k).filter (fun i => S.flen i == m)).length = _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1; ext i; simp

private theorem patList_rotate {k : Nat} (S : StarData k) (s : Nat) :
    patList (S.rotate s) = rotateList (patList S) s := by
  have hk := S.hk
  apply List.ext_getElem
  · simp [patList, rotateList, show k ≠ 0 by omega]
  · intro i hi1 hi2
    have hik : i < k := by simpa [patList] using hi1
    simp only [patList, rotateList, List.length_map, List.length_finRange, show k ≠ 0 by omega,
      ↓reduceIte, List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hmod : (i + s) % k < k := Nat.mod_lt _ (by omega)
    have h1 := patList_getD S ⟨(i + s) % k, hmod⟩
    unfold patList at h1
    rw [h1]; rfl

private theorem evalTerms_target_tot {k : Nat} (S : StarData k) :
    evalTerms S (targetOf (patList S) false) = ∑ i : Fin k, S.t i := by
  simp only [targetOf, patList_length, Bool.false_eq_true, ↓reduceIte]
  have h := evalTerms_sum_range S 1 (1 + 3 * k) S.t (evalVar_t S)
  simpa using h

private theorem evalTerms_target_tri {k : Nat} (S : StarData k) :
    evalTerms S (targetOf (patList S) true) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i := by
  simp only [targetOf, patList_length, ↓reduceIte, evalTerms, List.map_map]
  have hnod : ((List.range k).filter (fun i => (patList S).getD i 0 == 3)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnod]
  refine Finset.sum_bij (fun i hi => ⟨i, (List.mem_range.mp (List.mem_filter.mp
    (List.mem_toFinset.mp hi)).1)⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hik : i < k := List.mem_range.mp hf.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← patList_getD S ⟨i, hik⟩]; exact beq_iff_eq.mp hf.2
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.val, ?_, by ext; rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_range.mpr j.isLt, beq_iff_eq.mpr (by rw [patList_getD S j]; exact hj)⟩
  · intro i hi
    have hik : i < k := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simp only [Function.comp_apply, Int.cast_one, one_mul]
    exact evalVar_t S ⟨i, hik⟩

private theorem targetOf_lt {k : Nat} (S : StarData k) (triOnly : Bool) :
    ∀ p ∈ targetOf (patList S) triOnly, p.1 < 1 + 5 * k := by
  intro p hp
  unfold targetOf at hp
  rw [patList_length] at hp
  cases triOnly with
  | true =>
    simp only [↓reduceIte, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨i, ⟨hi, _⟩, rfl⟩; dsimp only; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩; dsimp only; omega

private theorem checkCase_sound_aux {k t q r5 r6 : Nat} (triOnly : Bool)
    {rhsNum rhsDen : Int} {bundles : List PatBundle}
    (hchk : checkCase k t q r5 r6 triOnly rhsNum rhsDen bundles = true)
    (S : StarData k)
    (ht : (Finset.univ.filter (fun i => S.flen i = 3)).card = t)
    (hq : (Finset.univ.filter (fun i => S.flen i = 4)).card = q)
    (hr5 : (Finset.univ.filter (fun i => S.flen i = 5)).card = r5)
    (hr6 : (Finset.univ.filter (fun i => S.flen i = 6)).card = r6) :
    ∃ s : Nat, (rhsNum : ℝ) / (rhsDen : ℝ) ≤
      evalTerms (S.rotate s) (targetOf (patList (S.rotate s)) triOnly) := by
  simp only [checkCase, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  obtain ⟨hbun, hrot⟩ := hchk
  have hmem : patList S ∈ allPatsWithCounts k t q r5 r6 := by
    have h36 : ∀ x ∈ patList S, x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      intro x hx; simp only [patList, List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩; have := S.hflen i; omega
    have h := mem_allPatsWithCounts (patList S) h36
    rwa [patList_length, patList_count_eq S 3, patList_count_eq S 4,
         patList_count_eq S 5, patList_count_eq S 6, ht, hq, hr5, hr6] at h
  obtain ⟨s, _, pb, hpb_mem, hpb_eq⟩ := hrot (patList S) hmem
  let S' := S.rotate s
  have hpat' : patList S' = pb.1 := (patList_rotate S s).trans hpb_eq.symm
  obtain ⟨brs, hbr⟩ := exists_validBranch S'
  have hpb_ok := hbun pb hpb_mem
  simp only [checkPatBundle, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hpb_ok
  have hbr_mem : brsList brs ∈ allBranches pb.1 := by
    rw [← hpat']; exact mem_allBranches_of_valid S' hbr
  obtain ⟨entry, _, _, hentry_chk⟩ := hpb_ok (brsList brs) hbr_mem
  rw [← hpat'] at hentry_chk
  exact ⟨s, checkCert_sound S' hbr (targetOf_lt S' triOnly) hentry_chk⟩

/-- **Master Case Soundness (Total Star Sum)**:
If `checkCase k t q r5 r6 false rhsNum rhsDen bundles = true` (proved by `decide +kernel`),
then ANY `S : StarData k` with face counts `(t, q, r5, r6)` satisfies
`rhsNum / rhsDen ≤ ∑ i, S.t i`! -/
theorem checkCase_sound_tot {k t q r5 r6 : Nat} {rhsNum rhsDen : Int} {bundles : List PatBundle}
    (hchk : checkCase k t q r5 r6 false rhsNum rhsDen bundles = true)
    (S : StarData k)
    (ht : (Finset.univ.filter (fun i => S.flen i = 3)).card = t)
    (hq : (Finset.univ.filter (fun i => S.flen i = 4)).card = q)
    (hr5 : (Finset.univ.filter (fun i => S.flen i = 5)).card = r5)
    (hr6 : (Finset.univ.filter (fun i => S.flen i = 6)).card = r6) :
    (rhsNum : ℝ) / (rhsDen : ℝ) ≤ ∑ i : Fin k, S.t i := by
  obtain ⟨s, hbound⟩ := checkCase_sound_aux false hchk S ht hq hr5 hr6
  rwa [evalTerms_target_tot (S.rotate s), S.rotate_sum_t s] at hbound

/-- **Master Case Soundness (Triangle-Only Sum)**:
If `checkCase k t q r5 r6 true rhsNum rhsDen bundles = true` (proved by `decide +kernel`),
then ANY `S : StarData k` with face counts `(t, q, r5, r6)` satisfies
`rhsNum / rhsDen ≤ ∑ i ∈ filter (flen = 3), S.t i`! -/
theorem checkCase_sound_tri {k t q r5 r6 : Nat} {rhsNum rhsDen : Int} {bundles : List PatBundle}
    (hchk : checkCase k t q r5 r6 true rhsNum rhsDen bundles = true)
    (S : StarData k)
    (ht : (Finset.univ.filter (fun i => S.flen i = 3)).card = t)
    (hq : (Finset.univ.filter (fun i => S.flen i = 4)).card = q)
    (hr5 : (Finset.univ.filter (fun i => S.flen i = 5)).card = r5)
    (hr6 : (Finset.univ.filter (fun i => S.flen i = 6)).card = r6) :
    (rhsNum : ℝ) / (rhsDen : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i => S.flen i = 3), S.t i := by
  obtain ⟨s, hbound⟩ := checkCase_sound_aux true hchk S ht hq hr5 hr6
  rw [evalTerms_target_tri (S.rotate s)] at hbound
  have hrot_eq : ∑ i ∈ Finset.univ.filter (fun i => (S.rotate s).flen i = 3), (S.rotate s).t i =
      ∑ i ∈ Finset.univ.filter (fun i => S.flen i = 3), S.t i := by
    have h := S.rotate_sum_t_filter s (fun n => n = 3)
    convert h using 2 <;> (ext i; simp)
  linarith

end

end Kepler.Text.Tame.Tight
