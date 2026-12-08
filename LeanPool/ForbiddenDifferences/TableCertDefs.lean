/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.Defs
public import LeanPool.ForbiddenDifferences.NatCertificate

/-!
# Certificate Constants for Section 4 Exact Tables ($S$ and $\mathbb{P} - 1$)

Defines the difference lists `sqDiffs75`, `sqDiffs105`, `pm1Diffs135`, and `pm1HalfDiffs250`,
bitmasks `sqMask75`, `sqMask105`, `pm1Mask135`, and `pm1HalfMask250`, the parity-splitting upper
bound `forbidDiffMax_primeSubOne_le_half` reducing `D(ℙ - 1, N)` to `pm1HalfSet`, and reusable
soundness helpers for verifying upper bounds on `D(S, N)` (`N ≤ 105`) and `D(ℙ - 1, N)`
(`N ≤ 500`).
-/

public section

namespace ForbiddenDifferences

/-- Positive squares below `75`. -/
@[expose] def sqDiffs75 : List Nat :=
  [1, 4, 9, 16, 25, 36, 49, 64]

/-- GMP bitmask encoding `sqDiffs75`. -/
@[expose] def sqMask75 : Nat :=
  0x10002001002010212

/-- Every member of `sqDiffs75` lies in `posSquareSet`. -/
theorem forall_mem_sqDiffs75 : ∀ d ∈ sqDiffs75, (d : ℤ) ∈ posSquareSet := by
  intro d hd
  simp only [sqDiffs75, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [mem_posSquareSet_iff]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨8, by decide, by decide⟩

private lemma sqMask75_all :
    (List.range 75).all (fun d ↦ !natBit sqMask75 d || decide (d ∈ sqDiffs75)) = true := by
  decide

private lemma sqMask75_all_le {N : Nat} (hN : N ≤ 75) :
    (List.range N).all (fun d ↦ !natBit sqMask75 d || decide (d ∈ sqDiffs75)) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  exact List.all_eq_true.mp sqMask75_all d (List.mem_range.mpr (lt_of_lt_of_le hd hN))

/-- Specialized upper-bound theorem for `D(S, N)` when `N ≤ 75` from an existential `checkNatCert`
certificate using `sqDiffs75` and `sqMask75`. -/
theorem forbidDiffMax_sq_le_succ_of_exists_checkNatCert {N cand bound : Nat} (hN : N ≤ 75)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ sqDiffs75) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert, checkNatCert N sqDiffs75 sqMask75 cand bound cert = true) :
    forbidDiffMax posSquareSet N ≤ bound + 1 :=
  forbidDiffMax_le_succ_of_exists_checkNatCert forall_mem_sqDiffs75
    (sqMask75_all_le hN) hcand hcert

/-- Positive squares below `105`. -/
@[expose] def sqDiffs105 : List Nat :=
  [1, 4, 9, 16, 25, 36, 49, 64, 81, 100]

/-- GMP bitmask encoding `sqDiffs105`. -/
@[expose] def sqMask105 : Nat :=
  0x10000200010002001002010212

/-- Every member of `sqDiffs105` lies in `posSquareSet`. -/
theorem forall_mem_sqDiffs105 : ∀ d ∈ sqDiffs105, (d : ℤ) ∈ posSquareSet := by
  intro d hd
  simp only [sqDiffs105, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [mem_posSquareSet_iff]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨8, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩

private lemma sqMask105_all :
    (List.range 105).all (fun d ↦ !natBit sqMask105 d || decide (d ∈ sqDiffs105)) = true := by
  decide

private lemma sqMask105_all_le {N : Nat} (hN : N ≤ 105) :
    (List.range N).all (fun d ↦ !natBit sqMask105 d || decide (d ∈ sqDiffs105)) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  exact List.all_eq_true.mp sqMask105_all d (List.mem_range.mpr (lt_of_lt_of_le hd hN))

/-- Specialized upper-bound theorem for `D(S, N)` when `N ≤ 105` from an existential
`checkNatCert` certificate using `sqDiffs105` and `sqMask105`. -/
theorem forbidDiffMax_sq105_le_succ_of_exists_checkNatCert {N cand bound : Nat} (hN : N ≤ 105)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ sqDiffs105) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert, checkNatCert N sqDiffs105 sqMask105 cand bound cert = true) :
    forbidDiffMax posSquareSet N ≤ bound + 1 :=
  forbidDiffMax_le_succ_of_exists_checkNatCert forall_mem_sqDiffs105
    (sqMask105_all_le hN) hcand hcert

/-- Elements of `ℙ - 1` below `135`. -/
@[expose] def pm1Diffs135 : List Nat :=
  [1, 2, 4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96,
   100, 102, 106, 108, 112, 126, 130]

/-- GMP bitmask encoding `pm1Diffs135`. -/
@[expose] def pm1Mask135 : Nat :=
  0x440011451010441441410451050451456

private lemma pm1Diffs135_primes :
    pm1Diffs135.all (fun d ↦ decide (Nat.Prime (d + 1))) = true := by
  decide

/-- Every member of `pm1Diffs135` lies in `shiftSet primeSet (-1)`. -/
theorem forall_mem_pm1Diffs135 : ∀ d ∈ pm1Diffs135, (d : ℤ) ∈ shiftSet primeSet (-1) := by
  intro d hd
  have hp : Nat.Prime (d + 1) :=
    decide_eq_true_eq.mp (List.all_eq_true.mp pm1Diffs135_primes d hd)
  rw [mem_shiftSet_sub_iff, mem_primeSet_iff]
  exact ⟨d + 1, hp, by omega⟩

private lemma pm1Mask135_all :
    (List.range 135).all (fun d ↦ !natBit pm1Mask135 d || decide (d ∈ pm1Diffs135)) = true := by
  decide

private lemma pm1Mask135_all_le {N : Nat} (hN : N ≤ 135) :
    (List.range N).all (fun d ↦ !natBit pm1Mask135 d || decide (d ∈ pm1Diffs135)) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  exact List.all_eq_true.mp pm1Mask135_all d (List.mem_range.mpr (lt_of_lt_of_le hd hN))

/-- Specialized upper-bound theorem for `D(ℙ - 1, N)` when `N ≤ 135` from an existential
`checkNatCert` certificate using `pm1Diffs135` and `pm1Mask135`. -/
theorem forbidDiffMax_pm1_le_succ_of_exists_checkNatCert {N cand bound : Nat} (hN : N ≤ 135)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ pm1Diffs135) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert, checkNatCert N pm1Diffs135 pm1Mask135 cand bound cert = true) :
    forbidDiffMax (shiftSet primeSet (-1)) N ≤ bound + 1 :=
  forbidDiffMax_le_succ_of_exists_checkNatCert forall_mem_pm1Diffs135
    (pm1Mask135_all_le hN) hcand hcert

/-- First 8-element slice of `pm1Diffs135`. -/
@[expose] def pm1D1 : List Nat := [1, 2, 4, 6, 10, 12, 16, 18]

/-- Second 8-element slice of `pm1Diffs135`. -/
@[expose] def pm1D2 : List Nat := [22, 28, 30, 36, 40, 42, 46, 52]

/-- Third 8-element slice of `pm1Diffs135`. -/
@[expose] def pm1D3 : List Nat := [58, 60, 66, 70, 72, 78, 82, 88]

/-- Fourth 8-element slice of `pm1Diffs135`. -/
@[expose] def pm1D4 : List Nat := [96, 100, 102, 106, 108, 112, 126, 130]

private lemma clearNatAdj_append (N v m : Nat) (ds1 ds2 : List Nat) :
    clearNatAdj N v m (ds1 ++ ds2) = clearNatAdj N v (clearNatAdj N v m ds1) ds2 := by
  induction ds1 generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma clearNatAdj_pm1_eq {N v cand candExc m1 m2 m3 candInc : Nat}
    (hexc : (clearNatBit cand v == candExc) = true)
    (h1 : (clearNatAdj N v candExc pm1D1 == m1) = true)
    (h2 : (clearNatAdj N v m1 pm1D2 == m2) = true)
    (h3 : (clearNatAdj N v m2 pm1D3 == m3) = true)
    (h4 : (clearNatAdj N v m3 pm1D4 == candInc) = true) :
    clearNatAdj N v (clearNatBit cand v) pm1Diffs135 = candInc := by
  rw [beq_iff_eq] at hexc h1 h2 h3 h4
  have hsplit : pm1Diffs135 = pm1D1 ++ (pm1D2 ++ (pm1D3 ++ pm1D4)) := rfl
  rw [hsplit, hexc, clearNatAdj_append, h1, clearNatAdj_append, h2, clearNatAdj_append, h3, h4]

/-- Branch combinator for `pm1Diffs135` splitting `clearNatAdj` into four 8-difference slices. -/
theorem checkNatCert_pm1_branch_cand {N cand candInc m1 m2 m3 candExc bound v : Nat}
    {inc exc : NatCert} (hv : v < N) (hb : 1 ≤ bound)
    (hexc : (clearNatBit cand v == candExc) = true)
    (h1 : (clearNatAdj N v candExc pm1D1 == m1) = true)
    (h2 : (clearNatAdj N v m1 pm1D2 == m2) = true)
    (h3 : (clearNatAdj N v m2 pm1D3 == m3) = true)
    (h4 : (clearNatAdj N v m3 pm1D4 == candInc) = true)
    (hinc : checkNatCert N pm1Diffs135 pm1Mask135 candInc (bound - 1) inc = true)
    (hexc_cert : checkNatCert N pm1Diffs135 pm1Mask135 candExc bound exc = true) :
    checkNatCert N pm1Diffs135 pm1Mask135 cand bound (.branch v inc exc) = true := by
  have hinc_eq : (clearNatAdj N v (clearNatBit cand v) pm1Diffs135 == candInc) = true :=
    beq_iff_eq.mpr (clearNatAdj_pm1_eq hexc h1 h2 h3 h4)
  exact checkNatCert_branch_cand hv hb hinc_eq hexc hinc hexc_cert

/-- Existential branch combinator for `pm1Diffs135` splitting `clearNatAdj` into four
8-difference slices. -/
theorem exists_checkNatCert_pm1_branch {N cand candInc m1 m2 m3 candExc bound v : Nat}
    (hv : v < N) (hb : 1 ≤ bound)
    (hexc : (clearNatBit cand v == candExc) = true)
    (h1 : (clearNatAdj N v candExc pm1D1 == m1) = true)
    (h2 : (clearNatAdj N v m1 pm1D2 == m2) = true)
    (h3 : (clearNatAdj N v m2 pm1D3 == m3) = true)
    (h4 : (clearNatAdj N v m3 pm1D4 == candInc) = true)
    (hinc : ∃ inc : NatCert, checkNatCert N pm1Diffs135 pm1Mask135 candInc (bound - 1) inc = true)
    (hexc_cert : ∃ exc : NatCert, checkNatCert N pm1Diffs135 pm1Mask135 candExc bound exc = true) :
    ∃ cert : NatCert, checkNatCert N pm1Diffs135 pm1Mask135 cand bound cert = true := by
  rcases hinc with ⟨inc, hinc⟩
  rcases hexc_cert with ⟨exc, hexc_cert⟩
  exact ⟨.branch v inc exc,
    checkNatCert_pm1_branch_cand hv hb hexc h1 h2 h3 h4 hinc hexc_cert⟩

/-- Halved forbidden-difference set `{d : ℤ | 2 * d ∈ ℙ - 1}` capturing same-parity differences
for `ℙ - 1`. -/
def pm1HalfSet : Set ℤ :=
  {d : ℤ | 2 * d ∈ shiftSet primeSet (-1)}

/-- Membership characterization in `pm1HalfSet`. -/
theorem mem_pm1HalfSet_iff (d : ℤ) :
    d ∈ pm1HalfSet ↔ 2 * d ∈ shiftSet primeSet (-1) :=
  Iff.rfl

/-- Parity-splitting upper bound: since every `x, y` of the same parity have `x - y = 2 * d`,
any `(ℙ - 1)`-difference-free subset `A ⊆ [1, N]` splits into even and odd parts bounded by
`D(pm1HalfSet, N / 2)` and `D(pm1HalfSet, (N + 1) / 2)`. -/
theorem forbidDiffMax_primeSubOne_le_half (N : ℕ) :
    forbidDiffMax (shiftSet primeSet (-1)) N ≤
      forbidDiffMax pm1HalfSet (N / 2) + forbidDiffMax pm1HalfSet ((N + 1) / 2) := by
  rw [forbidDiffMax_le_iff]
  intro A hsub hfree
  rw [isDiffFreeFinset_def] at hfree
  let Aeven := A.filter (fun x ↦ x % 2 = 0)
  let Aodd := A.filter (fun x ↦ x % 2 ≠ 0)
  have hpart : A.card = Aeven.card + Aodd.card :=
    (Finset.card_filter_add_card_filter_not (fun x ↦ x % 2 = 0)).symm
  let Beven := Aeven.image (fun x ↦ x / 2)
  have hBeven_sub : Beven ⊆ Finset.Icc 1 (N / 2) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hxI := Finset.mem_Icc.mp (hsub hx.1)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hBeven_inj : Set.InjOn (fun x ↦ x / 2) (Aeven : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hBeven_card : Beven.card = Aeven.card := Finset.card_image_of_injOn hBeven_inj
  have hBeven_free : IsDiffFreeFinset pm1HalfSet Beven := by
    rw [isDiffFreeFinset_def]
    intro u hu v hv huv hmem
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hx hy
    have hxy : x ≠ y := fun h ↦ huv (by rw [h])
    rw [mem_pm1HalfSet_iff] at hmem
    have hdiff : (2 : ℤ) * ((x / 2 : ℕ) : ℤ) - (2 : ℤ) * ((y / 2 : ℕ) : ℤ) =
        (x : ℤ) - (y : ℤ) := by omega
    have hdiff' : (2 : ℤ) * (((x / 2 : ℕ) : ℤ) - ((y / 2 : ℕ) : ℤ)) = (x : ℤ) - (y : ℤ) := by
      rw [Int.mul_sub, hdiff]
    rw [hdiff'] at hmem
    exact hfree x hx.1 y hy.1 hxy hmem
  have hBeven_le : Aeven.card ≤ forbidDiffMax pm1HalfSet (N / 2) := by
    rw [← hBeven_card]
    exact card_le_forbidDiffMax hBeven_sub hBeven_free
  let Bodd := Aodd.image (fun x ↦ (x + 1) / 2)
  have hBodd_sub : Bodd ⊆ Finset.Icc 1 ((N + 1) / 2) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hxI := Finset.mem_Icc.mp (hsub hx.1)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hBodd_inj : Set.InjOn (fun x ↦ (x + 1) / 2) (Aodd : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hBodd_card : Bodd.card = Aodd.card := Finset.card_image_of_injOn hBodd_inj
  have hBodd_free : IsDiffFreeFinset pm1HalfSet Bodd := by
    rw [isDiffFreeFinset_def]
    intro u hu v hv huv hmem
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hx hy
    have hxy : x ≠ y := fun h ↦ huv (by rw [h])
    rw [mem_pm1HalfSet_iff] at hmem
    have hdiff' : (2 : ℤ) * ((((x + 1) / 2 : ℕ) : ℤ) - (((y + 1) / 2 : ℕ) : ℤ)) =
        (x : ℤ) - (y : ℤ) := by omega
    rw [hdiff'] at hmem
    exact hfree x hx.1 y hy.1 hxy hmem
  have hBodd_le : Aodd.card ≤ forbidDiffMax pm1HalfSet ((N + 1) / 2) := by
    rw [← hBodd_card]
    exact card_le_forbidDiffMax hBodd_sub hBodd_free
  omega

/-- Parity-splitting upper bound at even `2 * M`: `D(ℙ - 1, 2 * M) ≤ 2 * D(pm1HalfSet, M)`. -/
theorem forbidDiffMax_primeSubOne_two_mul_le (M : ℕ) :
    forbidDiffMax (shiftSet primeSet (-1)) (2 * M) ≤ 2 * forbidDiffMax pm1HalfSet M := by
  have h := forbidDiffMax_primeSubOne_le_half (2 * M)
  have h1 : (2 * M) / 2 = M := by omega
  have h2 : (2 * M + 1) / 2 = M := by omega
  rw [h1, h2] at h
  omega

/-- First 47 elements of `pm1HalfDiffs250`. -/
@[expose] def pm1HalfDiffs250Lo : List Nat :=
  [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50,
   51, 53, 54, 56, 63, 65, 68, 69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111]

/-- Remaining 47 elements of `pm1HalfDiffs250`. -/
@[expose] def pm1HalfDiffs250Hi : List Nat :=
  [113, 114, 116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155, 156, 158, 165,
   168, 173, 174, 176, 179, 183, 186, 189, 191, 194, 198, 200, 204, 209, 210, 215, 216, 219, 221,
   224, 228, 230, 231, 233, 239, 243, 245, 249]

/-- Positive elements of `pm1HalfSet` below `250`, i.e., `d ∈ {1, ..., 249}` with `2 * d + 1`
prime. -/
@[expose] def pm1HalfDiffs250 : List Nat :=
  pm1HalfDiffs250Lo ++ pm1HalfDiffs250Hi

/-- GMP bitmask encoding `pm1HalfDiffs250`. -/
@[expose] def pm1HalfMask250 : Nat :=
  0x22882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private lemma pm1HalfDiffs250Lo_nodiv :
    pm1HalfDiffs250Lo.all (fun d ↦
      decide (1 ≤ d ∧ d < 250) &&
      !([2, 3, 5, 7, 11, 13, 17, 19].any
        (fun p ↦ decide (p < 2 * d + 1) && ((2 * d + 1) % p == 0))))
      = true := by
  decide

private lemma pm1HalfDiffs250Hi_nodiv :
    pm1HalfDiffs250Hi.all (fun d ↦
      decide (1 ≤ d ∧ d < 250) &&
      !([2, 3, 5, 7, 11, 13, 17, 19].any
        (fun p ↦ decide (p < 2 * d + 1) && ((2 * d + 1) % p == 0))))
      = true := by
  decide

private lemma prime_of_nodiv_small {n : Nat} (h3 : 3 ≤ n) (hlt : n < 529)
    (hnodiv : [2, 3, 5, 7, 11, 13, 17, 19].any (fun p ↦ decide (p < n) && (n % p == 0)) = false) :
    Nat.Prime n := by
  by_contra hnp
  have h1 : n ≠ 1 := by omega
  have hle := Nat.minFac_sq_le_self (by omega) hnp
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime h1
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hmf_lt : Nat.minFac n < 23 := by nlinarith
  have hmf_ge : 2 ≤ Nat.minFac n := hp.two_le
  have hsmall : ∀ k ∈ List.range 23, 2 ≤ k →
      k ∈ [2, 3, 5, 7, 11, 13, 17, 19] ∨ (2 < k ∧ k % 2 = 0) ∨ (3 < k ∧ k % 3 = 0) := by
    decide
  have hmf_mem : Nat.minFac n ∈ [2, 3, 5, 7, 11, 13, 17, 19] := by
    rcases hsmall (Nat.minFac n) (List.mem_range.mpr hmf_lt) hmf_ge with hm | ⟨h2, hm2⟩ | ⟨h3', hm3⟩
    · exact hm
    · have h2d : 2 ∣ Nat.minFac n := Nat.dvd_of_mod_eq_zero hm2
      have h2eq : 2 = Nat.minFac n := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h2d
      omega
    · have h3d : 3 ∣ Nat.minFac n := Nat.dvd_of_mod_eq_zero hm3
      have h3eq : 3 = Nat.minFac n := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3d
      omega
  have hmlt : Nat.minFac n < n := by
    have hle' : Nat.minFac n * Nat.minFac n ≤ n := by simpa [sq] using hle
    nlinarith
  have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have htrue : [2, 3, 5, 7, 11, 13, 17, 19].any (fun p ↦ decide (p < n) && (n % p == 0)) = true :=
    List.any_eq_true.mpr ⟨Nat.minFac n, hmf_mem, by simp [hmlt, hmod]⟩
  rw [htrue] at hnodiv
  contradiction

/-- Every member of `pm1HalfDiffs250` lies in `pm1HalfSet`. -/
theorem forall_mem_pm1HalfDiffs250 :
    ∀ d ∈ pm1HalfDiffs250, (d : ℤ) ∈ pm1HalfSet := by
  intro d hd
  have hchk : (decide (1 ≤ d ∧ d < 250) &&
      !([2, 3, 5, 7, 11, 13, 17, 19].any
        (fun p ↦ decide (p < 2 * d + 1) && ((2 * d + 1) % p == 0)))) = true := by
    rw [pm1HalfDiffs250, List.mem_append] at hd
    rcases hd with hlo | hhi
    · exact List.all_eq_true.mp pm1HalfDiffs250Lo_nodiv d hlo
    · exact List.all_eq_true.mp pm1HalfDiffs250Hi_nodiv d hhi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  have hp : Nat.Prime (2 * d + 1) :=
    prime_of_nodiv_small (by omega) (by omega) hchk.2
  rw [mem_pm1HalfSet_iff, mem_shiftSet_sub_iff, mem_primeSet_iff]
  exact ⟨2 * d + 1, hp, by omega⟩

private lemma pm1HalfMask250_seg (k : Nat) (hk : k < 5) :
    (List.range 50).all (fun i ↦
      let d := k * 50 + i
      !natBit pm1HalfMask250 d ||
        decide (d ∈ pm1HalfDiffs250Lo) || decide (d ∈ pm1HalfDiffs250Hi)) = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma pm1HalfMask250_all_le {N : Nat} (hN : N ≤ 250) :
    (List.range N).all
      (fun d ↦ !natBit pm1HalfMask250 d || decide (d ∈ pm1HalfDiffs250)) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  have hlt : d < 250 := lt_of_lt_of_le hd hN
  have hseg := List.all_eq_true.mp (pm1HalfMask250_seg (d / 50) (by omega)) (d % 50)
    (List.mem_range.mpr (by omega))
  dsimp only at hseg
  have hdiv : d / 50 * 50 + d % 50 = d := by omega
  rw [hdiv] at hseg
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hseg ⊢
  rcases hseg with (hbit | hlo) | hhi
  · exact Or.inl hbit
  · exact Or.inr (List.mem_append.mpr (Or.inl hlo))
  · exact Or.inr (List.mem_append.mpr (Or.inr hhi))

/-- Specialized upper-bound theorem for `D(pm1HalfSet, N)` when `N ≤ 250` from an existential
`checkNatCert` certificate using `pm1HalfDiffs250` and `pm1HalfMask250`. -/
theorem forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert {N cand bound : Nat} (hN : N ≤ 250)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ pm1HalfDiffs250) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound cert = true) :
    forbidDiffMax pm1HalfSet N ≤ bound + 1 :=
  forbidDiffMax_le_succ_of_exists_checkNatCert forall_mem_pm1HalfDiffs250
    (pm1HalfMask250_all_le hN) hcand hcert

/-- Slice 1 of `pm1HalfDiffs250` (16 elements). -/
@[expose] def pm1HD1 : List Nat :=
  [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29]

/-- Slice 2 of `pm1HalfDiffs250` (16 elements). -/
@[expose] def pm1HD2 : List Nat :=
  [30, 33, 35, 36, 39, 41, 44, 48, 50, 51, 53, 54, 56, 63, 65, 68]

/-- Slice 3 of `pm1HalfDiffs250` (15 elements). -/
@[expose] def pm1HD3 : List Nat :=
  [69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111]

/-- Slice 4 of `pm1HalfDiffs250` (16 elements). -/
@[expose] def pm1HD4 : List Nat :=
  [113, 114, 116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155]

/-- Slice 5 of `pm1HalfDiffs250` (16 elements). -/
@[expose] def pm1HD5 : List Nat :=
  [156, 158, 165, 168, 173, 174, 176, 179, 183, 186, 189, 191, 194, 198, 200, 204]

/-- Slice 6 of `pm1HalfDiffs250` (15 elements). -/
@[expose] def pm1HD6 : List Nat :=
  [209, 210, 215, 216, 219, 221, 224, 228, 230, 231, 233, 239, 243, 245, 249]

private lemma clearNatAdj_pm1Half_eq {N v cand candExc m1 m2 m3 m4 m5 candInc : Nat}
    (hexc : (clearNatBit cand v == candExc) = true)
    (h1 : (clearNatAdj N v candExc pm1HD1 == m1) = true)
    (h2 : (clearNatAdj N v m1 pm1HD2 == m2) = true)
    (h3 : (clearNatAdj N v m2 pm1HD3 == m3) = true)
    (h4 : (clearNatAdj N v m3 pm1HD4 == m4) = true)
    (h5 : (clearNatAdj N v m4 pm1HD5 == m5) = true)
    (h6 : (clearNatAdj N v m5 pm1HD6 == candInc) = true) :
    clearNatAdj N v (clearNatBit cand v) pm1HalfDiffs250 = candInc := by
  rw [beq_iff_eq] at hexc h1 h2 h3 h4 h5 h6
  have hsplit : pm1HalfDiffs250 =
      pm1HD1 ++ (pm1HD2 ++ (pm1HD3 ++ (pm1HD4 ++ (pm1HD5 ++ pm1HD6)))) := rfl
  rw [hsplit, hexc, clearNatAdj_append, h1, clearNatAdj_append, h2, clearNatAdj_append, h3,
    clearNatAdj_append, h4, clearNatAdj_append, h5, h6]

/-- Existential branch combinator for `pm1HalfDiffs250` splitting `clearNatAdj` into six slices. -/
theorem exists_checkNatCert_pm1Half_branch
    {N cand candInc m1 m2 m3 m4 m5 candExc bound v : Nat}
    (hv : v < N) (hb : 1 ≤ bound)
    (hexc : (clearNatBit cand v == candExc) = true)
    (h1 : (clearNatAdj N v candExc pm1HD1 == m1) = true)
    (h2 : (clearNatAdj N v m1 pm1HD2 == m2) = true)
    (h3 : (clearNatAdj N v m2 pm1HD3 == m3) = true)
    (h4 : (clearNatAdj N v m3 pm1HD4 == m4) = true)
    (h5 : (clearNatAdj N v m4 pm1HD5 == m5) = true)
    (h6 : (clearNatAdj N v m5 pm1HD6 == candInc) = true)
    (hinc : ∃ inc : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 candInc (bound - 1) inc = true)
    (hexc_cert : ∃ exc : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 candExc bound exc = true) :
    ∃ cert : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound cert = true := by
  rcases hinc with ⟨inc, hinc⟩
  rcases hexc_cert with ⟨exc, hexc_cert⟩
  have hinc_eq : (clearNatAdj N v (clearNatBit cand v) pm1HalfDiffs250 == candInc) = true :=
    beq_iff_eq.mpr (clearNatAdj_pm1Half_eq hexc h1 h2 h3 h4 h5 h6)
  exact ⟨.branch v inc exc,
    checkNatCert_branch_cand hv hb hinc_eq hexc hinc hexc_cert⟩

end ForbiddenDifferences
