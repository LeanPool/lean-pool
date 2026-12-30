/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Search
public import LeanPool.LonelyRunnerTen.LonelyRunner.TopSum
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.CertCheckers
public import LeanPool.LonelyRunnerTen.LonelyRunner.Lemma11

/-!
# Level-1 Folded Set-Cover Equivalence and Executable Branch-and-Bound Checker

Closes the level-1 set-cover enumeration gap between `Search.lean` / `TopSum.lean` and the `hR`
hypothesis of `Criterion.criterion_fold`, `Lemma11.criterion_fold_16`, and
`CertCheckers.criterion_fold_tightH`:

1. **Folded Level-1 Set-Cover Equivalence (`witnessFree_iff_isCover_folded`)**:
   * `foldedUniv q = Finset.Icc 1 ((q - 1) / 2)` and `FoldedTime q = { t // t ∈ foldedUniv q }`.
   * `coveredTimesNat K q x` and `coveredTimes K q x : Finset (FoldedTime q)`.
   * Exact identity `dist1 ((z : ℝ) / q) = classOf q z / q`, giving
     `BadAt K q w T i ↔ (K + 1) * classOf q (T * w i) < q`.
   * Equivalence `WitnessFree K q c ↔ Search.IsCover (coveredTimes K q) (univ.image (fold q ∘ c))`
     for every odd `q ≥ 3`.

2. **Minimal Cover Extraction, Multiset Extensions, and Unit-Orbit Reduction**:
   * `exists_minCover_subset`: every finite set cover contains a minimal cover.
   * `multisetsOfList`, `multisetsOfCard`, `kExtensions`: executable `O(binom(|U|+k-1, k))`
     enumeration of `K`-element multiset extensions of minimal covers, with
     `multiset_mem_kExtensions`.
   * `exists_unit_contains_one` and `isMinCover_image_fold_mul`: for prime `q > 2`, every nonempty
     subset of `foldedUniv q` has a unit multiple containing `1`, and unit multiplication permutes
     minimal covers.

3. **Executable Branch-and-Bound Cover-Tree Checker (`CoverTree` + `checkCoverTree`)**:
   * `CoverTree` with constructors `.leaf`, `.pruneB`, `.elim`, `.branch`.
   * `checkCoverTree` and `emittedCovers`, with exact soundness and completeness
     `mem_emittedCovers_iff_inE` and `inE_subset_emittedCovers`.
   * Root specialization at `(S = {1}, R = (foldedUniv q).erase 1)`
     (`exists_unit_mem_kExtensions_of_coverTree`).
   * End-to-end prime-gate pipeline theorems `prime_dvd_prod_of_certs`,
     `prime_dvd_prod_16_of_certs` (zero `Tight` hypothesis via `tight_16_257`),
     `prime_dvd_prod_17_of_certs` (via `HypTightH 17`), and `prime_dvd_prod_17_of_all_certs`.
   * Kernel-verified (`decide +kernel`) smoke tests at `K = 2, q = 5`.
-/

@[expose] public section

namespace LonelyRunner

/-! ## §1  Folded Classes, Folded Times, and Level-1 Set-Cover Equivalence -/

/-- Alias for `Criterion.classOf`: folds an integer `w` mod `q` into `0 .. q / 2` via
`min (w % q).toNat (q - (w % q).toNat)`. -/
abbrev fold (q : ℕ) (w : ℤ) : ℕ := classOf q w

/-- Universe of nonzero folded classes and folded times `1 .. (q - 1) / 2`. -/
def foldedUniv (q : ℕ) : Finset ℕ := Finset.Icc 1 ((q - 1) / 2)

/-- Subtype of folded times `{1, …, (q - 1) / 2}`, serving as the target universe `T` in
`Search.IsCover`. -/
abbrev FoldedTime (q : ℕ) : Type := { t : ℕ // t ∈ foldedUniv q }

/-- Folded times in `1 .. (q - 1) / 2` (as a `Finset ℕ`) covered by folded class `x : ℕ`. -/
def coveredTimesNat (K q : ℕ) (x : ℕ) : Finset ℕ :=
  (foldedUniv q).filter (fun t => (K + 1) * min ((t * x) % q) (q - (t * x) % q) < q)

/-- Folded times (as `Finset (FoldedTime q)`) covered by class `x : ℕ`. -/
def coveredTimes (K q : ℕ) (x : ℕ) : Finset (FoldedTime q) :=
  (coveredTimesNat K q x).subtype (· ∈ foldedUniv q)

@[simp]
theorem mem_coveredTimes_iff {K q x : ℕ} {t : FoldedTime q} :
    t ∈ coveredTimes K q x ↔
      (K + 1) * min ((t.val * x) % q) (q - (t.val * x) % q) < q := by
  simp [coveredTimes, coveredTimesNat, t.property]

theorem one_mem_foldedUniv {q : ℕ} (hq3 : 3 ≤ q) : 1 ∈ foldedUniv q := by
  rw [foldedUniv, Finset.mem_Icc]
  omega

theorem prime_gt_two_ge_three_and_odd {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    3 ≤ q ∧ q % 2 = 1 := by
  rcases hq.eq_two_or_odd with rfl | hodd
  · omega
  · exact ⟨by omega, hodd⟩

/-! ### Algebraic properties of `classOf` (`fold`) -/

theorem classOf_congr {q : ℕ} {z₁ z₂ : ℤ} (h : z₁ ≡ z₂ [ZMOD (q : ℤ)]) :
    classOf q z₁ = classOf q z₂ := by
  unfold classOf
  rw [show z₁ % (q : ℤ) = z₂ % (q : ℤ) from h]

theorem classOf_zero_of_dvd {q : ℕ} {z : ℤ} (h : (q : ℤ) ∣ z) :
    classOf q z = 0 := by
  unfold classOf
  rw [Int.emod_eq_zero_of_dvd h]
  simp

theorem classOf_neg {q : ℕ} (hq : 0 < q) (z : ℤ) :
    classOf q (-z) = classOf q z := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  by_cases hdvd : (q : ℤ) ∣ z
  · rw [classOf_zero_of_dvd hdvd, classOf_zero_of_dvd (dvd_neg.mpr hdvd)]
  · set r : ℤ := z % (q : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z hqZ.ne'
    have hr_ne : r ≠ 0 := fun h0 => hdvd (Int.dvd_of_emod_eq_zero h0)
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 hr_ne.symm
    have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos z hqZ
    have hmod_neg : -z ≡ (q : ℤ) - r [ZMOD (q : ℤ)] := by
      have hz_r : z ≡ r [ZMOD (q : ℤ)] := Int.mod_modEq z (q : ℤ) |>.symm
      have h1 : -z ≡ -r [ZMOD (q : ℤ)] := hz_r.neg
      have h2 : -r ≡ (q : ℤ) - r [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
      exact h1.trans h2
    have hneg_rem : (-z) % (q : ℤ) = (q : ℤ) - r := by
      have hEq : (-z) % (q : ℤ) = ((q : ℤ) - r) % (q : ℤ) := hmod_neg
      rw [hEq, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold classOf
    rw [hneg_rem]
    have htoNat : ((q : ℤ) - r).toNat = q - r.toNat := by omega
    have hsub : q - (q - r.toNat) = r.toNat := by omega
    rw [htoNat, hsub, Nat.min_comm]

theorem exists_sign_classOf_modEq {q : ℕ} (hq : 0 < q) (z : ℤ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (classOf q z : ℤ) ≡ ε * z [ZMOD (q : ℤ)] := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  set r : ℕ := (z % (q : ℤ)).toNat
  have hr_nonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqZ.ne'
  have hr_lt_Z : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hrZ : (r : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < q := by omega
  have hr_mod : (r : ℤ) ≡ z [ZMOD (q : ℤ)] := by
    change (r : ℤ) % (q : ℤ) = z % (q : ℤ)
    rw [hrZ, Int.emod_emod]
  unfold classOf
  change ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((min r (q - r) : ℕ) : ℤ) ≡ ε * z [ZMOD (q : ℤ)]
  rcases le_total r (q - r) with hle | hge
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Nat.min_eq_left hle, one_mul]
    exact hr_mod
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [Nat.min_eq_right hge]
    have hcast : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by omega
    rw [hcast]
    have h1 : (q : ℤ) - (r : ℤ) ≡ -(r : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    have h2 : -(r : ℤ) ≡ -1 * z [ZMOD (q : ℤ)] := by
      simpa using hr_mod.mul_left (-1 : ℤ)
    exact h1.trans h2

theorem classOf_mul_classOf_right {q : ℕ} (hq : 0 < q) (a z : ℤ) :
    classOf q (a * (classOf q z : ℤ)) = classOf q (a * z) := by
  obtain ⟨ε, hε, hmod⟩ := exists_sign_classOf_modEq hq z
  have hmul : a * (classOf q z : ℤ) ≡ a * (ε * z) [ZMOD (q : ℤ)] := hmod.mul_left a
  rw [classOf_congr hmul]
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [show a * (-1 * z) = -(a * z) by ring, classOf_neg hq]

theorem classOf_mul_classOf_left {q : ℕ} (hq : 0 < q) (z a : ℤ) :
    classOf q ((classOf q z : ℤ) * a) = classOf q (z * a) := by
  rw [mul_comm, classOf_mul_classOf_right hq, mul_comm]

theorem classOf_mul_classOf {q : ℕ} (hq : 0 < q) (z₁ z₂ : ℤ) :
    classOf q ((classOf q z₁ : ℤ) * (classOf q z₂ : ℤ)) = classOf q (z₁ * z₂) := by
  rw [classOf_mul_classOf_left hq, classOf_mul_classOf_right hq]

theorem classOf_natCast_of_mem_foldedUniv {q x : ℕ} (hq3 : 3 ≤ q) (hx : x ∈ foldedUniv q) :
    classOf q (x : ℤ) = x := by
  rw [foldedUniv, Finset.mem_Icc] at hx
  unfold classOf
  have hx_lt : (x : ℤ) < (q : ℤ) := by omega
  have hrem : (x : ℤ) % (q : ℤ) = (x : ℤ) := Int.emod_eq_of_lt (by omega) hx_lt
  rw [hrem]
  have htoNat : (x : ℤ).toNat = x := Int.toNat_natCast x
  rw [htoNat]
  exact Nat.min_eq_left (by omega)

theorem classOf_mem_foldedUniv {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {z : ℤ} (hz : ¬ (q : ℤ) ∣ z) :
    classOf q z ∈ foldedUniv q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  set r : ℤ := z % (q : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg z hqZ.ne'
  have hr_ne : r ≠ 0 := fun h0 => hz (Int.dvd_of_emod_eq_zero h0)
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  rw [foldedUniv, Finset.mem_Icc]
  unfold classOf
  change 1 ≤ min r.toNat (q - r.toNat) ∧ min r.toNat (q - r.toNat) ≤ (q - 1) / 2
  omega

theorem min_mod_eq_classOf_mul (q t x : ℕ) :
    min ((t * x) % q) (q - (t * x) % q) = classOf q ((t : ℤ) * (x : ℤ)) := by
  unfold classOf
  have hcast : ((t : ℤ) * (x : ℤ)) % (q : ℤ) = (((t * x) % q : ℕ) : ℤ) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod]
  rw [hcast, Int.toNat_natCast]

/-! ### Exact `dist1` and `BadAt` characterization via `classOf` -/

theorem dist1_of_nonneg_le_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    dist1 y = y := by
  apply le_antisymm
  · calc dist1 y ≤ |y - ((0 : ℤ) : ℝ)| := dist1_le_abs_sub_int y 0
      _ = y := by simp [abs_of_nonneg h0]
  · have h := le_dist1_of_mem (0 : ℤ) (le_refl y) (by linarith : y ≤ 1 - y)
    simpa using h

theorem dist1_div_eq_classOf_div {q : ℕ} (hq : 0 < q) (z : ℤ) :
    dist1 ((z : ℝ) / (q : ℝ)) = (classOf q z : ℝ) / (q : ℝ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set r : ℕ := (z % (q : ℤ)).toNat
  have hr_nonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqZ.ne'
  have hr_lt_Z : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hrZ : (r : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < q := by omega
  have hz_div : z = (q : ℤ) * (z / (q : ℤ)) + (r : ℤ) := by
    rw [hrZ]
    exact (Int.mul_ediv_add_emod z (q : ℤ)).symm
  have hsplit : (z : ℝ) / (q : ℝ) = (r : ℝ) / (q : ℝ) + ((z / (q : ℤ) : ℤ) : ℝ) := by
    have hzR : (z : ℝ) = (q : ℝ) * ((z / (q : ℤ) : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast hz_div
    rw [hzR]
    field_simp
    ring
  rw [hsplit, dist1_add_int]
  unfold classOf
  change dist1 ((r : ℝ) / (q : ℝ)) = ((min r (q - r) : ℕ) : ℝ) / (q : ℝ)
  rcases le_total r (q - r) with hle | hge
  · rw [Nat.min_eq_left hle]
    apply dist1_of_nonneg_le_half (by positivity)
    rw [div_le_div_iff₀ hqR two_pos]
    have h2r : 2 * r ≤ q := by omega
    have h2rR : (2 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2r
    linarith
  · rw [Nat.min_eq_right hge]
    set r' : ℕ := q - r
    have hr'_add : r + r' = q := by omega
    have hr'_eq : (r : ℝ) / (q : ℝ) = -((r' : ℝ) / (q : ℝ)) + ((1 : ℤ) : ℝ) := by
      have hR : (r : ℝ) + (r' : ℝ) = (q : ℝ) := by exact_mod_cast hr'_add
      push_cast
      field_simp
      linarith
    rw [hr'_eq, dist1_add_int, dist1_neg]
    apply dist1_of_nonneg_le_half (by positivity)
    rw [div_le_div_iff₀ hqR two_pos]
    have h2r' : 2 * r' ≤ q := by omega
    have h2r'R : (2 : ℝ) * (r' : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2r'
    linarith

theorem badAt_iff_classOf_lt {K q : ℕ} (hq : 0 < q) (w : Fin K → ℤ) (T : ℤ) (i : Fin K) :
    BadAt K q w T i ↔ (K + 1) * classOf q (T * w i) < q := by
  unfold BadAt
  rw [dist1_div_eq_classOf_div hq]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hqR hKR, one_mul]
  constructor
  · intro h
    have h' : ((K + 1 : ℕ) : ℝ) * (classOf q (T * w i) : ℝ) < (q : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((K + 1 : ℕ) : ℝ) * (classOf q (T * w i) : ℝ) < (q : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-- **Folded Level-1 Set-Cover Equivalence (`witnessFree_iff_isCover_folded`).**
For any odd `q ≥ 3` (`q % 2 = 1`) and any `c : Fin K → ℤ`, `c` is witness-free mod `q` if and only
if its folded classes `{fold q (c i) | i}` cover all folded times `1 .. (q - 1) / 2`. -/
theorem witnessFree_iff_isCover_folded {K q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (c : Fin K → ℤ) :
    WitnessFree K q c ↔
      Search.IsCover (coveredTimes K q) (Finset.univ.image (fun i => fold q (c i))) := by
  have hq0 : 0 < q := by omega
  constructor
  · intro hWF t
    obtain ⟨i, hi⟩ := hWF (t.val : ℤ)
    rw [badAt_iff_classOf_lt hq0] at hi
    refine ⟨fold q (c i), Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rw [mem_coveredTimes_iff, min_mod_eq_classOf_mul]
    unfold fold
    rw [classOf_mul_classOf_right hq0]
    exact hi
  · intro hcov
    have h1_mem : 1 ∈ foldedUniv q := one_mem_foldedUniv hq3
    obtain ⟨x₀, hx₀, _⟩ := hcov ⟨1, h1_mem⟩
    obtain ⟨i₀, _, _⟩ := Finset.mem_image.mp hx₀
    intro T
    by_cases hdvd : (q : ℤ) ∣ T
    · refine ⟨i₀, (badAt_iff_classOf_lt hq0 c T i₀).mpr ?_⟩
      rw [classOf_zero_of_dvd (dvd_mul_of_dvd_left hdvd (c i₀)), Nat.mul_zero]
      exact hq0
    · have ht_mem : classOf q T ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd hdvd
      obtain ⟨x, hxS, htx⟩ := hcov ⟨classOf q T, ht_mem⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
      refine ⟨i, (badAt_iff_classOf_lt hq0 c T i).mpr ?_⟩
      rw [mem_coveredTimes_iff, min_mod_eq_classOf_mul] at htx
      unfold fold at htx
      rwa [classOf_mul_classOf hq0] at htx

theorem image_fold_subset_foldedUniv {K q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {c : Fin K → ℤ} (hc : ∀ i, ¬ (q : ℤ) ∣ c i) :
    Finset.univ.image (fun i => fold q (c i)) ⊆ foldedUniv q := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact classOf_mem_foldedUniv hq3 hq_odd (hc i)

theorem mem_foldedUniv_of_mem_foldClasses {K q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {c : Fin K → ℤ} (hc : ∀ i, ¬ (q : ℤ) ∣ c i) {x : ℕ} (hx : x ∈ foldClasses q c) :
    x ∈ foldedUniv q := by
  unfold foldClasses at hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  exact classOf_mem_foldedUniv hq3 hq_odd (hc i)

/-! ## §2  Minimal Cover Extraction, Multiset Extensions, and Unit-Orbit Reduction -/

/-- Every finite set cover `S` contains a minimal cover `C ⊆ S`. -/
theorem exists_minCover_subset {X T : Type*} {A : X → Finset T}
    {S : Finset X} (hS : Search.IsCover A S) :
    ∃ C ⊆ S, Search.IsMinCover A C := by
  classical
  by_cases hmin : Search.IsMinCover A S
  · exact ⟨S, Finset.Subset.refl S, hmin⟩
  · rw [Search.isMinCover_iff_erase, not_and_or] at hmin
    rcases hmin with hnc | hex
    · exact absurd hS hnc
    · simp only [not_forall, Classical.not_not] at hex
      obtain ⟨x, hxS, hcov⟩ := hex
      have _hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
      obtain ⟨C, hCS, hCmin⟩ := exists_minCover_subset hcov
      exact ⟨C, hCS.trans (Finset.erase_subset x S), hCmin⟩
termination_by S.card

/-- Inner structural recursion on `k` for `multisetsOfList (x :: xs) k`. -/
def multisetsOfListAux {X : Type*} (x : X) (recXs : ℕ → List (Multiset X)) :
    ℕ → List (Multiset X)
  | 0 => [0]
  | k + 1 => (multisetsOfListAux x recXs k).map (fun m => x ::ₘ m) ++ recXs (k + 1)

/-- Generate all multisets of cardinality `k` supported on `l : List X` without duplicate
combinations (`O(binom(|l| + k - 1, k))`), using pure structural recursion on `l` and `k` for
direct kernel reduction (`decide +kernel`). -/
def multisetsOfList {X : Type*} : List X → ℕ → List (Multiset X)
  | [], 0 => [0]
  | [], _ + 1 => []
  | x :: xs, k => multisetsOfListAux x (multisetsOfList xs) k

theorem mem_multisetsOfList {X : Type*} :
    ∀ (l : List X) (k : ℕ) (m : Multiset X),
      m ∈ multisetsOfList l k ↔ m.card = k ∧ ∀ y ∈ m, y ∈ l
  | [], 0, m => by
    classical
    simp only [multisetsOfList, List.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | [], k + 1, m => by
    classical
    simp only [multisetsOfList, List.not_mem_nil, false_iff, not_and]
    intro hcard hall
    have hne : m ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hall y hy
  | x :: xs, 0, m => by
    classical
    simp only [multisetsOfList, multisetsOfListAux, List.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | x :: xs, k + 1, m => by
    classical
    change m ∈ (multisetsOfList (x :: xs) k).map (fun m' => x ::ₘ m') ++
        multisetsOfList xs (k + 1) ↔ m.card = k + 1 ∧ ∀ y ∈ m, y ∈ x :: xs
    rw [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨m', hm', rfl⟩ | hm)
      · obtain ⟨hc, hall⟩ := (mem_multisetsOfList (x :: xs) k m').mp hm'
        refine ⟨by simp [hc], fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact hall y hy'
      · obtain ⟨hc, hall⟩ := (mem_multisetsOfList xs (k + 1) m).mp hm
        exact ⟨hc, fun y hy => List.mem_cons_of_mem x (hall y hy)⟩
    · rintro ⟨hcard, hall⟩
      by_cases hxm : x ∈ m
      · left
        refine ⟨m.erase x, (mem_multisetsOfList (x :: xs) k (m.erase x)).mpr ⟨?_, ?_⟩,
          Multiset.cons_erase hxm⟩
        · rw [Multiset.card_erase_of_mem hxm, hcard]
          rfl
        · intro y hy
          exact hall y (Multiset.mem_of_mem_erase hy)
      · right
        refine (mem_multisetsOfList xs (k + 1) m).mpr ⟨hcard, fun y hy => ?_⟩
        rcases List.mem_cons.mp (hall y hy) with rfl | hys
        · exact absurd hy hxm
        · exact hys

/-- Kernel-exposed insertion into a sorted list (`List.orderedInsert` is not `@[expose]`d in
`module` mode). -/
def insOrd {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α) : List α → List α
  | [] => [a]
  | b :: l => if r a b then a :: b :: l else b :: insOrd r a l

/-- Kernel-exposed insertion sort (`List.insertionSort` is not `@[expose]`d in `module` mode). -/
def insSort {α : Type*} (r : α → α → Prop) [DecidableRel r] : List α → List α
  | [] => []
  | a :: l => insOrd r a (insSort r l)

theorem insOrd_eq_orderedInsert {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α) :
    ∀ l : List α, insOrd r a l = List.orderedInsert r a l
  | [] => by simp [insOrd]
  | b :: l => by
    simp only [insOrd, List.orderedInsert_cons]
    split_ifs <;> simp [insOrd_eq_orderedInsert r a l]

theorem insSort_eq_insertionSort {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    ∀ l : List α, insSort r l = List.insertionSort r l
  | [] => by simp [insSort]
  | a :: l => by
    simp [insSort, insOrd_eq_orderedInsert, insSort_eq_insertionSort r l]

theorem insertionSort_le_perm_eq {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    insSort (· ≤ ·) l₁ = insSort (· ≤ ·) l₂ := by
  simp only [insSort_eq_insertionSort]
  have hs₁ : (List.insertionSort (· ≤ ·) l₁).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) l₁
  have hs₂ : (List.insertionSort (· ≤ ·) l₂).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) l₂
  have hp' : (List.insertionSort (· ≤ ·) l₁).Perm (List.insertionSort (· ≤ ·) l₂) :=
    (List.perm_insertionSort (· ≤ ·) l₁).trans (hp.trans (List.perm_insertionSort (· ≤ ·) l₂).symm)
  exact hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs₁ hs₂

/-- Sort a `Finset ℕ` in ascending order via `insSort` (pure structural recursion,
kernel-reducible in `module` mode so `decide +kernel` reduces directly). -/
def sortAscFinset (U : Finset ℕ) : List ℕ :=
  U.val.liftOn (insSort (· ≤ ·)) (fun _ _ hp => insertionSort_le_perm_eq hp)

@[simp]
theorem mem_sortAscFinset {U : Finset ℕ} {y : ℕ} :
    y ∈ sortAscFinset U ↔ y ∈ U := by
  rcases U with ⟨⟨l⟩, _⟩
  change y ∈ insSort (· ≤ ·) l ↔ y ∈ Multiset.ofList l
  rw [insSort_eq_insertionSort, List.mem_insertionSort]
  rfl

/-- Computable `Finset` of all multisets of cardinality `k` with elements in `U : Finset ℕ`. -/
def multisetsOfCard (U : Finset ℕ) (k : ℕ) : Finset (Multiset ℕ) :=
  (multisetsOfList (sortAscFinset U) k).toFinset

@[simp]
theorem mem_multisetsOfCard {U : Finset ℕ} {k : ℕ} {m : Multiset ℕ} :
    m ∈ multisetsOfCard U k ↔ m.card = k ∧ ∀ y ∈ m, y ∈ U := by
  unfold multisetsOfCard
  rw [List.mem_toFinset, mem_multisetsOfList]
  simp

/-- Explicit `Finset` of all `K`-element multiset extensions `C.val + extra` of `C ∈ covers`
(`C.card ≤ K`) with `extra` drawn from `U`. -/
def kExtensions (K : ℕ) (U : Finset ℕ) (covers : Finset (Finset ℕ)) : Finset (Multiset ℕ) :=
  (covers.filter (fun C => C.card ≤ K)).biUnion fun C =>
    (multisetsOfCard U (K - C.card)).image (fun extra => C.val + extra)

theorem mem_kExtensions_iff {K : ℕ} {U : Finset ℕ} {covers : Finset (Finset ℕ)}
    {M : Multiset ℕ} :
    M ∈ kExtensions K U covers ↔
      ∃ C ∈ covers, C.card ≤ K ∧
        ∃ extra : Multiset ℕ, extra.card = K - C.card ∧
          (∀ y ∈ extra, y ∈ U) ∧ C.val + extra = M := by
  unfold kExtensions
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, mem_multisetsOfCard]
  constructor
  · rintro ⟨C, ⟨hC, hCK⟩, extra, ⟨hcard, hall⟩, heq⟩
    exact ⟨C, hC, hCK, extra, hcard, hall, heq⟩
  · rintro ⟨C, hC, hCK, extra, hcard, hall, heq⟩
    exact ⟨C, ⟨hC, hCK⟩, extra, ⟨hcard, hall⟩, heq⟩

/-- If `C ⊆ Finset.univ.image (fold q ∘ c)` and `∀ i, ¬ q ∣ c i`, then `foldClasses q c` decomposes
as `C.val + extra` with `extra.card = K - C.card` and `∀ y ∈ extra, y ∈ foldedUniv q`. -/
theorem foldClasses_eq_add_extra {K q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {c : Fin K → ℤ} (hc : ∀ i, ¬ (q : ℤ) ∣ c i)
    {C : Finset ℕ} (hC : C ⊆ Finset.univ.image (fun i => fold q (c i))) :
    C.card ≤ K ∧ ∃ extra : Multiset ℕ,
      extra.card = K - C.card ∧
      (∀ y ∈ extra, y ∈ foldedUniv q) ∧
      C.val + extra = foldClasses q c := by
  have hCK : C.card ≤ K := by
    calc C.card ≤ (Finset.univ.image (fun i => fold q (c i))).card := Finset.card_le_card hC
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  have hCle : C.val ≤ foldClasses q c := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ C
    · have hle1 : Multiset.count x C.val ≤ 1 := (Multiset.nodup_iff_count_le_one.mp C.nodup) x
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hC hx)
      have hpos : 0 < Multiset.count (fold q (c i)) (foldClasses q c) :=
        Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
      omega
    · have h0 : Multiset.count x C.val = 0 := Multiset.count_eq_zero.mpr hx
      omega
  obtain ⟨extra, heq⟩ := Multiset.le_iff_exists_add.mp hCle
  refine ⟨hCK, extra, ?_, ?_, heq.symm⟩
  · have hsum : (foldClasses q c).card = (C.val + extra).card := congrArg Multiset.card heq
    have hMcard : (foldClasses q c).card = K := by simp [foldClasses]
    rw [Multiset.card_add] at hsum
    have hCval : C.val.card = C.card := rfl
    omega
  · intro y hy
    have hyM : y ∈ foldClasses q c := by
      rw [heq]
      exact Multiset.mem_add.mpr (Or.inr hy)
    exact mem_foldedUniv_of_mem_foldClasses hq3 hq_odd hc hyM

/-- Consequently, for odd `q ≥ 3` and any witness-free `c : Fin K → ℤ` with `∀ i, ¬ q ∣ c i`,
there is a minimal cover `C ⊆ foldedUniv q` of size `≤ K` such that `foldClasses q c` is a
`K`-extension of `C`. -/
theorem multiset_mem_extensions {K q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {c : Fin K → ℤ} (hc : ∀ i, ¬ (q : ℤ) ∣ c i) (hWF : WitnessFree K q c) :
    ∃ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C ∧
      C ⊆ foldedUniv q ∧ C.card ≤ K ∧
      ∃ extra : Multiset ℕ, extra.card = K - C.card ∧
        (∀ y ∈ extra, y ∈ foldedUniv q) ∧
        C.val + extra = foldClasses q c := by
  have hcov := (witnessFree_iff_isCover_folded hq3 hq_odd c).mp hWF
  obtain ⟨C, hCS, hCmin⟩ := exists_minCover_subset hcov
  have hCU : C ⊆ foldedUniv q := hCS.trans (image_fold_subset_foldedUniv hq3 hq_odd hc)
  obtain ⟨hCK, extra, hextra⟩ := foldClasses_eq_add_extra hq3 hq_odd hc hCS
  exact ⟨C, hCmin, hCU, hCK, extra, hextra⟩

/-! ### Unit-Orbit Reduction Modulo Prime `q > 2` -/

private theorem not_dvd_mul_of_prime {q : ℕ} (hq : q.Prime) {a b : ℤ}
    (ha : ¬ (q : ℤ) ∣ a) (hb : ¬ (q : ℤ) ∣ b) :
    ¬ (q : ℤ) ∣ a * b := by
  intro hab
  have h1 : q ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hab
  rcases hq.dvd_mul.mp h1 with hd1 | hd2
  · exact ha (Int.natCast_dvd.mpr hd1)
  · exact hb (Int.natCast_dvd.mpr hd2)

private theorem exists_int_inv_mod_prime {q : ℕ} (hq : q.Prime) (_hq2 : 2 < q)
    {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) :
    ∃ b : ℤ, ¬ (q : ℤ) ∣ b ∧ b * a ≡ 1 [ZMOD (q : ℤ)] := by
  have : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (a : ZMod q)
  have hx0 : x ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp h0)
  have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have hb_lt : (x⁻¹).val < q := (x⁻¹).val_lt
  have hb_pos : 0 < (x⁻¹).val := by
    rcases Nat.eq_zero_or_pos (x⁻¹).val with h0 | hpos
    · exfalso
      apply hinv0
      rw [← ZMod.natCast_zmod_val (x⁻¹), h0, Nat.cast_zero]
    · exact hpos
  refine ⟨((x⁻¹).val : ℤ), ?_, ?_⟩
  · intro hdvd
    have hle := Nat.le_of_dvd hb_pos (Int.natCast_dvd_natCast.mp hdvd)
    omega
  · apply (ZMod.intCast_eq_intCast_iff (((x⁻¹).val : ℤ) * a) 1 q).mp
    push_cast
    dsimp only [x]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hx0]

theorem fold_inv_mul_fold {q : ℕ} (hq3 : 3 ≤ q) {a b : ℤ} (hba : b * a ≡ 1 [ZMOD (q : ℤ)])
    {x : ℕ} (hx : x ∈ foldedUniv q) :
    fold q (b * (fold q (a * (x : ℤ)) : ℤ)) = x := by
  have hq0 : 0 < q := by omega
  unfold fold
  rw [classOf_mul_classOf_right hq0, ← mul_assoc]
  have hmod : b * a * (x : ℤ) ≡ (x : ℤ) [ZMOD (q : ℤ)] := by
    simpa using hba.mul_right (x : ℤ)
  rw [classOf_congr hmod]
  exact classOf_natCast_of_mem_foldedUniv hq3 hx

theorem image_fold_mul_subset_foldedUniv {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) {C : Finset ℕ} (hC : C ⊆ foldedUniv q) :
    C.image (fun x : ℕ => fold q (a * (x : ℤ))) ⊆ foldedUniv q := by
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  intro y hy
  obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hy
  have hxU := hC hxC
  rw [foldedUniv, Finset.mem_Icc] at hxU
  have hx_nd : ¬ (q : ℤ) ∣ (x : ℤ) := by
    intro hd
    have hnat : q ∣ x := Int.natCast_dvd_natCast.mp hd
    have hle : q ≤ x := Nat.le_of_dvd (by omega) hnat
    omega
  exact classOf_mem_foldedUniv hq3 hq_odd (not_dvd_mul_of_prime hq ha hx_nd)

theorem card_image_fold_mul {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) {C : Finset ℕ} (hC : C ⊆ foldedUniv q) :
    (C.image (fun x : ℕ => fold q (a * (x : ℤ)))).card = C.card := by
  obtain ⟨hq3, _⟩ := prime_gt_two_ge_three_and_odd hq hq2
  obtain ⟨b, _, hba⟩ := exists_int_inv_mod_prime hq hq2 ha
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  dsimp only at hxy
  have h1 := fold_inv_mul_fold hq3 hba (hC hx)
  have h2 := fold_inv_mul_fold hq3 hba (hC hy)
  rw [← h1, ← h2, hxy]

theorem isCover_image_fold_mul {K q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) {C : Finset ℕ}
    (hC : Search.IsCover (coveredTimes K q) C) :
    Search.IsCover (coveredTimes K q) (C.image (fun x : ℕ => fold q (a * (x : ℤ)))) := by
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  have hq0 : 0 < q := by omega
  intro t
  have ht_bounds : 1 ≤ t.val ∧ t.val ≤ (q - 1) / 2 := Finset.mem_Icc.mp t.property
  have ht_nd : ¬ (q : ℤ) ∣ (t.val : ℤ) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
    omega
  have hat_mem : fold q (a * (t.val : ℤ)) ∈ foldedUniv q :=
    classOf_mem_foldedUniv hq3 hq_odd (not_dvd_mul_of_prime hq ha ht_nd)
  obtain ⟨x, hxC, htx⟩ := hC ⟨fold q (a * (t.val : ℤ)), hat_mem⟩
  refine ⟨fold q (a * (x : ℤ)), Finset.mem_image_of_mem _ hxC, ?_⟩
  rw [mem_coveredTimes_iff, min_mod_eq_classOf_mul] at htx ⊢
  unfold fold at htx ⊢
  rw [classOf_mul_classOf_right hq0, show (t.val : ℤ) * (a * (x : ℤ)) = (a * (t.val : ℤ)) *
      (x : ℤ) by
    ring,
    ← classOf_mul_classOf_left hq0]
  exact htx

/-- **Unit multiplication permutes minimal covers (`isMinCover_image_fold_mul`).** -/
theorem isMinCover_image_fold_mul {K q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) {C : Finset ℕ} (hCU : C ⊆ foldedUniv q)
    (hC : Search.IsMinCover (coveredTimes K q) C) :
    Search.IsMinCover (coveredTimes K q) (C.image (fun x : ℕ => fold q (a * (x : ℤ)))) := by
  obtain ⟨hq3, _⟩ := prime_gt_two_ge_three_and_odd hq hq2
  obtain ⟨b, hb, hba⟩ := exists_int_inv_mod_prime hq hq2 ha
  set C' := C.image (fun x : ℕ => fold q (a * (x : ℤ)))
  have hC'U : C' ⊆ foldedUniv q := image_fold_mul_subset_foldedUniv hq hq2 ha hCU
  have hC'card : C'.card = C.card := card_image_fold_mul hq hq2 ha hCU
  refine ⟨isCover_image_fold_mul hq hq2 ha hC.1, fun D' hD'ss hD'cov => ?_⟩
  set D := D'.image (fun y : ℕ => fold q (b * (y : ℤ)))
  have hDsub : D ⊆ C := by
    intro z hz
    obtain ⟨y, hyD', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp (hD'ss.1 hyD')
    rw [fold_inv_mul_fold hq3 hba (hCU hxC)]
    exact hxC
  have hDcard : D.card < C.card := by
    calc D.card = D'.card := card_image_fold_mul hq hq2 hb (hD'ss.1.trans hC'U)
      _ < C'.card := Finset.card_lt_card hD'ss
      _ = C.card := hC'card
  have hDss : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDsub, fun hEq => by
    subst hEq; exact Nat.lt_irrefl _ hDcard⟩
  exact hC.2 D hDss (isCover_image_fold_mul hq hq2 hb hD'cov)

/-- **Unit-orbit reduction (`exists_unit_contains_one`).**
For prime `q > 2` and any nonempty `C ⊆ foldedUniv q`, there exists `a : ℤ` (`¬ q ∣ a`) such that
`1 ∈ C.image (fun x => fold q (a * x))`. -/
theorem exists_unit_contains_one {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {C : Finset ℕ} (hCU : C ⊆ foldedUniv q) (hCne : C.Nonempty) :
    ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ 1 ∈ C.image (fun x : ℕ => fold q (a * (x : ℤ))) := by
  obtain ⟨hq3, _⟩ := prime_gt_two_ge_three_and_odd hq hq2
  obtain ⟨x, hxC⟩ := hCne
  have hxU := hCU hxC
  rw [foldedUniv, Finset.mem_Icc] at hxU
  have hx_nd : ¬ (q : ℤ) ∣ (x : ℤ) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
    omega
  obtain ⟨a, ha, hax⟩ := exists_int_inv_mod_prime hq hq2 hx_nd
  refine ⟨a, ha, ?_⟩
  have hfold1 : fold q (a * (x : ℤ)) = 1 := by
    unfold fold
    rw [classOf_congr hax]
    exact classOf_natCast_of_mem_foldedUniv hq3 (one_mem_foldedUniv hq3)
  exact Finset.mem_image.mpr ⟨x, hxC, hfold1⟩

/-! ## §3  Executable Branch-and-Bound Cover-Tree Checker (`CoverTree` + `checkCoverTree`) -/

/-- Branch-and-bound certificate tree for minimal set-cover enumeration, mirroring `Search.lean`
and `TopSum.lean`:
* `.leaf` — emits `S` if `S` is a minimal cover of size `≤ K`, or stops if `S` is a non-minimal /
  oversized cover, has no free slots (`K ≤ S.card`), or has an uncovered element with no remaining
  candidate in `R`;
* `.pruneB w` — dead-node certificate via `Search.prune_B_topSum`;
* `.elim x w next` — candidate elimination certificate via `Search.prune_E_topSum`, continuing at
  `(S, R.erase x)`;
* `.branch x withX withoutX` — binary split on `x ∈ R \ S` into `(insert x S, R.erase x)` and
  `(S, R.erase x)`. -/
inductive CoverTree (X T : Type*) where
  | leaf : CoverTree X T
  | pruneB (w : T → ℕ) : CoverTree X T
  | elim (x : X) (w : T → ℕ) (next : CoverTree X T) : CoverTree X T
  | branch (x : X) (withX : CoverTree X T) (withoutX : CoverTree X T) : CoverTree X T

theorem insertionSort_ge_perm_eq {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    insSort (· ≥ ·) l₁ = insSort (· ≥ ·) l₂ := by
  simp only [insSort_eq_insertionSort]
  have hs₁ : (List.insertionSort (· ≥ ·) l₁).Pairwise (· ≥ ·) :=
    List.pairwise_insertionSort (· ≥ ·) l₁
  have hs₂ : (List.insertionSort (· ≥ ·) l₂).Pairwise (· ≥ ·) :=
    List.pairwise_insertionSort (· ≥ ·) l₂
  have hp' : (List.insertionSort (· ≥ ·) l₁).Perm (List.insertionSort (· ≥ ·) l₂) :=
    (List.perm_insertionSort (· ≥ ·) l₁).trans (hp.trans (List.perm_insertionSort (· ≥ ·) l₂).symm)
  exact hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs₁ hs₂

/-- Kernel-reducible counterpart of `Search.topSum` using `insSort` (pure structural
recursion) instead of `Multiset.sort` (`List.mergeSort` via `WellFounded.fix`). -/
def topSumExec {X : Type*} (f : X → ℕ) (R : Finset X) (s : ℕ) : ℕ :=
  ((R.val.liftOn (fun l => insSort (· ≥ ·) (l.map f))
    (fun _ _ hp => insertionSort_ge_perm_eq (hp.map f))).take s).sum

theorem topSumExec_eq_topSum {X : Type*} (f : X → ℕ) (R : Finset X) (s : ℕ) :
    topSumExec f R s = Search.topSum f R s := by
  classical
  unfold topSumExec Search.topSum
  congr 2
  rcases R with ⟨⟨l⟩, _⟩
  change insSort (· ≥ ·) (l.map f) = (Multiset.ofList (l.map f)).sort (· ≥ ·)
  rw [insSort_eq_insertionSort]
  have hs₁ : (List.insertionSort (· ≥ ·) (l.map f)).Pairwise (· ≥ ·) :=
    List.pairwise_insertionSort (· ≥ ·) _
  have hs₂ : ((Multiset.ofList (l.map f)).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hp : (List.insertionSort (· ≥ ·) (l.map f)).Perm
      ((Multiset.ofList (l.map f)).sort (· ≥ ·)) := by
    have h1 : (List.insertionSort (· ≥ ·) (l.map f)).Perm (l.map f) :=
      List.perm_insertionSort (· ≥ ·) _
    have h2 : (((Multiset.ofList (l.map f)).sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
        Multiset.ofList (l.map f) := Multiset.sort_eq _ _
    exact h1.trans (Multiset.coe_eq_coe.mp h2).symm
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs₁ hs₂

section CoverChecker

variable {X T : Type*} [DecidableEq X] [DecidableEq T] [Fintype T]

/-- Computable boolean test for `Search.IsCover A C` (`uncov A C = ∅`). -/
def isCoverBool (A : X → Finset T) (C : Finset X) : Bool :=
  decide (Search.uncov A C = ∅)

/-- Computable boolean test for `Search.IsMinCover A C` via `O(|C|)` single-element erasures. -/
def isMinCoverBool (A : X → Finset T) (C : Finset X) : Bool :=
  isCoverBool A C && decide (∀ x ∈ C, ¬ Search.uncov A (C.erase x) = ∅)

/-- Computable boolean test that some uncovered time `u ∈ uncov A S` has no candidate in `R`. -/
def hasUncovNoCand (A : X → Finset T) (S R : Finset X) : Bool :=
  decide (∃ u ∈ Search.uncov A S, ∀ x ∈ R, u ∉ A x)

omit [DecidableEq X] in
theorem isCoverBool_eq_true_iff {A : X → Finset T} {C : Finset X} :
    isCoverBool A C = true ↔ Search.IsCover A C := by
  unfold isCoverBool Search.uncov Search.IsCover
  rw [decide_eq_true_eq, Finset.filter_eq_empty_iff]
  constructor
  · intro h t
    have ht := h (Finset.mem_univ t)
    classical
    by_contra hno
    exact ht fun x hx htx => hno ⟨x, hx, htx⟩
  · intro h t _
    obtain ⟨x, hx, htx⟩ := h t
    exact fun hall => hall x hx htx

theorem isMinCoverBool_eq_true_iff {A : X → Finset T} {C : Finset X} :
    isMinCoverBool A C = true ↔ Search.IsMinCover A C := by
  unfold isMinCoverBool
  rw [Bool.and_eq_true, isCoverBool_eq_true_iff, decide_eq_true_eq, Search.isMinCover_iff_erase]
  apply and_congr_right'
  refine forall₂_congr fun x _ => not_congr ?_
  have h := isCoverBool_eq_true_iff (A := A) (C := C.erase x)
  unfold isCoverBool at h
  rwa [decide_eq_true_eq] at h

/-- **Executable Branch-and-Bound Cover-Tree Checker (`checkCoverTree`).** -/
def checkCoverTree (A : X → Finset T) (K : ℕ) (S R : Finset X) : CoverTree X T → Bool
  | .leaf =>
    isCoverBool A S || decide (K ≤ S.card) || hasUncovNoCand A S R
  | .pruneB w =>
    let U := Search.uncov A S
    decide (topSumExec (Search.gain A w U) R (K - S.card) < ∑ t ∈ U, w t)
  | .elim x w next =>
    let U := Search.uncov A S
    decide (x ∈ R \ S) &&
    decide (Search.gain A w U x + topSumExec (Search.gain A w U) R (K - S.card - 1) <
      ∑ t ∈ U, w t) &&
    checkCoverTree A K S (R.erase x) next
  | .branch x withX withoutX =>
    decide (x ∈ R \ S) &&
    checkCoverTree A K (insert x S) (R.erase x) withX &&
    checkCoverTree A K S (R.erase x) withoutX

/-- Finite set of minimal covers of size `≤ K` emitted by a `CoverTree`. -/
def emittedCovers (A : X → Finset T) (K : ℕ) (S : Finset X) : CoverTree X T → Finset (Finset X)
  | .leaf =>
    if isMinCoverBool A S && decide (S.card ≤ K) then {S} else ∅
  | .pruneB _ => ∅
  | .elim _ _ next => emittedCovers A K S next
  | .branch x withX withoutX =>
    emittedCovers A K (insert x S) withX ∪ emittedCovers A K S withoutX

/-- **Exact Soundness and Completeness of `checkCoverTree` (`mem_emittedCovers_iff_inE`).**
When `checkCoverTree A K S R tree = true`, `emittedCovers A K S tree` equals the exact set of
`C` satisfying `Search.InE A K S R C`. -/
theorem mem_emittedCovers_iff_inE {A : X → Finset T} {K : ℕ} {S R : Finset X}
    {tree : CoverTree X T} (hchk : checkCoverTree A K S R tree = true) (C : Finset X) :
    C ∈ emittedCovers A K S tree ↔ Search.InE A K S R C := by
  induction tree generalizing S R with
  | leaf =>
    unfold checkCoverTree at hchk
    unfold emittedCovers
    split_ifs with hgood
    · rw [Finset.mem_singleton]
      rw [Bool.and_eq_true, isMinCoverBool_eq_true_iff, decide_eq_true_eq] at hgood
      constructor
      · rintro rfl
        exact ⟨hgood.1, Finset.Subset.refl _, by simp, hgood.2⟩
      · intro hC
        exact Search.eq_of_inE_of_cover hgood.1.1 hC
    · simp only [Finset.notMem_empty, false_iff]
      intro hC
      simp only [Bool.or_eq_true, isCoverBool_eq_true_iff, decide_eq_true_eq,
        hasUncovNoCand] at hchk
      rcases hchk with (hcov | hslot) | hnocand
      · have hCS := Search.eq_of_inE_of_cover hcov hC
        subst hCS
        apply hgood
        rw [Bool.and_eq_true, isMinCoverBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨hC.1, hC.2.2.2⟩
      · by_cases hcov : Search.IsCover A S
        · have hCS := Search.eq_of_inE_of_cover hcov hC
          subst hCS
          apply hgood
          rw [Bool.and_eq_true, isMinCoverBool_eq_true_iff, decide_eq_true_eq]
          exact ⟨hC.1, hC.2.2.2⟩
        · exact Search.no_slot hcov hslot C hC
      · obtain ⟨u, huU, huR⟩ := hnocand
        have huS : ∀ x ∈ S, u ∉ A x := (Finset.mem_filter.mp huU).2
        exact Search.no_candidate u huS huR C hC
  | pruneB w =>
    unfold checkCoverTree at hchk
    rw [decide_eq_true_eq, topSumExec_eq_topSum] at hchk
    unfold emittedCovers
    simp only [Finset.notMem_empty, false_iff]
    exact Search.prune_B_topSum w hchk C
  | elim x w next ih =>
    unfold checkCoverTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, topSumExec_eq_topSum] at hchk
    obtain ⟨⟨_hxRS, hfail⟩, hnext⟩ := hchk
    unfold emittedCovers
    rw [ih hnext]
    constructor
    · rintro ⟨hmin, hS, hR, hK⟩
      exact ⟨hmin, hS, hR.trans (Finset.erase_subset x R), hK⟩
    · intro hC
      exact ⟨hC.1, hC.2.1, Search.prune_E_topSum w x hfail C hC, hC.2.2.2⟩
  | branch x withX withoutX ih₁ ih₂ =>
    unfold checkCoverTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff] at hchk
    obtain ⟨⟨⟨hxR, hxS⟩, h1⟩, h2⟩ := hchk
    unfold emittedCovers
    rw [Finset.mem_union, ih₁ h1, ih₂ h2, Search.inE_insert_iff hxR, Search.inE_erase_iff hxS]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨h, hxC⟩
      · exact Or.inr ⟨h, hxC⟩

/-- **Completeness of `checkCoverTree` (`inE_subset_emittedCovers`).** -/
theorem inE_subset_emittedCovers {A : X → Finset T} {K : ℕ} {S R : Finset X}
    {tree : CoverTree X T} (hchk : checkCoverTree A K S R tree = true)
    {C : Finset X} (hC : Search.InE A K S R C) :
    C ∈ emittedCovers A K S tree :=
  (mem_emittedCovers_iff_inE hchk C).mpr hC

end CoverChecker

/-! ## §4  Root Specialization (`S = {1}`) and Full Prime-Gate Pipeline -/

/-- **Root Level-1 Cover Enumeration Theorem (`exists_unit_mem_kExtensions_of_coverTree`).**
For prime `q > 2`, if `coverTree` passes `checkCoverTree` at root `(S = {1}, R = (foldedUniv
q).erase 1)`
with output `minCovs1`, then for EVERY `c : Fin K → ℤ` with `(∀ i, ¬ q ∣ c i)` and `WitnessFree K q
c`,
there exists a unit multiplier `a : ℤ` (`¬ q ∣ a`) such that `foldClasses q (fun i => a * c i)`
belongs to `kExtensions K (foldedUniv q) minCovs1`. -/
theorem exists_unit_mem_kExtensions_of_coverTree {K q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    (hchk : checkCoverTree (coveredTimes K q) K {1} ((foldedUniv q).erase 1) coverTree = true)
    {c : Fin K → ℤ} (hc : ∀ i, ¬ (q : ℤ) ∣ c i) (hWF : WitnessFree K q c) :
    ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧
      foldClasses q (fun i => a * c i) ∈
        kExtensions K (foldedUniv q) (emittedCovers (coveredTimes K q) K {1} coverTree) := by
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  have hq0 : 0 < q := by omega
  have hcov0 := (witnessFree_iff_isCover_folded hq3 hq_odd c).mp hWF
  obtain ⟨C₀, hC₀S, hC₀min⟩ := exists_minCover_subset hcov0
  have hC₀U : C₀ ⊆ foldedUniv q := hC₀S.trans (image_fold_subset_foldedUniv hq3 hq_odd hc)
  have hC₀ne : C₀.Nonempty := by
    obtain ⟨x, hx, _⟩ := hC₀min.1 ⟨1, one_mem_foldedUniv hq3⟩
    exact ⟨x, hx⟩
  obtain ⟨a, ha, h1mem⟩ := exists_unit_contains_one hq hq2 hC₀U hC₀ne
  set C := C₀.image (fun x : ℕ => fold q (a * (x : ℤ)))
  have hCmin : Search.IsMinCover (coveredTimes K q) C :=
    isMinCover_image_fold_mul hq hq2 ha hC₀U hC₀min
  have hCU : C ⊆ foldedUniv q := image_fold_mul_subset_foldedUniv hq hq2 ha hC₀U
  have hCK : C.card ≤ K := by
    calc C.card = C₀.card := card_image_fold_mul hq hq2 ha hC₀U
      _ ≤ (Finset.univ.image (fun i => fold q (c i))).card := Finset.card_le_card hC₀S
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  have hCinE : Search.InE (coveredTimes K q) K {1} ((foldedUniv q).erase 1) C := by
    refine ⟨hCmin, Finset.singleton_subset_iff.mpr h1mem, ?_, hCK⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact Finset.mem_erase.mpr ⟨hx.2, hCU hx.1⟩
  have hCmem : C ∈ emittedCovers (coveredTimes K q) K {1} coverTree :=
    inE_subset_emittedCovers hchk hCinE
  have hac : ∀ i, ¬ (q : ℤ) ∣ a * c i := fun i => not_dvd_mul_of_prime hq ha (hc i)
  have hCS_ac : C ⊆ Finset.univ.image (fun i => fold q (a * c i)) := by
    intro y hy
    obtain ⟨x, hxC₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hC₀S hxC₀)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact (classOf_mul_classOf_right hq0 a (c i)).symm
  obtain ⟨_, extra, hcard, hall, heq⟩ := foldClasses_eq_add_extra hq3 hq_odd hac hCS_ac
  exact ⟨a, ha, mem_kExtensions_iff.mpr ⟨C, hCmem, hCK, extra, hcard, hall, heq⟩⟩

/-! ### Linking `CoverTree` + `DyadicGateTree` Certificates to `q ∣ ∏ i, v i` -/

/-- Folded class multiset of a natural-number vector `r : Fin K → ℕ` mod `q`. -/
def foldClassesNat {K : ℕ} (q : ℕ) (r : Fin K → ℕ) : Multiset ℕ :=
  foldClasses q (fun i => (r i : ℤ))

/-- Action of multiplier `a` on a multiset of folded classes mod `q`. -/
def mulFoldMultiset (q : ℕ) (a : ℤ) (M : Multiset ℕ) : Multiset ℕ :=
  M.map (fun x : ℕ => fold q (a * (x : ℤ)))

theorem mulFoldMultiset_foldClasses {K q : ℕ} (hq : 0 < q) (a : ℤ) (w : Fin K → ℤ) :
    mulFoldMultiset q a (foldClasses q w) = foldClasses q (fun i => a * w i) := by
  unfold mulFoldMultiset foldClasses fold
  rw [Multiset.map_map]
  congr 1
  funext i
  exact classOf_mul_classOf_right hq a (w i)

/-- Check whether `M` matches the folded classes of some gate entry in `gates` by structural
recursion on `gates`. -/
def inGatesList {K : ℕ} (q : ℕ) (M : Multiset ℕ) :
    List ((Fin K → ℕ) × DyadicGateTree K) → Bool
  | [] => false
  | (rc, _) :: rest => decide (M = foldClassesNat q rc) || inGatesList q M rest

private theorem exists_mem_of_inGatesList {K q : ℕ} {M : Multiset ℕ} :
    ∀ gates : List ((Fin K → ℕ) × DyadicGateTree K),
      inGatesList q M gates = true →
      ∃ p ∈ gates, M = foldClassesNat q p.1
  | [], h => by simp [inGatesList] at h
  | (rc, sub) :: rest, h => by
    unfold inGatesList at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · rw [decide_eq_true_eq] at hhead
      exact ⟨(rc, sub), List.mem_cons_self, hhead⟩
    · obtain ⟨p, hp, heq⟩ := exists_mem_of_inGatesList rest htail
      exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩

/-- Check whether `M` (or a unit multiple `a • M` for `1 ≤ a < q`, testing `a = 1` first) matches
the folded classes of some gate entry in `gates`. -/
def inGateOrbits {K : ℕ} (q : ℕ) (M : Multiset ℕ)
    (gates : List ((Fin K → ℕ) × DyadicGateTree K)) : Bool :=
  anyFin (q - 1) fun j =>
    inGatesList q (mulFoldMultiset q ((j.val + 1 : ℕ) : ℤ) M) gates

/-- **Combined Prime-Gate Certificate Checker (`checkPrimeGateCert`).**
Verifies in one `Bool` computation:
1. the level-1 branch-and-bound `coverTree` at `(S = {1}, R = (foldedUniv q).erase 1)`;
2. every `DyadicGateTree` in `gates` at root level `0`;
3. every `K`-extension of every emitted minimal cover is covered (directly or up to a unit mod `q`)
   by `gates`. -/
def checkPrimeGateCert (K q Q0 : ℕ) (requireCoprime : Bool)
    (coverTree : CoverTree ℕ (FoldedTime q))
    (gates : List ((Fin K → ℕ) × DyadicGateTree K)) : Bool :=
  checkCoverTree (coveredTimes K q) K {1} ((foldedUniv q).erase 1) coverTree &&
  checkDyadicChildren K q Q0 requireCoprime 0 gates &&
  let minCovs1 := emittedCovers (coveredTimes K q) K {1} coverTree
  let exts := kExtensions K (foldedUniv q) minCovs1
  decide (∀ M ∈ exts, inGateOrbits q M gates = true)

private theorem checkDyadicGate_of_mem_gates {K q Q0 : ℕ} {requireCoprime : Bool}
    {rc : Fin K → ℕ} {sub : DyadicGateTree K} :
    ∀ gates : List ((Fin K → ℕ) × DyadicGateTree K),
      checkDyadicChildren K q Q0 requireCoprime 0 gates = true →
      (rc, sub) ∈ gates →
      checkDyadicGate K q Q0 requireCoprime 0 (fun i => (rc i : ℤ)) sub = true
  | [], _, hmem => by simp at hmem
  | (rc₀, sub₀) :: rest, hchk, hmem => by
    unfold checkDyadicChildren at hchk
    rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact hchk.1
    · exact checkDyadicGate_of_mem_gates rest hchk.2 htail

private theorem hR_of_checkPrimeGateCert {K q Q0 : ℕ} {requireCoprime : Bool}
    (hq : q.Prime) (hq2 : 2 < q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin K → ℕ) × DyadicGateTree K)}
    (hcert : checkPrimeGateCert K q Q0 requireCoprime coverTree gates = true)
    (c : Fin K → ℤ) (hc : ∀ i, ¬ (q : ℤ) ∣ c i) (hWF : WitnessFree K q c) :
    ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈
      ({ m | ∃ p ∈ gates, m = foldClassesNat q p.1 } : Set (Multiset ℕ)) := by
  unfold checkPrimeGateCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hcov, _hgates⟩, hexts⟩ := hcert
  obtain ⟨a₀, _, hM⟩ := exists_unit_mem_kExtensions_of_coverTree hq hq2 hcov hc hWF
  have horb := hexts _ hM
  unfold inGateOrbits at horb
  rw [anyFin_eq_true] at horb
  obtain ⟨j, hj⟩ := horb
  obtain ⟨p, hp, hEq⟩ := exists_mem_of_inGatesList gates hj
  have hq0 : 0 < q := by omega
  rw [mulFoldMultiset_foldClasses hq0] at hEq
  refine ⟨((j.val + 1 : ℕ) : ℤ) * a₀, p, hp, ?_⟩
  simpa [mul_assoc] using hEq

/-- **General End-to-End Prime-Gate Theorem (`prime_dvd_prod_of_certs`, `requireCoprime = true`).**
Combines `CoverTree`, `DyadicGateTree`, and `Criterion.criterion_fold`. -/
theorem prime_dvd_prod_of_certs {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin K → ℕ) × DyadicGateTree K)}
    (hcert : checkPrimeGateCert K q Q0 true coverTree gates = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  have hq0 : 0 < q := by omega
  set R : Set (Multiset ℕ) := { m | ∃ p ∈ gates, m = foldClassesNat q p.1 }
  have hdyad : checkDyadicChildren K q Q0 true 0 gates = true := by
    unfold checkPrimeGateCert at hcert
    simp only [Bool.and_eq_true] at hcert
    exact hcert.1.2
  refine criterion_fold hq hqK H Q0 hT R
    (hR_of_checkPrimeGateCert hq hq2 hcert) ?_ v hv hprim
  rintro r ⟨⟨rc, gt⟩, hmem, rfl⟩
  have hgt := checkDyadicGate_of_mem_gates gates hdyad hmem
  exact ⟨gt.depth, alt_of_checkDyadicGate_fold hq0 hgt⟩

/-- **Composite-`K+1` End-to-End Prime-Gate Theorem (`prime_dvd_prod_tightH_of_certs`).**
Combines `CoverTree`, `DyadicGateTree` (`requireCoprime = false`), and
`CertCheckers.criterion_fold_tightH`. -/
theorem prime_dvd_prod_tightH_of_certs {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin K → ℕ) × DyadicGateTree K)}
    (hcert : checkPrimeGateCert K q Q0 false coverTree gates = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  have hq0 : 0 < q := by omega
  set R : Set (Multiset ℕ) := { m | ∃ p ∈ gates, m = foldClassesNat q p.1 }
  have hdyad : checkDyadicChildren K q Q0 false 0 gates = true := by
    unfold checkPrimeGateCert at hcert
    simp only [Bool.and_eq_true] at hcert
    exact hcert.1.2
  refine criterion_fold_tightH hq hqK H Q0 hTH R
    (hR_of_checkPrimeGateCert hq hq2 hcert) ?_ v hv hprim
  rintro r ⟨⟨rc, gt⟩, hmem, rfl⟩
  have hgt := checkDyadicGate_of_mem_gates gates hdyad hmem
  exact ⟨gt.depth, altTightH_of_checkDyadicGate_fold hq0 hgt⟩

/-- **`K = 16` End-to-End Prime-Gate Theorem (`prime_dvd_prod_16_of_certs`).**
Uses `Lemma11.criterion_fold_16` (`tight_16_257`) so NO `Tight` hypothesis is needed!
Supports any `Q0 ≥ 257` (in particular `Q0 = 257` or `Q0 = 273`). -/
theorem prime_dvd_prod_16_of_certs {q Q0 : ℕ} (hq : q.Prime) (hq17 : 17 < q) (hQ0 : 257 ≤ Q0)
    (H : HypH 16)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin 16 → ℕ) × DyadicGateTree 16)}
    (hcert : checkPrimeGateCert 16 q Q0 true coverTree gates = true)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hq2 : 2 < q := by omega
  have hq0 : 0 < q := by omega
  set R : Set (Multiset ℕ) := { m | ∃ p ∈ gates, m = foldClassesNat q p.1 }
  have hdyad : checkDyadicChildren 16 q Q0 true 0 gates = true := by
    unfold checkPrimeGateCert at hcert
    simp only [Bool.and_eq_true] at hcert
    exact hcert.1.2
  by_cases h257 : Q0 = 257
  · subst h257
    refine criterion_fold_16 hq hq17 H R
      (hR_of_checkPrimeGateCert hq hq2 hcert) ?_ v hv hprim
    rintro r ⟨⟨rc, gt⟩, hmem, rfl⟩
    have hgt := checkDyadicGate_of_mem_gates gates hdyad hmem
    exact ⟨gt.depth, alt_of_checkDyadicGate_fold hq0 hgt⟩
  · exact prime_dvd_prod_of_certs hq hq17 H (tight_16_of_ge hQ0) hcert v hv hprim

/-- **`K = 17` End-to-End Prime-Gate Theorem (`prime_dvd_prod_17_of_certs`).**
Combines `CoverTree` + `DyadicGateTree` (`requireCoprime = false`) with `HypTightH 17`. -/
theorem prime_dvd_prod_17_of_certs {q Q0 : ℕ} (hq : q.Prime) (hq18 : 18 < q)
    (H : HypH 17) (hTH : ∀ Q ≥ Q0, HypTightH 17 Q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin 17 → ℕ) × DyadicGateTree 17)}
    (hcert : checkPrimeGateCert 17 q Q0 false coverTree gates = true)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_prod_tightH_of_certs hq hq18 H hTH hcert v hv hprim

/-- **`K = 17` Fully-Certified End-to-End Prime-Gate Theorem (`prime_dvd_prod_17_of_all_certs`).**
Discharges `HypTightH 17` directly from `TightCertTree` certificates for `d = 2` and `d = 9`,
requiring ONLY `HypH 17`! -/
theorem prime_dvd_prod_17_of_all_certs {q Q0 : ℕ} (hq : q.Prime) (hq18 : 18 < q)
    (H : HypH 17)
    {t2 t9 : TightCertTree 17}
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht9 : checkTightCertTree 17 9 Q0 t9 = true)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {gates : List ((Fin 17 → ℕ) × DyadicGateTree 17)}
    (hcert : checkPrimeGateCert 17 q Q0 false coverTree gates = true)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_prod_17_of_certs hq hq18 H (hypTightH_17_of_trees ht2 ht9) hcert v hv hprim

end LonelyRunner
