/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Tight

/-!
# Executable Level-1 Cover-Search Checker & `WitnessFree → foldClasses` Bridge

Closes the formal gap between `WitnessFree K q c` (`Criterion.lean`, `hR` hypothesis) and the
`sbdd4` / Option B level-1 cover enumeration + `mkrows` row generation:

1. **Folded half-grid badness (`isBadClassAt`, `foldedMul`):**
   * `badAt_imp_isBadClassAt`: if `BadAt K q c (t : ℤ) i` (`0 < q`), then the folded class
     `classOf q (c i)` covers half-grid time `t`.
   * `classOf_mul_nat`: `classOf q ((u : ℤ) * z) = foldedMul q u (classOf q z)`.
   * `classOf_bounds_of_not_dvd`: for odd `q ≥ 3` and `¬ (q : ℤ) ∣ z`,
     `1 ≤ classOf q z ≤ (q - 1) / 2`.

2. **Multiplicity / `mkrows` decomposition (`foldClasses_eq_ofList_of_subset`,
   `exists_mkrows_ext_of_subset`):**
   * At **clean primes** (`|C₀| = K` for every orbit representative `C₀`), containing `C₀` in the
     image set `S_{u • c}` forces `foldClasses q (u • c) = Multiset.ofList C₀` directly.
   * At **general / census / block primes** (`|C₀| ≤ K`), containing `C₀` (`C₀.Nodup`) in
     `S_{u • c}` forces `foldClasses q (u • c) = Multiset.ofList C₀ + F` where `F` has size
     `K - C₀.length` and elements in `{1, …, (q - 1) / 2}` (the exact `mkrows` / `f = K - |C₀|`
     row expansion).

3. **Executable Level-1 Branch-and-Bound Checker (`Level1Tree`, `checkLevel1Tree`):**
   * Root-fixes class `1` via unit multiplication mod `q` (avoiding Finding F6 completely),
   * Supports weighted-gain `(B)` pruning (`pruneGain weights τ`) and `(E)` candidate deletion
     (`deleteGain x weights τ sub`) via Lagrangian threshold `τ` (no sorting proofs required),
   * Supports uncovered-time refutation (`pruneUncovered t`), binary branching (`branch x l r`),
     and unit-mapped orbit emission (`emit u idx`),
   * Proves `hR` from `checkLevel1Root K q orbits tree = true` (`hR_of_checkLevel1Root_clean`
     and `hR_of_checkLevel1Root_mkrows`), with kernel tests (`decide +kernel`).
-/

@[expose] public section

namespace LonelyRunner

/-! ## §1  Folded modular arithmetic on `{1, …, (q - 1) / 2}` -/

/-- Folded residue `min (a % q) (q - a % q)` of `a : ℕ` modulo `q`. -/
def foldedMod (q a : ℕ) : ℕ := min (a % q) (q - a % q)

/-- Action of a natural multiplier `u` on folded classes modulo `q`. -/
def foldedMul (q u x : ℕ) : ℕ := foldedMod q (u * x)

/-- Computable test whether folded class `x` is bad at time `t` on the `1 / q` grid:
`(K + 1) * min ((t * x) % q) (q - (t * x) % q) < q`. -/
def isBadClassAt (K q x t : ℕ) : Bool :=
  decide ((K + 1) * foldedMod q (t * x) < q)

/-- Reflection invariance of `foldedMod q (u * a)` under `a ↦ q - a` (when `a ≤ q`). -/
theorem foldedMod_mul_sub {q u a : ℕ} (ha : a ≤ q) :
    foldedMod q (u * (q - a)) = foldedMod q (u * a) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have ha0 : a = 0 := by omega
    subst ha0; simp [foldedMod]
  · unfold foldedMod
    set r₁ := (u * a) % q
    set r₂ := (u * (q - a)) % q
    have hr₁ : r₁ < q := Nat.mod_lt _ hq
    have hr₂ : r₂ < q := Nat.mod_lt _ hq
    have hsum : u * a + u * (q - a) = q * u := by
      calc u * a + u * (q - a) = u * (a + (q - a)) := (Nat.mul_add u a (q - a)).symm
        _ = u * q := by rw [Nat.add_sub_of_le ha]
        _ = q * u := Nat.mul_comm u q
    have hmod0 : (r₁ + r₂) % q = 0 := by
      dsimp only [r₁, r₂]
      rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
    by_cases hr₁0 : r₁ = 0
    · have hr₂0 : r₂ = 0 := by
        rw [hr₁0, zero_add, Nat.mod_eq_of_lt hr₂] at hmod0
        exact hmod0
      rw [hr₁0, hr₂0]
    · have hdiv := Nat.div_add_mod (r₁ + r₂) q
      rw [hmod0, add_zero] at hdiv
      have hq_lt : (r₁ + r₂) / q < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize (r₁ + r₂) / q = k at hdiv hq_lt
      have hk_ne0 : k ≠ 0 := by
        intro hk0; rw [hk0, mul_zero] at hdiv; omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hdiv
      have heq1 : r₂ = q - r₁ := by omega
      have hsub2 : q - (q - r₁) = r₁ := by omega
      rw [heq1, hsub2, min_comm]

/-- `((u : ℤ) * z) % (q : ℤ)` matches `(u * (z % q).toNat) % q` for `0 < q`. -/
private theorem toNat_mul_emod_eq {q : ℕ} (hq : 0 < q) (u : ℕ) (z : ℤ) :
    (((u : ℤ) * z) % (q : ℤ)).toNat = (u * (z % (q : ℤ)).toNat) % q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  set a : ℕ := (z % (q : ℤ)).toNat
  have haZ : (a : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hqZ.ne')
  have h1 : ((u : ℤ) * z) % (q : ℤ) = ((u : ℤ) * (a : ℤ)) % (q : ℤ) := by
    have hcong : z ≡ (a : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(z / (q : ℤ)), by
        have hdiv := Int.mul_ediv_add_emod z (q : ℤ)
        linarith⟩
    exact hcong.mul_left (u : ℤ)
  have h2 : ((u : ℤ) * (a : ℤ)) % (q : ℤ) = (((u * a) % q : ℕ) : ℤ) := by
    push_cast; rfl
  rw [h1, h2, Int.toNat_natCast]

/-- Compatibility of `classOf q` with natural multiplication:
`classOf q ((u : ℤ) * z) = foldedMul q u (classOf q z)`. -/
theorem classOf_mul_nat {q : ℕ} (hq : 0 < q) (u : ℕ) (z : ℤ) :
    classOf q ((u : ℤ) * z) = foldedMul q u (classOf q z) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  unfold classOf foldedMul
  rw [toNat_mul_emod_eq hq u z]
  set a : ℕ := (z % (q : ℤ)).toNat
  have ha_lt : a < q := by
    have hlt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
    have haZ : (a : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hqZ.ne')
    omega
  by_cases hle : a ≤ q - a
  · rw [min_eq_left hle]; rfl
  · rw [min_eq_right (by omega : q - a ≤ a)]
    exact (foldedMod_mul_sub ha_lt.le).symm

/-- For odd `q ≥ 3` and `¬ (q : ℤ) ∣ z`, `1 ≤ classOf q z ∧ classOf q z ≤ (q - 1) / 2`. -/
theorem classOf_bounds_of_not_dvd {q : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    {z : ℤ} (hnd : ¬ (q : ℤ) ∣ z) :
    1 ≤ classOf q z ∧ classOf q z ≤ (q - 1) / 2 := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  unfold classOf
  set a : ℕ := (z % (q : ℤ)).toNat
  have ha0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqZ.ne'
  have ha_ltZ : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have haZ : (a : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg ha0
  have ha_ne0 : a ≠ 0 := by
    intro h0
    have hz0 : z % (q : ℤ) = 0 := by linarith
    exact hnd (Int.dvd_of_emod_eq_zero hz0)
  have ha_lt : a < q := by omega
  omega

/-- If `BadAt K q w (t : ℤ) i` holds (`0 < q`), then `isBadClassAt K q (classOf q (w i)) t = true`.
-/
theorem badAt_imp_isBadClassAt {K q t : ℕ} (hq : 0 < q) {w : Fin K → ℤ} {i : Fin K}
    (hbad : BadAt K q w (t : ℤ) i) :
    isBadClassAt K q (classOf q (w i)) t = true := by
  unfold isBadClassAt
  rw [decide_eq_true_eq]
  have heq : foldedMod q (t * classOf q (w i)) =
      foldedMod q ((((t : ℤ) * w i) % (q : ℤ)).toNat) := by
    have h1 := classOf_mul_nat hq t (w i)
    unfold foldedMul at h1
    rw [← h1]
    unfold classOf foldedMod
    have hlt : (((t : ℤ) * w i) % (q : ℤ)).toNat < q := by
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hlo := Int.emod_nonneg ((t : ℤ) * w i) hqZ.ne'
      have hhi := Int.emod_lt_of_pos ((t : ℤ) * w i) hqZ
      have hZ := Int.toNat_of_nonneg hlo
      omega
    rw [Nat.mod_eq_of_lt hlt]
  rw [heq]
  set r : ℕ := (((t : ℤ) * w i) % (q : ℤ)).toNat
  unfold foldedMod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hr_lo : 0 ≤ ((t : ℤ) * w i) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
  have hr_hi : ((t : ℤ) * w i) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have hrZ : (r : ℤ) = ((t : ℤ) * w i) % (q : ℤ) := Int.toNat_of_nonneg hr_lo
  have hr_lt : r < q := by omega
  rw [Nat.mod_eq_of_lt hr_lt]
  by_contra hge
  have hge' : q ≤ (K + 1) * min r (q - r) := Nat.not_lt.mp hge
  have h1 : q ≤ (K + 1) * r := le_trans hge' (Nat.mul_le_mul_left (K + 1) (min_le_left _ _))
  have h2 : q ≤ (K + 1) * (q - r) := le_trans hge' (Nat.mul_le_mul_left (K + 1) (min_le_right _ _))
  unfold BadAt at hbad
  set quot : ℤ := ((t : ℤ) * w i) / (q : ℤ)
  have hdiv : (t : ℤ) * w i = (q : ℤ) * quot + (r : ℤ) := by
    rw [hrZ]
    exact (Int.mul_ediv_add_emod ((t : ℤ) * w i) (q : ℤ)).symm
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hreal : (((t : ℤ) * w i : ℤ) : ℝ) / (q : ℝ) = (quot : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hcast : (((t : ℤ) * w i : ℤ) : ℝ) = (q : ℝ) * (quot : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast]
    field_simp
  have hdist : 1 / ((K : ℝ) + 1) ≤ dist1 ((((t : ℤ) * w i : ℤ) : ℝ) / (q : ℝ)) := by
    rw [hreal]
    apply le_dist1_of_mem quot
    · rw [div_le_div_iff₀ hKR hqR]
      have h1R : (q : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast h1
      push_cast at h1R
      linarith
    · have hsub : 1 - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by field_simp; ring
      rw [hsub, div_le_div_iff₀ hqR hKR]
      have hmul : (K + 1) * r + (K + 1) * (q - r) = (K + 1) * q := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hr_lt.le]
      have h2' : q + (K + 1) * r ≤ (K + 1) * q := by omega
      have h2R : (q : ℝ) + ((K + 1 : ℕ) : ℝ) * (r : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (q : ℝ) := by
        exact_mod_cast h2'
      push_cast at h2R
      nlinarith
  linarith

/-! ## §2  Modular inverse and root-fixing to `1 ∈ image (classOf q)` -/

/-- Natural modular inverse for `1 ≤ x < q` when `q` is prime: `1 ≤ a < q` and `(a * x) % q = 1`. -/
private theorem exists_nat_inv_of_prime {q x : ℕ} (hq : q.Prime) (hx1 : 1 ≤ x) (hxq : x < q) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ (a * x) % q = 1 := by
  have hnd : ¬ q ∣ x := fun hd => by have := Nat.le_of_dvd hx1 hd; omega
  have hcop : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr hnd).symm
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x q + (q : ℤ) * Nat.gcdB x q := by
    have h := Nat.gcd_eq_gcd_ab x q
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  set r : ℤ := Nat.gcdA x q % (q : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqZ.ne'
  have hrq : r < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  set a : ℕ := r.toNat
  have haZ : (a : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmodZ : ((a * x : ℕ) : ℤ) % (q : ℤ) = 1 := by
    push_cast
    rw [haZ, mul_comm r (x : ℤ)]
    have h1 : (x : ℤ) * (Nat.gcdA x q % (q : ℤ)) % (q : ℤ) =
        ((x : ℤ) * Nat.gcdA x q) % (q : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (x : ℤ) * Nat.gcdA x q = 1 + (q : ℤ) * (-Nat.gcdB x q) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hq.two_le)]
  have hmod : (a * x) % q = 1 := by exact_mod_cast hmodZ
  have ha_ne0 : a ≠ 0 := by
    intro h0; rw [h0, zero_mul, Nat.zero_mod] at hmod; omega
  exact ⟨a, by omega, by omega, hmod⟩

/-- Root-fixing lemma: for any prime `q ≥ 3`, `K ≥ 1`, and `c : Fin K → ℤ` with
`(∀ i, ¬ (q : ℤ) ∣ c i)` and `WitnessFree K q c`, there exists `1 ≤ a₀ < q` such that
`c' := fun i => (a₀ : ℤ) * c i` satisfies `(∀ i, ¬ (q : ℤ) ∣ c' i)`, `WitnessFree K q c'`, and
`1 ∈ Finset.univ.image (fun i => classOf q (c' i))`. -/
theorem exists_unit_smul_mem_one {K q : ℕ} (hK : 1 ≤ K) (hq : q.Prime) (hq3 : 3 ≤ q)
    {c : Fin K → ℤ} (hnd : ∀ i, ¬ (q : ℤ) ∣ c i) (hWF : WitnessFree K q c) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ < q ∧
      (∀ i, ¬ (q : ℤ) ∣ (a₀ : ℤ) * c i) ∧
      WitnessFree K q (fun i => (a₀ : ℤ) * c i) ∧
      1 ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q ((a₀ : ℤ) * c i)) := by
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  let i₀ : Fin K := ⟨0, hK⟩
  set x₀ : ℕ := classOf q (c i₀)
  obtain ⟨hx1, hxh⟩ := classOf_bounds_of_not_dvd hq3 hqodd (hnd i₀)
  obtain ⟨a₀, ha1, haq, hinv⟩ := exists_nat_inv_of_prime hq hx1 (by omega)
  have hnd_a₀ : ¬ (q : ℤ) ∣ (a₀ : ℤ) := by
    intro hd
    have hdN : q ∣ a₀ := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd ha1 hdN
    omega
  have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  refine ⟨a₀, ha1, haq, fun i hd => ?_, hWF.smul (a₀ : ℤ), ?_⟩
  · rcases hpZ.dvd_or_dvd hd with h1 | h2
    · exact hnd_a₀ h1
    · exact hnd i h2
  · apply Finset.mem_image.mpr
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [classOf_mul_nat hq.pos a₀ (c i₀)]
    change foldedMod q (a₀ * x₀) = 1
    unfold foldedMod
    rw [hinv]
    omega

/-! ## §3  Multiplicity / `mkrows` Bridge (`Finset` subset → `foldClasses` multiset) -/

/-- **Clean-prime multiset bridge:** if `C₀ : List ℕ` has `C₀.Nodup`, `C₀.length = K`, and every
element of `C₀` occurs in `{classOf q (w i) | i : Fin K}`, then `foldClasses q w = Multiset.ofList
C₀`. -/
theorem foldClasses_eq_ofList_of_subset {K q : ℕ} {w : Fin K → ℤ} {C₀ : List ℕ}
    (hnodup : C₀.Nodup) (hlen : C₀.length = K)
    (hsub : ∀ y ∈ C₀, y ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (w i))) :
    foldClasses q w = Multiset.ofList C₀ := by
  set f : Fin K → ℕ := fun i => classOf q (w i)
  have hsub_fin : C₀.toFinset ⊆ (Finset.univ : Finset (Fin K)).image f := by
    intro y hy
    exact hsub y (List.mem_toFinset.mp hy)
  have hcard_C₀ : C₀.toFinset.card = K := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hcard_img : ((Finset.univ : Finset (Fin K)).image f).card ≤ K := by
    calc ((Finset.univ : Finset (Fin K)).image f).card
        ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  have heq_fin : C₀.toFinset = (Finset.univ : Finset (Fin K)).image f :=
    Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  have hcard_eq : ((Finset.univ : Finset (Fin K)).image f).card =
      (Finset.univ : Finset (Fin K)).card := by
    rw [← heq_fin, hcard_C₀]; simp
  have hinj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).InjOn f :=
    Finset.card_image_iff.mp hcard_eq
  have hval_img : ((Finset.univ : Finset (Fin K)).image f).val = foldClasses q w := by
    unfold foldClasses
    exact Finset.image_val_of_injOn hinj
  have hval_C₀ : C₀.toFinset.val = Multiset.ofList C₀ := by
    rw [List.toFinset_val, List.dedup_eq_self.mpr hnodup]
  rw [← hval_img, ← heq_fin, hval_C₀]

/-- **General `mkrows` multiset bridge (`|C₀| ≤ K`):** if `C₀ : List ℕ` has `C₀.Nodup` and every
element of `C₀` occurs in `{classOf q (w i) | i : Fin K}`, while `(∀ i, ¬ (q : ℤ) ∣ w i)` with odd
`q ≥ 3`, then `foldClasses q w = Multiset.ofList C₀ + F` for some multiset `F` of size
`K - C₀.length` whose elements all lie in `{1, …, (q - 1) / 2}`. -/
theorem exists_mkrows_ext_of_subset {K q : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    {w : Fin K → ℤ} (hnd : ∀ i, ¬ (q : ℤ) ∣ w i) {C₀ : List ℕ}
    (hnodup : C₀.Nodup)
    (hsub : ∀ y ∈ C₀, y ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (w i))) :
    ∃ F : Multiset ℕ,
      foldClasses q w = Multiset.ofList C₀ + F ∧
      F.card = K - C₀.length ∧
      ∀ z ∈ F, 1 ≤ z ∧ z ≤ (q - 1) / 2 := by
  have hle : Multiset.ofList C₀ ≤ foldClasses q w := by
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y ∈ C₀
    · have hc1 : (Multiset.ofList C₀).count y = 1 := by
        simpa using List.count_eq_one_of_mem hnodup hy
      rw [hc1]
      obtain ⟨i, _, hfi⟩ := Finset.mem_image.mp (hsub y hy)
      apply Multiset.one_le_count_iff_mem.mpr
      unfold foldClasses
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, hfi⟩
    · have hc0 : (Multiset.ofList C₀).count y = 0 := by
        simpa using List.count_eq_zero_of_not_mem hy
      rw [hc0]; omega
  obtain ⟨F, hF⟩ := Multiset.le_iff_exists_add.mp hle
  have hcard_w : (foldClasses q w).card = K := by
    unfold foldClasses; simp
  have hcard_F : F.card = K - C₀.length := by
    have h1 := congrArg Multiset.card hF
    rw [hcard_w, Multiset.card_add, Multiset.coe_card] at h1
    omega
  refine ⟨F, hF, hcard_F, fun z hz => ?_⟩
  have hz_mem : z ∈ foldClasses q w := by
    rw [hF]; exact Multiset.mem_add.mpr (Or.inr hz)
  unfold foldClasses at hz_mem
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz_mem
  exact classOf_bounds_of_not_dvd hq3 hqodd (hnd i)

/-! ## §4  Executable Level-1 Search-Tree Certificate Checker (`Level1Tree`) -/

/-- Uncovered half-grid times in `{1, …, m}` given selected classes `S`. -/
def uncoveredHalfTimes (K q m : ℕ) (S : List ℕ) : List ℕ :=
  (List.range' 1 m).filter (fun t => !(S.any (fun x => isBadClassAt K q x t)))

/-- Weighted gain of class `x` on weighted uncovered times `wt : List (ℕ × ℕ)` (pairs `(t, w_t)`).
-/
def weightedGain (K q : ℕ) (wt : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (wt.foldl (fun acc tw => if isBadClassAt K q x tw.1 then acc + tw.2 else acc) 0)

/-- Exact natural sum of `f` over a `List α`. -/
def sumListNat {α : Type*} (l : List α) (f : α → ℕ) : ℕ :=
  (l.map f).sum

theorem sumListNat_nil {α : Type*} (f : α → ℕ) : sumListNat [] f = 0 := rfl

theorem sumListNat_cons {α : Type*} (a : α) (l : List α) (f : α → ℕ) :
    sumListNat (a :: l) f = f a + sumListNat l f := by
  simp [sumListNat]

/-- Simpler recursive weighted gain on `wt : List (ℕ × ℕ)` so `sum` lemmas are immediate. -/
def classGain (K q : ℕ) (wt : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  sumListNat wt (fun tw => if isBadClassAt K q x tw.1 then tw.2 else 0)

/-- Total weight on uncovered times `wt : List (ℕ × ℕ)`, requiring every `t` in `wt` to actually lie
in `{1, …, m}` and be uncovered by `S`. -/
def validWeights (K q m : ℕ) (S : List ℕ) (wt : List (ℕ × ℕ)) : Bool :=
  wt.all (fun tw =>
    decide (1 ≤ tw.1) && decide (tw.1 ≤ m) &&
    !(S.any (fun x => isBadClassAt K q x tw.1)))

/-- Executable level-1 branch-and-bound certificate tree for `sbdd4` / Option B. -/
inductive Level1Tree where
  | pruneUncovered (t : ℕ) : Level1Tree
  | pruneNoSlot (t : ℕ) : Level1Tree
  | pruneGain (wt : List (ℕ × ℕ)) (tau : ℕ) : Level1Tree
  | deleteGain (x : ℕ) (wt : List (ℕ × ℕ)) (tau : ℕ) (sub : Level1Tree) : Level1Tree
  | branch (x : ℕ) (left right : Level1Tree) : Level1Tree
  | emit (u : ℕ) (orbitIdx : ℕ) : Level1Tree

/-- Recursive `Bool` checker for `Level1Tree` at node `(S, R)` (`S`: selected classes, `R`:
available
classes, `orbits`: list of canonical orbit representative lists). -/
def checkLevel1Tree (K q : ℕ) (orbits : List (List ℕ)) (S R : List ℕ) : Level1Tree → Bool
  | .pruneUncovered t =>
    let m := (q - 1) / 2
    decide (1 ≤ t) && decide (t ≤ m) &&
    !(S.any (fun x => isBadClassAt K q x t)) &&
    !(R.any (fun x => isBadClassAt K q x t))
  | .pruneNoSlot t =>
    let m := (q - 1) / 2
    decide (K ≤ S.length) &&
    decide (1 ≤ t) && decide (t ≤ m) &&
    !(S.any (fun x => isBadClassAt K q x t))
  | .pruneGain wt tau =>
    let m := (q - 1) / 2
    let s := K - S.length
    validWeights K q m S wt &&
    decide (s * tau + sumListNat R (fun x => classGain K q wt x - tau) <
      sumListNat wt Prod.snd)
  | .deleteGain x wt tau sub =>
    let m := (q - 1) / 2
    let s := K - S.length
    decide (1 ≤ s) &&
    validWeights K q m S wt &&
    decide (classGain K q wt x +
        ((s - 1) * tau + sumListNat (R.erase x) (fun y => classGain K q wt y - tau)) <
      sumListNat wt Prod.snd) &&
    checkLevel1Tree K q orbits S (R.erase x) sub
  | .branch x left right =>
    decide (x ∈ R) && decide (x ∉ S) &&
    checkLevel1Tree K q orbits (x :: S) (R.erase x) left &&
    checkLevel1Tree K q orbits S (R.erase x) right
  | .emit u idx =>
    decide (1 ≤ u) && decide (u < q) &&
    match orbits[idx]? with
    | none => false
    | some C₀ =>
      let Su := S.map (foldedMul q u)
      C₀.all (fun y => decide (y ∈ Su))

/-- Root-level checker: checks that every orbit representative in `orbits` is `Nodup` of length
`≤ K` with entries in `1 .. (q - 1) / 2`, and checks `tree` from root `S = [1]`,
`R = [2, …, (q - 1) / 2]`. -/
def checkLevel1Root (K q : ℕ) (orbits : List (List ℕ)) (tree : Level1Tree) : Bool :=
  let m := (q - 1) / 2
  decide (1 ≤ K) && decide (3 ≤ q) &&
  orbits.all (fun C₀ =>
    decide C₀.Nodup && decide (C₀.length ≤ K) &&
    C₀.all (fun y => decide (1 ≤ y) && decide (y ≤ m))) &&
  checkLevel1Tree K q orbits [1] (List.range' 2 (m - 1)) tree

/-! ## §5  Soundness of Lagrangian `Top_s` Gain Pruning & `checkLevel1Tree` -/

private theorem sum_finset_le_sumListNat {α : Type*} (f : α → ℕ) :
    ∀ (R : List α) (X : Finset α),
      (∀ x ∈ X, x ∈ R) → ∑ x ∈ X, f x ≤ sumListNat R f
  | [], X, hsub => by
    classical
    have hX : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using hsub x hx
    subst hX; simp [sumListNat]
  | r :: rs, X, hsub => by
    classical
    rw [sumListNat_cons]
    by_cases hr : r ∈ X
    · have h1 : ∑ x ∈ X, f x = f r + ∑ x ∈ X.erase r, f x :=
        (Finset.add_sum_erase X f hr).symm
      rw [h1]
      refine Nat.add_le_add_left (sum_finset_le_sumListNat f rs (X.erase r) fun x hx => ?_) _
      rcases Finset.mem_erase.mp hx with ⟨hne, hxX⟩
      exact (List.mem_cons.mp (hsub x hxX)).resolve_left hne
    · have hsub' : ∀ x ∈ X, x ∈ rs := fun x hx =>
        (List.mem_cons.mp (hsub x hx)).resolve_left (fun h => hr (h ▸ hx))
      exact le_trans (sum_finset_le_sumListNat f rs X hsub') (Nat.le_add_left _ _)

/-- **Lagrangian `Top_s` inequality:** for any finite subset `X ⊆ R` with `X.card ≤ s` and any
threshold `τ : ℕ`, `∑_{x ∈ X} g x ≤ s * τ + sumListNat R (fun x => g x - τ)`. -/
theorem sum_le_lagrangian_top {α : Type*} (g : α → ℕ) (R : List α)
    (X : Finset α) (s tau : ℕ) (hsub : ∀ x ∈ X, x ∈ R) (hcard : X.card ≤ s) :
    ∑ x ∈ X, g x ≤ s * tau + sumListNat R (fun x => g x - tau) := by
  classical
  have hpt : ∀ x ∈ X, g x ≤ tau + (g x - tau) := fun x _ => by omega
  calc ∑ x ∈ X, g x
      ≤ ∑ x ∈ X, (tau + (g x - tau)) := Finset.sum_le_sum hpt
    _ = (∑ _x ∈ X, tau) + ∑ x ∈ X, (g x - tau) := Finset.sum_add_distrib
    _ = X.card * tau + ∑ x ∈ X, (g x - tau) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ s * tau + sumListNat R (fun x => g x - tau) :=
        Nat.add_le_add (Nat.mul_le_mul_right tau hcard)
          (sum_finset_le_sumListNat (fun x => g x - tau) R X hsub)

/-- Coverage lower bound on weighted uncovered times: if every `(t, w)` in `wt` is covered by at
least one `x ∈ X`, then `sumListNat wt Prod.snd ≤ ∑ x ∈ X, classGain K q wt x`. -/
private theorem weight_sum_le_sum_classGain (K q : ℕ) (X : Finset ℕ) :
    ∀ wt : List (ℕ × ℕ),
      (∀ tw ∈ wt, ∃ x ∈ X, isBadClassAt K q x tw.1 = true) →
      sumListNat wt Prod.snd ≤ ∑ x ∈ X, classGain K q wt x
  | [], _ => by simp [sumListNat]
  | (t, w) :: rest, hcov => by
    rw [sumListNat_cons]
    obtain ⟨x₀, hx₀, hbad₀⟩ := hcov (t, w) List.mem_cons_self
    have ih := weight_sum_le_sum_classGain K q X rest (fun tw htw => hcov tw (List.mem_cons_of_mem
      _ htw))
    have hhead : w ≤ ∑ x ∈ X, (if isBadClassAt K q x t then w else 0) := by
      have hmem : (if isBadClassAt K q x₀ t then w else 0) ≤
          ∑ x ∈ X, (if isBadClassAt K q x t then w else 0) :=
        Finset.single_le_sum (f := fun x => if isBadClassAt K q x t then w else 0)
          (fun _ _ => Nat.zero_le _) hx₀
      simpa [hbad₀] using hmem
    have hsplit : ∑ x ∈ X, classGain K q ((t, w) :: rest) x =
        (∑ x ∈ X, (if isBadClassAt K q x t then w else 0)) + ∑ x ∈ X, classGain K q rest x := by
      unfold classGain
      simp_rw [sumListNat_cons]
      exact Finset.sum_add_distrib
    rw [hsplit]
    exact Nat.add_le_add hhead ih

/-- Inductive soundness of `checkLevel1Tree`: if `S_c = image (classOf q ∘ c')` covers
`{1, …, (q - 1) / 2}`, has `S_c.card ≤ K`, and satisfies the node invariant `(S, R)` (`S.Nodup`,
`S ⊆ S_c`, `S_c \ S ⊆ R`), then `checkLevel1Tree K q orbits S R tree = true` produces `1 ≤ u < q`
and `C₀ ∈ orbits` such that every `y ∈ C₀` lies in `S_{u • c'}`. -/
theorem exists_orbit_of_checkLevel1Tree {K q : ℕ} (hq : q.Prime) (orbits : List (List ℕ))
    {c' : Fin K → ℤ} (hWF : WitnessFree K q c') :
    ∀ (tree : Level1Tree) (S R : List ℕ),
      S.Nodup →
      (∀ x ∈ S, x ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (c' i))) →
      (∀ x ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (c' i)), x ∈ S ∨ x ∈ R) →
      checkLevel1Tree K q orbits S R tree = true →
      ∃ u : ℕ, ∃ C₀ ∈ orbits, 1 ≤ u ∧ u < q ∧
        ∀ y ∈ C₀, y ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q ((u : ℤ) * c' i))
  | .pruneUncovered t, S, R, _, _, hSR, hchk => by
    exfalso
    unfold checkLevel1Tree at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false] at hchk
    obtain ⟨⟨⟨_ht1, _htm⟩, hnoS⟩, hnoR⟩ := hchk
    obtain ⟨i, hi⟩ := hWF (t : ℤ)
    have hbad := badAt_imp_isBadClassAt hq.pos hi
    have hmem : classOf q (c' i) ∈
        (Finset.univ : Finset (Fin K)).image (fun j => classOf q (c' j)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases hSR _ hmem with hxS | hxR
    · exact absurd hbad (by simp [hnoS _ hxS])
    · exact absurd hbad (by simp [hnoR _ hxR])
  | .pruneNoSlot t, S, R, hnodup, hS_sub, _, hchk => by
    exfalso
    unfold checkLevel1Tree at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false] at hchk
    obtain ⟨⟨⟨hKlen, _ht1⟩, _htm⟩, hnoS⟩ := hchk
    set Sc := (Finset.univ : Finset (Fin K)).image (fun j => classOf q (c' j))
    have hsub_fin : S.toFinset ⊆ Sc := fun x hx => hS_sub x (List.mem_toFinset.mp hx)
    have hcard_S : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnodup
    have hcard_Sc : Sc.card ≤ K := by
      calc Sc.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
        _ = K := by simp
    have heq : S.toFinset = Sc := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
    obtain ⟨i, hi⟩ := hWF (t : ℤ)
    have hbad := badAt_imp_isBadClassAt hq.pos hi
    have hxSc : classOf q (c' i) ∈ Sc := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [← heq, List.mem_toFinset] at hxSc
    exact absurd hbad (by simp [hnoS _ hxSc])
  | .pruneGain wt tau, S, R, hnodup, hS_sub, hSR, hchk => by
    exfalso
    unfold checkLevel1Tree validWeights at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨hwt, hlt_gain⟩ := hchk
    set Sc := (Finset.univ : Finset (Fin K)).image (fun j => classOf q (c' j))
    set X := Sc \ S.toFinset
    have hS_fin : S.toFinset ⊆ Sc := fun x hx => hS_sub x (List.mem_toFinset.mp hx)
    have hX_card : X.card ≤ K - S.length := by
      have h1 : X.card = Sc.card - S.toFinset.card := by
        dsimp only [X]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_fin]
      have h2 : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnodup
      have h3 : Sc.card ≤ K := by
        calc Sc.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
          _ = K := by simp
      omega
    have hX_R : ∀ x ∈ X, x ∈ R := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxSc, hxnotS⟩
      exact (hSR x hxSc).resolve_left (fun h => hxnotS (List.mem_toFinset.mpr h))
    have hcov_wt : ∀ tw ∈ wt, ∃ x ∈ X, isBadClassAt K q x tw.1 = true := by
      intro tw htw
      have htw_ok := hwt tw htw
      simp only [Bool.not_eq_true', List.any_eq_false] at htw_ok
      obtain ⟨_, hnoS⟩ := htw_ok
      obtain ⟨i, hi⟩ := hWF (tw.1 : ℤ)
      have hbad := badAt_imp_isBadClassAt hq.pos hi
      have hxSc : classOf q (c' i) ∈ Sc := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hxnotS : classOf q (c' i) ∉ S.toFinset := by
        intro hxS
        have hfalse := hnoS _ (List.mem_toFinset.mp hxS)
        exact hfalse hbad
      exact ⟨classOf q (c' i), Finset.mem_sdiff.mpr ⟨hxSc, hxnotS⟩, hbad⟩
    have hlo := weight_sum_le_sum_classGain K q X wt hcov_wt
    have hhi := sum_le_lagrangian_top (classGain K q wt) R X (K - S.length) tau hX_R hX_card
    omega
  | .deleteGain x wt tau sub, S, R, hnodup, hS_sub, hSR, hchk => by
    unfold checkLevel1Tree validWeights at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨hs1, hwt⟩, hlt_del⟩, hsub_chk⟩ := hchk
    set Sc := (Finset.univ : Finset (Fin K)).image (fun j => classOf q (c' j))
    -- Show `x ∉ Sc \ S`: if `x ∈ Sc` and `x ∉ S`, `(E)` inequality yields a contradiction.
    have hx_not_rem : ¬ (x ∈ Sc ∧ x ∉ S) := by
      rintro ⟨hxSc, hxnotS⟩
      set X := Sc \ S.toFinset
      have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨hxSc, fun h => hxnotS (List.mem_toFinset.mp h)⟩
      have hS_fin : S.toFinset ⊆ Sc := fun y hy => hS_sub y (List.mem_toFinset.mp hy)
      have hX_card : X.card ≤ K - S.length := by
        have h1 : X.card = Sc.card - S.toFinset.card := by
          dsimp only [X]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_fin]
        have h2 : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnodup
        have h3 : Sc.card ≤ K := by
          calc Sc.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
            _ = K := by simp
        omega
      have hXe_card : (X.erase x).card ≤ K - S.length - 1 := by
        have h1 : (X.erase x).card = X.card - 1 := Finset.card_erase_of_mem hxX
        omega
      have hXe_R : ∀ y ∈ X.erase x, y ∈ R.erase x := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyx, hyX⟩
        rcases Finset.mem_sdiff.mp hyX with ⟨hySc, hynotS⟩
        have hyR : y ∈ R := (hSR y hySc).resolve_left (fun h => hynotS (List.mem_toFinset.mpr h))
        exact List.mem_erase_of_ne hyx |>.mpr hyR
      have hcov_wt : ∀ tw ∈ wt, ∃ y ∈ X, isBadClassAt K q y tw.1 = true := by
        intro tw htw
        have htw_ok := hwt tw htw
        simp only [Bool.not_eq_true', List.any_eq_false] at htw_ok
        obtain ⟨_, hnoS⟩ := htw_ok
        obtain ⟨i, hi⟩ := hWF (tw.1 : ℤ)
        have hbad := badAt_imp_isBadClassAt hq.pos hi
        have hySc : classOf q (c' i) ∈ Sc := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hynotS : classOf q (c' i) ∉ S.toFinset := by
          intro hyS
          have hfalse := hnoS _ (List.mem_toFinset.mp hyS)
          exact hfalse hbad
        exact ⟨classOf q (c' i), Finset.mem_sdiff.mpr ⟨hySc, hynotS⟩, hbad⟩
      have hlo := weight_sum_le_sum_classGain K q X wt hcov_wt
      have hsplitX : ∑ y ∈ X, classGain K q wt y =
          classGain K q wt x + ∑ y ∈ X.erase x, classGain K q wt y :=
        (Finset.add_sum_erase X (classGain K q wt) hxX).symm
      have hhi := sum_le_lagrangian_top (classGain K q wt) (R.erase x) (X.erase x)
        (K - S.length - 1) tau hXe_R hXe_card
      omega
    have hSR' : ∀ y ∈ Sc, y ∈ S ∨ y ∈ R.erase x := by
      intro y hySc
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · have hyR : y ∈ R := (hSR y hySc).resolve_left hyS
        have hyx : y ≠ x := fun h => hx_not_rem ⟨h ▸ hySc, h ▸ hyS⟩
        exact Or.inr ((List.mem_erase_of_ne hyx).mpr hyR)
    exact exists_orbit_of_checkLevel1Tree hq orbits hWF sub S (R.erase x) hnodup hS_sub hSR'
      hsub_chk
  | .branch x left right, S, R, hnodup, hS_sub, hSR, hchk => by
    unfold checkLevel1Tree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_hxR, hxnotS⟩, hleft⟩, hright⟩ := hchk
    set Sc := (Finset.univ : Finset (Fin K)).image (fun j => classOf q (c' j))
    by_cases hxSc : x ∈ Sc
    · refine exists_orbit_of_checkLevel1Tree hq orbits hWF left (x :: S) (R.erase x)
        (List.nodup_cons.mpr ⟨hxnotS, hnodup⟩) ?_ ?_ hleft
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyS
        · exact hxSc
        · exact hS_sub y hyS
      · intro y hySc
        by_cases hyx : y = x
        · exact Or.inl (hyx ▸ List.mem_cons_self)
        · rcases hSR y hySc with hyS | hyR
          · exact Or.inl (List.mem_cons_of_mem x hyS)
          · exact Or.inr ((List.mem_erase_of_ne hyx).mpr hyR)
    · refine exists_orbit_of_checkLevel1Tree hq orbits hWF right S (R.erase x) hnodup hS_sub ?_
        hright
      intro y hySc
      rcases hSR y hySc with hyS | hyR
      · exact Or.inl hyS
      · have hyx : y ≠ x := fun h => hxSc (h ▸ hySc)
        exact Or.inr ((List.mem_erase_of_ne hyx).mpr hyR)
  | .emit u idx, S, _R, _hnodup, hS_sub, _hSR, hchk => by
    unfold checkLevel1Tree at hchk
    cases hget : orbits[idx]? with
    | none => simp [hget] at hchk
    | some C₀ =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hu1, huq⟩, hall⟩ := hchk
      have hC₀_mem : C₀ ∈ orbits := List.mem_of_getElem? hget
      refine ⟨u, C₀, hC₀_mem, hu1, huq, fun y hyC₀ => ?_⟩
      have hySu : y ∈ S.map (foldedMul q u) := hall y hyC₀
      obtain ⟨x, hxS, rfl⟩ := List.mem_map.mp hySu
      obtain ⟨i, _, hfi⟩ := Finset.mem_image.mp (hS_sub x hxS)
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [classOf_mul_nat hq.pos u (c' i), hfi]

/-- **Master Clean-Prime `hR` Theorem (`hR_of_checkLevel1Root_clean`).**
If `checkLevel1Root K q orbits tree = true` and every `C₀ ∈ orbits` has `C₀.length = K`, then for
every `c : Fin K → ℤ` with `(∀ i, ¬ (q : ℤ) ∣ c i)` and `WitnessFree K q c`, there exists `a : ℤ`
such that `foldClasses q (fun i => a * c i) ∈ orbits.map Multiset.ofList`. -/
theorem hR_of_checkLevel1Root_clean {K q : ℕ} (hq : q.Prime)
    {orbits : List (List ℕ)} {tree : Level1Tree}
    (hroot : checkLevel1Root K q orbits tree = true)
    (hclean : ∀ C₀ ∈ orbits, C₀.length = K) :
    ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ (orbits.map Multiset.ofList) := by
  unfold checkLevel1Root at hroot
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hroot
  obtain ⟨⟨⟨hK1, hq3⟩, horb_ok⟩, htree⟩ := hroot
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  intro c hnd hWF
  obtain ⟨a₀, _ha1, _haq, hnd', hWF', hmem1⟩ := exists_unit_smul_mem_one hK1 hq hq3 hnd hWF
  set c' : Fin K → ℤ := fun i => (a₀ : ℤ) * c i
  have hSR_root : ∀ x ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (c' i)),
      x ∈ ([1] : List ℕ) ∨ x ∈ List.range' 2 ((q - 1) / 2 - 1) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hci : 1 ≤ classOf q (c' i) ∧ classOf q (c' i) ≤ (q - 1) / 2 :=
      classOf_bounds_of_not_dvd hq3 hqodd (hnd' i)
    set y := classOf q (c' i)
    have h1 : 1 ≤ y := hci.1
    have hm : y ≤ (q - 1) / 2 := hci.2
    by_cases hx1 : y = 1
    · exact Or.inl (by simp [hx1])
    · right
      rw [List.mem_range']
      exact ⟨y - 2, by omega, by omega⟩
  obtain ⟨u, C₀, hC₀_mem, _hu1, _huq, hsub_u⟩ :=
    exists_orbit_of_checkLevel1Tree hq orbits hWF' tree [1]
      (List.range' 2 ((q - 1) / 2 - 1)) (List.nodup_singleton 1)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hmem1) hSR_root htree
  have hC₀_props := horb_ok C₀ hC₀_mem
  have hC₀_nodup : C₀.Nodup := hC₀_props.1.1
  have hC₀_len : C₀.length = K := hclean C₀ hC₀_mem
  have heq : foldClasses q (fun i => ((u : ℤ) * (a₀ : ℤ)) * c i) = Multiset.ofList C₀ := by
    have hmul : (fun i => ((u : ℤ) * (a₀ : ℤ)) * c i) = (fun i => (u : ℤ) * c' i) := by
      funext i; dsimp only [c']; ring
    rw [hmul]
    exact foldClasses_eq_ofList_of_subset hC₀_nodup hC₀_len hsub_u
  refine ⟨(u : ℤ) * (a₀ : ℤ), ?_⟩
  rw [heq]
  exact List.mem_map_of_mem hC₀_mem

/-- **Master General / `mkrows` `hR` Theorem (`hR_of_checkLevel1Root_mkrows`).**
If `checkLevel1Root K q orbits tree = true` (allowing orbit representatives of any size `≤ K`), then
for every `c : Fin K → ℤ` with `(∀ i, ¬ (q : ℤ) ∣ c i)` and `WitnessFree K q c`, there exist
`a : ℤ`, `C₀ ∈ orbits`, and `F : Multiset ℕ` of size `K - C₀.length` with elements in
`{1, …, (q - 1) / 2}` such that `foldClasses q (fun i => a * c i) = Multiset.ofList C₀ + F`. -/
theorem hR_of_checkLevel1Root_mkrows {K q : ℕ} (hq : q.Prime)
    {orbits : List (List ℕ)} {tree : Level1Tree}
    (hroot : checkLevel1Root K q orbits tree = true) :
    ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ (a : ℤ) (C₀ : List ℕ) (F : Multiset ℕ),
        C₀ ∈ orbits ∧
        foldClasses q (fun i => a * c i) = Multiset.ofList C₀ + F ∧
        F.card = K - C₀.length ∧
        ∀ z ∈ F, 1 ≤ z ∧ z ≤ (q - 1) / 2 := by
  unfold checkLevel1Root at hroot
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hroot
  obtain ⟨⟨⟨hK1, hq3⟩, horb_ok⟩, htree⟩ := hroot
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  intro c hnd hWF
  obtain ⟨a₀, _ha1, _haq, hnd', hWF', hmem1⟩ := exists_unit_smul_mem_one hK1 hq hq3 hnd hWF
  set c' : Fin K → ℤ := fun i => (a₀ : ℤ) * c i
  have hSR_root : ∀ x ∈ (Finset.univ : Finset (Fin K)).image (fun i => classOf q (c' i)),
      x ∈ ([1] : List ℕ) ∨ x ∈ List.range' 2 ((q - 1) / 2 - 1) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hci : 1 ≤ classOf q (c' i) ∧ classOf q (c' i) ≤ (q - 1) / 2 :=
      classOf_bounds_of_not_dvd hq3 hqodd (hnd' i)
    set y := classOf q (c' i)
    have h1 : 1 ≤ y := hci.1
    have hm : y ≤ (q - 1) / 2 := hci.2
    by_cases hx1 : y = 1
    · exact Or.inl (by simp [hx1])
    · right
      rw [List.mem_range']
      exact ⟨y - 2, by omega, by omega⟩
  obtain ⟨u, C₀, hC₀_mem, hu1, huq, hsub_u⟩ :=
    exists_orbit_of_checkLevel1Tree hq orbits hWF' tree [1]
      (List.range' 2 ((q - 1) / 2 - 1)) (List.nodup_singleton 1)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hmem1) hSR_root htree
  have hC₀_nodup : C₀.Nodup := (horb_ok C₀ hC₀_mem).1.1
  have hnd_u : ¬ (q : ℤ) ∣ (u : ℤ) := by
    intro hd
    have hdN : q ∣ u := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd hu1 hdN
    omega
  have hnd_u_c' : ∀ i : Fin K, ¬ (q : ℤ) ∣ (u : ℤ) * c' i := by
    intro i hd
    rcases hpZ.dvd_or_dvd hd with h1 | h2
    · exact hnd_u h1
    · exact hnd' i h2
  obtain ⟨F, hF, hcard, hbounds⟩ :=
    exists_mkrows_ext_of_subset hq3 hqodd hnd_u_c' hC₀_nodup hsub_u
  refine ⟨(u : ℤ) * (a₀ : ℤ), C₀, F, hC₀_mem, ?_, hcard, hbounds⟩
  have hmul : (fun i => ((u : ℤ) * (a₀ : ℤ)) * c i) = (fun i => (u : ℤ) * c' i) := by
    funext i; dsimp only [c']; ring
  rw [hmul]
  exact hF

end LonelyRunner
