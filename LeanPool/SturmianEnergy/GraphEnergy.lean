/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Classification
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sturmian energy — Spectral energy of integral circulant graphs `ICG(p^s, D)`

Formalizes the spectral application in Rolando’s Theorem 1.4(1) and §5.1 using the energy formula
of Sander and Sander (2011, Theorem 2.1):
- `icgAdjacencySet p s A`: the connecting set `{x < p^s | ∃ i ∈ A, gcd(x, p^s) = p^i}`
  of the integral circulant graph `ICG(p^s, {p^i : i ∈ A})`.
- `ramanujanPrimePow p m k`: the prime-power Ramanujan sum `c_{p^m}(k)`.
- `circulantEigenvalue_eq_icgEigenvalue`: evaluates the Fourier sum of the connecting set at
  every frequency `k` as the integer `icgEigenvalue p s A k`.
- `sander_sander_energy`: exact Sander–Sander formula
  `E(p^s, D) = 2 * (p - 1) * p^(s - 1) * (|A| - (p - 1) * H(p, A))`.
- `icgEnergy_maximizers` / `icgEnergy_maximizer_unique`: complete classification of all
  energy-maximal divisor sets of fixed cardinality `r` for all primes `p` (including `p = 2`)
  and all `2 ≤ r ≤ s`, resolving the fixed-cardinality prime-power problem of
  Sander & Sander (2012).
-/

@[expose] public section

namespace SturmianEnergy

/-! ### 1. Prime-power Ramanujan sums and circulant eigenvalues -/

/-- Prime-power Ramanujan sum `c_{p^m}(k)` (for `m ≥ 1`). -/
def ramanujanPrimePow (p m k : ℕ) : ℤ :=
  if m = 0 then 1
  else if p ^ m ∣ k then ((p : ℤ) - 1) * (p : ℤ) ^ (m - 1)
  else if p ^ (m - 1) ∣ k then -((p : ℤ) ^ (m - 1))
  else 0

/-- The `k`-th eigenvalue of `ICG(p^s, {p^i : i ∈ A})`, as a sum of Ramanujan sums. -/
def icgEigenvalue (p s : ℕ) (A : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ A, ramanujanPrimePow p (s - i) k

/-- The graph energy `E(p^s, {p^i : i ∈ A}) = ∑_{k < p^s} |λ_k|`. -/
noncomputable def icgEnergy (p s : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ k ∈ Finset.range (p ^ s), |(icgEigenvalue p s A k : ℝ)|

/-- The connecting set of the circulant graph `ICG(p^s, {p^i : i ∈ A})` inside `{0, ..., p^s
- 1}`. -/
def icgAdjacencySet (p s : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ s)).filter (fun x => ∃ i ∈ A, Nat.gcd x (p ^ s) = p ^ i)

/-- Standard root-of-unity geometric sum over `{0, ..., M - 1}`:
`∑_{y < M} exp(2πi k y / M)` equals `M` if `M ∣ k` and `0` otherwise. -/
lemma sum_exp_two_pi_I_div (M k : ℕ) (hM : 0 < M) :
    ∑ y ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / (M : ℂ)) =
    if M ∣ k then (M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ y : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / (M : ℂ)) = ζ ^ y := by
    intro y
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hdvd : M ∣ k
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * Real.pi * Complex.I * ((M * q : ℕ) : ℂ) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I q
    simp [hζ]
  · rw [ite_eq_right hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkn : (k : ℂ) = (n : ℂ) * (M : ℂ) := by
        have hmul : 2 * Real.pi * Complex.I * (k : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
          have := congrArg (· * (M : ℂ)) hn
          simpa [div_mul_cancel₀ _ hM0] using this
        have hmul' : 2 * Real.pi * Complex.I * (k : ℂ) =
            2 * Real.pi * Complex.I * ((n : ℂ) * (M : ℂ)) := by
          linear_combination hmul
        exact mul_left_cancel₀ hpi hmul'
      have hkn_int : (k : ℤ) = n * (M : ℤ) := by
        exact_mod_cast hkn
      have hM_dvd_int : (M : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hM_dvd_int)
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    have hgeom : (∑ y ∈ Finset.range M, ζ ^ y) * (ζ - 1) = ζ ^ M - 1 := by
      rw [geom_sum_mul]
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- For prime `p` and `m ≥ 1`, the sum of `exp(2πi k y / p^m)` over `y < p^m` coprime to `p`
equals `ramanujanPrimePow p m k`. -/
lemma sum_exp_coprime_eq_ramanujan {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) (k : ℕ) :
    ∑ y ∈ (Finset.range (p ^ m)).filter (fun y => ¬ p ∣ y),
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)) =
    (ramanujanPrimePow p m k : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ m)) (fun y => p ∣ y)
    (fun y => Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)))
  have hfull : ∑ y ∈ Finset.range (p ^ m),
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)) =
      if p ^ m ∣ k then ((p ^ m : ℕ) : ℂ) else 0 :=
    sum_exp_two_pi_I_div (p ^ m) k (by positivity)
  have hdiv_set : (Finset.range (p ^ m)).filter (fun y => p ∣ y) =
      (Finset.range (p ^ (m - 1))).image (fun z => p * z) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, ⟨z, rfl⟩⟩
      refine ⟨z, ?_, rfl⟩
      have hpow : p ^ m = p * p ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hpow] at hy
      exact Nat.lt_of_mul_lt_mul_left hy
    · rintro ⟨z, hz, rfl⟩
      have hpow : p ^ m = p * p ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      exact ⟨by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hz hp_pos, ⟨z, rfl⟩⟩
  have hdiv_sum : ∑ y ∈ (Finset.range (p ^ m)).filter (fun y => p ∣ y),
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)) =
      if p ^ (m - 1) ∣ k then ((p ^ (m - 1) : ℕ) : ℂ) else 0 := by
    rw [hdiv_set, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
    have hpow : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hcongr : ∀ z ∈ Finset.range (p ^ (m - 1)),
        Complex.exp (2 * Real.pi * Complex.I * ((k * (p * z) : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k * z : ℕ) : ℂ) / ((p ^ (m - 1) : ℕ) : ℂ)) := by
      intro z _
      congr 1
      rw [hpow]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hcongr]
    exact sum_exp_two_pi_I_div (p ^ (m - 1)) k (by positivity)
  have hsub : ∑ y ∈ (Finset.range (p ^ m)).filter (fun y => ¬ p ∣ y),
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ m : ℕ) : ℂ)) =
      (if p ^ m ∣ k then ((p ^ m : ℕ) : ℂ) else 0) -
      (if p ^ (m - 1) ∣ k then ((p ^ (m - 1) : ℕ) : ℂ) else 0) := by
    rw [hfull, hdiv_sum] at hsplit
    linear_combination hsplit
  rw [hsub]
  unfold ramanujanPrimePow
  rw [ite_eq_right (by omega : m ≠ 0)]
  by_cases h1 : p ^ m ∣ k
  · have h2 : p ^ (m - 1) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) h1
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
    have hpow : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow]; push_cast; ring
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : p ^ (m - 1) ∣ k
    · rw [ite_eq_left h2, ite_eq_left h2]; push_cast; ring
    · rw [ite_eq_right h2, ite_eq_right h2]; simp

/-- **Circulant eigenvalue identity**: for any prime `p`, `s : ℕ`, `A ⊆ range s`, and `k : ℕ`,
the `k`-th Fourier eigenvalue of `ICG(p^s, {p^i : i ∈ A})` equals `icgEigenvalue p s A k`. -/
theorem circulantEigenvalue_eq_icgEigenvalue {p s : ℕ} (hp : Nat.Prime p) {A : Finset ℕ}
    (hA : A ⊆ Finset.range s) (k : ℕ) :
    ∑ x ∈ icgAdjacencySet p s A,
      Complex.exp (2 * Real.pi * Complex.I * ((k * x : ℕ) : ℂ) / ((p ^ s : ℕ) : ℂ)) =
    (icgEigenvalue p s A k : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hbiUnion : icgAdjacencySet p s A =
      A.biUnion (fun i => (Finset.range (p ^ s)).filter (fun x => Nat.gcd x (p ^ s) = p ^ i)) := by
    ext x
    simp only [icgAdjacencySet, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, i, hi, hgcd⟩
      exact ⟨i, hi, hx, hgcd⟩
    · rintro ⟨i, hi, hx, hgcd⟩
      exact ⟨hx, i, hi, hgcd⟩
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ)
      (fun i => (Finset.range (p ^ s)).filter (fun x => Nat.gcd x (p ^ s) = p ^ i)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi_eq := (Finset.mem_filter.mp hxi).2
    have hj_eq := (Finset.mem_filter.mp hxj).2
    have hpeq : p ^ i = p ^ j := hi_eq.symm.trans hj_eq
    exact hij (Nat.pow_right_injective hp.two_le hpeq)
  rw [hbiUnion, Finset.sum_biUnion hdisj]
  unfold icgEigenvalue
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have his : i < s := Finset.mem_range.mp (hA hi)
  have hset : (Finset.range (p ^ s)).filter (fun x => Nat.gcd x (p ^ s) = p ^ i) =
      ((Finset.range (p ^ (s - i))).filter (fun y => ¬ p ∣ y)).image (fun y => p ^ i * y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have hpow : p ^ s = p ^ i * p ^ (s - i) := by
      rw [← pow_add]; congr 1; omega
    constructor
    · rintro ⟨hx, hgcd⟩
      have hdvd : p ^ i ∣ x := hgcd ▸ Nat.gcd_dvd_left x (p ^ s)
      rcases hdvd with ⟨y, rfl⟩
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [hpow] at hx
        exact Nat.lt_of_mul_lt_mul_left hx
      · intro hp_dvd_y
        rcases hp_dvd_y with ⟨z, rfl⟩
        have h1 : p ^ (i + 1) ∣ p ^ i * (p * z) := ⟨z, by rw [pow_succ]; ring⟩
        have h2 : p ^ (i + 1) ∣ p ^ s := pow_dvd_pow p (by omega)
        have h3 : p ^ (i + 1) ∣ Nat.gcd (p ^ i * (p * z)) (p ^ s) := Nat.dvd_gcd h1 h2
        rw [hgcd] at h3
        have hle := Nat.le_of_dvd (by positivity) h3
        have hlt : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
    · rintro ⟨y, ⟨hy, hndvd⟩, rfl⟩
      refine ⟨by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hy (by positivity), ?_⟩
      rw [hpow, Nat.gcd_mul_left]
      have hcop : Nat.Coprime y (p ^ (s - i)) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (s - i)
      rw [hcop.gcd_eq_one, mul_one]
  rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
  have hpow : p ^ s = p ^ i * p ^ (s - i) := by
    rw [← pow_add]; congr 1; omega
  have hcongr : ∀ y ∈ (Finset.range (p ^ (s - i))).filter (fun y => ¬ p ∣ y),
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * ((p ^ i * y : ℕ) : ℂ)) / (p : ℂ) ^ s) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * y : ℕ) : ℂ) / ((p ^ (s - i) : ℕ) : ℂ)) := by
    intro y _
    congr 1
    have hpowC : (p : ℂ) ^ s = (p : ℂ) ^ i * (p : ℂ) ^ (s - i) := by
      rw [← pow_add]; congr 1; omega
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    rw [hpowC]
    field_simp
  rw [Finset.sum_congr rfl hcongr]
  exact sum_exp_coprime_eq_ramanujan hp (by omega) k

/-! ### 2. Sander–Sander exact energy formula -/

/-- For `u < s`, the subset of `k ∈ range (p^s)` with `v_p(k) = s - 1 - u`,
i.e., `p^(s - 1 - u) ∣ k` and `¬ p^(s - u) ∣ k`. -/
def valLayer (p s u : ℕ) : Finset ℕ :=
  (Finset.range (p ^ s)).filter (fun k => p ^ (s - 1 - u) ∣ k ∧ ¬ p ^ (s - u) ∣ k)

lemma card_valLayer {p s u : ℕ} (hp : Nat.Prime p) (hu : u < s) :
    (valLayer p s u).card = (p - 1) * p ^ u := by
  have hp_pos : 0 < p := hp.pos
  set v := s - 1 - u
  have hv1 : v + 1 = s - u := by omega
  have hpow1 : p ^ s = p ^ v * p ^ (u + 1) := by rw [← pow_add]; congr 1; omega
  have hpow2 : p ^ (u + 1) = p * p ^ u := by rw [pow_succ']
  have hset : valLayer p s u =
      ((Finset.range (p ^ (u + 1))).filter (fun y => ¬ p ∣ y)).image (fun y => p ^ v * y) := by
    ext k
    simp only [valLayer, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, ⟨y, rfl⟩, hndvd⟩
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [hpow1] at hk; exact Nat.lt_of_mul_lt_mul_left hk
      · intro hpy
        rcases hpy with ⟨z, rfl⟩
        apply hndvd
        rw [← hv1, pow_succ]
        exact ⟨z, by ring⟩
    · rintro ⟨y, ⟨hy, hndvd⟩, rfl⟩
      refine ⟨by rw [hpow1]; exact Nat.mul_lt_mul_of_pos_left hy (by positivity), ⟨y, rfl⟩, ?_⟩
      intro hdvd
      rw [← hv1, pow_succ] at hdvd
      rcases hdvd with ⟨z, hz⟩
      have hy_eq : y = p * z := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ v)
        linarith
      exact hndvd ⟨z, hy_eq⟩
  rw [hset,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
  have hdiv : ((Finset.range (p ^ (u + 1))).filter (fun y => p ∣ y)).card = p ^ u := by
    have hdiv_set : (Finset.range (p ^ (u + 1))).filter (fun y => p ∣ y) =
        (Finset.range (p ^ u)).image (fun z => p * z) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hy, ⟨z, rfl⟩⟩
        rw [hpow2] at hy
        exact ⟨z, Nat.lt_of_mul_lt_mul_left hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by rw [hpow2]; exact Nat.mul_lt_mul_of_pos_left hz hp_pos, ⟨z, rfl⟩⟩
    rw [hdiv_set,
      Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h),
      Finset.card_range]
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.range (p ^ (u + 1))) (p := fun y => p ∣ y)
  rw [Finset.card_range, hdiv, hpow2] at htot
  have hp1 : 1 ≤ p := hp.one_le
  have hmul : (p - 1) * p ^ u + p ^ u = p * p ^ u := by
    calc (p - 1) * p ^ u + p ^ u = ((p - 1) + 1) * p ^ u := by ring
      _ = p * p ^ u := by rw [Nat.sub_add_cancel hp1]
  have htot' : p ^ u + ((Finset.range (p ^ (u + 1))).filter (fun y => ¬ p ∣ y)).card =
      (p - 1) * p ^ u + p ^ u := by
    simpa [hmul, hpow2] using htot
  omega

/-- Partition of `range (p^s)` into `{0}` and `valLayer p s u` for `u < s`. -/
lemma range_eq_insert_zero_biUnion_valLayer {p s : ℕ} (hp : Nat.Prime p) :
    Finset.range (p ^ s) = insert 0 ((Finset.range s).biUnion (valLayer p s)) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_biUnion, valLayer, Finset.mem_filter]
  constructor
  · intro hk
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have hne : ¬ p ^ s ∣ k := by
        intro hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
        omega
      -- Let v be the largest exponent < s with p^v ∣ k
      have hex : ∃ v < s, p ^ v ∣ k ∧ ¬ p ^ (v + 1) ∣ k := by
        have hex' : ∀ m, 1 ≤ m → ¬ p ^ m ∣ k → ∃ v < m, p ^ v ∣ k ∧ ¬ p ^ (v + 1) ∣ k := by
          intro m
          induction m with
          | zero => intro h; omega
          | succ m ih =>
            intro _ hndvd
            by_cases hm : p ^ m ∣ k
            · exact ⟨m, by omega, hm, hndvd⟩
            · by_cases hm0 : m = 0
              · subst hm0; simp at hm
              · rcases ih (by omega) hm with ⟨v, hvm, hv1, hv2⟩
                exact ⟨v, by omega, hv1, hv2⟩
        have hs1 : 1 ≤ s := by
          by_contra hs0
          have : s = 0 := by omega
          subst this
          have hk' : k < 1 := by simpa only [pow_zero] using hk
          exact hk0 (Nat.lt_one_iff.mp hk')
        exact hex' s hs1 hne
      rcases hex with ⟨v, hvs, hv1, hv2⟩
      refine ⟨s - 1 - v, by omega, hk, ?_, ?_⟩
      · have heq : s - 1 - (s - 1 - v) = v := by omega
        rwa [heq]
      · have heq : s - (s - 1 - v) = v + 1 := by omega
        rwa [heq]
  · rintro (rfl | ⟨u, _, hk, _, _⟩)
    · exact Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
    · exact hk

lemma abs_icgEigenvalue_zero {p s : ℕ} (hp : Nat.Prime p) {A : Finset ℕ}
    (hA : A ⊆ Finset.range s) :
    |(icgEigenvalue p s A 0 : ℝ)| =
      ∑ i ∈ A, ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) := by
  have heq : (icgEigenvalue p s A 0 : ℝ) =
      ∑ i ∈ A, ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) := by
    unfold icgEigenvalue
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have his : i < s := Finset.mem_range.mp (hA hi)
    unfold ramanujanPrimePow
    rw [ite_eq_right (by omega : s - i ≠ 0), ite_eq_left (dvd_zero _)]
    have hsub : s - i - 1 = s - 1 - i := by omega
    rw [hsub]; push_cast; ring
  rw [heq, abs_of_nonneg]
  apply Finset.sum_nonneg
  intro i _
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  positivity

lemma abs_icgEigenvalue_on_valLayer {p s u k : ℕ} (hp : Nat.Prime p) (hu : u < s)
    {A : Finset ℕ} (hA : A ⊆ Finset.range s) (hk : k ∈ valLayer p s u) :
    |(icgEigenvalue p s A k : ℝ)| =
      if u ∈ A then
        (p : ℝ) ^ (s - 1 - u) - ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)
      else
        ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) := by
  have hk_dvd : p ^ (s - 1 - u) ∣ k := (Finset.mem_filter.mp hk).2.1
  have hk_ndvd : ¬ p ^ (s - u) ∣ k := (Finset.mem_filter.mp hk).2.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hval : (icgEigenvalue p s A k : ℝ) =
      (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) -
      if u ∈ A then (p : ℝ) ^ (s - 1 - u) else 0 := by
    unfold icgEigenvalue
    push_cast
    have hterm : ∀ i ∈ A, (ramanujanPrimePow p (s - i) k : ℝ) =
        (if u < i then ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) else 0) -
        (if i = u then (p : ℝ) ^ (s - 1 - u) else 0) := by
      intro i hi
      have his : i < s := Finset.mem_range.mp (hA hi)
      unfold ramanujanPrimePow
      rw [ite_eq_right (by omega : s - i ≠ 0)]
      by_cases hgt : u < i
      · have hdvd : p ^ (s - i) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hk_dvd
        rw [ite_eq_left hdvd, ite_eq_left hgt, ite_eq_right (by omega : i ≠ u)]
        have hsub : s - i - 1 = s - 1 - i := by omega
        rw [hsub]; push_cast; ring
      · by_cases heq : i = u
        · subst heq
          have hsub : s - i - 1 = s - 1 - i := by omega
          rw [ite_eq_right hk_ndvd, hsub, ite_eq_left hk_dvd, ite_eq_right (by omega : ¬ i < i),
            ite_eq_left rfl]
          push_cast; ring
        · have hlt : i < u := by omega
          have hnd1 : ¬ p ^ (s - i) ∣ k := fun h =>
            hk_ndvd (dvd_trans (pow_dvd_pow p (by omega)) h)
          have hnd2 : ¬ p ^ (s - i - 1) ∣ k := fun h =>
            hk_ndvd (dvd_trans (pow_dvd_pow p (by omega)) h)
          rw [ite_eq_right hnd1, ite_eq_right hnd2, ite_eq_right hgt, ite_eq_right heq]
          simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1
    by_cases huA : u ∈ A
    · rw [ite_eq_left huA, Finset.sum_ite_eq' A u]
      simp [huA]
    · rw [ite_eq_right huA]
      apply Finset.sum_eq_zero
      intro i hi
      rw [ite_eq_right (fun (h : i = u) => huA (h ▸ hi))]
  rw [hval]
  by_cases huA : u ∈ A
  · rw [ite_eq_left huA, ite_eq_left huA]
    -- Show ∑_{i ∈ A, i > u} (p - 1) * p^(s - 1 - i) ≤ p^(s - 1 - u)
    have hbound : ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) ≤
        (p : ℝ) ^ (s - 1 - u) := by
      have hsub : A.filter (u < ·) ⊆ (Finset.range s).filter (u < ·) :=
        Finset.filter_subset_filter _ hA
      calc ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)
          ≤ ∑ i ∈ (Finset.range s).filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro i _ _
            have hp0 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
            exact mul_nonneg hp0 (by positivity)
        _ = ∑ j ∈ Finset.range (s - 1 - u), ((p : ℝ) - 1) * (p : ℝ) ^ j := by
            apply Finset.sum_bij (fun i _ => s - 1 - i)
            · intro i hi
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have h2 := (Finset.mem_filter.mp hi).2
              exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb hab
              have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
              have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
              omega
            · intro j hj
              have hj' := Finset.mem_range.mp hj
              refine ⟨s - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
                by omega⟩
            · intro i _; rfl
        _ = (p : ℝ) ^ (s - 1 - u) - 1 := by
            rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
        _ ≤ (p : ℝ) ^ (s - 1 - u) := by linarith
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [ite_eq_right huA, ite_eq_right huA, sub_zero, abs_of_nonneg]
    apply Finset.sum_nonneg
    intro i _
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    positivity

/-- The exact energy formula of Sander and Sander (2011, Theorem 2.1 and equation (9)).
For every prime `p`, every `s : ℕ`, and every `A ⊆ range s`,
`E(p^s, {p^i : i ∈ A}) = 2 * (p - 1) * p^(s - 1) * (|A| - (p - 1) * H(p, A))`.
The Lean identity extends the positive-exponent, nonempty-divisor-set formula to `s = 0`
and to the empty divisor set, using the same explicit Fourier energy. -/
theorem sander_sander_energy {p s : ℕ} (hp : Nat.Prime p) {A : Finset ℕ}
    (hA : A ⊆ Finset.range s) :
    icgEnergy p s A =
      2 * ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1) * ((A.card : ℝ) - ((p : ℝ) - 1) * H (p : ℝ) A) := by
  by_cases hs : s = 0
  · subst hs
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    subst hA0
    simp [icgEnergy, icgEigenvalue, H]
  have hs1 : 1 ≤ s := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  unfold icgEnergy
  rw [range_eq_insert_zero_biUnion_valLayer hp]
  have hzero_not_mem : (0 : ℕ) ∉ (Finset.range s).biUnion (valLayer p s) := by
    simp only [Finset.mem_biUnion, valLayer, Finset.mem_filter, not_exists, not_and]
    intro u _ _ _ hndvd
    exact hndvd (dvd_zero _)
  have hdisj : Set.PairwiseDisjoint (Finset.range s : Set ℕ) (valLayer p s) := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hku hkv
    have hu' := Finset.mem_range.mp hu
    have hv' := Finset.mem_range.mp hv
    have hku1 := (Finset.mem_filter.mp hku).2.1
    have hku2 := (Finset.mem_filter.mp hku).2.2
    have hkv1 := (Finset.mem_filter.mp hkv).2.1
    have hkv2 := (Finset.mem_filter.mp hkv).2.2
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hkv2 (dvd_trans (pow_dvd_pow p (by omega)) hku1)
    · exact hku2 (dvd_trans (pow_dvd_pow p (by omega)) hkv1)
  rw [Finset.sum_insert hzero_not_mem, Finset.sum_biUnion hdisj, abs_icgEigenvalue_zero hp hA]
  -- Evaluate each layer sum
  have hlayer : ∀ u ∈ Finset.range s,
      ∑ k ∈ valLayer p s u, |(icgEigenvalue p s A k : ℝ)| =
      (((p : ℝ) - 1) * (p : ℝ) ^ u) *
        (if u ∈ A then
          (p : ℝ) ^ (s - 1 - u) - ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)
        else
          ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [Finset.sum_congr rfl (fun k hk => abs_icgEigenvalue_on_valLayer hp hu' hA hk)]
    rw [Finset.sum_const, nsmul_eq_mul, card_valLayer hp hu']
    have hp1 : 1 ≤ p := hp.one_le
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_pow]
  rw [Finset.sum_congr rfl hlayer]
  -- Rewrite the if-then-else as: (+ tail) + (if u ∈ A then p^(s-1-u) - 2 * tail else 0)
  have hrew : ∀ u ∈ Finset.range s,
      (((p : ℝ) - 1) * (p : ℝ) ^ u) *
        (if u ∈ A then
          (p : ℝ) ^ (s - 1 - u) - ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)
        else
          ∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) =
      (((p : ℝ) - 1) * (p : ℝ) ^ u) *
        (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) +
      if u ∈ A then
        ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1) -
        2 * (((p : ℝ) - 1) * (p : ℝ) ^ u) *
          (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))
      else 0 := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    have hpow : (p : ℝ) ^ u * (p : ℝ) ^ (s - 1 - u) = (p : ℝ) ^ (s - 1) := by
      rw [← pow_add]; congr 1; omega
    split_ifs
    · linear_combination ((p : ℝ) - 1) * hpow
    · ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  -- Part 1: λ_0 + ∑_{u < s} (p-1) p^u ∑_{i ∈ A, u < i} (p-1) p^(s-1-i) = |A| (p-1) p^(s-1)
  have hpart1 :
      (∑ i ∈ A, ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) +
      (∑ u ∈ Finset.range s, (((p : ℝ) - 1) * (p : ℝ) ^ u) *
        (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))) =
      (A.card : ℝ) * (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1)) := by
    have hswap :
        ∑ u ∈ Finset.range s, (((p : ℝ) - 1) * (p : ℝ) ^ u) *
          (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)) =
        ∑ i ∈ A, ((∑ u ∈ Finset.range i, ((p : ℝ) - 1) * (p : ℝ) ^ u) *
          (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))) := by
      calc ∑ u ∈ Finset.range s, (((p : ℝ) - 1) * (p : ℝ) ^ u) *
              (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))
          = ∑ u ∈ Finset.range s, ∑ i ∈ A,
              if u < i then (((p : ℝ) - 1) * (p : ℝ) ^ u) * (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))
              else 0 := by
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = ∑ i ∈ A, ∑ u ∈ Finset.range s,
              if u < i then (((p : ℝ) - 1) * (p : ℝ) ^ u) * (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))
              else 0 := Finset.sum_comm
        _ = ∑ i ∈ A, ((∑ u ∈ Finset.range i, ((p : ℝ) - 1) * (p : ℝ) ^ u) *
              (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))) := by
            apply Finset.sum_congr rfl; intro i hi
            have his : i < s := Finset.mem_range.mp (hA hi)
            rw [← Finset.sum_filter, Finset.sum_mul]
            have hfilt : (Finset.range s).filter (· < i) = Finset.range i := by
              ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt]
    rw [hswap, ← Finset.sum_add_distrib]
    calc ∑ i ∈ A, (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i) +
            (∑ u ∈ Finset.range i, ((p : ℝ) - 1) * (p : ℝ) ^ u) *
              (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i)))
        = ∑ i ∈ A, (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1)) := by
          apply Finset.sum_congr rfl; intro i hi
          have his : i < s := Finset.mem_range.mp (hA hi)
          have hgeom : ∑ u ∈ Finset.range i, ((p : ℝ) - 1) * (p : ℝ) ^ u = (p : ℝ) ^ i - 1 := by
            rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
          have hpow : (p : ℝ) ^ i * (p : ℝ) ^ (s - 1 - i) = (p : ℝ) ^ (s - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hgeom]
          linear_combination ((p : ℝ) - 1) * hpow
      _ = (A.card : ℝ) * (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Part 2: ∑_{u ∈ A} ((p-1) p^(s-1) - 2 (p-1)^2 p^(s-1) ∑_{i ∈ A, u < i} 1/p^(i-u))
  have hpart2 :
      (∑ u ∈ Finset.range s,
        if u ∈ A then
          ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1) -
          2 * (((p : ℝ) - 1) * (p : ℝ) ^ u) *
            (∑ i ∈ A.filter (u < ·), ((p : ℝ) - 1) * (p : ℝ) ^ (s - 1 - i))
        else 0) =
      (A.card : ℝ) * (((p : ℝ) - 1) * (p : ℝ) ^ (s - 1)) -
      2 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (s - 1) * H (p : ℝ) A := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range s).filter (· ∈ A) = A := Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr hA)
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hui : u < i := (Finset.mem_filter.mp hi).2
    have his : i < s := Finset.mem_range.mp (hA hiA)
    have hpow : (p : ℝ) ^ u * (p : ℝ) ^ (s - 1 - i) * (p : ℝ) ^ (i - u) = (p : ℝ) ^ (s - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpiu : (p : ℝ) ^ (i - u) ≠ 0 := pow_ne_zero _ hp_ne
    field_simp
    rw [← hpow]
    ring
  rw [← add_assoc, hpart1, hpart2]
  ring

/-! ### 3. Classification of energy-maximal divisor sets of fixed cardinality -/

/-- **Complete classification of energy-maximal integral circulant graphs of prime-power order
and fixed divisor-set cardinality** (resolving the fixed-cardinality prime-power problem of
Sander & Sander 2012 for all primes `p`, including `p = 2`, and all `2 ≤ r ≤ s`):
For `A ∈ Admissible s r`, `E(p^s, {p^i : i ∈ A})` is maximal if and only if
`A = AStar s r` or `A = R s (AStar s r)`. -/
theorem icgEnergy_maximizers {p s r : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r) (hrs : r ≤ s)
    {A : Finset ℕ} (hA : Admissible s r A) :
    (∀ B : Finset ℕ, Admissible s r B → icgEnergy p s B ≤ icgEnergy p s A) ↔
    (A = AStar s r ∨ A = R s (AStar s r)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < 2 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (s - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) := by linarith
    positivity
  have hequiv :
      (∀ B : Finset ℕ, Admissible s r B → icgEnergy p s B ≤ icgEnergy p s A) ↔
      (∀ B : Finset ℕ, Admissible s r B → H (p : ℝ) A ≤ H (p : ℝ) B) := by
    constructor <;> intro h B hB
    · have hle := h B hB
      rw [sander_sander_energy hp hB.1, sander_sander_energy hp hA.1, hB.2, hA.2] at hle
      have hdiff : 0 ≤ 2 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (s - 1) * (H (p : ℝ) B - H (p : ℝ) A) := by
        linarith
      have hsub : 0 ≤ H (p : ℝ) B - H (p : ℝ) A := nonneg_of_mul_nonneg_right hdiff hpos
      linarith
    · have hle := h B hB
      rw [sander_sander_energy hp hB.1, sander_sander_energy hp hA.1, hB.2, hA.2]
      have hmul : 0 ≤ 2 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (s - 1) * (H (p : ℝ) B - H (p : ℝ) A) :=
        mul_nonneg (le_of_lt hpos) (by linarith)
      linarith
  rw [hequiv]
  exact theorem_T1 hr hrs hp2 hA

/-- Uniqueness of the energy-maximal divisor set when `gcd(s, r - 1) = 1`. -/
theorem icgEnergy_maximizer_unique {p s r : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r) (hrs : r ≤ s)
    (hgcd : Nat.gcd s (r - 1) = 1) {A : Finset ℕ} (hA : Admissible s r A) :
    (∀ B : Finset ℕ, Admissible s r B → icgEnergy p s B ≤ icgEnergy p s A) ↔
    A = AStar s r := by
  rw [icgEnergy_maximizers hp hr hrs hA]
  have hsym := (AStar_eq_R_iff hr hrs).mpr hgcd
  rw [← hsym, or_self]

end SturmianEnergy
