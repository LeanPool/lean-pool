/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Perfect powers and the series `∑ 1/(m − 1) = 1`

A perfect power is a natural number `aᵇ` with `a, b ≥ 2`. Every `m ≥ 2` is `nᵉ` for a unique base
`n ≥ 2` that is not a perfect power and a unique exponent `e ≥ 1`. Summing `1/(m − 1)` over the
perfect powers, each counted once, gives `1`: writing `1/(m − 1) = ∑_{k ≥ 1} m^{-k}` turns the
sum into `∑_{a ≥ 2} ∑_{j ≥ 2} a^{-j}`, through the bijection `(a, j) ↦ (m, k)` with
`m^k = a^j`, and that double series telescopes to `∑_{a ≥ 2} 1/(a(a − 1)) = 1`.

## Main definitions

* `Nat.IsPerfectPower m`: `m = aᵇ` for some `a, b ≥ 2`.

## Main statements

* `Nat.exists_pow_eq_of_not_isPerfectPower`: every `m ≥ 2` is `nᵉ` with `n ≥ 2` not a perfect
  power and `e ≥ 1`.
* `Nat.eq_of_pow_eq_pow_of_not_isPerfectPower`: such a representation is unique.
* `Nat.hasSum_one_div_sub_one_isPerfectPower`: `∑ 1/(m − 1)` over the perfect powers is `1`.
-/

public section

open Filter Topology Finset

namespace Nat

/-- A perfect power: a natural number `aᵇ` with `a, b ≥ 2`. -/
def IsPerfectPower (m : ℕ) : Prop :=
  ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a ^ b = m

theorem isPerfectPower_pow {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : IsPerfectPower (a ^ b) :=
  ⟨a, b, ha, hb, rfl⟩

theorem IsPerfectPower.two_le {m : ℕ} (h : IsPerfectPower m) : 2 ≤ m := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ha.trans (le_self_pow (by omega) (by omega))

theorem exists_pow_eq_of_not_isPerfectPower (m : ℕ) (hm : 2 ≤ m) :
    ∃ n e, 2 ≤ n ∧ ¬IsPerfectPower n ∧ 1 ≤ e ∧ n ^ e = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hp : IsPerfectPower m
    · obtain ⟨a, b, ha, hb, rfl⟩ := hp
      have hlt : a < a ^ b := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ b := pow_lt_pow_right₀ (by omega) (by omega)
      obtain ⟨n, e, hn, hnp, he, rfl⟩ := ih a hlt ha
      exact ⟨n, e * b, hn, hnp, Nat.mul_pos he (by omega), pow_mul n e b⟩
    · exact ⟨m, 1, hm, hp, le_rfl, pow_one m⟩

theorem eq_of_pow_eq_pow_of_not_isPerfectPower {n n' e e' : ℕ} (hn : 2 ≤ n)
    (hp : ¬IsPerfectPower n) (hp' : ¬IsPerfectPower n') (he : 1 ≤ e) (he' : 1 ≤ e')
    (h : n ^ e = n' ^ e') : n = n' ∧ e = e' := by
  obtain ⟨c, hc, hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg : 0 < Nat.gcd e e' := Nat.gcd_pos_of_pos_left _ he
  have h1 : 1 ≤ e' / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd he' (Nat.gcd_dvd_right e e')) hg
  have h2 : 1 ≤ e / Nat.gcd e e' := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left e e')) hg
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have : c ^ (e' / Nat.gcd e e') ≤ 1 := pow_le_one₀ (Nat.zero_le c) (by omega)
    omega
  have k1 : e' / Nat.gcd e e' = 1 := by
    by_contra hk
    exact hp (by rw [hc]; exact isPerfectPower_pow hc2 (by omega))
  have k2 : e / Nat.gcd e e' = 1 := by
    by_contra hk
    exact hp' (by rw [hc']; exact isPerfectPower_pow hc2 (by omega))
  rw [k1, pow_one] at hc
  rw [k2, pow_one] at hc'
  have hnn : n = n' := hc.trans hc'.symm
  subst hnn
  exact ⟨rfl, Nat.pow_right_injective hn h⟩

private theorem hasSum_inv_pow_succ {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ ↦ 1 / x ^ (k + 1)) (1 / (x - 1)) := by
  have hx0' : 0 < x := by linarith
  have hx0 : x ≠ 0 := hx0'.ne'
  have hx1 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  have h := (hasSum_geometric_of_lt_one (r := 1 / x) (one_div_nonneg.mpr hx0'.le)
    ((div_lt_one hx0').mpr hx)).mul_left (1 / x)
  convert h using 1
  · funext k
    ring
  · field_simp

private theorem hasSum_telescope {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i = g i - g (i + 1)) (hg : Tendsto g atTop (𝓝 0)) : HasSum f (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf]
  have e : (fun n ↦ ∑ i ∈ range n, f i) = fun n ↦ g 0 - g n := by
    funext n
    rw [sum_congr rfl fun i _ ↦ h i, sum_range_sub']
  rw [e]
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ g 0) atTop (𝓝 (g 0))).sub hg

private theorem hasSum_one_div_mul_succ :
    HasSum (fun a : ℕ ↦ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1))) 1 := by
  have hf : ∀ a : ℕ, 0 ≤ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)) := fun a ↦ by positivity
  have he : ∀ a : ℕ, 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)) =
      1 / ((a : ℝ) + 1) - 1 / (((a + 1 : ℕ) : ℝ) + 1) := fun a ↦ by
    push_cast
    field_simp
    ring
  have h := hasSum_telescope (f := fun a : ℕ ↦ 1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1)))
    (g := fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) hf he tendsto_one_div_add_atTop_nhds_zero_nat
  convert h using 1
  norm_num

private noncomputable def rootOf (a : ℕ) : ℕ :=
  (exists_pow_eq_of_not_isPerfectPower (a + 2) (by omega)).choose

private noncomputable def expOf (a : ℕ) : ℕ :=
  (exists_pow_eq_of_not_isPerfectPower (a + 2) (by omega)).choose_spec.choose

private theorem rootOf_spec (a : ℕ) :
    2 ≤ rootOf a ∧ ¬IsPerfectPower (rootOf a) ∧ 1 ≤ expOf a ∧ rootOf a ^ expOf a = a + 2 :=
  (exists_pow_eq_of_not_isPerfectPower (a + 2) (by omega)).choose_spec.choose_spec

/-- `(a, j) ↦ (m, k)` with `m^(k+1) = (a + 2)^(j+2)`: if `a + 2 = nᵉ`, then `m = n^(j+2)` and
`k + 1 = e`. -/
private noncomputable def pairMap (x : ℕ × ℕ) : {m : ℕ // IsPerfectPower m} × ℕ :=
  (⟨rootOf x.1 ^ (x.2 + 2), isPerfectPower_pow (rootOf_spec x.1).1 (by omega)⟩, expOf x.1 - 1)

private theorem pairMap_pow (x : ℕ × ℕ) :
    ((pairMap x).1 : ℕ) ^ ((pairMap x).2 + 1) = (x.1 + 2) ^ (x.2 + 2) := by
  obtain ⟨_, _, he, hpow⟩ := rootOf_spec x.1
  change (rootOf x.1 ^ (x.2 + 2)) ^ (expOf x.1 - 1 + 1) = (x.1 + 2) ^ (x.2 + 2)
  rw [Nat.sub_add_cancel he, ← pow_mul, mul_comm, pow_mul, hpow]

private theorem pairMap_injective : Function.Injective pairMap := by
  rintro ⟨a, j⟩ ⟨a', j'⟩ hx
  obtain ⟨hn, hp, he, hpow⟩ := rootOf_spec a
  obtain ⟨_, hp', he', hpow'⟩ := rootOf_spec a'
  have h1 : rootOf a ^ (j + 2) = rootOf a' ^ (j' + 2) :=
    congrArg Subtype.val (congrArg Prod.fst hx)
  have h2 : expOf a - 1 = expOf a' - 1 := congrArg Prod.snd hx
  obtain ⟨hr, hj⟩ := eq_of_pow_eq_pow_of_not_isPerfectPower hn hp hp' (by omega) (by omega) h1
  have hexp : expOf a = expOf a' := by omega
  have ha : a + 2 = a' + 2 := by rw [← hpow, ← hpow', hr, hexp]
  simp only [Prod.mk.injEq]
  omega

private theorem pairMap_surjective : Function.Surjective pairMap := by
  rintro ⟨⟨m, hm⟩, k⟩
  obtain ⟨n, t, hn, hnp, ht, hnt⟩ := exists_pow_eq_of_not_isPerfectPower m hm.two_le
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t = 1 := by omega
    subst this
    rw [pow_one] at hnt
    exact hnp (by rw [hnt]; exact hm)
  have hnk : 2 ≤ n ^ (k + 1) := hn.trans (le_self_pow (by omega) (by omega))
  refine ⟨(n ^ (k + 1) - 2, t - 2), ?_⟩
  obtain ⟨hr, hp, he, hpow⟩ := rootOf_spec (n ^ (k + 1) - 2)
  rw [Nat.sub_add_cancel hnk] at hpow
  obtain ⟨hrn, hek⟩ := eq_of_pow_eq_pow_of_not_isPerfectPower hr hp hnp he (by omega) hpow
  refine Prod.ext (Subtype.ext ?_) ?_
  · change rootOf (n ^ (k + 1) - 2) ^ (t - 2 + 2) = m
    rw [hrn, Nat.sub_add_cancel ht2, hnt]
  · change expOf (n ^ (k + 1) - 2) - 1 = k
    omega

theorem hasSum_one_div_sub_one_isPerfectPower :
    HasSum (fun m : {m : ℕ // IsPerfectPower m} ↦ 1 / (((m : ℕ) : ℝ) - 1)) 1 := by
  have hA : ∀ a : ℕ, HasSum (fun j : ℕ ↦ 1 / ((a + 2 : ℕ) : ℝ) ^ (j + 2))
      (1 / ((a : ℝ) + 2) * (1 / ((a : ℝ) + 1))) := by
    intro a
    have h := (hasSum_inv_pow_succ (x := ((a + 2 : ℕ) : ℝ)) (by norm_cast; omega)).mul_left
      (1 / ((a + 2 : ℕ) : ℝ))
    convert h using 1
    · funext j
      ring
    · push_cast
      ring
  have hG : Summable (fun x : ℕ × ℕ ↦ 1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨fun a ↦ (hA a).summable, ?_⟩
    convert hasSum_one_div_mul_succ.summable using 1
    funext a
    exact (hA a).tsum_eq
  have hG1 : HasSum (fun x : ℕ × ℕ ↦ 1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)) 1 := by
    have h := hG.hasSum.prod_fiberwise hA
    convert hG.hasSum using 1
    exact (h.unique hasSum_one_div_mul_succ).symm
  let e := Equiv.ofBijective pairMap ⟨pairMap_injective, pairMap_surjective⟩
  have hH : HasSum (fun y : {m : ℕ // IsPerfectPower m} × ℕ ↦ 1 / ((y.1 : ℕ) : ℝ) ^ (y.2 + 1))
      1 := by
    rw [← e.hasSum_iff]
    convert hG1 using 1
    funext x
    change 1 / (((pairMap x).1 : ℕ) : ℝ) ^ ((pairMap x).2 + 1) =
      1 / ((x.1 + 2 : ℕ) : ℝ) ^ (x.2 + 2)
    rw [← Nat.cast_pow, ← Nat.cast_pow, pairMap_pow]
  exact hH.prod_fiberwise fun m ↦ hasSum_inv_pow_succ (x := ((m : ℕ) : ℝ))
    (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two m.2.two_le)

end Nat
