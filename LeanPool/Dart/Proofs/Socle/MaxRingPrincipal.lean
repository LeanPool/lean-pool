/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Max rings and principal one-sided ideals: Tuganbaev, Proposition 26.13

A **left max ring** is a ring over which every nonzero left module has a maximal submodule
(DART `PROP_000148`, stated on the right there; this repo is left-handed).  Tuganbaev,
*Rings Close to Regular*, Proposition 26.13 (p. 218), says that a right max ring which

1. is a prime right Goldie ring whose ideals are principal as right ideals is **simple**; and
2. is a principal right ideal domain is **simple**.

This file proves the mirror image of both, and in a form strictly stronger than the source:
`isSimpleRing_of_prime` needs only *prime* + *ACC on left ideals* + *every **two-sided** ideal is
principal as a left ideal* + *left max*.  The domain statement `isSimpleRing` — which is DART's
`LOG_000392` — is a corollary of it, and the prime statement is a rule DaRT does not state
    (`DartLean/Slop/RingTheorems/T100042.lean`).

## Strengthening of the source

* Tuganbaev assumes *prime right Goldie*.  The proof below uses only primeness together with the
  ascending chain condition on left annihilators (`IsNoetherianRing` is convenient, and is what
  the DaRT-shaped rule has on hand anyway); **finite uniform dimension is never used**, so the
  Goldie hypothesis can be dropped.
* Tuganbaev assumes *every ideal is a principal right ideal*.  Only the **two-sided** ideals need
  to be principal as one-sided ideals; nothing is asked of the one-sided ideals.
* Tuganbaev's proof embeds `R` into its classical quotient ring `Q` via Goldie's theorem and
  works inside `⋃ₙ d⁻ⁿ R ⊆ Q`.  The proof below goes through a colimit instead and needs
  neither Goldie's theorem, nor the Ore condition, nor any ring of fractions.

## The proof, and how it is arranged here

Fix a nonzero two-sided ideal `D` and write it as `D = R d`.  The module `⋃ₙ R d⁻ⁿ` that
Tuganbaev builds inside `Q` is, intrinsically, the direct limit of

  `R --·d--> R --·d--> R --·d--> ⋯`

(right multiplication by `d` is a homomorphism of **left** `R`-modules), and every step of the
argument is a statement about that colimit.  Writing `uₙ` for the image of `1 : R` from the `n`-th
copy (morally `d⁻ⁿ`):

* `d • uₙ₊₁ = uₙ`  (`Colim.smul_gen_succ`);
* every element of the colimit is `x • uₙ`  (`Colim.exists_gen`);
* each structure map into the colimit is injective when `d ≠ 0` (`Colim.of_injective` for a
  domain, `Colim.of_injective_of_prime` in general).

If `R • u₀` is everything then `u₁ = x • u₀` forces `x * d = 1`, so `D = ⊤`.  Otherwise the
quotient `V` by `R • u₀` is a nonzero left module, so by the max hypothesis it has a maximal
submodule `P`.  Let `n` be least with `vₙ ∉ P` (it exists because the `R • vₙ` exhaust `V`, and
`n ≠ 0` because `v₀ = 0`).  Maximality writes `vₙ₊₁ = a • vₙ + p` with `p ∈ P`; multiplying by
`d` and using `d * a = b * d` — which holds because `d * a ∈ D = R d` — gives
`vₙ = b • vₙ₋₁ + d • p ∈ P`, a contradiction.

The one place where the domain hypothesis was genuinely used is the injectivity of the structure
maps, i.e. `x * d ^ k = 0 → x = 0`.  In the prime case this is `pow_cancel`, whose content is
`lann_eq_zero`: the right annihilator `r(d)` is zero for free (`rann_eq_zero`, from primeness and
two-sidedness of `R d`), and for the left annihilator one uses that the chain
`l(d) ⊆ l(d²) ⊆ ⋯` stabilizes at some `N ≥ 1`, whence `l(d^N) ⊓ R d^N = ⊥`; but `R d^N` is a
nonzero two-sided ideal of a prime ring, hence an *essential* left ideal, so `l(d^N) = ⊥`.  (The
essentiality step is inlined as three lines of `lann_eq_zero` rather than imported from
`DartLean/Slop/ChainConditions/Goldie.lean`, to keep this file off the whole
    Goldie/uniform-dimension stack.)

## Main results

* `DartLean.MaxRingPrincipal.eq_top_of_ne_bot_of_prime` — the ideal-theoretic core, for a prime
  ring with ACC on left ideals whose two-sided ideals are principal as left ideals;
* `DartLean.MaxRingPrincipal.isSimpleRing_of_prime` — the strengthened Proposition 26.13(1),
  left-handed: such a ring which is a left max ring is simple;
* `DartLean.MaxRingPrincipal.eq_top_of_ne_bot` / `DartLean.MaxRingPrincipal.isSimpleRing` — the
  domain corollaries, i.e. Proposition 26.13(2) = DART `LOG_000392`.
-/

@[expose] public section



universe u

namespace DartLean

namespace MaxRingPrincipal

variable {R : Type u} [Ring R]

/-! ### The colimit `⋃ₙ R d⁻ⁿ` -/

/-- The directed system `R --·d--> R --·d--> ⋯` indexed by `ℕ`: the map from stage `i` to
stage `j ≥ i` is right multiplication by `d ^ (j - i)`. -/
def sysMap (d : R) (i j : ℕ) (_ : i ≤ j) : R →ₗ[R] R := LinearMap.mulRight R (d ^ (j - i))

@[simp] theorem sysMap_apply (d : R) (i j : ℕ) (h : i ≤ j) (x : R) :
    sysMap d i j h x = x * d ^ (j - i) := rfl

instance directedSystem (d : R) :
    DirectedSystem (fun _ : ℕ => R) (fun i j h => ⇑(sysMap d i j h)) where
  map_self := by intro i x; simp
  map_map := by
    intro k j i hij hjk x
    simp only [sysMap_apply, mul_assoc, ← pow_add]
    congr 2
    omega

/-- The colimit `⋃ₙ R d⁻ⁿ`, realized as `lim→ (R --·d--> R --·d--> ⋯)`. -/
abbrev Colim (d : R) : Type u := Module.DirectLimit (fun _ : ℕ => R) (sysMap d)

namespace Colim

/-- The structure map from the `n`-th stage. -/
noncomputable abbrev of (d : R) (n : ℕ) : R →ₗ[R] Colim d :=
  Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (sysMap d) n

/-- The image of `1 : R` from the `n`-th stage — morally `d⁻ⁿ`. -/
noncomputable def gen (d : R) (n : ℕ) : Colim d := of d n 1

theorem smul_gen (d : R) (n : ℕ) (x : R) : x • gen d n = of d n x := by
  rw [gen, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- `d • d⁻⁽ⁿ⁺¹⁾ = d⁻ⁿ`. -/
theorem smul_gen_succ (d : R) (n : ℕ) : d • gen d (n + 1) = gen d n := by
  rw [smul_gen]
  have h : sysMap d n (n + 1) (Nat.le_succ n) 1 = d := by simp
  calc of d (n + 1) d = of d (n + 1) (sysMap d n (n + 1) (Nat.le_succ n) 1) := by rw [h]
    _ = gen d n := Module.DirectLimit.of_f

/-- Every element of the colimit is `x • d⁻ⁿ` for some `n` and some `x : R`. -/
theorem exists_gen (d : R) (z : Colim d) : ∃ (n : ℕ) (x : R), x • gen d n = z := by
  obtain ⟨n, x, hx⟩ := Module.DirectLimit.exists_of z
  exact ⟨n, x, by rw [smul_gen]; exact hx⟩

/-- The structure maps are injective as soon as `d ≠ 0` (in a domain right multiplication by
`d ^ k` is injective, and two elements identified in the colimit are already identified at some
finite stage). -/
theorem of_injective [IsDomain R] {d : R} (hd : d ≠ 0) (n : ℕ) :
    Function.Injective (of d n) := by
  intro x y h
  obtain ⟨j, hnj, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  simp only [sysMap_apply] at hj
  exact mul_right_cancel₀ (pow_ne_zero _ hd) hj

end Colim

/-! ### Annihilators of a generator of a two-sided ideal in a prime ring

Throughout this section `d : R` generates a two-sided ideal as a left ideal.  That hypothesis is
used only through its elementwise shape `hnorm : ∀ a, ∃ b, d * a = b * d` ("`d` normalizes"),
which is exactly `d * a ∈ R d`. -/

/-- The **right** annihilator of `d` vanishes, when `R d` is two-sided and `R` is prime.  This
needs no chain condition: `d * x = 0` makes `d * r * x = 0` for every `r`, by `d * r = b * d`. -/
theorem rann_eq_zero (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {d : R} (hd0 : d ≠ 0) (hnorm : ∀ a : R, ∃ b : R, d * a = b * d)
    {x : R} (hx : d * x = 0) : x = 0 := by
  rcases hprime d x (fun r => by
    obtain ⟨b, hb⟩ := hnorm r
    rw [hb, mul_assoc, hx, mul_zero]) with h | h
  · exact absurd h hd0
  · exact h

theorem pow_ne_zero_of_prime (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {d : R} (hd0 : d ≠ 0) (hnorm : ∀ a : R, ∃ b : R, d * a = b * d) (n : ℕ) : d ^ n ≠ 0 := by
  induction n with
  | zero =>
    have : Nontrivial R := nontrivial_of_ne d 0 hd0
    simp
  | succ k ih =>
    intro h
    exact ih (rann_eq_zero hprime hd0 hnorm (by rw [← pow_succ']; exact h))

/-- `d ^ n` normalizes as soon as `d` does. -/
theorem hnorm_pow {d : R} (hnorm : ∀ a : R, ∃ b : R, d * a = b * d) :
    ∀ (n : ℕ) (a : R), ∃ b : R, d ^ n * a = b * d ^ n := by
  intro n
  induction n with
  | zero => intro a; exact ⟨a, by simp⟩
  | succ k ih =>
    intro a
    obtain ⟨b, hb⟩ := ih a
    obtain ⟨c, hc⟩ := hnorm b
    refine ⟨c, ?_⟩
    calc d ^ (k + 1) * a = d * (d ^ k * a) := by rw [pow_succ', mul_assoc]
      _ = d * (b * d ^ k) := by rw [hb]
      _ = (d * b) * d ^ k := by rw [mul_assoc]
      _ = (c * d) * d ^ k := by rw [hc]
      _ = c * d ^ (k + 1) := by rw [mul_assoc, ← pow_succ']

/-- The left ideal `R d ^ n` is two-sided when `R d` is. -/
theorem span_pow_right_mul {d : R} (hnorm : ∀ a : R, ∃ b : R, d * a = b * d) (n : ℕ)
    {a : R} (ha : a ∈ Submodule.span R {d ^ n}) (r : R) : a * r ∈ Submodule.span R {d ^ n} := by
  rw [Submodule.mem_span_singleton] at ha ⊢
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨b, hb⟩ := hnorm_pow hnorm n r
  exact ⟨t * b, by simp only [smul_eq_mul, mul_assoc, ← hb]⟩

/-- **The left annihilator of `d` vanishes**, for `d` a generator of a nonzero two-sided ideal
`R d` of a prime ring with ACC on left ideals.  No Goldie theory and no uniform dimension is
used: the ascending chain `l(d) ⊆ l(d²) ⊆ ⋯` stabilizes at some `N ≥ 1`, which makes
`l(d^N) ⊓ R d^N = ⊥`, and `R d^N` is a nonzero two-sided ideal of a prime ring, hence an
essential left ideal. -/
theorem lann_eq_zero [IsNoetherianRing R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {d : R} (hd0 : d ≠ 0) (hnorm : ∀ a : R, ∃ b : R, d * a = b * d)
    {z : R} (hz : z * d = 0) : z = 0 := by
  classical
  have hmono : Monotone (fun n : ℕ => leftAnnihilator ({d ^ n} : Set R)) := by
    intro m n hmn x hx
    simp only [mem_leftAnnihilator_singleton] at hx ⊢
    have hsplit : d ^ n = d ^ m * d ^ (n - m) := by rw [← pow_add]; congr 1; omega
    rw [hsplit, ← mul_assoc, hx, zero_mul]
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance
    ⟨_, hmono⟩
  set N := n + 1 with hN
  have hstab : leftAnnihilator ({d ^ (N + N)} : Set R) = leftAnnihilator ({d ^ N} : Set R) :=
    (hn (N + N) (by omega)).symm.trans (hn N (by omega))
  -- Stabilization at `N` gives `l(d^N) ⊓ R d^N = ⊥`.
  have hinf : leftAnnihilator ({d ^ N} : Set R) ⊓ Submodule.span R {d ^ N} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hx1
    simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at hx2
    obtain ⟨t, rfl⟩ := hx2
    simp only [smul_eq_mul] at hx1 ⊢
    have ht : t ∈ leftAnnihilator ({d ^ (N + N)} : Set R) := by
      simp only [mem_leftAnnihilator_singleton, pow_add, ← mul_assoc]
      exact hx1
    rw [hstab, mem_leftAnnihilator_singleton] at ht
    exact ht
  -- `R d^N` is a nonzero two-sided ideal of a prime ring, hence essential: it meets every
  -- nonzero left ideal, in particular `l(d^N)`, which is therefore `⊥`.
  have hzero : leftAnnihilator ({d ^ N} : Set R) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro b hb
    by_contra hb0
    have hd0' : d ^ N ≠ 0 := pow_ne_zero_of_prime hprime hd0 hnorm N
    refine hb0 ((hprime (d ^ N) b fun r => ?_).resolve_left hd0')
    have hmem : d ^ N * r * b ∈
        leftAnnihilator ({d ^ N} : Set R) ⊓ Submodule.span R {d ^ N} :=
      ⟨Ideal.mul_mem_left _ _ hb,
        span_pow_right_mul hnorm N
          (span_pow_right_mul hnorm N (Submodule.mem_span_singleton_self _) r) b⟩
    rw [hinf, Submodule.mem_bot] at hmem
    exact hmem
  have hz1 : z ∈ leftAnnihilator ({d ^ 1} : Set R) := by simpa using hz
  have hmem : z ∈ leftAnnihilator ({d ^ N} : Set R) := hmono (show 1 ≤ N by omega) hz1
  rw [hzero] at hmem
  exact (Submodule.mem_bot R).1 hmem

/-- `x * d ^ k = 0 → x = 0`, from `l(d) = ⊥`. -/
theorem pow_cancel [IsNoetherianRing R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {d : R} (hd0 : d ≠ 0) (hnorm : ∀ a : R, ∃ b : R, d * a = b * d) :
    ∀ (k : ℕ) (x : R), x * d ^ k = 0 → x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ j ih =>
    intro x hx
    refine ih x (lann_eq_zero hprime hd0 hnorm (z := x * d ^ j) ?_)
    rw [mul_assoc, ← pow_succ]
    exact hx

/-- The structure maps of the colimit are injective in the prime case too. -/
theorem Colim.of_injective_of_prime [IsNoetherianRing R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {d : R} (hd0 : d ≠ 0) (hnorm : ∀ a : R, ∃ b : R, d * a = b * d) (n : ℕ) :
    Function.Injective (Colim.of d n) := by
  intro x y h
  obtain ⟨j, hnj, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  simp only [sysMap_apply] at hj
  have := pow_cancel hprime hd0 hnorm (j - n) (x - y) (by rw [sub_mul, hj, sub_self])
  exact sub_eq_zero.1 this

/-! ### The main theorems -/

/-- **The core of Tuganbaev's Proposition 26.13(1)**, left-handed and strengthened: in a *prime*
ring with ACC on left ideals whose two-sided ideals are principal as left ideals, and which is a
left max ring, every nonzero two-sided ideal is everything. -/
theorem eq_top_of_ne_bot_of_prime [IsNoetherianRing R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hprinc : ∀ D : TwoSidedIdeal R, ∃ d : R, TwoSidedIdeal.asIdeal D = Submodule.span R {d})
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N)
    (D : TwoSidedIdeal R) (hD : D ≠ ⊥) : D = ⊤ := by
  classical
  obtain ⟨d, hd⟩ := hprinc D
  -- `d` lies in `D`, and it is nonzero because `D ≠ ⊥`.
  have hdD : d ∈ D := by
    rw [← TwoSidedIdeal.mem_asIdeal, hd]
    exact Submodule.mem_span_singleton_self d
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hD (by
      ext x
      rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, hd, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ => by simpa using ha.symm, fun h => ⟨0, by simp [h]⟩⟩)
  -- Because `D = R d` is two-sided, `d` normalizes: `d * a ∈ R d` for every `a`.
  have hnorm : ∀ a : R, ∃ b : R, d * a = b * d := by
    intro a
    have hmem : d * a ∈ TwoSidedIdeal.asIdeal D :=
      TwoSidedIdeal.mem_asIdeal.2 (D.mul_mem_right d a hdD)
    rw [hd, Submodule.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, by rw [← hb, smul_eq_mul]⟩
  -- It suffices to produce `x` with `x * d = 1`.
  suffices h : ∃ x : R, x * d = 1 by
    obtain ⟨x, hx⟩ := h
    refine TwoSidedIdeal.eq_top D ?_
    rw [← TwoSidedIdeal.mem_asIdeal, hd, Submodule.mem_span_singleton]
    exact ⟨x, by rw [smul_eq_mul, hx]⟩
  set N : Submodule R (Colim d) := Submodule.span R {Colim.gen d 0} with hN_def
  by_cases hN : N = ⊤
  · -- `R • u₀` is everything, so `u₁ = x • u₀`, which forces `x * d = 1`.
    have h1 : Colim.gen d 1 ∈ N := hN ▸ Submodule.mem_top
    rw [hN_def, Submodule.mem_span_singleton] at h1
    obtain ⟨x, hx⟩ := h1
    refine ⟨x, Colim.of_injective_of_prime hprime hd0 hnorm 1 ?_⟩
    have h2 : Colim.of d 1 (x * d) = Colim.of d 0 x := by
      have hs : sysMap d 0 1 (Nat.zero_le 1) x = x * d := by simp
      rw [← hs]
      exact Module.DirectLimit.of_f
    rw [h2, ← Colim.smul_gen, hx, Colim.gen]
  · -- Otherwise the quotient is a nonzero module and the max hypothesis gives a contradiction.
    exfalso
    have hnt : Nontrivial (Colim d ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
    obtain ⟨P, hP⟩ := hmax (Colim d ⧸ N) hnt
    set v : ℕ → (Colim d ⧸ N) := fun n => N.mkQ (Colim.gen d n) with hv_def
    have hv0 : v 0 ∈ P := by
      have hz : v 0 = 0 := by
        simp only [hv_def, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
      rw [hz]; exact P.zero_mem
    have hvd : ∀ n, d • v (n + 1) = v n := by
      intro n
      rw [hv_def]
      simp only
      rw [← map_smul, Colim.smul_gen_succ]
    have hspan : ∀ z : Colim d ⧸ N, ∃ (n : ℕ) (x : R), x • v n = z := by
      intro z
      obtain ⟨w, rfl⟩ := N.mkQ_surjective z
      obtain ⟨n, x, hx⟩ := Colim.exists_gen d w
      exact ⟨n, x, by rw [hv_def]; simp only; rw [← map_smul, hx]⟩
    have hex : ∃ n, v n ∉ P := by
      by_contra hcon
      have hall : ∀ n, v n ∈ P := fun n => not_not.1 fun h => hcon ⟨n, h⟩
      refine hP.1 (eq_top_iff.2 fun z _ => ?_)
      obtain ⟨n, x, hx⟩ := hspan z
      exact hx ▸ P.smul_mem x (hall n)
    -- take the least `n` with `vₙ ∉ P`; it is not `0` because `v₀ = 0`.
    obtain ⟨n, hn, hlt⟩ : ∃ n, v n ∉ P ∧ ∀ k, k < n → v k ∈ P :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => exact absurd hv0 hn
      | succ m => exact ⟨m, rfl⟩
    have hvm : v m ∈ P := hlt m (Nat.lt_succ_self m)
    -- `P` is a coatom, so `R • vₙ ⊔ P = ⊤`.
    have hsup : Submodule.span R {v (m + 1)} ⊔ P = ⊤ := by
      refine hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hn ?_)
      rw [hcon]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hmem : v (m + 1 + 1) ∈ Submodule.span R {v (m + 1)} ⊔ P := by
      rw [hsup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    obtain ⟨y, hy, p, hp, hsum⟩ := hmem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨b, hb⟩ := hnorm a
    refine hn ?_
    have key : v (m + 1) = b • v m + d • p := by
      rw [← hvd (m + 1), ← hsum, smul_add, smul_smul, hb, ← smul_smul, hvd m]
    rw [key]
    exact P.add_mem (P.smul_mem b hvm) (P.smul_mem d hp)

/-- **Tuganbaev, Proposition 26.13(1)**, left-handed and strengthened (see the module docstring):
a prime ring with ACC on left ideals whose *two-sided* ideals are principal as left ideals, and
which is a left max ring, is a simple ring.  This is a rule DaRT does not state, formalized as
    `T100042`. -/
theorem isSimpleRing_of_prime [Nontrivial R] [IsNoetherianRing R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hprinc : ∀ D : TwoSidedIdeal R, ∃ d : R, TwoSidedIdeal.asIdeal D = Submodule.span R {d})
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) :
    IsSimpleRing R :=
  IsSimpleRing.of_eq_bot_or_eq_top fun I =>
    or_iff_not_imp_left.2 fun h => eq_top_of_ne_bot_of_prime hprime hprinc hmax I h

/-! ### The domain case (DART `LOG_000392`)

A domain is prime, a principal ideal ring is Noetherian, and *all* its ideals — in particular the
two-sided ones — are principal as left ideals, so both statements below are immediate corollaries
of the prime case. -/

/-- A domain is a prime ring, in the elementwise form used above. -/
theorem prime_of_isDomain [IsDomain R] (a b : R) (h : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.1 (by simpa using h 1)

/-- **The core of Tuganbaev's Proposition 26.13(2)**, left-handed: in a principal left ideal
domain that is a left max ring, every nonzero two-sided ideal is everything. -/
theorem eq_top_of_ne_bot [IsDomain R] [IsPrincipalIdealRing R]
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N)
    (D : TwoSidedIdeal R) (hD : D ≠ ⊥) : D = ⊤ :=
  eq_top_of_ne_bot_of_prime prime_of_isDomain
    (fun D => (Submodule.IsPrincipal.principal (TwoSidedIdeal.asIdeal D)).imp fun _ hd => hd)
    hmax D hD

/-- **Tuganbaev, Proposition 26.13(2)** (left-handed): a principal left ideal domain that is a
left max ring is a simple ring.  This is DART `LOG_000392` (`T392`). -/
theorem isSimpleRing [IsDomain R] [IsPrincipalIdealRing R]
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) :
    IsSimpleRing R :=
  IsSimpleRing.of_eq_bot_or_eq_top fun I =>
    or_iff_not_imp_left.2 fun h => eq_top_of_ne_bot hmax I h

end MaxRingPrincipal

end DartLean
