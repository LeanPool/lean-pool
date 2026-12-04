/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.RingProperties.P155.Def
public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Tactic.LinearCombination

/-! # `LOG_000423`: a commutative arithmetical ring is Armendariz

The mathematical content is **Gauss's lemma for arithmetical rings** (Tsang 1965): a commutative
ring whose ideal lattice is distributive is *Gaussian*, i.e. `c(fg) = c(f) c(g)`. Mathlib has
neither an arithmetical/Gaussian predicate nor the Dedekind–Mertens lemma (an explicit TODO in
`Mathlib/RingTheory/Polynomial/ContentIdeal.lean`), so the whole chain is developed here.

The proof follows

* D. D. Anderson and B. G. Kang, *Content formulas for polynomials and power series and complete
  integral closure*, J. Algebra **181** (1996) 82–94, **Theorem 1.1 (p. 84)**, whose proof (p. 83,
  attributed there to [2] = D. D. Anderson, *Some remarks on the ring `R(X)`*, Comm. Math. Univ.
  St. Pauli **26** (1977) 137–140, and [22] = H. Tsang, *Gauss' Lemma*, dissertation, Univ. of
  Chicago, 1965) reads, verbatim:

  > Actually, it can be proved directly [2, 22] that if `A_f` is locally principal, then
  > `A_fg = A_f A_g` for all `g ∈ T(R)[X]`. This may be seen as follows. First, we may reduce to
  > the case where `(R, M)` is quasilocal and `f ∈ R[X]`. So `A_f` is principal and hence
  > `A_f = (a_i)` for some `i`. "Factoring out" `a_i`, we are reduced to the case where `A_f = R`
  > and `a_i` is a unit. Thus we may suppose that `a_0, …, a_{i-1} ∈ M` and `a_i = 1`. Then for
  > `g ∈ T(R)[X]`, it is easily seen that `A_fg + (a_0, a_1, …, a_{i-1}) A_g = A_g`. […] By
  > Nakayama's Lemma, `A_fg = A_g`.

  This is `T423.contentIdeal_mul_of_comparable` below. Two deviations: the "it is easily seen"
  step is an honest strong induction on `j` (`T423.mul_coeff_mem`), reading off the `(i+j)`-th
  coefficient of `fg`; and the "factoring out `a_i`" reduction is skipped, since the induction
  runs just as well with `a_i` a common divisor of the coefficients instead of a unit — which
  also sidesteps the question of what "factoring out" means when `a_i` is a zero divisor.

* The other half — *arithmetical ⟹ the content is locally principal* — is **not** in
  Anderson–Kang; they take it as known (it is Jensen, *A remark on arithmetical rings*, Proc.
  Amer. Math. Soc. **15** (1964) 951–954). It is proved here elementwise:
  distributivity gives, for each `a b`, an `r` with `(1-r)a ∈ (b)` and `rb ∈ (a)`
  (`T423.exists_of_distributive`), and in a localization at a prime one of `r`, `1-r` is a unit,
  so the images of `a` and `b` are comparable for divisibility
  (`T423.dvd_or_dvd_localization`). Finitely many pairwise comparable elements have a common
  divisor among them, so the content of `f` becomes principal in every localization.

DART's citation for `LOG_000423` is `CITE_000317` → `PUB_000097` = D. D. Anderson and V. Camillo,
*Armendariz rings and Gaussian rings*, Comm. Algebra **26** (1998) 2265–2272, at **p. 2269**,
which only *states* "an arithmetical ring is Gaussian, and hence Armendariz", citing Anderson–Kang
and Tsang; the Gaussian ⟹ Armendariz step is the unnumbered remark on p. 2268. Both steps are
proved in full below.
-/

@[expose] public section

universe u

namespace DartLean

open Polynomial



namespace T423

/-! ### Step 0: a "smallest" coefficient under divisibility

If the coefficients of `f` are pairwise comparable for divisibility, then one of them divides
all the others (there are only finitely many nonzero ones). -/

variable {A : Type u} [CommRing A]

theorem exists_dvd_coeff (f : A[X])
    (hcomp : ∀ k l, f.coeff k ∣ f.coeff l ∨ f.coeff l ∣ f.coeff k) :
    ∃ i, ∀ k, f.coeff i ∣ f.coeff k := by
  have H : ∀ n : ℕ, ∃ i, ∀ k ≤ n, f.coeff i ∣ f.coeff k := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k hk => by rw [Nat.le_zero.mp hk]⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      rcases hcomp i (n + 1) with h | h
      · refine ⟨i, fun k hk => ?_⟩
        rcases eq_or_lt_of_le hk with rfl | hk'
        · exact h
        · exact hi k (Nat.lt_succ_iff.mp hk')
      · refine ⟨n + 1, fun k hk => ?_⟩
        rcases eq_or_lt_of_le hk with rfl | hk'
        · exact dvd_rfl
        · exact h.trans (hi k (Nat.lt_succ_iff.mp hk'))
  obtain ⟨i, hi⟩ := H f.natDegree
  refine ⟨i, fun k => ?_⟩
  by_cases hk : k ≤ f.natDegree
  · exact hi k hk
  · rw [f.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact dvd_zero _

theorem contentIdeal_eq_span_of_dvd (f : A[X]) (i : ℕ) (hdvd : ∀ k, f.coeff i ∣ f.coeff k) :
    f.contentIdeal = Ideal.span {f.coeff i} := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.contentIdeal_def, Ideal.span_le]
    rintro x hx
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact Ideal.mem_span_singleton.mpr (hdvd n)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact f.coeff_mem_contentIdeal i

/-! ### Step 1: Anderson–Kang, Theorem 1.1 (local case)

The heart of the matter: over a *local* ring, if the content of `f` is generated by one of its
own coefficients `a i` — with `i` chosen minimal, so that all earlier coefficients are
`𝔪`-multiples of `a i` — then Nakayama's lemma upgrades the trivial inclusion
`c(fg) ⊆ c(f)c(g)` to an equality. -/

section Local

variable [IsLocalRing A]

open IsLocalRing in
/-- The induction that feeds Nakayama's lemma: every `a i * b j` lies in
`c(fg) + 𝔪 · (c(f) c(g))`. Proved by strong induction on `j`, reading off the
`(i+j)`-th coefficient of `f * g`. -/
theorem mul_coeff_mem (f g : A[X]) (i : ℕ) (hdvd : ∀ k, f.coeff i ∣ f.coeff k)
    (hmin : ∀ k < i, ∃ c ∈ maximalIdeal A, f.coeff k = c * f.coeff i) (j : ℕ) :
    f.coeff i * g.coeff j ∈
      (f * g).contentIdeal ⊔ (maximalIdeal A) • (f.contentIdeal * g.contentIdeal) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  set N : Ideal A :=
    (f * g).contentIdeal ⊔ (maximalIdeal A) • (f.contentIdeal * g.contentIdeal) with hN
  have hmemad : ((i, j) : ℕ × ℕ) ∈ Finset.antidiagonal (i + j) := by simp
  have hsplit : (f * g).coeff (i + j)
      = f.coeff i * g.coeff j
        + ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j), f.coeff x.1 * g.coeff x.2 := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmemad]
  have heq : f.coeff i * g.coeff j
      = (f * g).coeff (i + j)
        - ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j), f.coeff x.1 * g.coeff x.2 := by
    rw [hsplit]; ring
  rw [heq]
  refine Submodule.sub_mem _ (Ideal.mem_sup_left ((f * g).coeff_mem_contentIdeal _)) ?_
  refine Submodule.sum_mem _ ?_
  rintro ⟨p, q⟩ hx
  rw [Finset.mem_erase, Finset.mem_antidiagonal] at hx
  obtain ⟨hne, hpq⟩ := hx
  have hp : p ≠ i := by
    rintro rfl
    exact hne (by simpa using (add_left_cancel hpq).symm ▸ rfl)
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · -- `p < i`: the coefficient is an `𝔪`-multiple of `a i`
    obtain ⟨c, hc, hpc⟩ := hmin p hlt
    have : f.coeff p * g.coeff q = c * (f.coeff i * g.coeff q) := by rw [hpc]; ring
    rw [this]
    exact Ideal.mem_sup_right
      (Submodule.smul_mem_smul hc
        (Ideal.mul_mem_mul (f.coeff_mem_contentIdeal i) (g.coeff_mem_contentIdeal q)))
  · -- `p > i`: then `q < j`, so the induction hypothesis applies, and `a i ∣ a p`
    have hq : q < j := by omega
    obtain ⟨d, hd⟩ := hdvd p
    have : f.coeff p * g.coeff q = d * (f.coeff i * g.coeff q) := by rw [hd]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (ih q hq)

open IsLocalRing in
/-- **Anderson–Kang, Theorem 1.1** (J. Algebra **181** (1996) 82–94, statement p. 84, proof
p. 83), quasilocal case: over a local ring, if the coefficients of `f` are pairwise comparable
for divisibility — equivalently `c f` is principal, generated by one of the coefficients — then
`c(fg) = c(f) c(g)`. -/
theorem contentIdeal_mul_of_comparable (f g : A[X])
    (hcomp : ∀ k l, f.coeff k ∣ f.coeff l ∨ f.coeff l ∣ f.coeff k) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  classical
  refine le_antisymm (Polynomial.contentIdeal_mul_le_mul_contentIdeal f g) ?_
  have hP : ∃ i, ∀ k, f.coeff i ∣ f.coeff k := exists_dvd_coeff f hcomp
  set i := Nat.find hP with hidef
  have hi : ∀ k, f.coeff i ∣ f.coeff k := Nat.find_spec hP
  -- minimality of `i` forces every earlier coefficient to be an `𝔪`-multiple of `a i`
  have hmin : ∀ k < i, ∃ c ∈ maximalIdeal A, f.coeff k = c * f.coeff i := by
    intro k hk
    obtain ⟨c, hc⟩ := hi k
    refine ⟨c, ?_, by rw [hc, mul_comm]⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hcu
    obtain ⟨u, hu⟩ := hcu
    refine Nat.find_min hP hk (fun l => dvd_trans ⟨(↑u⁻¹ : A), ?_⟩ (hi l))
    rw [hc, ← hu, mul_assoc, Units.mul_inv, mul_one]
  set N : Ideal A :=
    (f * g).contentIdeal ⊔ (maximalIdeal A) • (f.contentIdeal * g.contentIdeal) with hNdef
  -- every `a i * y` with `y ∈ c g` lands in `N`
  have hgen : ∀ y ∈ g.contentIdeal, f.coeff i * y ∈ N := by
    intro y hy
    rw [Polynomial.contentIdeal_def] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hx
      obtain ⟨n, -, rfl⟩ := hx
      exact mul_coeff_mem f g i hi hmin n
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm (f.coeff i) c, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  -- hence `c(f) c(g) ≤ N`
  have hNN : f.contentIdeal * g.contentIdeal ≤ N := by
    rw [contentIdeal_eq_span_of_dvd f i hi]
    refine Ideal.mul_le.mpr ?_
    intro r hr s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hgen s hs)
  -- Nakayama
  have hjac : maximalIdeal A ≤ Ring.jacobson A :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  exact Submodule.le_of_le_smul_of_le_jacobson
    (Ideal.FG.mul f.contentIdeal_FG g.contentIdeal_FG) hjac hNN

end Local

/-! ### Step 2: distributivity is inherited, elementwise, by every localization -/

/-- In a ring with distributive ideal lattice, for any `a b` there is an `r` with
`(1 - r) a ∈ (b)` and `r b ∈ (a)`. Since `r` and `1 - r` cannot both be non-units in a local
ring, this says exactly that `(a)` and `(b)` become comparable in every localization. -/
theorem exists_of_distributive
    (hdist : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (a b : A) :
    ∃ r : A, (1 - r) * a ∈ Ideal.span {b} ∧ r * b ∈ Ideal.span {a} := by
  -- the dual distributive law
  have hsup : ∀ I J K : Ideal A, (I ⊔ J) ⊓ (I ⊔ K) = I ⊔ (J ⊓ K) := by
    intro I J K
    calc (I ⊔ J) ⊓ (I ⊔ K) = ((I ⊔ J) ⊓ I) ⊔ ((I ⊔ J) ⊓ K) := hdist _ _ _
      _ = I ⊔ ((I ⊔ J) ⊓ K) := by rw [inf_eq_right.mpr (le_sup_left : I ≤ I ⊔ J)]
      _ = I ⊔ (K ⊓ (I ⊔ J)) := by rw [inf_comm (I ⊔ J) K]
      _ = I ⊔ ((K ⊓ I) ⊔ (K ⊓ J)) := by rw [hdist]
      _ = (I ⊔ (K ⊓ I)) ⊔ (K ⊓ J) := (sup_assoc _ _ _).symm
      _ = I ⊔ (K ⊓ J) := by rw [sup_eq_left.mpr (inf_le_right : K ⊓ I ≤ I)]
      _ = I ⊔ (J ⊓ K) := by rw [inf_comm K J]
  have hab : Ideal.span ({a + b} : Set A) ⊔ Ideal.span {a}
      = Ideal.span ({a} : Set A) ⊔ Ideal.span {b} := by
    refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right ?_) <;>
      rw [Ideal.span_singleton_le_iff_mem]
    · exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
    · have h : (a + b) - a ∈ Ideal.span ({a + b} : Set A) ⊔ Ideal.span {a} :=
        Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (a + b)))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      simpa using h
  have hab' : Ideal.span ({a + b} : Set A) ⊔ Ideal.span {b}
      = Ideal.span ({a} : Set A) ⊔ Ideal.span {b} := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
      rw [Ideal.span_singleton_le_iff_mem]
    · exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
    · have h : (a + b) - b ∈ Ideal.span ({a + b} : Set A) ⊔ Ideal.span {b} :=
        Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (a + b)))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
      simpa using h
  have key := hsup (Ideal.span {a + b}) (Ideal.span {a}) (Ideal.span {b})
  rw [hab, hab', inf_idem] at key
  have hmem : a ∈ Ideal.span ({a} : Set A) ⊔ Ideal.span {b} :=
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  rw [key, Submodule.mem_sup] at hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
  have ha : a = r * (a + b) + z := by rw [hr, hyz]
  refine ⟨r, ?_, ?_⟩
  · have h : (1 - r) * a = z + r * b := by linear_combination ha
    rw [h]
    exact Ideal.add_mem _ (Ideal.mem_inf.mp hz).2 (Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton_self b))
  · have h : r * b = (1 - r) * a - z := by linear_combination -ha
    rw [h]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))
      (Ideal.mem_inf.mp hz).1

/-- Distributivity localizes, elementwise: in `A_P` the images of any two elements of `A` are
comparable for divisibility. -/
theorem dvd_or_dvd_localization
    (hdist : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K))
    (P : Ideal A) [P.IsPrime] (a b : A) :
    (algebraMap A (Localization.AtPrime P)) a ∣ (algebraMap A (Localization.AtPrime P)) b ∨
      (algebraMap A (Localization.AtPrime P)) b ∣ (algebraMap A (Localization.AtPrime P)) a := by
  obtain ⟨r, h1, h2⟩ := exists_of_distributive hdist a b
  set L := Localization.AtPrime P
  by_cases hr : r ∈ P
  · -- `1 - r` is a unit downstairs, and `(1 - r) a ∈ (b)`
    have hnr : (1 - r) ∈ P.primeCompl := by
      intro h
      refine ‹P.IsPrime›.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      simpa using P.add_mem h hr
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units L (⟨1 - r, hnr⟩ : P.primeCompl))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h1
    refine Or.inr ⟨v * algebraMap A L s, ?_⟩
    have hmul : algebraMap A L (1 - r) * algebraMap A L a
        = algebraMap A L b * algebraMap A L s := by
      rw [← map_mul, ← map_mul, ← hs, mul_comm s b]
    calc algebraMap A L a = (algebraMap A L (1 - r) * v) * algebraMap A L a := by
          rw [hv, one_mul]
      _ = v * (algebraMap A L (1 - r) * algebraMap A L a) := by ring
      _ = v * (algebraMap A L b * algebraMap A L s) := by rw [hmul]
      _ = algebraMap A L b * (v * algebraMap A L s) := by ring
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units L (⟨r, hr⟩ : P.primeCompl))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h2
    refine Or.inl ⟨v * algebraMap A L s, ?_⟩
    have hmul : algebraMap A L r * algebraMap A L b
        = algebraMap A L a * algebraMap A L s := by
      rw [← map_mul, ← map_mul, ← hs, mul_comm s a]
    calc algebraMap A L b = (algebraMap A L r * v) * algebraMap A L b := by rw [hv, one_mul]
      _ = v * (algebraMap A L r * algebraMap A L b) := by ring
      _ = v * (algebraMap A L a * algebraMap A L s) := by rw [hmul]
      _ = algebraMap A L a * (v * algebraMap A L s) := by ring

/-! ### Step 3: arithmetical ⟹ Gaussian -/

/-- **An arithmetical ring is Gaussian** (Tsang, 1965): if the ideal lattice of `A` is
distributive then the content ideal is multiplicative. Anderson–Kang, Theorem 1.1 (p. 84) is the
local half; `dvd_or_dvd_localization` is the "arithmetical ⟹ locally principal" half. Quoted
without proof by Anderson–Camillo, Comm. Algebra **26** (1998), p. 2269 — DART's citation for
`LOG_000423`. -/
theorem contentIdeal_mul_of_distributive
    (hdist : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (f g : A[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  have : P.IsPrime := Ideal.IsMaximal.isPrime hP
  have : IsLocalRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isLocalRing (Localization.AtPrime P) P
  rw [Ideal.map_mul, ← Polynomial.contentIdeal_map_eq_map_contentIdeal,
    ← Polynomial.contentIdeal_map_eq_map_contentIdeal,
    ← Polynomial.contentIdeal_map_eq_map_contentIdeal, Polynomial.map_mul]
  refine contentIdeal_mul_of_comparable _ _ fun k l => ?_
  simpa [Polynomial.coeff_map] using dvd_or_dvd_localization hdist P (f.coeff k) (f.coeff l)

end T423

variable {R : Type u} [Ring R]

/-- DART `LOG_000423`: "ring is commutative AND ring is distributive on the left or right ===>
ring is Armendariz".

`P104` ("distributive": the one-sided ideal lattice is distributive) is a plain `RingProperty`
carrying DART side code 4 = "on the left or right", formalized as `P104.left R ∨ P104.right R`
(same shape as `T492`/`T168`); under commutativity the disjunction collapses via
`RingProperty.left_iff_right_of_isMulCommutative`. `P1` and `P155` (Armendariz) are symmetric.

Given commutativity, "commutative + distributive" is exactly *arithmetical*, and the route to
Armendariz is the one DART cites: arithmetical ⟹ **Gaussian** (`c(fg) = c(f)c(g)`) ⟹ Armendariz.
The first step is `T423.contentIdeal_mul_of_distributive` (Anderson–Kang 1996, Thm 1.1); the
second is the trivial one and is done here: if `f * g = 0` then `c(f) * c(g) = c(0) = ⊥`, and
`aᵢ ∈ c(f)`, `bⱼ ∈ c(g)` give `aᵢbⱼ ∈ c(f) * c(g) = 0`. -/
@[dart_ring_theorem]
theorem T423 : P1 R ∧ (P104.left R ∨ P104.right R) → P155 R := by
  dsimp [P1, P104, P155]
  rintro ⟨hcomm, hdist⟩
  have hleft : P104.left R := by
    rcases hdist with h | h
    · exact h
    · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P104) hcomm).mpr h
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro f g hfg i j
  have hc : f.contentIdeal * g.contentIdeal = ⊥ := by
    rw [← T423.contentIdeal_mul_of_distributive hleft f g, hfg, Polynomial.contentIdeal_zero]
  have hmem : f.coeff i * g.coeff j ∈ f.contentIdeal * g.contentIdeal :=
    Ideal.mul_mem_mul (Polynomial.coeff_mem_contentIdeal f i) (Polynomial.coeff_mem_contentIdeal g
      j)
  rw [hc] at hmem
  simpa using hmem

end DartLean
