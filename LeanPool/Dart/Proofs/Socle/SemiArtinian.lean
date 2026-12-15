/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.Radicals.TNilpotent
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Semi-Artinian rings

`P177` ("semi-Artinian", left-handed here) says every proper left ideal is covered by another:
`∀ N ≠ ⊤, ∃ M > N` minimal over `N`. This file collects everything the
    `T553`/`T555`/`T556`/`T557` cluster needs.

## Contents

* `exists_reverse_prod_eq_zero_of_semiArtinian` — the core T-nilpotency statement: for a
  semi-Artinian ring, every sequence in `J(R)` has a vanishing *reverse* product. This is the
  mathematical content of `T555`, which only repackages it into `P97.right`'s `Rᵐᵒᵖ` spelling.
* `isNilpotent_of_mem_jacobson_of_semiArtinian` — hence `J(R)` is nil (constant sequences).
* `isLeftTNilpotent_jacobson_of_semiArtinian_of_comm` — over a commutative ring the reverse and
  index orders agree, so `J(R)` is left T-nilpotent in `IsLeftTNilpotent`'s sense.
* `isMaximal_of_isPrime_of_semiArtinian` — every prime of a *commutative* semi-Artinian ring is
  maximal (`dim R = 0`).
* `exists_sub_mul_mem_jacobson_of_semiArtinian` (and the `'` variant taking commutativity as a
  hypothesis rather than an instance) — `R ⧸ J(R)` is von Neumann regular in the commutative
  case, elementwise.
* `not_P177_pi` / `finite_of_P177_pi` — **Camillo–Fuller, *On Loewy length of rings*, Pacific J.
  Math. **53** (1974) 347–354, Remark (2), p. 352**: no infinite direct product of nontrivial
  rings is semi-Artinian. ("Loewy ring" is Camillo–Fuller's name for semi-Artinian; they say so
  on p. 347.) The same statement is **Clark–Smith, Proc. Edinburgh Math. Soc. 39 (1996) 263–290,
  Lemma 1(1)** and **Baccella, J. Algebra 173 (1995) 587–612, Proposition 4.5, p. 608**, so
  three of the four sources in the `T553` chain reduce to this one lemma. It is the one step of
  the Clark–Smith proof of `T553` that needs neither self-injectivity nor the Chase–Faith
  structure theorem.
-/

@[expose] public section

namespace DartLean

universe u



section Radical

variable {R : Type u} [Ring R]

open MulOpposite

/-- **The Jacobson radical of a semi-Artinian ring is T-nilpotent**, in the *reverse*-index form
that the socle argument produces: for every sequence `g : ℕ → J(R)` some reverse product
`g n * ⋯ * g 0` vanishes.

This is the mathematical content of `T555` (`LOG_000555`), which only repackages it into
`P97.right`'s `Rᵐᵒᵖ` spelling.

Proof: if all the partial reverse products `x k` were nonzero, Zorn gives a left ideal `N`
maximal among those avoiding every `x k`. Semi-Artinianness supplies an ideal `M` covering `N`;
simplicity of `M / N` forces `J(R) * M ⊆ N`, and maximality of `N` forces `N ⊔ (y) ∌`-failure
for `y ∈ M \ N`, i.e. some `x k ∈ N ⊔ (y)`. Combining the two gives `x (k+1) ∈ N`,
contradicting the choice of `N`. -/
theorem exists_reverse_prod_eq_zero_of_semiArtinian (hsa : P177.left R)
    (g : ℕ → R) (hgJ : ∀ i, g i ∈ Ring.jacobson R) :
    ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).reverse.prod = 0 := by
  -- partial reverse products `x k = g (k-1) * ⋯ * g 0`, `x 0 = 1`
  let x : ℕ → R := fun n => Nat.rec (1 : R) (fun k p => g k * p) n
  have hxs : ∀ k, x (k + 1) = g k * x k := fun _ => rfl
  have hprod : ∀ m : ℕ, x (m + 1) = (List.ofFn (fun i : Fin (m + 1) => g i)).reverse.prod := by
    intro m
    induction m with
    | zero => simp [x]
    | succ m ih =>
      rw [hxs (m + 1), List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      simp only [Fin.val_last, Fin.val_castSucc]
      congr 1
  by_contra hcon
  rw [not_exists] at hcon
  have hxne : ∀ k, x k ≠ 0 := fun k hk =>
    hcon k (by rw [← hprod k, hxs k, hk, mul_zero])
  -- Zorn: a left ideal maximal among those avoiding every `x k`
  set S : Set (Ideal R) := {N | ∀ k, x k ∉ N} with hS
  have hbot : (⊥ : Ideal R) ∈ S := fun k hk => hxne k (Ideal.mem_bot.mp hk)
  obtain ⟨N, hNmax⟩ := zorn_le₀ S (by
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hbot, by simp⟩
    · exact ⟨sSup c, fun k hk => by
        obtain ⟨y, hyc, hxy⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hk
        exact hcS hyc k hxy, fun z hz => le_sSup hz⟩)
  have hNS : ∀ k, x k ∉ N := hNmax.1
  have hNtop : N ≠ ⊤ := fun h => hNS 0 (h ▸ Submodule.mem_top)
  -- semi-Artinian: a minimal ideal `M/N` of `R/N`
  obtain ⟨M, hNM, hMN, hmin⟩ := hsa N hNtop
  -- `M/N` simple ⟹ `J(R) * M ⊆ N`
  have hJM : ∀ j ∈ Ring.jacobson R, ∀ y ∈ M, j * y ∈ N := by
    intro j hj y hy
    by_contra hjy
    have hyN : y ∉ N := fun h => hjy (N.mul_mem_left j h)
    have hjyM : j * y ∈ M := M.mul_mem_left j hy
    have hle : N ⊔ Ideal.span {j * y} ≤ M :=
      sup_le hNM (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hjyM))
    have hne' : N ⊔ Ideal.span {j * y} ≠ N := fun hc =>
      hjy (hc ▸ (le_sup_right : Ideal.span {j * y} ≤ _) (Ideal.subset_span rfl))
    rcases hmin _ le_sup_left hle with hc | hc
    · exact hne' hc
    · -- `M = N ⊔ (j*y)`, so `y = u + r * j * y` and `(1 - r*j) y ∈ N` with `1 - r*j` a unit
      have hymem : y ∈ N ⊔ Ideal.span {j * y} := by rw [hc]; exact hy
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hymem
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
      have hv' : r * (j * y) = v := by simpa using hr
      have hkey : (1 - r * j) * y = u := by
        rw [sub_mul, one_mul, mul_assoc, hv', ← huv, add_sub_cancel_right]
      have hunit : IsUnit (1 - r * j) := by
        rw [sub_eq_add_neg]
        simpa using
          TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
            (neg_mem (Ideal.mul_mem_left _ r hj)) 1
      obtain ⟨w, hw⟩ := hunit.exists_left_inv
      have h1 : (1 - r * j) * y ∈ N := by rw [hkey]; exact hu
      exact hyN (by simpa [← mul_assoc, hw] using N.mul_mem_left w h1)
  -- maximality of `N`: adjoining any `y ∈ M \ N` captures some `x k`
  obtain ⟨y, hyM, hyN⟩ : ∃ y ∈ M, y ∉ N := by
    by_contra hc
    push Not at hc
    exact hMN (le_antisymm hc hNM)
  have hbig : ¬ (N ⊔ Ideal.span {y} ∈ S) := fun hmem =>
    hyN (hNmax.2 hmem le_sup_left ((le_sup_right : Ideal.span {y} ≤ _) (Ideal.subset_span rfl)))
  simp only [hS, Set.mem_ofPred_eq, not_forall, not_not] at hbig
  obtain ⟨k, hk⟩ := hbig
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hk
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
  have hvM : v ∈ M := by rw [← hr]; simpa using M.mul_mem_left r hyM
  refine hNS (k + 1) ?_
  rw [hxs k, ← huv, mul_add]
  exact N.add_mem (N.mul_mem_left _ hu) (hJM (g k) (hgJ k) v hvM)

/-- **A (left) semi-Artinian ring has nil Jacobson radical**: apply
`exists_reverse_prod_eq_zero_of_semiArtinian` to the constant sequence `g i = a`, whose reverse
product over `Fin (n + 1)` is `a ^ (n + 1)`. No commutativity needed. -/
theorem isNilpotent_of_mem_jacobson_of_semiArtinian (hsa : P177.left R) {a : R}
    (ha : a ∈ Ring.jacobson R) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := exists_reverse_prod_eq_zero_of_semiArtinian hsa (fun _ => a) (fun _ => ha)
  exact ⟨n + 1, by rwa [List.ofFn_const, List.reverse_replicate, List.prod_replicate] at hn⟩

/-- In a ring all of whose elements commute, a list product is unchanged by reversal. -/
theorem list_prod_reverse_of_comm (hcomm : ∀ a b : R, a * b = b * a) (l : List R) :
    l.reverse.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.reverse_cons, List.prod_append, ih, List.prod_singleton, List.prod_cons]
      exact hcomm _ _

/-- For a **commutative** semi-Artinian ring the radical is left T-nilpotent in the index order
required by `IsLeftTNilpotent` (`= P97.left`).

`exists_reverse_prod_eq_zero_of_semiArtinian` gives the *reverse*-order statement; over a
commutative ring the two orders agree, by `list_prod_reverse_of_comm`. -/
theorem isLeftTNilpotent_jacobson_of_semiArtinian_of_comm
    (hcomm : ∀ a b : R, a * b = b * a) (hsa : P177.left R) :
    IsLeftTNilpotent (Ring.jacobson R) := by
  intro g hg
  obtain ⟨n, hn⟩ := exists_reverse_prod_eq_zero_of_semiArtinian hsa g hg
  exact ⟨n, by rwa [list_prod_reverse_of_comm hcomm] at hn⟩

end Radical

section Pi

variable {A : Type u} (R : A → Type u) [∀ a, Ring (R a)]

/-- The two-sided ideal `⊕_A R_a` of finitely-supported elements inside `∏_A R_a`, viewed (per this
repo's left-handed convention) as an element of the *left* ideal lattice `Ideal (∀ a, R a)`. -/
def piFinsuppIdeal : Ideal (∀ a, R a) where
  carrier := {x | {a | x a ≠ 0}.Finite}
  add_mem' {x y} hx hy := by
    refine Set.Finite.subset (hx.union hy) ?_
    intro a ha
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact ha (by simp [Pi.add_apply, hc.1, hc.2])
  zero_mem' := by
    refine Set.Finite.subset (Set.finite_empty) ?_
    intro a ha
    simp at ha
  smul_mem' c x hx := by
    refine Set.Finite.subset hx ?_
    intro a ha
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_not] at hc
    exact ha (by simp [smul_eq_mul, hc])

@[simp] theorem mem_piFinsuppIdeal {x : ∀ a, R a} :
    x ∈ piFinsuppIdeal R ↔ {a | x a ≠ 0}.Finite := Iff.rfl

theorem piFinsuppIdeal_ne_top [Infinite A] [∀ a, Nontrivial (R a)] :
    piFinsuppIdeal R ≠ ⊤ := by
  intro h
  have h1 : (1 : ∀ a, R a) ∈ piFinsuppIdeal R := by rw [h]; trivial
  rw [mem_piFinsuppIdeal] at h1
  have : {a | (1 : ∀ a, R a) a ≠ 0} = Set.univ := by
    ext a; simp
  rw [this] at h1
  exact Set.infinite_univ h1

/-- **Camillo–Fuller Remark (2)** (= Clark–Smith Lemma 1(1) = Baccella Prop. 4.5): an infinite
direct product of nontrivial rings is never semi-Artinian.

Concretely, the proper ideal `⊕_A R_a` has no cover in the left-ideal lattice of `∏_A R_a`: given
any `x ∉ ⊕_A R_a`, its support splits into two infinite pieces, and the "first half" of `x` (cut
out by the idempotent supported on one piece) generates a strictly intermediate ideal. -/
theorem not_P177_pi [Infinite A] [∀ a, Nontrivial (R a)] : ¬ P177.left (∀ a, R a) := by
  classical
  intro h
  obtain ⟨M, hNM, hMne, hmin⟩ := h (piFinsuppIdeal R) (piFinsuppIdeal_ne_top R)
  -- Pick `x ∈ M` outside `⊕_A R_a`; its support `s` is infinite.
  obtain ⟨x, hxM, hxN⟩ : ∃ x, x ∈ M ∧ x ∉ piFinsuppIdeal R := by
    by_contra hc
    push Not at hc
    exact hMne (le_antisymm hc hNM)
  set s : Set A := {a | x a ≠ 0} with hs
  have hsinf : s.Infinite := by rwa [mem_piFinsuppIdeal] at hxN
  -- Split `s` into two infinite pieces `B` and (a subset of) `s \ B`.
  set e : ℕ ↪ (s : Set A) := hsinf.natEmbedding with he
  set f : ℕ → A := fun n => (e n : A) with hf
  have hfinj : Function.Injective f := fun m n hmn =>
    e.injective (Subtype.ext hmn)
  have hfmem : ∀ n, f n ∈ s := fun n => (e n).property
  set B : Set A := Set.range (fun n => f (2 * n)) with hB
  have hBsub : B ⊆ s := by rintro _ ⟨n, rfl⟩; exact hfmem _
  have hBinf : B.Infinite :=
    Set.infinite_range_of_injective (fun m n hmn => by
      have := hfinj hmn; omega)
  have hdiff : (s \ B).Infinite := by
    refine Set.Infinite.mono (s := Set.range (fun n => f (2 * n + 1))) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      refine ⟨hfmem _, ?_⟩
      rintro ⟨m, hm⟩
      have := hfinj hm; omega
    · exact Set.infinite_range_of_injective (fun m n hmn => by
        have := hfinj hmn; omega)
  -- `y` is `x` cut down to `B`; it lies in `M` since it is `ε * x` for an idempotent `ε`.
  set ε : ∀ a, R a := fun a => if a ∈ B then 1 else 0 with hε
  set y : ∀ a, R a := ε * x with hy
  have hyapp : ∀ a, y a = if a ∈ B then x a else 0 := by
    intro a; by_cases hab : a ∈ B <;> simp [hy, hε, hab]
  have hyM : y ∈ M := by
    have := M.smul_mem ε hxM
    rwa [smul_eq_mul] at this
  have hysupp : {a | y a ≠ 0} = B := by
    ext a
    constructor
    · intro ha
      by_contra hab
      exact ha (by simp [hyapp a, hab])
    · intro hab
      have : y a = x a := by simp [hyapp a, hab]
      rw [Set.mem_ofPred_eq, this]
      exact hBsub hab
  -- The intermediate ideal.
  set M' : Ideal (∀ a, R a) := piFinsuppIdeal R ⊔ Ideal.span {y} with hM'
  have hy_mem : y ∈ M' := (le_sup_right : Ideal.span {y} ≤ M') (Ideal.subset_span rfl)
  have h1 : piFinsuppIdeal R ≤ M' := le_sup_left
  have h2 : M' ≤ M := sup_le hNM (Ideal.span_le.mpr (by simpa using hyM))
  rcases hmin M' h1 h2 with hcase | hcase
  · -- `M' = ⊕` would make `y` finitely supported, but its support is `B`, which is infinite.
    rw [hcase, mem_piFinsuppIdeal, hysupp] at hy_mem
    exact hBinf hy_mem
  · -- `M' = M` would put `x` in `⊕ + (∀a,R a)·y`, forcing `s \ B` to be finite.
    have hxM' : x ∈ M' := hcase ▸ hxM
    rw [hM'] at hxM'
    obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp hxM'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mem_piFinsuppIdeal] at hn
    refine hdiff (hn.subset ?_)
    rintro a ⟨has, haB⟩
    have hya : y a = 0 := by simp [hyapp a, haB]
    have : x a = n a := by
      have := congrArg (fun w => w a) hnz
      simpa [Pi.add_apply, smul_eq_mul, hya] using this.symm
    rw [Set.mem_ofPred_eq, ← this]
    exact has

/-- Contrapositive packaging: a semi-Artinian ring is not an infinite product of nontrivial rings.
This is the step "`Λ` is finite" in Baccella's proof of Cor. 4.6 and in Camillo–Fuller Remark
  (3). -/
theorem finite_of_P177_pi [∀ a, Nontrivial (R a)] (h : P177.left (∀ a, R a)) : Finite A := by
  by_contra hc
  have : Infinite A := not_finite_iff_infinite.mp hc
  exact not_P177_pi R h

end Pi

section CommHelpers

variable {R : Type u} [CommRing R]

/-- **Every prime of a commutative semi-Artinian ring is maximal** (i.e. `dim R = 0`).

Given a prime `P`, semi-Artinianness supplies an ideal `M` covering `P`.  Pick `x ∈ M \ P`.
Then `P ⊔ (x²)` sits between `P` and `M` and is not `P` (primality), so it *is* `M`; writing
`x = p + r·x²` gives `x·(1 - r·x) = p ∈ P`, hence `1 - r·x ∈ P` and `1 ∈ P + (x) ≤ M`.  So
`M = ⊤`, and the covering property of `M` over `P` is then exactly maximality of `P`. -/
theorem isMaximal_of_isPrime_of_semiArtinian (hsa : P177.left R)
    {P : Ideal R} (hP : P.IsPrime) : P.IsMaximal := by
  obtain ⟨M, hPM, hMne, hcov⟩ := hsa P hP.ne_top
  obtain ⟨x, hxM, hxP⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hPM (Ne.symm hMne))
  have hx2 : x * x ∉ P := fun h => hxP ((hP.mem_or_mem h).elim id id)
  have hxxM : x * x ∈ M := M.mul_mem_left x hxM
  have hle : P ⊔ Ideal.span {x * x} ≤ M :=
    sup_le hPM (Ideal.span_le.mpr (by simpa using hxxM))
  have hM : M = ⊤ := by
    rcases hcov (P ⊔ Ideal.span {x * x}) le_sup_left hle with heq | heq
    · exact absurd (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)) hx2
    · have hxmem : x ∈ P ⊔ Ideal.span {x * x} := heq ▸ hxM
      obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hxmem
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
      have hxz : x * (1 - r * x) = p := by linear_combination -hpz - hr
      have h1P : 1 - r * x ∈ P := (hP.mem_or_mem (hxz ▸ hp)).resolve_left hxP
      refine Ideal.eq_top_iff_one M |>.mpr ?_
      have := M.add_mem (hPM h1P) (M.mul_mem_left r hxM)
      simpa using this
  refine ⟨⟨hP.ne_top, ?_⟩⟩
  intro b hb
  rcases hcov b (le_of_lt hb) (hM ▸ le_top) with h | h
  · exact absurd h (ne_of_gt hb)
  · rw [h, hM]

/-- The key elementwise statement behind "semi-Artinian ⟹ `R ⧸ J(R)` is von Neumann regular":
for every `x` there is a `y` with `x - x·y·x ∈ J(R)`.

Proof.  Let `N = (J : x) + (x)`.  If `N ≠ ⊤`, take a maximal `m ⊇ N` and consider the
multiplicative set `S = {s·xⁿ : s ∉ m}`.  It misses `0`: `s·xⁿ = 0` with `n ≥ 1` makes `s·x`
nilpotent, hence `s·x ∈ nilradical ≤ J`, i.e. `s ∈ (J : x) ≤ m`, a contradiction (and `n = 0`
gives `s = 0 ∈ m`).  So some prime `q` is disjoint from `S`; `q ≤ m` because `S` contains the
complement of `m`, and `x ∉ q` because `x ∈ S`.  But `q` is maximal
(`isMaximal_of_isPrime_of_semiArtinian`) and `q ≤ m ≠ ⊤`, so `q = m ∋ x` — contradiction.
Hence `1 = a + b·x` with `a·x ∈ J`, and `x - x·b·x = a·x ∈ J`. -/
theorem exists_sub_mul_mem_jacobson_of_semiArtinian (hsa : P177.left R) (x : R) :
    ∃ y : R, x - x * y * x ∈ Ring.jacobson R := by
  have hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a := fun _ ha =>
    isNilpotent_of_mem_jacobson_of_semiArtinian hsa ha
  set J : Ideal R := Ring.jacobson R with hJ
  -- the ideal `(J : x) = {a | a * x ∈ J}`
  let C : Ideal R :=
    { carrier := {a : R | a * x ∈ J}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simpa [add_mul] using J.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        simpa [smul_eq_mul, mul_assoc] using J.mul_mem_left c ha }
  have hmemC : ∀ a : R, a ∈ C ↔ a * x ∈ J := fun _ => Iff.rfl
  have htop : C ⊔ Ideal.span {x} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hNm⟩ := Ideal.exists_le_maximal _ hne
    have hxm : x ∈ m := hNm (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hCm : C ≤ m := le_trans le_sup_left hNm
    -- the multiplicative set `{s * xⁿ : s ∉ m}`
    let S : Submonoid R :=
      { carrier := {t : R | ∃ s : R, s ∉ m ∧ ∃ n : ℕ, t = s * x ^ n}
        one_mem' := ⟨1, fun h => hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h), 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨s, hs, n, rfl⟩ ⟨t, ht, k, rfl⟩
          refine ⟨s * t, fun h => ?_, n + k, by ring⟩
          rcases hm.isPrime.mem_or_mem h with h | h
          exacts [hs h, ht h] }
    have hdisj : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
      rw [Set.disjoint_left]
      rintro a ha ⟨s, hs, n, rfl⟩
      have h0 : s * x ^ n = 0 := by simpa using ha
      match n with
      | 0 =>
        have hs0 : s = 0 := by simpa using h0
        exact hs (hs0 ▸ m.zero_mem)
      | (n + 1) =>
        have hnp : (s * x) ^ (n + 1) = 0 := by
          have : (s * x) ^ (n + 1) = s ^ n * (s * x ^ (n + 1)) := by ring
          rw [this, h0, mul_zero]
        have : s * x ∈ J :=
          nilradical_le_jacobson R (mem_nilradical.mpr ⟨n + 1, hnp⟩)
        exact hs (hCm ((hmemC s).mpr this))
    obtain ⟨q, hq, -, hqS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdisj
    have hqm : q ≤ m := by
      intro a haq
      by_contra hamem
      exact Set.disjoint_left.mp hqS haq ⟨a, hamem, 0, by simp⟩
    have hxq : x ∉ q := fun hxq =>
      Set.disjoint_left.mp hqS hxq ⟨1, fun h => hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h), 1,
        by simp⟩
    have hqmax : q.IsMaximal := isMaximal_of_isPrime_of_semiArtinian hsa hq
    exact hxq (hqmax.eq_of_le hm.ne_top hqm ▸ hxm)
  obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨b, ?_⟩
  have hxx : x - x * b * x = a * x := by linear_combination -x * haz - x * hb
  rw [hxx]
  exact (hmemC a).mp ha

end CommHelpers

section RadicalComm

variable {R : Type u} [Ring R]

/-- `T556`'s "`R ⧸ J(R)` is von Neumann regular", restated with commutativity as a *hypothesis*
rather than as an instance, so that it can be used in a context carrying a `Module R M`. -/
theorem exists_sub_mul_mem_jacobson_of_semiArtinian' (hcomm : ∀ a b : R, a * b = b * a)
    (hsa : P177.left R) (x : R) : ∃ y : R, x - x * y * x ∈ Ring.jacobson R := by
  have : IsMulCommutative R := ⟨⟨hcomm⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact exists_sub_mul_mem_jacobson_of_semiArtinian hsa x

end RadicalComm

end DartLean
