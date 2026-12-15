/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.Socle
public import LeanPool.Dart.Proofs.QuasiFrobenius.DualRing

/-! # Johns rings: one-sided Noetherian dual rings

A ring is a **right Johns ring** if it is right Noetherian and every right ideal is an annihilator
(`rl(T) = T`); this is exactly the hypothesis of DART's `LOG_000595`.  Under this repo's
left-handed convention we work throughout with the mirror image, the **left Johns rings**: left
Noetherian rings in which `lr(L) = L` for every left ideal `L` (`IsLeftDualRing`).

The file develops Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Lemma 8.6 and
Lemma 8.7(2)(4), mirrored:

* `exists_mul_ne_zero_isSimpleModule` — the *Claim* inside N&Y Lemma 8.6(2): every nonzero right
  ideal `x R` of a left Noetherian right P-injective ring contains an element `x * y ≠ 0`
  generating a **simple left ideal**; hence `soc(_R R)` and a fortiori `r(J)` are essential as
  *right* ideals;
* `isNilpotent_jacobson_of_johns` — `J(R)` is nilpotent (N&Y Lemma 8.6(1));
* `exists_mem_span_ne_zero_mul_eq_zero` — `r(J)` is essential as a *left* ideal (Lemma 8.6(3));
* `rightAnnihilatorIdeal_jacobson_le_leftAnnihilator_jacobson` — `r(J) ≤ l(J)` (Lemma 8.7(2));
* `socle_eq_rightAnnihilatorIdeal_jacobson_of_johns` — `soc(_R R) = r(J) = l(J)` (Lemma 8.7(2));
* `isEssential_socle_of_johns` — hence the left socle is essential in `_R R` (Lemma 8.7(4)).

Everything about right ideals is stated elementwise, so that no right ideal ever has to be
bundled as a `Submodule Rᵐᵒᵖ R`.
-/

@[expose] public section



namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-! ## Nilpotent ideals lie in the radical -/

/-! ## Left dual rings -/

/-- The content of left-dualness (`IsLeftDualRing`, from
    `DartLean/Slop/QuasiFrobenius/DualRing.lean`): an
element annihilating everything that `L` annihilates lies in `L`. -/
theorem IsLeftDualRing.mem_of_forall (hd : IsLeftDualRing R) (L : Ideal R) {x : R}
    (hx : ∀ y : R, (∀ b ∈ L, b * y = 0) → x * y = 0) : x ∈ L := by
  have h := hd L
  rw [← h]
  exact hx

/-- **Left dual ⟹ right P-injective** (N&Y §6.4, p. 143, mirrored): `l(r(a)) = R a`, in the
elementwise form used below — if `x` annihilates everything that `a` annihilates, then
`x ∈ R a`. -/
theorem IsLeftDualRing.mem_span_of_forall (hd : IsLeftDualRing R) {a x : R}
    (hx : ∀ y : R, a * y = 0 → x * y = 0) : x ∈ Ideal.span ({a} : Set R) := by
  refine hd.mem_of_forall _ fun y hy => hx y ?_
  exact hy a (Ideal.subset_span (Set.mem_singleton a))

/-! ## N&Y Lemma 8.6(2): simple left ideals inside every nonzero right ideal -/

/-- **The Claim inside N&Y Lemma 8.6(2)**, mirrored.  In a left Noetherian, right P-injective
ring (e.g. a left dual ring), every nonzero right ideal `x R` contains an element `x * y ≠ 0`
that generates a **simple left ideal**.

Proof: choose `y` with `x * y ≠ 0` and `l(x * y)` maximal among `{l(x * z) | x * z ≠ 0}` (left
Noetherian).  If `R (t * (x * y))` were a nonzero proper submodule of `R (x * y)`, right
P-injectivity would give `r(x * y) ⊊ r(t * x * y)`, i.e. some `b` with `t * x * y * b = 0` but
`x * y * b ≠ 0`; then `l(x * y) ⊊ l(x * (y * b))`, contradicting maximality. -/
theorem exists_mul_ne_zero_isSimpleModule [IsNoetherianRing R] (hd : IsLeftDualRing R) {x : R}
    (hx : x ≠ 0) :
    ∃ y : R, x * y ≠ 0 ∧ IsSimpleModule R (Ideal.span ({x * y} : Set R)) := by
  classical
  -- the family of left annihilators of the nonzero elements of `x R`
  set F : Set (Ideal R) := {L | ∃ y : R, x * y ≠ 0 ∧ L = leftAnnihilator {x * y}} with hF
  have hFne : F.Nonempty := ⟨leftAnnihilator {x * 1}, 1, by simpa using hx, rfl⟩
  obtain ⟨L, hLF, hLmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr inferInstance F hFne
  obtain ⟨y, hxy, rfl⟩ := hLF
  refine ⟨y, hxy, ?_⟩
  -- maximality, in elementwise form
  have hmax : ∀ z : R, x * z ≠ 0 → leftAnnihilator {x * y} ≤ leftAnnihilator {x * z} →
      leftAnnihilator {x * z} ≤ leftAnnihilator {x * y} := by
    intro z hz hle
    by_contra hcon
    exact hLmax _ ⟨z, hz, rfl⟩ (lt_of_le_of_ne hle fun hc => hcon (le_of_eq hc.symm))
  rw [isSimpleModule_iff_isAtom]
  constructor
  · intro hc
    exact hxy (by simpa [hc] using Ideal.subset_span (Set.mem_singleton (x * y)))
  intro N hN
  by_contra h
  -- pick a nonzero `t * (x * y)` in `N`
  obtain ⟨u, huN, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hN.le huN)
  have htne : t * (x * y) ≠ 0 := by rw [ht]; exact hu0
  -- `r(x*y) ⊆ r(t*x*y)` is an equality, else maximality of `l(x*y)` is contradicted
  have hrr : ∀ b : R, t * (x * y) * b = 0 → x * y * b = 0 := by
    intro b hb
    by_contra hxyb
    have hle : leftAnnihilator {x * y} ≤ leftAnnihilator {x * (y * b)} := by
      intro c hc
      simp only [mem_leftAnnihilator_singleton] at hc ⊢
      have : c * (x * (y * b)) = c * (x * y) * b := by rw [← mul_assoc x y b, ← mul_assoc]
      rw [this, hc, zero_mul]
    have hyb : x * (y * b) ≠ 0 := by rwa [← mul_assoc]
    have hback := hmax (y * b) hyb hle
    have htmem : t ∈ leftAnnihilator {x * (y * b)} := by
      simp only [mem_leftAnnihilator_singleton, ← mul_assoc]
      simpa [mul_assoc] using hb
    have := hback htmem
    simp only [mem_leftAnnihilator_singleton] at this
    exact htne this
  -- hence `x * y ∈ R (t * x * y) ⊆ N` by right P-injectivity, contradicting `N < span {x*y}`
  have hmem : x * y ∈ Ideal.span ({t * (x * y)} : Set R) :=
    hd.mem_span_of_forall (a := t * (x * y)) hrr
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
  have hxyN : x * y ∈ N := by
    rw [← hs, ht]
    exact Ideal.mul_mem_left N s huN
  exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxyN)) hN.not_ge

/-! ## N&Y Lemma 8.6(1): the radical of a left Johns ring is nilpotent -/

/-- N&Y Lemma 8.6(2) mirrored, in elementwise form: **`r(J(R))` meets every nonzero right
ideal** — a simple left ideal is killed by the radical, so the element produced by
`exists_mul_ne_zero_isSimpleModule` lies in `r(J(R))`. -/
theorem exists_mul_ne_zero_jacobson_mul_eq_zero [IsNoetherianRing R] (hd : IsLeftDualRing R)
    {x : R} (hx : x ≠ 0) :
    ∃ y : R, x * y ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, j * (x * y) = 0 := by
  obtain ⟨y, hxy, hsimple⟩ := exists_mul_ne_zero_isSimpleModule hd hx
  refine ⟨y, hxy, fun j hj => ?_⟩
  have hle : Ideal.span ({x * y} : Set R) ≤ Ring.socle R := TauCeti.le_socle hsimple
  exact jacobson_mul_socle_eq_zero hj (hle (Ideal.subset_span rfl))

/-- **N&Y Lemma 8.6(1)**, mirrored: the Jacobson radical of a left Noetherian left dual ring is
nilpotent.

`r(J ^ k)` is an ascending chain of left ideals, so it stabilises at some `k ≥ 1`.  If
`J ^ k ≠ 0`,
pick `x` with `J ^ k x ≠ 0` and `l(x)` maximal among such (left Noetherian).  Then
`J ^ (2 * k) x ≠ 0` because `r(J ^ (2 * k)) = r(J ^ k)`, so `c * (b * x) ≠ 0` for some
`b, c ∈ J ^ k`; applying `exists_mul_ne_zero_jacobson_mul_eq_zero` to `b * x` gives `d` with
`b * x * d ≠ 0` and `J (b * x * d) = 0`.  Then `l(x) < l(x * d)` while `J ^ k (x * d) ≠ 0`,
contradicting maximality. -/
theorem isNilpotent_jacobson_of_johns [IsNoetherianRing R] (hd : IsLeftDualRing R) :
    IsNilpotent (Ring.jacobson R) := by
  classical
  set J := Ring.jacobson R with hJ
  -- the ascending chain `k ↦ r(J ^ k)`
  let f : ℕ →o Ideal R :=
    ⟨fun k => rightAnnihilatorIdeal (J ^ k), fun k m hkm z hz j hj =>
      hz j (Ideal.pow_le_pow_right hkm hj)⟩
  obtain ⟨k₀, hk₀⟩ :=
    (monotone_stabilizes_iff_noetherian (R := R) (M := R)).mpr inferInstance f
  refine ⟨k₀ + 1, ?_⟩
  set k := k₀ + 1 with hk
  by_contra hne
  have hstab : rightAnnihilatorIdeal (J ^ k) = rightAnnihilatorIdeal (J ^ (2 * k)) := by
    have h1 := hk₀ k (by omega)
    have h2 := hk₀ (2 * k) (by omega)
    exact h1.symm.trans h2
  -- the family of left annihilators of the elements not killed by `J ^ k`
  set F : Set (Ideal R) :=
    {L | ∃ z : R, (∃ j ∈ J ^ k, j * z ≠ 0) ∧ L = leftAnnihilator {z}} with hF
  have hFne : F.Nonempty := by
    obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨leftAnnihilator {(1 : R)}, 1, ⟨j, hj, by simpa using hj0⟩, rfl⟩
  obtain ⟨L, hLF, hLmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr inferInstance F hFne
  obtain ⟨x, hxk, rfl⟩ := hLF
  -- `J ^ (2 * k) x ≠ 0`
  have hx2 : ∃ u ∈ J ^ (2 * k), u * x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj, hj0⟩ := hxk
    exact hj0 (by
      have : x ∈ rightAnnihilatorIdeal (J ^ (2 * k)) := fun u hu => hcon u hu
      rw [← hstab] at this
      exact this j hj)
  -- split `u ∈ J ^ k * J ^ k`
  have hsplit : ∃ b ∈ J ^ k, ∃ c ∈ J ^ k, c * (b * x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hu0⟩ := hx2
    refine hu0 ?_
    have heq : J ^ (k + k) = (J ^ k) * (J ^ k) := Ideal.IsTwoSided.pow_add k k
    have hu' : u ∈ (J ^ k) * (J ^ k) :=
      heq ▸ ((Ideal.pow_le_pow_right (by omega)) hu)
    refine Submodule.mul_induction_on hu' (fun b hb c hc => ?_) (fun p q hp hq => by
      rw [add_mul, hp, hq, add_zero])
    rw [mul_assoc]
    exact hcon c hc b hb
  obtain ⟨b, hb, c, hc, hbc⟩ := hsplit
  have hbx : b * x ≠ 0 := fun h => hbc (by rw [h, mul_zero])
  obtain ⟨d, hd0, hdJ⟩ := exists_mul_ne_zero_jacobson_mul_eq_zero hd hbx
  -- `l(x) < l(x * d)`
  have hle : leftAnnihilator {x} ≤ leftAnnihilator {x * d} :=
    leftAnnihilator_singleton_le_mul_right x d
  have hmem : c * b ∈ leftAnnihilator {x * d} := by
    simp only [mem_leftAnnihilator_singleton]
    have : c * b * (x * d) = c * (b * x * d) := by simp only [mul_assoc]
    rw [this]
    exact hdJ c (Ideal.pow_le_self (by omega) hc)
  have hnotmem : c * b ∉ leftAnnihilator {x} := by
    simp only [mem_leftAnnihilator_singleton, mul_assoc]
    exact hbc
  have hlt : leftAnnihilator {x} < leftAnnihilator {x * d} :=
    lt_of_le_of_ne hle fun hcon => hnotmem (hcon ▸ hmem)
  refine hLmax _ ⟨x * d, ⟨b, hb, ?_⟩, rfl⟩ hlt
  rw [← mul_assoc]
  exact hd0

/-! ## The right annihilator of a two-sided ideal, and its tower -/

/-- The right annihilator of a two-sided ideal is again two-sided. -/
instance rightAnnihilatorIdeal_isTwoSided (I : Ideal R) [I.IsTwoSided] :
    (rightAnnihilatorIdeal I).IsTwoSided :=
  ⟨fun b hx j hj => by rw [← mul_assoc, hx j hj, zero_mul]⟩

theorem rightAnnihilatorIdeal_antitone {I K : Ideal R} [I.IsTwoSided] [K.IsTwoSided]
    (h : I ≤ K) : rightAnnihilatorIdeal K ≤ rightAnnihilatorIdeal I :=
  fun _ hy j hj => hy j (h hj)

/-- A nilpotent ideal lies in the Jacobson radical. -/
theorem le_jacobson_of_isNilpotent {I : Ideal R} (h : IsNilpotent I) : I ≤ Ring.jacobson R := by
  obtain ⟨n, hn⟩ := h
  refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent fun x hx => ⟨n, ?_⟩
  have : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n
  rw [hn] at this
  simpa using this

/-! ## N&Y Lemma 8.6(3): `r(J)` is essential as a left ideal -/

/-- If a two-sided ideal `I` is nilpotent then `r(I)` is an **essential left ideal**: for
`x ≠ 0` take the last `m` with `I ^ m x ≠ 0`; any `u ∈ I ^ m` with `u * x ≠ 0` gives
`0 ≠ u * x ∈ R x` killed by `I`. -/
theorem isEssential_rightAnnihilatorIdeal_of_isNilpotent {I : Ideal R} [I.IsTwoSided]
    (hI : IsNilpotent I) : IsEssential (rightAnnihilatorIdeal I) := by
  classical
  obtain ⟨n, hn⟩ := hI
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  set P : ℕ → Prop := fun m => ∃ u ∈ I ^ m, u * x ≠ 0 with hP
  have h10 : (1 : R) ∈ I ^ 0 := by
    rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  have hP0 : P 0 := ⟨1, h10, by simpa using hx0⟩
  set m := Nat.findGreatest P n with hm
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le n) hP0
  have hnext : ∀ v ∈ I ^ (m + 1), v * x = 0 := by
    intro v hv
    by_cases hle : m + 1 ≤ n
    · have hnot : ¬ P (m + 1) := Nat.findGreatest_is_greatest (by omega) hle
      by_contra hc
      exact hnot ⟨v, hv, hc⟩
    · have : v ∈ I ^ n := (Ideal.pow_le_pow_right (by omega)) hv
      rw [hn] at this
      have hv0 : v = 0 := by simpa using this
      rw [hv0, zero_mul]
  obtain ⟨u, hu, hu0⟩ := hPm
  have hmem : u * x ∈ rightAnnihilatorIdeal I ⊓ K := by
    refine ⟨fun j hj => ?_, Ideal.mul_mem_left K u hxK⟩
    rw [← mul_assoc]
    refine hnext (j * u) ?_
    have : I ^ (m + 1) = I * I ^ m := Ideal.IsTwoSided.pow_succ m
    rw [this]
    exact Ideal.mul_mem_mul hj hu
  rw [hcon] at hmem
  exact hu0 (by simpa using hmem)

/-! ## N&Y Lemma 8.7(2): `r(J) = l(J)` -/

/-- **Mewborn–Winton step**: if `r(I)` is an essential left ideal then `r(r(I))` is nilpotent,
hence contained in `J(R)`.  (Every `a ∈ r(r(I))` is annihilated on the left by `r(I)`, so
`l(a) ⊇ r(I)` is essential.) -/
theorem rightAnnihilatorIdeal_sq_le_jacobson [IsNoetherianRing R] {I : Ideal R} [I.IsTwoSided]
    (hess : IsEssential (rightAnnihilatorIdeal I)) :
    rightAnnihilatorIdeal (rightAnnihilatorIdeal I) ≤ Ring.jacobson R := by
  refine le_jacobson_of_isNilpotent (isNilpotent_of_forall_isEssential_leftAnnihilator ?_ ?_)
  · intro a ha r
    exact Ideal.IsTwoSided.mul_mem_of_left r ha
  · intro a ha
    refine hess.mono (fun z hz => ?_)
    simpa using ha z hz

/-! ### The annihilator tower `I, r(I), r(r(I)), …` -/

private def annTower (I : Ideal R) [hI : I.IsTwoSided] : ℕ → {K : Ideal R // K.IsTwoSided}
  | 0 => ⟨I, hI⟩
  | (k + 1) =>
      ⟨@rightAnnihilatorIdeal R _ (annTower I k).val (annTower I k).property,
        @rightAnnihilatorIdeal_isTwoSided R _ (annTower I k).val (annTower I k).property⟩

/-- `annStep I k = r^k(I)`, the `k`-fold right annihilator of a two-sided ideal. -/
private def annStep (I : Ideal R) [I.IsTwoSided] (k : ℕ) : Ideal R := (annTower I k).val

private theorem annStep_zero (I : Ideal R) [I.IsTwoSided] : annStep I 0 = I := rfl

private theorem annStep_one (I : Ideal R) [I.IsTwoSided] :
    annStep I 1 = rightAnnihilatorIdeal I := rfl

private theorem annStep_two (I : Ideal R) [I.IsTwoSided] :
    annStep I 2 = rightAnnihilatorIdeal (rightAnnihilatorIdeal I) := rfl

private theorem mem_annStep_succ {I : Ideal R} [I.IsTwoSided] {k : ℕ} {x : R} :
    x ∈ annStep I (k + 1) ↔ ∀ j ∈ annStep I k, j * x = 0 := Iff.rfl

private theorem annStep_antitone {I : Ideal R} [I.IsTwoSided] {k m : ℕ}
    (h : annStep I k ≤ annStep I m) : annStep I (m + 1) ≤ annStep I (k + 1) :=
  fun _ hx => mem_annStep_succ.mpr fun j hj => mem_annStep_succ.mp hx j (h hj)

private theorem coe_annStep_succ {I : Ideal R} [I.IsTwoSided] (k : ℕ) :
    ((annStep I (k + 1) : Ideal R) : Set R) = {y : R | ∀ b ∈ annStep I k, b * y = 0} := rfl

/-- In a left dual ring the tower is recovered by left annihilators: `l(r^{k+1}(I)) = r^k(I)`. -/
private theorem leftAnnihilator_annStep_succ (hd : IsLeftDualRing R) {I : Ideal R}
    [I.IsTwoSided] (k : ℕ) :
    leftAnnihilator ((annStep I (k + 1) : Ideal R) : Set R) = annStep I k := by
  rw [coe_annStep_succ]
  exact hd (annStep I k)

/-- **N&Y Lemma 8.7(2)**, mirrored: in a left Noetherian left dual ring `J = r(r(J))`, i.e.
`r(J) ≤ l(J)`.

`r²(J) ≤ J` is the Mewborn–Winton step; applying `r` repeatedly gives an ascending chain
`r(J) ≤ r³(J) ≤ r⁵(J) ≤ ⋯` of left ideals, which stabilises.  Applying `l` (and left-duality,
which recovers `r^k(J)` from `r^{k+1}(J)`) walks the equality back down to `J = r²(J)`. -/
theorem jacobson_le_rightAnnihilatorIdeal_sq [IsNoetherianRing R] (hd : IsLeftDualRing R) :
    Ring.jacobson R
      ≤ rightAnnihilatorIdeal (rightAnnihilatorIdeal (Ring.jacobson R)) := by
  classical
  set J := Ring.jacobson R with hJ
  have hnil : IsNilpotent J := isNilpotent_jacobson_of_johns hd
  have hess : IsEssential (rightAnnihilatorIdeal J) :=
    isEssential_rightAnnihilatorIdeal_of_isNilpotent hnil
  -- `r²(J) ≤ J`
  have h20 : annStep J 2 ≤ annStep J 0 := by
    rw [annStep_two, annStep_zero]
    exact rightAnnihilatorIdeal_sq_le_jacobson hess
  -- the even steps descend, hence the odd steps ascend
  have hQ : ∀ m : ℕ, annStep J (2 * m + 2) ≤ annStep J (2 * m) := by
    intro m
    induction m with
    | zero => simpa using h20
    | succ m ih =>
        have h1 : annStep J (2 * m + 1) ≤ annStep J (2 * m + 3) := by
          have := annStep_antitone ih
          simpa [show 2 * m + 2 + 1 = 2 * m + 3 from rfl] using this
        have := annStep_antitone h1
        have hrw : 2 * (m + 1) + 2 = 2 * m + 3 + 1 := by omega
        have hrw2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hrw, hrw2]
        exact this
  have hodd : ∀ m : ℕ, annStep J (2 * m + 1) ≤ annStep J (2 * m + 3) := by
    intro m
    have := annStep_antitone (hQ m)
    simpa [show 2 * m + 2 + 1 = 2 * m + 3 from rfl] using this
  -- the ascending chain of odd steps stabilises
  let f : ℕ →o Ideal R :=
    ⟨fun m => annStep J (2 * m + 1), monotone_nat_of_le_succ fun m => by
      have := hodd m
      simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using this⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).mpr inferInstance f
  have hbase : annStep J (2 * N + 1) = annStep J (2 * N + 1 + 2) := by
    have := hN (N + 1) (by omega)
    simpa [f, show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by omega] using this
  -- walk the equality down to `J = r²(J)`
  have step : ∀ k : ℕ,
      annStep J (k + 1) = annStep J (k + 3) → annStep J k = annStep J (k + 2) := by
    intro k hk
    have h1 := leftAnnihilator_annStep_succ hd (I := J) k
    have h2 := leftAnnihilator_annStep_succ hd (I := J) (k + 2)
    rw [← h1, ← h2, show k + 2 + 1 = k + 3 from rfl, hk]
  have descend : ∀ d k : ℕ, k + d = 2 * N + 1 → annStep J k = annStep J (k + 2) := by
    intro d
    induction d with
    | zero => intro k hk; subst_vars; simpa using hbase
    | succ d ih =>
        intro k hk
        exact step k (ih (k + 1) (by omega))
  have h02 : annStep J 0 = annStep J 2 := descend (2 * N + 1) 0 (by omega)
  rw [← annStep_two, ← h02, annStep_zero]

/-! ## From annihilators to the socle -/

/-- A left ideal contained in **every** essential left ideal is contained in the socle: each of
its submodules `K` has the complement `C ⊓ N` inside it (`C` a complement of `K` in `R`), so `N`
is semisimple. -/
theorem le_socle_of_le_forall_isEssential {N : Ideal R}
    (h : ∀ L : Ideal R, IsEssential L → N ≤ L) : N ≤ Ring.socle R := by
  have hcompl : ComplementedLattice (Set.Iic N) := by
    rw [Set.Iic.complementedLattice_iff]
    intro K hK
    obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential K
    refine ⟨C ⊓ N, inf_le_right, ?_, ?_⟩
    · exact le_bot_iff.mp ((inf_le_inf_left K inf_le_left).trans hdisj.le_bot)
    · refine le_antisymm (sup_le hK inf_le_right) (le_of_eq ?_)
      have hmod : (K ⊔ C) ⊓ N = K ⊔ C ⊓ N := sup_inf_assoc_of_le C hK
      calc N = (K ⊔ C) ⊓ N := (inf_eq_right.mpr (h _ hess)).symm
        _ = K ⊔ C ⊓ N := hmod
  have := hcompl
  have : ComplementedLattice (Submodule R N) := (Submodule.mapIic N).symm.complementedLattice
  have : IsSemisimpleModule R N := ⟨⟩
  exact le_socle_of_isSemisimpleModule N

/-- **The left singular ideal of a left Noetherian ring lies in the radical** (Mewborn–Winton
plus "nilpotent ⟹ in the radical"). -/
theorem mem_jacobson_of_isEssential_leftAnnihilator_of_noetherian [IsNoetherianRing R] {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : z ∈ Ring.jacobson R := by
  refine le_jacobson_of_isNilpotent
    (isNilpotent_of_forall_isEssential_leftAnnihilator (I := singularSubmodule R R) ?_ ?_)
    (mem_singularSubmodule_self.mpr hz)
  · intro a ha r
    exact mem_singularSubmodule_self.mpr
      (IsEssential.mono (leftAnnihilator_singleton_le_mul_right a r)
        (mem_singularSubmodule_self.mp ha))
  · intro a ha
    exact mem_singularSubmodule_self.mp ha

/-- **N&Y Lemma 8.7(2)**, second half, mirrored: in a left Noetherian left dual ring, `l(J)` is
contained in every essential left ideal.  (If `L` is essential and `L y = 0` then `l(y) ⊇ L` is
essential, so `y ∈ J`; hence `l(J) ⊆ l(r(L)) = L` by left-dualness.) -/
theorem leftAnnihilator_jacobson_le_of_isEssential [IsNoetherianRing R] (hd : IsLeftDualRing R)
    {L : Ideal R} (hL : IsEssential L) :
    leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R) ≤ L := by
  intro x hx
  refine hd.mem_of_forall L fun y hy => ?_
  have hyJ : y ∈ Ring.jacobson R := by
    refine mem_jacobson_of_isEssential_leftAnnihilator_of_noetherian (hL.mono fun b hb => ?_)
    simpa using hy b hb
  exact hx y hyJ

/-! ## The payoff: `soc(_R R) = r(J) = l(J)` is essential -/

/-- **N&Y Lemma 8.7(2)(4)**, mirrored: in a left Noetherian left dual ring the left socle is the
right annihilator of the radical (equivalently its left annihilator). -/
theorem socle_eq_rightAnnihilatorIdeal_jacobson_of_johns [IsNoetherianRing R]
    (hd : IsLeftDualRing R) :
    Ring.socle R = rightAnnihilatorIdeal (Ring.jacobson R) := by
  refine le_antisymm (fun s hs => fun j hj => jacobson_mul_socle_eq_zero hj hs) ?_
  -- `r(J) ≤ l(J)` is `J ≤ r(r(J))`
  have hrl : rightAnnihilatorIdeal (Ring.jacobson R)
      ≤ leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R) := by
    intro z hz j hj
    exact (jacobson_le_rightAnnihilatorIdeal_sq hd hj) z hz
  refine hrl.trans (le_socle_of_le_forall_isEssential fun L hL => ?_)
  exact leftAnnihilator_jacobson_le_of_isEssential hd hL

/-- **N&Y Lemma 8.7(4)**, mirrored, the statement `T595` needs: the left socle of a left
Noetherian left dual ring (a "left Johns ring") is **essential** as a left ideal. -/
theorem isEssential_socle_of_johns [IsNoetherianRing R] (hd : IsLeftDualRing R) :
    IsEssential (Ring.socle R) := by
  rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd]
  exact isEssential_rightAnnihilatorIdeal_of_isNilpotent (isNilpotent_jacobson_of_johns hd)

end DartLean
