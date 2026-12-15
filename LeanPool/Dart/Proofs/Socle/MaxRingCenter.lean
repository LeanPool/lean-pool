/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MaxRingPrincipal
public import LeanPool.Dart.Proofs.RingTheorems.T388
public import LeanPool.Dart.Proofs.Radicals.TNilpotent
public import LeanPool.Dart.Proofs.Annihilators.Singular
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular
public import Mathlib.Tactic.Positivity.Finset

/-!
# The centre of a left max ring is a max ring

A **left max ring** (DART `PROP_000148`, `P148.left`) is a ring over which every nonzero left
module has a maximal submodule.  This file proves that the centre `Z(R)` of a left max ring is again
a max ring (`MaxRingCenter.center`), which is `MP10_P148`.

1. **Central elements are π-regular** (`exists_pow_weakInverse`).  For central `c`, the colimit
   `M = lim→ (R --·c--> R --·c--> ⋯)` (`MaxRingPrincipal.Colim`) modulo the image `N` of stage `0`
   is `c`-torsion and `c`-divisible, and `c` acts `R`-linearly on it.  A maximal submodule `P ⊇ N`
   would have to contain every generator `[1]ₙ` (least-counterexample argument, as in
   `MaxRingPrincipal.eq_top_of_ne_bot_of_prime`), so `M ⧸ N = 0`.  Hence `[1]₁ = x [1]₀`, i.e.
   `cᵏ = x cᵏ⁺¹` for some `k`; iterating gives `cᵐ = cᵐ xᵐ cᵐ`, and
   `Center.exists_central_weakInverse` makes the weak inverse central.
2. **The nilradical of `Z(R)` is T-nilpotent.**  A central nilpotent lies in `J(R)`
   (`DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent`), and `J(R)` is left T-nilpotent
     (`T388_mirror`).
3. **Hamsher's easy direction.**  For a nonzero `Z(R)`-module `M`, `nil(Z) • M ≠ M`
   (`smul_top_ne_top_of_isLeftTNilpotent`), `Z(R)` acts von-Neumann-regularly on `M ⧸ nil(Z) • M`
   by step 1, so that quotient has a maximal submodule
   (`exists_isCoatom_of_isVonNeumannRegularOn`), which pulls back to `M`.

R. M. Hamsher, *Commutative rings over which every module has a maximal submodule*, Proc. Amer.
Math. Soc. **18** (1967) 1133–1137.
-/

@[expose] public section



universe u

namespace DartLean

namespace MaxRingCenter

open MaxRingPrincipal

variable {R : Type u} [Ring R]

/-- In a left max ring, for **central** `d` the colimit `lim→ (R --·d--> R --·d--> ⋯)` is generated
by the image of `1` from stage `0`. -/
theorem span_gen_zero_eq_top {d : R} (hd : ∀ a : R, d * a = a * d)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) :
    Submodule.span R {Colim.gen d 0} = ⊤ := by
  classical
  set N : Submodule R (Colim d) := Submodule.span R {Colim.gen d 0} with hN_def
  by_contra hN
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
  obtain ⟨n, hn, hlt⟩ : ∃ n, v n ∉ P ∧ ∀ k, k < n → v k ∈ P :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => exact absurd hv0 hn
    | succ m => exact ⟨m, rfl⟩
  have hvm : v m ∈ P := hlt m (Nat.lt_succ_self m)
  have hsup : Submodule.span R {v (m + 1)} ⊔ P = ⊤ := by
    refine hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hn ?_)
    rw [hcon]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hmem : v (m + 1 + 1) ∈ Submodule.span R {v (m + 1)} ⊔ P := by
    rw [hsup]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hmem
  obtain ⟨y, hy, p, hp, hsum⟩ := hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine hn ?_
  have key : v (m + 1) = a • v m + d • p := by
    rw [← hvd (m + 1), ← hsum, smul_add, smul_smul, hd a, ← smul_smul, hvd m]
  rw [key]
  exact P.add_mem (P.smul_mem a hvm) (P.smul_mem d hp)

/-- In a left max ring, every central `d` satisfies `dᵏ = x dᵏ⁺¹` for some `k` and `x`. -/
theorem exists_pow_eq_mul_pow_succ {d : R} (hd : ∀ a : R, d * a = a * d)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) :
    ∃ (k : ℕ) (x : R), d ^ k = x * d ^ (k + 1) := by
  have h1 : Colim.gen d 1 ∈ Submodule.span R {Colim.gen d 0} := by
    rw [span_gen_zero_eq_top hd hmax]; exact Submodule.mem_top
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h1
  have h2 : Colim.of d 1 (x * d) = Colim.of d 1 1 := by
    have hs : sysMap d 0 1 (Nat.zero_le 1) x = x * d := by simp
    rw [← hs, Module.DirectLimit.of_f, ← Colim.smul_gen, hx]
    rfl
  obtain ⟨j, _, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h2
  simp only [sysMap_apply, one_mul] at hj
  refine ⟨j - 1, x, ?_⟩
  rw [← hj, mul_assoc, ← pow_succ']

/-- **Central elements of a left max ring are π-regular, with a central weak inverse.** -/
theorem exists_pow_weakInverse {d : R} (hd : ∀ a : R, d * a = a * d)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) :
    ∃ (k : ℕ) (v : Subring.center R), d ^ (k + 1) = d ^ (k + 1) * v * d ^ (k + 1) := by
  obtain ⟨k, x, hk⟩ := exists_pow_eq_mul_pow_succ hd hmax
  have hdx : ∀ n : ℕ, d ^ n * x = x * d ^ n := fun n => ((Commute.pow_left (hd x) n)).eq
  have hm : d ^ (k + 1) = x * d ^ (k + 1 + 1) := by
    rw [pow_succ, hk, mul_assoc, ← pow_succ]
  have key : ∀ n : ℕ, d ^ (k + 1) = x ^ n * d ^ (n + (k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, pow_add, hm, ← mul_assoc (d ^ n), hdx n, mul_assoc, ← mul_assoc (x ^ n),
        ← pow_succ, ← pow_add]
      congr 2
      omega
  have ht : d ^ (k + 1) = d ^ (k + 1) * x ^ (k + 1) * d ^ (k + 1) := by
    conv_lhs => rw [key (k + 1)]
    rw [(Commute.pow_pow (hd x) (k + 1) (k + 1)).eq, mul_assoc, ← pow_add]
  have hc : ∀ g : R, g * d ^ (k + 1) = d ^ (k + 1) * g := fun g =>
    ((Commute.pow_left (hd g) (k + 1))).eq.symm
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hc ht
  exact ⟨k, v, hv⟩

/-- A central nilpotent element lies in the Jacobson radical. -/
theorem mem_jacobson_of_isNilpotent_of_central {z : R} (hz : ∀ a : R, a * z = z * a)
    (hn : IsNilpotent z) : z ∈ Ring.jacobson R := by
  refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := Ideal.span {z}) ?_
    (Ideal.subset_span rfl)
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, by rw [Commute.mul_pow (hz a), hn, mul_zero]⟩

/-- **Hamsher's easy direction, π-regular form.**  A commutative ring whose nilradical is
T-nilpotent and in which every element has a power with a weak inverse is a max ring. -/
theorem exists_isCoatom_of_piRegular {A : Type*} [CommRing A]
    (hT : IsLeftTNilpotent (nilradical A))
    (hpi : ∀ a : A, ∃ (k : ℕ) (v : A), a ^ (k + 1) = a ^ (k + 1) * v * a ^ (k + 1))
    (M : Type*) [AddCommGroup M] [Module A M] [Nontrivial M] :
    ∃ N : Submodule A M, IsCoatom N := by
  set I : Ideal A := nilradical A with hI
  have hne : I • (⊤ : Submodule A M) ≠ ⊤ := smul_top_ne_top_of_isLeftTNilpotent hT
  set K : Submodule A M := I • (⊤ : Submodule A M) with hK
  have hntq : Nontrivial (M ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hne
  have hreg : IsVonNeumannRegularOn A (M ⧸ K) := by
    intro a
    obtain ⟨k, v, hvZ⟩ := hpi a
    set e : A := v * a ^ (k + 1) with he
    have heid : IsIdempotentElem (1 - e) := by
      refine IsIdempotentElem.one_sub ?_
      change e * e = e
      calc e * e = v * (a ^ (k + 1) * v * a ^ (k + 1)) := by rw [he]; ring
        _ = e := by rw [← hvZ]
    have hnil : IsNilpotent (a * (v * a ^ k) * a - a) := by
      refine ⟨k + 1, ?_⟩
      have h1 : a * (v * a ^ k) * a - a = -(a * (1 - e)) := by rw [he]; ring
      have h2 : a ^ (k + 1) * (1 - e) = 0 := by
        rw [mul_sub, mul_one, he, ← mul_assoc, ← hvZ, sub_self]
      rw [h1, neg_pow, mul_pow, heid.pow_succ_eq, h2, mul_zero]
    refine ⟨v * a ^ k, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K z
    have hmem : (a * (v * a ^ k) * a - a) • y ∈ K :=
      Submodule.smul_mem_smul (by rw [hI, mem_nilradical]; exact hnil) Submodule.mem_top
    have heq : (Submodule.Quotient.mk ((a * (v * a ^ k) * a) • y) : M ⧸ K)
        = (Submodule.Quotient.mk (a • y) : M ⧸ K) :=
      (Submodule.Quotient.eq K).mpr (by rwa [← sub_smul])
    simpa using heq
  exact exists_isCoatom_of_quotient (K := K)
    (exists_isCoatom_of_isVonNeumannRegularOn (M := M ⧸ K) mul_comm hreg)

/-- **The centre of a left max ring is a max ring.** -/
theorem center (h : P148.left R) : P148.left (Subring.center R) := by
  have hmax := h
  dsimp only [P148, RingProperty.left] at hmax ⊢
  intro M _ _ hnt
  -- `nil(Z(R))` is left T-nilpotent.
  have hT : IsLeftTNilpotent (nilradical (Subring.center R)) := by
    intro f hf
    have hJ : ∀ i, (f i : R) ∈ Ring.jacobson R := fun i =>
      mem_jacobson_of_isNilpotent_of_central (Subring.mem_center_iff.1 (f i).property)
        ((mem_nilradical.1 (hf i)).map (Subring.center R).subtype)
    obtain ⟨n, hn⟩ := T388_mirror h (fun i => (f i : R)) hJ
    refine ⟨n, Subtype.ext ?_⟩
    rw [ZeroMemClass.coe_zero, ← hn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    rfl
  have hpi : ∀ a : Subring.center R, ∃ (k : ℕ) (v : Subring.center R),
      a ^ (k + 1) = a ^ (k + 1) * v * a ^ (k + 1) := by
    intro a
    obtain ⟨k, v, hv⟩ := exists_pow_weakInverse (d := (a : R))
      (fun b => (Subring.mem_center_iff.1 a.property b).symm) hmax
    exact ⟨k, v, Subtype.ext (by simpa using hv)⟩
  exact exists_isCoatom_of_piRegular hT hpi M

end MaxRingCenter

end DartLean
