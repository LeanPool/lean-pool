/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P97.Def
public import LeanPool.Dart.Proofs.RingProperties.P148.Def

import Mathlib.Data.Sym.Sym2.Init
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-! # Database of Ring Theory logic entry 000388 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The Jacobson radical maps every element of a module into any maximal submodule: if `P` is a
coatom of `Submodule R M` and `j ∈ J(R)`, then `j • m ∈ P` for every `m`.

(This is the module-theoretic form of "`J(R)` annihilates every simple module", proved here
directly from `1 - rj` being a unit, as in `T555`.) -/
theorem smul_mem_of_isCoatom {M : Type*} [AddCommGroup M] [Module R M] {P : Submodule R M}
    (hP : IsCoatom P) {j : R} (hj : j ∈ Ring.jacobson R) (m : M) : j • m ∈ P := by
  by_contra hjm
  have hmemsup : j • m ∈ P ⊔ Submodule.span R {j • m} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hlt : P < P ⊔ Submodule.span R {j • m} :=
    lt_of_le_of_ne le_sup_left (fun hc => hjm (hc ▸ hmemsup))
  have htop : P ⊔ Submodule.span R {j • m} = ⊤ := hP.2 _ hlt
  have hm : m ∈ P ⊔ Submodule.span R {j • m} := htop ▸ Submodule.mem_top
  obtain ⟨p, hp, y, hy, hpy⟩ := Submodule.mem_sup.mp hm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
  have hkey : (1 - r * j) • m = p := by
    rw [sub_smul, one_smul, mul_smul, hr, ← hpy]
    abel
  have hunit : IsUnit (1 - r * j) := by
    rw [sub_eq_add_neg]
    simpa using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
        (neg_mem (Ideal.mul_mem_left _ r hj)) 1
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  have hmP : m ∈ P := by
    have h := P.smul_mem w hp
    rwa [← hkey, smul_smul, hw, one_smul] at h
  exact hjm (P.smul_mem j hmP)

section Hamsher

variable (f : ℕ → R)

/-- The relation vector `eᵢ - fᵢ · e_{i+1}` inside the free left module `ℕ →₀ R`. -/
noncomputable def relVec (i : ℕ) : ℕ →₀ R := Finsupp.single i (1 : R) - Finsupp.single (i + 1) (f i)

/-- The submodule of relations: `N = ⟨eᵢ - fᵢ e_{i+1} : i ∈ ℕ⟩`.  The quotient `(ℕ →₀ R)/N` is the
colimit of `R --·f₀--> R --·f₁--> ⋯`. -/
noncomputable def relSubmodule : Submodule R (ℕ →₀ R) := Submodule.span R (Set.range (relVec f))

/-- Coefficient `j` of a relation combination: `(Σ cᵢ (eᵢ - fᵢ e_{i+1}))_j`. -/
theorem relVec_sum_apply (c : ℕ →₀ R) (j : ℕ) :
    (c.sum fun i a => a • relVec f i) j
      = (∑ i ∈ c.support, if i = j then c i else 0)
        - ∑ i ∈ c.support, if i + 1 = j then c i * f i else 0 := by
  change (∑ i ∈ c.support, c i • relVec f i) j = _
  rw [sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [relVec, smul_apply, sub_apply, Finsupp.single_apply, smul_eq_mul,
    mul_sub, mul_ite, mul_one, mul_zero]
  by_cases hji : j = i
  · subst j
    simp
  by_cases hji1 : j = i + 1
  · subst j
    simp
  have hij : i ≠ j := Ne.symm hji
  have hij1 : i + 1 ≠ j := by omega
  simp only [ite_eq_right hji, ite_eq_right hji1, ite_eq_right hij, ite_eq_right hij1, sub_zero]

/-- If all the "initial products" `f₀ f₁ ⋯ fₙ` are nonzero, then `e₀` is not a relation: the
colimit module is nonzero.

The proof is the classical coefficient comparison: writing `e₀ = Σ cᵢ (eᵢ - fᵢ e_{i+1})` and
reading off coefficients gives `c₀ = 1` and `c_{k+1} = c_k fₖ`, hence `c_{n+1} = f₀ f₁ ⋯ fₙ` for
every `n`; but `c` has finite support, so some `c_{n+1}` vanishes. -/
theorem single_zero_not_mem_relSubmodule
    (hne : ∀ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod ≠ 0) :
    Finsupp.single 0 (1 : R) ∉ relSubmodule f := by
  intro hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hite : ∀ k : ℕ, (if k ∈ c.support then c k else 0) = c k := by
    intro k
    by_cases hs : k ∈ c.support
    · rw [ite_eq_left hs]
    · rw [ite_eq_right hs, Finsupp.notMem_support_iff.mp hs]
  -- read off coefficient `0`
  have h0 : c 0 = 1 := by
    have h := congrArg (fun x : ℕ →₀ R => x 0) hc
    simp only [relVec_sum_apply, Finsupp.single_eq_same] at h
    rw [Finset.sum_ite_eq' c.support 0 (fun i => c i), hite] at h
    have hz : (∑ i ∈ c.support, if i + 1 = 0 then c i * f i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (Nat.succ_ne_zero i)
    rw [hz, sub_zero] at h
    exact h
  -- read off coefficient `k + 1`
  have hstep : ∀ k : ℕ, c (k + 1) = c k * f k := by
    intro k
    have h := congrArg (fun x : ℕ →₀ R => x (k + 1)) hc
    simp only [relVec_sum_apply, Finsupp.single_apply] at h
    rw [Finset.sum_ite_eq' c.support (k + 1) (fun i => c i)] at h
    have hz : (∑ i ∈ c.support, if i + 1 = k + 1 then c i * f i else 0)
        = if k ∈ c.support then c k * f k else 0 := by
      rw [← Finset.sum_ite_eq' c.support k (fun i => c i * f i)]
      exact Finset.sum_congr rfl fun i _ => if_congr (by omega) rfl rfl
    have hcs : (if k ∈ c.support then c k * f k else 0) = c k * f k := by
      by_cases hs : k ∈ c.support
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs, (Finsupp.notMem_support_iff).mp hs, zero_mul]
    rw [hz, hite, hcs] at h
    simpa using sub_eq_zero.mp (by simpa using h)
  -- `c (n+1)` is the `n`-th initial product
  have hprod : ∀ n : ℕ, c (n + 1) = (List.ofFn (fun i : Fin (n + 1) => f i)).prod := by
    intro n
    induction n with
    | zero => simp [hstep 0, h0]
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => f i)).prod
          = (List.ofFn (fun i : Fin (n + 1) => f i)).prod * f (n + 1) := by
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      rw [hstep (n + 1), ih, hlast]
  -- but `c` has finite support
  set n : ℕ := c.support.sup id with hn
  have hzero : c (n + 1) = 0 := by
    by_contra hc0
    have : n + 1 ∈ c.support := Finsupp.mem_support_iff.mpr hc0
    have hle : n + 1 ≤ n := Finset.le_sup (f := id) this
    omega
  exact hne n (by rw [← hprod n, hzero])

end Hamsher

/-- DART `LOG_000388`: "ring is max ring on the right ===> ring is T-nilpotent radical on the
right".

Both properties carry DART side code `3` ("on the right"), which is this repo's `.right` directly
(`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T417`'s docstring): `P148.right R →
    P97.right
R`, proved below as `T388` from the left-handed core `T388_mirror`.  Note the *index order* built
into `P97`'s predicate (products `f 0 * f 1 * ⋯ * f n`) is exactly the order this proof produces,
matching the treatment in `T555`.

This is Hamsher's theorem (one half of Bass' characterization of max rings: `R` is a left max ring
iff `R/J` is left semiartinian and `J` is left T-nilpotent).

Proof (contrapositive).  Suppose `fᵢ ∈ J(R)` with every initial product `f₀ f₁ ⋯ fₙ ≠ 0`.  Form
the colimit module `M = (ℕ →₀ R)/N` of `R --·f₀--> R --·f₁--> ⋯`, i.e. the free module on
`e₀, e₁, …` modulo the relations `eᵢ = fᵢ e_{i+1}`.  Then:

* `M ≠ 0`, since `e₀ ∉ N` by coefficient comparison
  (`single_zero_not_mem_relSubmodule`) — this is where the nonvanishing products are used;
* every maximal submodule `P` of `M` contains `J(R) • M` (`smul_mem_of_isCoatom`), hence contains
  every generator `ēᵢ = fᵢ · ē_{i+1}`, hence is all of `M` — contradicting `P ≠ ⊤`.

So `M` is a nonzero module with no maximal submodule, i.e. `R` is not a left max ring.

Universe note: `P148` quantifies only over modules in `Type u` (see its docstring); the module
built here is `(ℕ →₀ R) ⧸ N : Type u`, so that restriction costs nothing. -/
theorem T388_mirror : P148.left R → P97.left R := by
  dsimp [P148, P97, RingProperty.left]
  intro hmax f hf
  by_contra hcon
  push Not at hcon
  have hne : ∀ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod ≠ 0 := hcon
  set N : Submodule R (ℕ →₀ R) := relSubmodule f with hN
  -- the colimit module is nonzero
  have hnt : Nontrivial ((ℕ →₀ R) ⧸ N) := by
    refine ⟨⟨Submodule.Quotient.mk (Finsupp.single 0 (1 : R)), 0, ?_⟩⟩
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact single_zero_not_mem_relSubmodule f hne
  obtain ⟨P, hP⟩ := hmax ((ℕ →₀ R) ⧸ N) hnt
  -- every generator of the quotient lies in the maximal submodule
  have hgen : ∀ i : ℕ, (Submodule.Quotient.mk (Finsupp.single i (1 : R)) : (ℕ →₀ R) ⧸ N) ∈ P := by
    intro i
    have hrel : (Submodule.Quotient.mk (Finsupp.single i (1 : R)) : (ℕ →₀ R) ⧸ N)
        = f i • (Submodule.Quotient.mk (Finsupp.single (i + 1) (1 : R)) : (ℕ →₀ R) ⧸ N) := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      have : Finsupp.single i (1 : R) - f i • Finsupp.single (i + 1) (1 : R) = relVec f i := by
        simp [relVec, Finsupp.smul_single]
      rw [this, hN]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [hrel]
    exact smul_mem_of_isCoatom hP (hf i) _
  -- hence the maximal submodule is everything
  refine hP.1 (eq_top_iff.mpr fun m _ => ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
  have hxeq : x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
  rw [show (Submodule.Quotient.mk x : (ℕ →₀ R) ⧸ N) = N.mkQ x from rfl, hxeq, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Finsupp.smul_single_one i (x i), map_smul]
  exact P.smul_mem _ (hgen i)

@[dart_ring_theorem]
theorem T388 : P148.right R → P97.right R := T388_mirror (R := Rᵐᵒᵖ)

end DartLean
