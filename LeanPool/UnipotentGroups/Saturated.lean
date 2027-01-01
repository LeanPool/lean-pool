/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.UnipotentGroups.PolynomialHopf
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Saturated Hopf subalgebras

Let `j : B → A` be an injective morphism of commutative Hopf algebras over an algebraically closed
field, `A` being a domain of finite type. The Hopf algebra `B` is *saturated* in `A` if every `c`
in `A` algebraic over `B`, with `Δc - c ⊗ 1 - 1 ⊗ c` in `B ⊗ B`, is in `B`.

* `exists_common`: the Euclidean algorithm for the additive polynomials. If `a` and `c` are related
  by an additive relation modulo a saturated `B`, they are additive polynomials in a same `g`,
  modulo `B`.
* `exists_saturated_step`: if `B` is saturated and `a ∉ B` has `Δa - a ⊗ 1 - 1 ⊗ a` in `B ⊗ B`,
  there is such an element `a'` with `B[a']` saturated.
-/

@[expose] public section

namespace LeanPool.UnipotentGroups

open TensorProduct Coalgebra Polynomial

universe u

-- `B[X]` has here the structure of `polyHopf`, and not the one of a monoid algebra
attribute [-instance] AddMonoidAlgebra.instCoalgebra AddMonoidAlgebra.instBialgebra
  AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instHopfAlgebra

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (j : B →ₐc[k] A)

/-- The elements of `A` which are additive modulo `B ⊗ B`. -/
noncomputable def addMod : Submodule k A :=
  (LinearMap.range (sq j).toLinearMap).comap (defect (Bialgebra.comulAlgHom k A))

theorem mem_addMod {c : A} :
    c ∈ addMod j ↔ ∃ φ, defect (Bialgebra.comulAlgHom k A) c = sq j φ :=
  exists_congr fun _ ↦ eq_comm

/-- The saturated Hopf subalgebras. -/
def Saturated : Prop :=
  ∀ c ∈ addMod j, ∀ P : B[X], P ≠ 0 → P.eval₂ (j : B →+* A) c = 0 → ∃ b, j b = c

variable (p : ℕ)

/-- The elements `b + ∑ γ_i g ^ (p ^ i)`, with `b` in `B` and `γ_i` in `k`. -/
def additiveSpan (g : A) : Submodule k A :=
  LinearMap.range (j : B →ₐ[k] A).toLinearMap ⊔ Submodule.span k (Set.range fun i ↦ g ^ p ^ i)

variable {j p}

theorem mem_additiveSpan {g x : A} : x ∈ additiveSpan j p g ↔
    ∃ (b : B) (n : ℕ) (δ : ℕ → k), x = j b + ∑ i ∈ Finset.range n, δ i • g ^ p ^ i := by
  constructor
  · intro hx
    obtain ⟨_, ⟨b, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨δ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
    refine ⟨b, δ.support.sup id + 1, δ, congrArg (_ + ·) ?_⟩
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.1 hi]
    exact zero_smul k _
  · rintro ⟨b, n, δ, rfl⟩
    exact add_mem (Submodule.mem_sup_left ⟨b, rfl⟩) (sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)))

theorem range_le_additiveSpan (g : A) (b : B) : j b ∈ additiveSpan j p g :=
  Submodule.mem_sup_left ⟨b, rfl⟩

theorem self_mem_additiveSpan (g : A) : g ∈ additiveSpan j p g :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨0, by simp⟩)

theorem additiveSpan_le_evX (g : A) {x : A} (hx : x ∈ additiveSpan j p g) :
    ∃ P : B[X], evX j g P = x := by
  obtain ⟨b, n, δ, rfl⟩ := mem_additiveSpan.1 hx
  refine ⟨C b + ∑ i ∈ Finset.range n, δ i • X ^ p ^ i, ?_⟩
  simp only [map_add, map_sum, map_smul, map_pow, evX_C, evX_X]

variable [Fact p.Prime] [CharP k p]

theorem additiveSpan_pow {g x : A} (hx : x ∈ additiveSpan j p g) (l : ℕ) :
    x ^ p ^ l ∈ additiveSpan j p g := by
  cases subsingleton_or_nontrivial A with
  | inl h => rw [Subsingleton.elim (x ^ p ^ l) x]; exact hx
  | inr h =>
    have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
    obtain ⟨b, n, δ, rfl⟩ := mem_additiveSpan.1 hx
    rw [add_pow_char_pow, sum_pow_char_pow, ← map_pow]
    refine add_mem (range_le_additiveSpan _ _) (sum_mem fun i _ ↦ ?_)
    rw [_root_.smul_pow, ← pow_mul, ← pow_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i + l, rfl⟩))

theorem addMod_pow {x : A} (hx : x ∈ addMod j) (l : ℕ) : x ^ p ^ l ∈ addMod j := by
  obtain ⟨φ, hφ⟩ := (mem_addMod j).1 hx
  exact (mem_addMod j).2 ⟨φ ^ p ^ l, by rw [defect_pow, hφ, map_pow]⟩

omit [CharP k p] in
/-- A saturated `B` has no additive torsion. -/
theorem Saturated.mem_of_sum [Nontrivial B] (hs : Saturated j) {c : A} (hc : c ∈ addMod j) {m : ℕ}
    {γ : ℕ → k} (hγ : ∃ i < m, γ i ≠ 0) {b : B}
    (h : ∑ i ∈ Finset.range m, γ i • c ^ p ^ i = j b) : ∃ b, j b = c := by
  have hp : p.Prime := Fact.out
  obtain ⟨l, hl, hl0⟩ := hγ
  refine hs c hc (∑ i ∈ Finset.range m, C (algebraMap k B (γ i)) * X ^ p ^ i - C b) ?_ ?_
  · intro h0
    have h1 := congrArg (fun P : B[X] ↦ P.coeff (p ^ l)) h0
    simp only [coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
      coeff_C_of_ne_zero (pow_ne_zero l hp.ne_zero), sub_zero, Polynomial.coeff_zero,
      (Nat.pow_right_injective hp.two_le).eq_iff] at h1
    rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi.symm, mul_zero])
      fun h ↦ absurd (Finset.mem_range.2 hl) h, ite_eq_left rfl, mul_one] at h1
    exact hl0 ((algebraMap k B).injective (h1.trans (map_zero _).symm))
  · rw [eval₂_sub, eval₂_finsetSum, eval₂_C]
    refine sub_eq_zero.2 (Eq.trans ?_ h)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, Algebra.smul_def]
    exact congrArg (· * _) (AlgHomClass.commutes j (γ i))

/-- **The Euclidean algorithm** for the additive polynomials modulo a saturated Hopf subalgebra. -/
theorem exists_common [Nontrivial B] [PerfectRing k p] (hs : Saturated j) (N : ℕ) :
    ∀ m n : ℕ, m + n ≤ N → ∀ a ∈ addMod j, ∀ c ∈ addMod j, ∀ γ δ : ℕ → k,
      ((∃ i < m, γ i ≠ 0) ∨ ∃ i < n, δ i ≠ 0) →
      (∃ b, ∑ i ∈ Finset.range m, γ i • c ^ p ^ i + ∑ i ∈ Finset.range n, δ i • a ^ p ^ i = j b) →
      ∃ g ∈ addMod j, a ∈ additiveSpan j p g ∧ c ∈ additiveSpan j p g := by
  have hp : p.Prime := Fact.out
  induction N with
  | zero =>
    intro m n hmn a _ c _ γ δ hne _
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by lia
    rcases hne with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ <;> exact absurd hi (Nat.not_lt_zero i)
  | succ N ih =>
    have key : ∀ r m : ℕ, (m + 1) + (r + m + 1) ≤ N + 1 → ∀ a ∈ addMod j, ∀ c ∈ addMod j,
        ∀ γ δ : ℕ → k, γ m ≠ 0 → (∃ b, ∑ i ∈ Finset.range (m + 1), γ i • c ^ p ^ i +
          ∑ i ∈ Finset.range (r + m + 1), δ i • a ^ p ^ i = j b) →
        ∃ g ∈ addMod j, a ∈ additiveSpan j p g ∧ c ∈ additiveSpan j p g := by
      intro r m hmr a ha c hc γ δ hγ ⟨b, hb⟩
      obtain ⟨l, hl⟩ := (bijective_iterateFrobenius k p m).2 ((γ m)⁻¹ * δ (r + m))
      rw [iterateFrobenius_def] at hl
      have hc' : c + l • a ^ p ^ r ∈ addMod j :=
        add_mem hc (Submodule.smul_mem _ _ (addMod_pow ha r))
      let δ' : ℕ → k := fun i ↦ if r ≤ i then γ (i - r) * l ^ p ^ (i - r) else 0
      have hδ1 (i : ℕ) : δ' (r + i) = γ i * l ^ p ^ i := by
        simp only [δ', Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      have hδ0 {i : ℕ} (hi : i < r) : δ' i = 0 := ite_eq_right (not_le.2 hi)
      have h1 : ∑ i ∈ Finset.range (r + m + 1), δ' i • a ^ p ^ i =
          ∑ i ∈ Finset.range (m + 1), γ i • (l • a ^ p ^ r) ^ p ^ i := by
        rw [add_assoc, Finset.sum_range_add, Finset.sum_eq_zero fun i hi ↦ by
          rw [hδ0 (Finset.mem_range.1 hi), zero_smul], zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hδ1, _root_.smul_pow, mul_smul, ← pow_mul, ← pow_add]
      have h2 : ∑ i ∈ Finset.range (m + 1), γ i • (c + l • a ^ p ^ r) ^ p ^ i =
          ∑ i ∈ Finset.range (m + 1), γ i • c ^ p ^ i +
            ∑ i ∈ Finset.range (m + 1), γ i • (l • a ^ p ^ r) ^ p ^ i := by
        cases subsingleton_or_nontrivial A with
        | inl h => exact Subsingleton.elim _ _
        | inr h =>
          have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [add_pow_char_pow, smul_add]
      have h3 : δ (r + m) - δ' (r + m) = 0 := by
        rw [hδ1, hl, mul_inv_cancel_left₀ hγ, sub_self]
      obtain ⟨g, hg, hag, hcg⟩ := ih (m + 1) (r + m) (by lia) a ha _ hc' γ (fun i ↦ δ i - δ' i)
        (Or.inl ⟨m, Nat.lt_succ_self m, hγ⟩) ⟨b, by
          have h4 := Finset.sum_range_succ (fun i ↦ (δ i - δ' i) • a ^ p ^ i) (r + m)
          rw [h3, zero_smul, add_zero] at h4
          rw [← h4, h2, ← h1, ← hb]
          simp only [sub_smul, Finset.sum_sub_distrib]
          ring⟩
      refine ⟨g, hg, hag, ?_⟩
      have := sub_mem hcg (Submodule.smul_mem _ l (additiveSpan_pow hag r))
      rwa [add_sub_cancel_right] at this
    intro m n hmn a ha c hc γ δ hne ⟨b, hb⟩
    obtain _ | m := m
    · rw [Finset.sum_range_zero, zero_add] at hb
      obtain ⟨b', rfl⟩ := hs.mem_of_sum ha
        (hne.resolve_left fun ⟨i, hi, _⟩ ↦ Nat.not_lt_zero i hi) hb
      exact ⟨c, hc, range_le_additiveSpan _ _, self_mem_additiveSpan _⟩
    obtain _ | n := n
    · rw [Finset.sum_range_zero, add_zero] at hb
      obtain ⟨b', rfl⟩ := hs.mem_of_sum hc
        (hne.resolve_right fun ⟨i, hi, _⟩ ↦ Nat.not_lt_zero i hi) hb
      exact ⟨a, ha, self_mem_additiveSpan _, range_le_additiveSpan _ _⟩
    have hlt {γ : ℕ → k} {m : ℕ} (h0 : γ m = 0) : (∃ i < m + 1, γ i ≠ 0) → ∃ i < m, γ i ≠ 0 :=
      fun ⟨i, hi, hi0⟩ ↦ ⟨i, (Nat.lt_succ_iff_lt_or_eq.1 hi).resolve_right
        fun h ↦ hi0 (h ▸ h0), hi0⟩
    by_cases hγ : γ m = 0
    · refine ih m (n + 1) (by lia) a ha c hc γ δ (hne.imp_left (hlt hγ)) ⟨b, ?_⟩
      rwa [Finset.sum_range_succ _ m, hγ, zero_smul, add_zero] at hb
    by_cases hδ : δ n = 0
    · refine ih (m + 1) n (by lia) a ha c hc γ δ (hne.imp_right (hlt hδ)) ⟨b, ?_⟩
      rwa [Finset.sum_range_succ _ n, hδ, zero_smul, add_zero] at hb
    rcases le_total m n with h | h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact key r m (by lia) a ha c hc γ δ hγ ⟨b, hb⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
      obtain ⟨g, hg, h1, h2⟩ := key r n (by lia) c hc a ha δ γ hδ ⟨b, by rw [add_comm, hb]⟩
      exact ⟨g, hg, h2, h1⟩

omit [Fact p.Prime] [CharP k p] in
theorem Saturated.evX_injective (hs : Saturated j) {a : A} (ha : a ∈ addMod j)
    (ha' : ∀ b, j b ≠ a) : Function.Injective (evX j a) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  by_contra h0
  obtain ⟨b, hb⟩ := hs a ha P h0 hP
  exact ha' b hb

section Poly

variable [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

instance : Algebra.FiniteType k B[X] := .trans (S := B) inferInstance inferInstance

variable {a : A} {s : B ⊗[k] B} (has : defect (Bialgebra.comulAlgHom k A) a = sq j s)
  (hinj : Function.Injective (evX j a))

include has hinj

omit [Fact p.Prime] [CharP k p] in
/-- The elements additive modulo `B ⊗ B` which are quotients of elements of `B[a]` are in
`B[a]`. -/
theorem exists_evX_of_mul {c : A} (hc : c ∈ addMod j) {u v : B[X]} (hv : v ≠ 0)
    (h : evX j a v * c = evX j a u) : ∃ P, evX j a P = c := by
  obtain ⟨φ, hφ⟩ := (mem_addMod j).1 hc
  let := polyHopf has hinj
  exact mem_range_of_mul (polyHom has hinj) hinj (φ := incl k B φ)
    (hφ.trans (map_evX_incl j a φ).symm) hv h

/-- An element additive modulo `B ⊗ B` and algebraic over `B[a]` has an additive polynomial in
the additive span of `a`. -/
theorem exists_additive_relation_poly [IsDomain (B ⊗[k] B)] {c : A}
    (hc : c ∈ addMod j) {Q : B[X][X]} (hQ : Q ≠ 0)
    (h : Q.eval₂ (evX j a : B[X] →+* A) c = 0) : ∃ (m : ℕ) (γ : ℕ → k),
      c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i ∈ additiveSpan j p a := by
  obtain ⟨φ, hφ⟩ := (mem_addMod j).1 hc
  let := polyHopf has hinj
  have : IsDomain (B[X] ⊗[k] B[X]) := isDomain_poly k
  have hφ' : defect (Bialgebra.comulAlgHom k A) c = sq (polyHom has hinj) (incl k B φ) :=
    hφ.trans (map_evX_incl j a φ).symm
  obtain ⟨m, γ, b, hb⟩ := exists_additive_relation (polyHom has hinj) hinj p hφ' hQ h
  refine ⟨m, γ, ?_⟩
  have h1 : defect (Bialgebra.comulAlgHom k B[X]) b =
      incl k B (φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • φ ^ p ^ i) := by
    apply sq_injective (polyHom has hinj) hinj
    have h2 : sq (polyHom has hinj) (defect (Bialgebra.comulAlgHom k B[X]) b) =
        defect (Bialgebra.comulAlgHom k A) (polyHom has hinj b) := by
      rw [defect_apply, defect_apply, map_sub, map_sub, sq_comul, sq_tmul, sq_tmul, map_one]
    rw [h2, ← hb, map_add, defect_sum, defect_pow, hφ']
    simp only [map_add, map_sum, map_smul, map_pow]
  obtain ⟨_, ⟨b', rfl⟩, y, hy, hby⟩ := Submodule.mem_sup.1 (mem_additive_of_defect_mem p
    (Bialgebra.counitAlgHom k B) (comul_poly_C has hinj) (comul_poly_X has hinj) _ b le_rfl
      ⟨_, h1.symm⟩)
  rw [hb]
  change evX j a b ∈ _
  rw [← hby, map_add]
  refine add_mem ?_ ?_
  · change evX j a (C b') ∈ _
    rw [evX_C]
    exact range_le_additiveSpan _ _
  · clear hby
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [map_pow, evX_X]
      exact additiveSpan_pow (self_mem_additiveSpan a) i
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul l x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- If the elements additive modulo `B ⊗ B` which are algebraic over `B[a]` are in `B[a]`, then
`B[a]` is saturated: the characteristic `p` case. -/
theorem saturated_poly_of_charP [IsDomain (B ⊗[k] B)] [Nontrivial B] [PerfectRing k p]
    (hgood : ∀ c ∈ addMod j, ∀ Q : B[X][X], Q ≠ 0 → Q.eval₂ (evX j a : B[X] →+* A) c = 0 →
      ∃ P, evX j a P = c) : letI := polyHopf has hinj; Saturated (polyHom has hinj) := by
  let := polyHopf has hinj
  have : IsDomain (B[X] ⊗[k] B[X]) := isDomain_poly k
  intro c hc Q hQ h
  obtain ⟨ψ, hψ⟩ := (mem_addMod _).1 hc
  obtain ⟨m, γ, b, hb⟩ := exists_additive_relation (polyHom has hinj) hinj p hψ hQ h
  have h2 (b : B[X]) : sq (polyHom has hinj) (defect (Bialgebra.comulAlgHom k B[X]) b) =
      defect (Bialgebra.comulAlgHom k A) (evX j a b) := by
    rw [defect_apply, defect_apply, map_sub, map_sub, sq_comul, sq_tmul, sq_tmul, map_one]; rfl
  have h1 : ψ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • ψ ^ p ^ i =
      defect (Bialgebra.comulAlgHom k B[X]) b := by
    apply sq_injective (polyHom has hinj) hinj
    rw [h2, ← polyHom_apply has hinj, ← hb, map_add (defect _), defect_sum, defect_pow, hψ]
    simp only [map_add, map_sum, map_smul, map_pow]
  obtain ⟨g, σ, hσ⟩ := exists_sub_defect_mem p (Bialgebra.counitAlgHom k B)
    (comul_poly_C has hinj) (comul_poly_X has hinj) m γ _ b le_rfl ψ h1
  have hc' : c - evX j a g ∈ addMod j := (mem_addMod j).2 ⟨σ, by
    rw [map_sub, hψ, ← h2, ← map_sub, ← map_evX_incl j a]
    exact congrArg _ hσ.symm⟩
  obtain ⟨P, hP⟩ := hgood _ hc' (Q.comp (X + C g)) (fun h0 ↦ hQ (by
    have h3 := congrArg (fun q ↦ q.comp (X - C g)) h0
    simpa [comp_assoc] using h3)) (by
    rw [eval₂_comp, eval₂_add, eval₂_X, eval₂_C]
    refine Eq.trans ?_ h
    congr 1
    exact sub_add_cancel c _)
  exact ⟨P + g, by rw [polyHom_apply, map_add, hP, sub_add_cancel]⟩

end Poly

omit [Fact p.Prime] [CharP k p] in
/-- In characteristic zero, all the Hopf subalgebras are saturated. -/
theorem saturated_of_charZero [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [CharZero k] (hj : Function.Injective j) : Saturated j := by
  intro c hc P hP h
  obtain ⟨φ, hφ⟩ := (mem_addMod _).1 hc
  exact mem_range_of_isAlgebraic j hj hφ hP h

section Fields

variable (F : Type u) [Field F] [Algebra A F] [Algebra k F]

variable (j) in
/-- The subfield generated by `B` and an element `a₀`. -/
noncomputable def baseField (a₀ : A) : IntermediateField k F :=
  .adjoin k (Set.range (fun b ↦ algebraMap A F (j b)) ∪ {algebraMap A F a₀})

variable (j) in
/-- The subfield generated by `B`, `a₀` and `a`. -/
noncomputable def stepField (a₀ a : A) : IntermediateField (baseField j F a₀) F :=
  .adjoin _ {algebraMap A F a}

theorem evX_mem_stepField (a₀ a : A) (P : B[X]) :
    algebraMap A F (evX j a P) ∈ stepField j F a₀ a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, evX_C, evX_X]
    refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
    exact (stepField j F a₀ a).algebraMap_mem ⟨algebraMap A F (j b),
      IntermediateField.subset_adjoin _ _ (Or.inl ⟨b, rfl⟩)⟩

/-- The elements of the subfield are quotients of elements of `B[a]`. -/
theorem exists_of_mem_stepField [IsScalarTower k A F] {a₀ a : A}
    (h₀ : ∃ P, evX j a P = a₀) {x : F} (hx : x ∈ stepField j F a₀ a) :
    ∃ u v : B[X], v ≠ 0 ∧ algebraMap A F (evX j a v) * x = algebraMap A F (evX j a u) := by
  have h1 : x ∈ IntermediateField.adjoin k ((Set.range (fun b ↦ algebraMap A F (j b)) ∪
      {algebraMap A F a₀}) ∪ {algebraMap A F a}) := by
    rw [← IntermediateField.adjoin_adjoin_left]
    exact hx
  have h2 : ∀ y ∈ Algebra.adjoin k ((Set.range (fun b ↦ algebraMap A F (j b)) ∪
      {algebraMap A F a₀}) ∪ {algebraMap A F a}), ∃ P, algebraMap A F (evX j a P) = y := by
    intro y hy
    have : Algebra.adjoin k ((Set.range (fun b ↦ algebraMap A F (j b)) ∪
        {algebraMap A F a₀}) ∪ {algebraMap A F a}) ≤
        ((IsScalarTower.toAlgHom k A F).comp (evX j a)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ((⟨b, rfl⟩ | rfl) | rfl)
      · exact ⟨C b, congrArg (algebraMap A F) (evX_C j a b)⟩
      · obtain ⟨P, hP⟩ := h₀
        exact ⟨P, congrArg (algebraMap A F) hP⟩
      · exact ⟨X, congrArg (algebraMap A F) (evX_X j a)⟩
    exact this hy
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 h1
  obtain ⟨u, rfl⟩ := h2 r hr
  obtain ⟨v, rfl⟩ := h2 s hs
  by_cases h0 : algebraMap A F (evX j a v) = 0
  · have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
    exact ⟨0, 1, one_ne_zero, by rw [h0]; simp⟩
  · exact ⟨u, v, fun hv ↦ h0 (by rw [hv, map_zero, map_zero]), mul_div_cancel₀ _ h0⟩

/-- The element `a` is algebraic over the subfield generated by `B` and `a₀`. -/
theorem stepField_le (hF : Function.Injective (algebraMap A F)) (hj : Function.Injective j)
    {a₀ a : A} (h₀ : ∃ P, evX j a P = a₀) (h₀' : ∀ b, j b ≠ a₀) :
    stepField j F a₀ a ≤ algebraicClosure (baseField j F a₀) F := by
  rw [stepField, IntermediateField.adjoin_simple_le_iff, mem_algebraicClosure_iff]
  obtain ⟨P, hP⟩ := h₀
  let φ : B →+* baseField j F a₀ := ((algebraMap A F).comp (j : B →+* A)).codRestrict _
    fun b ↦ IntermediateField.subset_adjoin _ _ (Or.inl ⟨b, rfl⟩)
  have hφ : Function.Injective φ := fun x y h ↦ hj (hF (congrArg Subtype.val h))
  let y : baseField j F a₀ :=
    ⟨algebraMap A F a₀, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩
  have hd : P.natDegree ≠ 0 := fun hd ↦ h₀' (P.coeff 0) (by
    rw [← hP, ← evX_C j a, ← eq_C_of_natDegree_eq_zero hd])
  refine ⟨P.map φ - C y, fun h0 ↦ hd ?_, ?_⟩
  · have h1 := congrArg (fun q ↦ q.coeff P.natDegree) h0
    simp only [coeff_sub, coeff_map, coeff_C_of_ne_zero hd, sub_zero, Polynomial.coeff_zero] at h1
    rw [leadingCoeff_eq_zero.1 (hφ (h1.trans (map_zero φ).symm)), natDegree_zero]
  · rw [map_sub, aeval_C, aeval_def, eval₂_map]
    refine sub_eq_zero.2 ?_
    refine Eq.trans ?_ (congrArg (algebraMap A F) hP)
    rw [evX_eq_eval₂, hom_eval₂]; rfl

end Fields

/-- **The choice of the coordinate** in characteristic `p`. -/
theorem exists_good [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] B)] [Nontrivial B] [PerfectRing k p] (hj : Function.Injective j)
    (hs : Saturated j) {a₀ : A} (h₀ : a₀ ∈ addMod j) (h₀' : ∀ b, j b ≠ a₀) :
    ∃ a ∈ addMod j, (∀ b, j b ≠ a) ∧ ∀ c ∈ addMod j, ∀ Q : B[X][X], Q ≠ 0 →
      Q.eval₂ (evX j a : B[X] →+* A) c = 0 → ∃ P, evX j a P = c := by
  by_contra! hbad
  let F := FractionRing A
  have hF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have : Algebra.EssFiniteType A F := .of_isLocalization F (nonZeroDivisors A)
  have : Algebra.EssFiniteType k F := .comp k A F
  have : Algebra.EssFiniteType (baseField j F a₀) F := .of_comp k _ F
  have hfin : FiniteDimensional (baseField j F a₀)
      (algebraicClosure (baseField j F a₀) F).toSubmodule :=
    TauCeti.finiteDimensional_algebraicClosure (k := baseField j F a₀) (K := F)
  have hle {a : A} (ha : ∃ P, evX j a P = a₀) := stepField_le F hF hj ha h₀'
  have key : ∀ n : ℕ, ∃ a ∈ addMod j, (∃ P, evX j a P = a₀) ∧
      n ≤ Module.finrank (baseField j F a₀) (stepField j F a₀ a) := by
    intro n
    induction n with
    | zero => exact ⟨a₀, h₀, ⟨X, evX_X j a₀⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨a, ha, haa, hn⟩ := ih
      have ha' : ∀ b, j b ≠ a := by
        rintro b rfl
        obtain ⟨P, hP⟩ := haa
        refine h₀' (P.eval b) (hP ▸ ?_)
        exact (eval₂_at_apply (j : B →+* A) b).symm
      have hinj := hs.evX_injective ha ha'
      obtain ⟨s, has⟩ := (mem_addMod j).1 ha
      obtain ⟨c, hc, Q, hQ, hQ0, hcP⟩ := hbad a ha ha'
      obtain ⟨m, γ, h⟩ := exists_additive_relation_poly (p := p) has hinj hc hQ hQ0
      obtain ⟨b, l, δ, hδ⟩ := mem_additiveSpan.1 h
      obtain ⟨g, hg, hag, hcg⟩ := exists_common (p := p) hs _ (m + 1) l le_rfl a ha c hc
        (fun i ↦ if i = m then 1 else γ i) (fun i ↦ - δ i) (Or.inl ⟨m, Nat.lt_succ_self m, by simp⟩)
        ⟨b, by
          rw [Finset.sum_range_succ, ite_eq_left rfl, one_smul, Finset.sum_congr rfl fun i hi ↦ by
            rw [ite_eq_right (Finset.mem_range.1 hi).ne]]
          simp only [neg_smul, Finset.sum_neg_distrib]
          linear_combination hδ⟩
      obtain ⟨Pa, hPa⟩ := additiveSpan_le_evX g hag
      have hsub (P : B[X]) : ∃ P', evX j g P' = evX j a P := by
        refine ⟨P.eval₂ C Pa, ?_⟩
        rw [evX_eq_eval₂ j a, ← hPa]
        change (evX j g : B[X] →+* A) _ = _
        rw [hom_eval₂]
        congr 1
        exact RingHom.ext fun b ↦ evX_C j g b
      have hgg : ∃ P, evX j g P = a₀ := by
        obtain ⟨P, rfl⟩ := haa
        exact hsub P
      refine ⟨g, hg, hgg, ?_⟩
      have hlt : stepField j F a₀ a < stepField j F a₀ g := by
        refine lt_of_le_of_ne ?_ fun heq ↦ ?_
        · rw [stepField, IntermediateField.adjoin_simple_le_iff, ← hPa]
          exact evX_mem_stepField F a₀ g Pa
        · obtain ⟨u, v, hv, huv⟩ := exists_of_mem_stepField F haa
            (heq ▸ IntermediateField.mem_adjoin_simple_self _ _ :
              algebraMap A F g ∈ stepField j F a₀ a)
          rw [← map_mul] at huv
          obtain ⟨Pg, hPg⟩ := exists_evX_of_mul has hinj hg hv (hF huv)
          obtain ⟨Pc, hPc⟩ := additiveSpan_le_evX g hcg
          refine hcP (Pc.eval₂ C Pg) ?_
          rw [← hPc, evX_eq_eval₂ j g, ← hPg]
          change (evX j a : B[X] →+* A) _ = _
          rw [hom_eval₂]
          congr 1
          exact RingHom.ext fun b ↦ evX_C j a b
      have : FiniteDimensional (baseField j F a₀) (stepField j F a₀ g).toSubmodule :=
        Submodule.finiteDimensional_of_le (S₂ :=
          (algebraicClosure (baseField j F a₀) F).toSubmodule) (hle hgg)
      exact Nat.succ_le_of_lt (hn.trans_lt (Submodule.finrank_lt_finrank_of_lt
        (s := (stepField j F a₀ a).toSubmodule) (t := (stepField j F a₀ g).toSubmodule) hlt))
  obtain ⟨a, -, haa, hn⟩ := key
    (Module.finrank (baseField j F a₀) (algebraicClosure (baseField j F a₀) F) + 1)
  exact absurd (Submodule.finrank_mono (s := (stepField j F a₀ a).toSubmodule)
    (t := (algebraicClosure (baseField j F a₀) F).toSubmodule) (hle haa)) (not_le.2 hn)

omit [Fact p.Prime] [CharP k p] in
/-- **The step of the construction**: if `B` is saturated in `A` and is not additively closed in
`A`, there is an element `a`, additive modulo `B ⊗ B`, transcendental over `B`, with `B[a]`
saturated. -/
theorem exists_saturated_step [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain (B ⊗[k] B)] (hj : Function.Injective j) (hs : Saturated j)
    {a₀ : A} (h₀ : a₀ ∈ addMod j) (h₀' : ∀ b, j b ≠ a₀) :
    ∃ (a : A) (s : B ⊗[k] B) (has : defect (Bialgebra.comulAlgHom k A) a = sq j s)
      (hinj : Function.Injective (evX j a)),
        letI := polyHopf has hinj; Saturated (polyHom has hinj) := by
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
  obtain ⟨q, hq⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k q with hq' | rfl
  · have : Fact q.Prime := ⟨hq'⟩
    have : PerfectRing k q := PerfectField.toPerfectRing q
    obtain ⟨a, ha, ha', hgood⟩ := exists_good (p := q) hj hs h₀ h₀'
    obtain ⟨s, has⟩ := (mem_addMod j).1 ha
    have hinj := hs.evX_injective ha ha'
    exact ⟨a, s, has, hinj, saturated_poly_of_charP (p := q) has hinj hgood⟩
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨s, has⟩ := (mem_addMod j).1 h₀
    have hinj := hs.evX_injective h₀ h₀'
    let := polyHopf has hinj
    exact ⟨a₀, s, has, hinj, saturated_of_charZero hinj⟩

end LeanPool.UnipotentGroups
