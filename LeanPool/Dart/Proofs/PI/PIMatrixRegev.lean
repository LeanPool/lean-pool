/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIGoodPermCount
public import LeanPool.Dart.Proofs.PI.PIStandardIdentity
public import LeanPool.Dart.Proofs.PI.PIMultilinearization
public import Mathlib.NumberTheory.SiegelsLemma

/-! # Matrix rings over PI rings are PI rings (Regev's theorem, integral monic form)

**Theorem** (`P51.P51_matrix_of_P51`). If `R` satisfies a monic polynomial identity (`P51 R`),
then so does `Mₙ(R)`.

This is Regev's counting argument (A. Regev, *Existence of identities in `A ⊗ B`*, Israel J. Math.
**11** (1972) 131–152; see Giambruno–Zaicev, *Polynomial Identities and Asymptotic Methods*,
Ch. 4), run over `ℤ`:

1. `R` satisfies a multilinear identity with coefficient `1` at the identity word
   (`P51.exists_multilinear`, rewritten as `exists_perm_identity`).
2. Latyshev's lemma (`Latyshev.span_perm`): every ordered product `r_{τ 0}⋯r_{τ (m-1)}` in `R` is an
   integral combination, with coefficients independent of `r`, of the products along the
   `d`-irreducible permutations, of which there are at most `d^m · d^m`
   (`Latyshev.card_goodSet_le`).
3. A multilinear polynomial `b : S_m → ℤ` is an identity of `Mₙ(R)` as soon as it vanishes on
   tuples of matrix units `single (θ k) (y k)`; entrywise that is a system of
   `≤ n^{2m} · n² · d^{2m}` integer linear equations in the `m!` unknowns `b τ`
   (`kernel_identity`).  For large `m` there are fewer equations than unknowns, and Siegel's lemma
   gives a nonzero integral solution.
4. **Monicity over `ℤ`.**  Divide the solution by the gcd of its entries (the kernel is saturated),
   use Bézout, and average the relabelings `b (τ * ·)` — the set of multilinear identities is closed
   under relabeling the variables — to reach an identity with coefficient exactly `1` at the
   identity word (`exists_identity_one`).  Every word of a multilinear polynomial has the same
   length, so this identity is monic, i.e. a `P51` witness.

(Regev's theorem is usually stated over a field; over `ℤ` a nonzero kernel vector need not have a
unit coordinate, which is why step 4 is needed.)
-/

@[expose] public section



namespace DartLean

namespace P51

namespace Regev

open Latyshev
open scoped List

/-! ### From `P51` to a permutation identity with leading coefficient `1` -/

theorem permWord_one (d : ℕ) : permWord (1 : Equiv.Perm (Fin d)) = stdWord d := by
  simp only [permWord, stdWord, Equiv.Perm.coe_one, List.ofFn_id]

theorem lift_permWord {R : Type*} [Ring R] {d : ℕ} (V : Fin d → R) (σ : Equiv.Perm (Fin d)) :
    FreeMonoid.lift V (permWord σ) = (List.ofFn fun i => V (σ i)).prod := by
  rw [FreeMonoid.lift_apply, toList_permWord, List.map_ofFn]
  rfl

/-- A ring with `P51` satisfies a multilinear identity, written over permutations, whose
coefficient at the identity permutation is `1`. -/
theorem exists_perm_identity {R : Type*} [Ring R] (h : P51 R) :
    ∃ (d : ℕ) (c : Equiv.Perm (Fin d) → ℤ), c 1 = 1 ∧
      ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0 := by
  classical
  obtain ⟨d, f, hml, hone, hid⟩ := exists_multilinear h
  refine ⟨d, fun σ => f.coeff (permWord σ), by simpa [permWord_one] using hone, fun V => ?_⟩
  let S : Finset (FreeMonoid (Fin d)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin d))).map ⟨permWord, permWord_injective⟩
  have hS : f.coeff.support ⊆ S := by
    intro w hw
    obtain ⟨hnd, hall⟩ := hml w hw
    let one : Equiv.Perm (Fin d) := 1
    have hperm : FreeMonoid.toList w ~ List.ofFn one :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_ofFn.mpr one.injective)).mpr
        fun x => ⟨fun _ => List.mem_ofFn.mpr ⟨x, rfl⟩, fun _ => hall x⟩
    obtain ⟨σ, hσ⟩ := exists_perm_ofFn_eq hperm
    refine Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    change FreeMonoid.ofList (List.ofFn σ) = w
    rw [hσ, FreeMonoid.ofList_toList]
  have := hid V
  rw [evalPI_apply, Finsupp.sum_of_support_subset _ hS (fun w c => c • FreeMonoid.lift V w)
    (fun _ _ => zero_smul _ _), Finset.sum_map] at this
  rw [← this]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.Embedding.coeFn_mk, lift_permWord]

/-! ### Multilinear polynomials given by their coefficients on permutations -/

/-- The multilinear polynomial `∑_τ h τ · x_{τ 0} ⋯ x_{τ (m-1)}`. -/
noncomputable def permPoly {m : ℕ} (h : Equiv.Perm (Fin m) → ℤ) : FreeIntAlgebra m :=
  ∑ τ : Equiv.Perm (Fin m), MonoidAlgebra.single (permWord τ) (h τ)

open scoped Classical in
theorem coeff_permPoly {m : ℕ} (h : Equiv.Perm (Fin m) → ℤ) (v : FreeMonoid (Fin m)) :
    (permPoly h).coeff v = ∑ τ : Equiv.Perm (Fin m), if permWord τ = v then h τ else 0 := by
  classical
  rw [permPoly, MonoidAlgebra.coeff_sum, sum_apply]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]

theorem coeff_permPoly_permWord {m : ℕ} (h : Equiv.Perm (Fin m) → ℤ) (τ : Equiv.Perm (Fin m)) :
    (permPoly h).coeff (permWord τ) = h τ := by
  classical
  rw [coeff_permPoly]
  rw [Finset.sum_eq_single τ (fun σ _ hσ => ite_eq_right fun h => absurd (permWord_injective h) hσ)
    (fun h => absurd (Finset.mem_univ τ) h)]
  exact ite_eq_left rfl

theorem length_le_of_mem_support_permPoly {m : ℕ} (h : Equiv.Perm (Fin m) → ℤ) :
    ∀ v ∈ (permPoly h).coeff.support, v.toList.length ≤ (permWord (1 : Equiv.Perm (Fin
      m))).toList.length := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, coeff_permPoly] at hv
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain rfl : permWord σ = v := by
    by_contra hne
    exact hσ (ite_eq_right hne)
  simp

theorem evalPI_permPoly {m : ℕ} {B : Type*} [Ring B] (h : Equiv.Perm (Fin m) → ℤ)
    (r : Fin m → B) :
    evalPI r (permPoly h) = ∑ τ, h τ • (List.ofFn fun t => r (τ t)).prod := by
  rw [permPoly, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [evalPI, MonoidAlgebra.lift_single, lift_permWord]

/-- A multilinear identity with coefficient `1` at the identity permutation is a `P51` witness. -/
theorem P51_of_perm_identity {m : ℕ} {B : Type*} [Ring B] (h : Equiv.Perm (Fin m) → ℤ)
    (h1 : h 1 = 1) (hid : ∀ r : Fin m → B, ∑ τ, h τ • (List.ofFn fun t => r (τ t)).prod = 0) :
    P51 B :=
  ⟨m, permPoly h, ⟨permWord 1, by rw [coeff_permPoly_permWord, h1],
    length_le_of_mem_support_permPoly h⟩, fun r => by rw [evalPI_permPoly, hid]⟩

/-! ### Monicity: from a nonzero identity to one with coefficient `1` -/

/-- Content extraction over `ℤ`: a nonzero integer vector is `g` times a vector whose entries
generate the unit ideal. -/
theorem exists_primitive {ι : Type*} [Fintype ι] (b : ι → ℤ) (hb : b ≠ 0) :
    ∃ (g : ℤ) (b' u : ι → ℤ), g ≠ 0 ∧ b = g • b' ∧ ∑ i, u i * b' i = 1 := by
  classical
  set I : Ideal ℤ := Ideal.span (Set.range b) with hI
  set g : ℤ := Submodule.IsPrincipal.generator I with hg
  have hIg : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
  have hdvd : ∀ i, g ∣ b i := fun i => by
    have : b i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hIg] at this
    exact Ideal.mem_span_singleton.mp this
  choose b' hb' using hdvd
  have hgI : g ∈ I := by rw [hIg]; exact Ideal.mem_span_singleton_self g
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hgI
  have hg0 : g ≠ 0 := by
    intro h0
    apply hb
    funext i
    rw [hb' i, h0, zero_mul, Pi.zero_apply]
  refine ⟨g, b', u, hg0, funext fun i => by simp [hb' i], ?_⟩
  apply mul_left_cancel₀ hg0
  rw [mul_one, Finset.mul_sum]
  conv_rhs => rw [← hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, hb' i]
  ring

/-- **Averaging relabelings.** If a primitive multilinear polynomial is an identity of `B`, some
integral combination of its relabelings is an identity of `B` with coefficient `1` at the
identity permutation. -/
theorem exists_identity_one {m : ℕ} {B : Type*} [Ring B] (b u : Equiv.Perm (Fin m) → ℤ)
    (hu : ∑ τ, u τ * b τ = 1)
    (hid : ∀ X : Fin m → B, ∑ τ, b τ • (List.ofFn fun t => X (τ t)).prod = 0) :
    ∃ h : Equiv.Perm (Fin m) → ℤ, h 1 = 1 ∧
      ∀ X : Fin m → B, ∑ τ, h τ • (List.ofFn fun t => X (τ t)).prod = 0 := by
  refine ⟨fun ρ => ∑ τ, u τ * b (τ * ρ), by simpa using hu, fun X => ?_⟩
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [← Finset.smul_sum]
  have key : ∑ ρ, b (τ * ρ) • (List.ofFn fun t => X (ρ t)).prod
      = ∑ ρ, b (τ * ρ) • (List.ofFn fun t => (fun k => X (τ⁻¹ k)) ((τ * ρ) t)).prod := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [key]
  have hsc := Equiv.sum_comp (Equiv.mulLeft τ)
    (fun ρ => b ρ • (List.ofFn fun t => (fun k => X (τ⁻¹ k)) (ρ t)).prod)
  exact (congrArg (u τ • ·) (hsc.trans (hid fun k => X (τ⁻¹ k)))).trans (smul_zero _)

/-! ### Products of matrix units -/

section MatrixUnits

variable {n : ℕ} {R : Type*} [Ring R]

/-- `PathOK es a c`: the list of edges `es` is a path from `a` to `c`. -/
def PathOK : List (Fin n × Fin n) → Fin n → Fin n → Prop
  | [], a, c => a = c
  | e :: es, a, _c => e.1 = a ∧ PathOK es e.2 _c

open scoped Classical in
theorem prod_single_apply (L : List ((Fin n × Fin n) × R)) (a c : Fin n) :
    (L.map fun p => Matrix.single p.1.1 p.1.2 p.2).prod a c
      = if PathOK (L.map Prod.fst) a c then (L.map Prod.snd).prod else 0 := by
  induction L generalizing a with
  | nil => simp [PathOK, Matrix.one_apply]
  | cons p L ih =>
    obtain ⟨⟨i, j⟩, x⟩ := p
    simp only [List.map_cons, List.prod_cons, PathOK]
    rw [Matrix.mul_apply]
    simp_rw [ih]
    by_cases hia : i = a
    · subst hia
      rw [Finset.sum_eq_single j]
      · by_cases hq : PathOK (L.map Prod.fst) j c <;> simp [hq]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hia]
      · intro k _
        simp [hia]

end MatrixUnits

/-! ### The kernel system -/

section Kernel

variable {R : Type*} [Ring R] {d : ℕ} (c : Equiv.Perm (Fin d) → ℤ)

/-- Row indices of the linear system: a matrix-unit pattern `θ`, an entry `(a, c)`, and an
irreducible permutation. -/
abbrev Idx (d m n : ℕ) := (Fin m → Fin n × Fin n) × Fin n × Fin n × (goodSet d m)

theorem card_Idx_le (d m n : ℕ) :
    Fintype.card (Idx d m n) ≤ (n * n) * (n * n * d * d) ^ m := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have := card_goodSet_le d m
  calc (n * n) ^ m * (n * (n * (goodSet d m).card))
      ≤ (n * n) ^ m * (n * (n * (d ^ m * d ^ m))) := by gcongr
    _ = (n * n) * (n * n * d * d) ^ m := by ring

open scoped Classical in
/-- The integer matrix of the linear system. -/
noncomputable def kerMat {m : ℕ} (n : ℕ) (a : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℤ) :
    Matrix (Idx d m n) (Equiv.Perm (Fin m)) ℤ :=
  fun i τ => (if PathOK (List.ofFn fun t => i.1 (τ t)) i.2.1 i.2.2.1 then 1 else 0) * a τ i.2.2.2

/-- **Solutions of the linear system are identities of `Mₙ(R)`.** -/
theorem kernel_identity {m n : ℕ} (a : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℤ)
    (ha : ∀ τ, (∀ σ, a τ σ ≠ 0 → ¬ Reducible d (List.ofFn σ)) ∧
      ∀ r : Fin m → R, (List.ofFn fun t => r (τ t)).prod
        = ∑ σ, a τ σ • (List.ofFn fun t => r (σ t)).prod)
    (b : Equiv.Perm (Fin m) → ℤ) (hb : (kerMat (d := d) n a).mulVec b = 0)
    (X : Fin m → Matrix (Fin n) (Fin n) R) :
    ∑ τ, b τ • (List.ofFn fun t => X (τ t)).prod = 0 := by
  classical
  -- multilinear expansion over matrix units
  have hX : X = fun k => ∑ e : Fin n × Fin n, Matrix.single e.1 e.2 (X k e.1 e.2) := by
    funext k
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq']
  have hexp : ∀ τ : Equiv.Perm (Fin m), (List.ofFn fun t => X (τ t)).prod
      = ∑ θ : Fin m → Fin n × Fin n, (List.ofFn fun t =>
          Matrix.single (θ (τ t)).1 (θ (τ t)).2 (X (τ t) (θ (τ t)).1 (θ (τ t)).2)).prod := by
    intro τ
    have := (prodPerm ℤ (Matrix (Fin n) (Fin n) R) τ).map_sum
      (fun k (e : Fin n × Fin n) => Matrix.single e.1 e.2 (X k e.1 e.2))
    rw [← hX] at this
    exact this
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun θ _ => ?_
  set y : Fin m → R := fun k => X k (θ k).1 (θ k).2 with hy
  ext a' c'
  rw [Matrix.sum_apply, Matrix.zero_apply]
  have hentry : ∀ τ : Equiv.Perm (Fin m), (List.ofFn fun t =>
      Matrix.single (θ (τ t)).1 (θ (τ t)).2 (X (τ t) (θ (τ t)).1 (θ (τ t)).2)).prod a' c'
      = if PathOK (List.ofFn fun t => θ (τ t)) a' c' then
          ∑ g : goodSet d m, a τ g • (List.ofFn fun t => y (g.val t)).prod else 0 := by
    intro τ
    have e1 := prod_single_apply (List.ofFn fun t => (θ (τ t), y (τ t))) a' c'
    simp only [List.map_ofFn, Function.comp_def] at e1
    rw [e1, (ha τ).2 y]
    congr 1
    rw [Finset.sum_coe_sort (goodSet d m) (fun σ => a τ σ • (List.ofFn fun t => y (σ t)).prod)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
    have : a τ σ = 0 := by
      by_contra h0
      exact hσ (mem_goodSet.mpr ((ha τ).1 σ h0))
    rw [this, zero_smul]
  simp only [Matrix.smul_apply, hentry]
  have hrow : ∀ g : goodSet d m,
      ∑ τ, kerMat n a (θ, a', c', g) τ * b τ = 0 := fun g => congrFun hb (θ, a', c', g)
  calc ∑ τ, b τ • (if PathOK (List.ofFn fun t => θ (τ t)) a' c' then
          ∑ g : goodSet d m, a τ g • (List.ofFn fun t => y (g.val t)).prod else 0)
      = ∑ τ, ∑ g : goodSet d m,
          (kerMat n a (θ, a', c', g) τ * b τ) • (List.ofFn fun t => y (g.val t)).prod := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hp : PathOK (List.ofFn fun t => θ (τ t)) a' c'
        · simp only [hp, ite_true, kerMat, Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun g _ => by congr 1; ring
        · simp [hp, kerMat]
    _ = ∑ g : goodSet d m,
          (∑ τ, kerMat n a (θ, a', c', g) τ * b τ) • (List.ofFn fun t => y (g.val t)).prod := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = 0 := Finset.sum_eq_zero fun g _ => by rw [hrow g, zero_smul]

end Kernel

/-! ### The theorem -/

/-- A nonzero integer vector in the kernel of an integer matrix with fewer rows than columns. -/
theorem exists_ne_zero_mulVec_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℤ) (h : Fintype.card α < Fintype.card β) :
    ∃ t : β → ℤ, t ≠ 0 ∧ A.mulVec t = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have hβ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun _ => 1, fun h1 => ?_, funext fun i => isEmptyElim i⟩
    obtain ⟨x⟩ := hβ
    exact one_ne_zero (congrFun h1 x)
  · obtain ⟨t, ht, hAt, -⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A h hpos
    exact ⟨t, ht, hAt⟩

/-- **`Mₙ(R)` is a PI ring whenever `R` is** (Regev), with a *monic* identity over `ℤ`. -/
theorem P51_matrix_of_P51 {R : Type*} [Ring R] (hR : P51 R) (n : ℕ) :
    P51 (Matrix (Fin n) (Fin n) R) := by
  classical
  obtain ⟨d, c, hc1, hc⟩ := exists_perm_identity hR
  obtain ⟨m, hm⟩ := (Nat.eventually_mul_pow_lt_factorial_sub (n * n) (n * n * d * d) 0).exists
  rw [Nat.sub_zero] at hm
  have hspan := fun τ : Equiv.Perm (Fin m) => span_perm c hc1 hc τ
  choose a ha using hspan
  have hcard : Fintype.card (Idx d m n) < Fintype.card (Equiv.Perm (Fin m)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_le_of_lt (card_Idx_le d m n) hm
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_mulVec_eq_zero (kerMat (d := d) n a) hcard
  obtain ⟨g, b', u, hg, rfl, hu⟩ := exists_primitive b hb0
  have hb' : (kerMat (d := d) n a).mulVec b' = 0 := by
    rw [Matrix.mulVec_smul] at hb
    exact (smul_eq_zero.mp hb).resolve_left hg
  obtain ⟨h, h1, hid⟩ := exists_identity_one b' u hu
    (kernel_identity (R := R) a (fun τ => ha τ) b' hb')
  exact P51_of_perm_identity h h1 hid

end Regev

end P51

end DartLean
