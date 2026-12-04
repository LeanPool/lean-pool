/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PICentralSimpleSpan
public import LeanPool.Dart.Proofs.PI.PICentralSimpleStaircase
public import LeanPool.Dart.Proofs.RingTheorems.T100015
public import TauCeti.Algebra.CentralSimple.Subfield

/-! # A PI division ring is finite-dimensional over its centre

**Theorem (Kaplansky 1948, division-ring case).** A division ring `D` satisfying a polynomial
identity (`P51`) is finite-dimensional over its centre (`finiteDimensional_of_P51`).

The proof is the standard maximal-subfield argument (cf. Lam, *A First Course in Noncommutative
Rings*, 2nd ed., GTM 131, §§15–16; Rowen, *Ring Theory* II, §6.1):

1. **Maximal subfield** (`exists_maximalSubfield`). By Zorn there is a maximal set `S ⊆ D` of
   pairwise commuting elements; then `L := C_D(S) = S` is a subfield of `D` containing the centre
   `F`, and anything commuting with `L` lies in `L`.
2. **`D` as a module over `L ⊗[F] D`** (`TauCeti.BaseChangeModule`): `l ⊗ a` acts by
   `x ↦ a x l`. It is a *simple* module (already simple over `D`), and its endomorphisms are the
   right multiplications by elements of `C_D(L) = L`, i.e. exactly the `L`-scalars.
3. **`L ⊗[F] D` is PI.** By multilinearization (`exists_multilinear`) `D` has a multilinear
   identity `f` of some degree `d` with coefficient `1`, and multilinear identities pass to
   scalar extensions (`evalPI_tensor_eq_zero`).
4. **Kaplansky's counting argument** (`Kaplansky.not_linearIndependent_succ`, from `T100015`):
   a simple module over a ring with a monic identity of degree `d` has no `d + 1` elements
   independent over its endomorphism ring. Here that ring is `L`, so `dim_L D ≤ d`.
5. **Faithfulness.** `L ⊗[F] D` is simple (central simple ⊗ field), so its action on `D` is
   faithful (`BaseChangeModule.toEndL_injective`): `L ⊗[F] D ↪ End_L(D)`, which has `L`-dimension
   `≤ d²`. Since `dim_L (L ⊗[F] D) = dim_F D`, `D` is finite-dimensional over `F`.

The sharp bound `dim_F D ≤ (d/2)²` is in `PICentralSimple.two_mul_deg_le`.
-/

@[expose] public section

universe u

namespace DartLean

namespace PICentralSimple

open P51 TauCeti
open scoped TensorProduct



section MaximalSubfield

variable (F : Type u) {D : Type u} [Field F] [DivisionRing D] [Algebra F D]

/-- A maximal set of pairwise commuting elements. -/
theorem exists_maximal_commuting (D : Type u) [Ring D] :
    ∃ S : Set D, (∀ x ∈ S, ∀ y ∈ S, Commute x y) ∧
      ∀ x : D, (∀ s ∈ S, Commute x s) → x ∈ S := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set D | ∀ x ∈ S, ∀ y ∈ S, Commute x y} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
    rcases hchain.total hs ht with h | h
    · exact hc ht x (h hxs) y hyt
    · exact hc hs x hxs y (h hyt))
  refine ⟨S, hS.prop, fun x hx => ?_⟩
  have hins : insert x S ∈ {S : Set D | ∀ x ∈ S, ∀ y ∈ S, Commute x y} := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Commute.refl _
    · exact hx b hb
    · exact (hx a ha).symm
    · exact hS.prop a ha b hb
  exact hS.eq_of_subset hins (Set.subset_insert x S) ▸ Set.mem_insert x S

/-- **Maximal subfields exist** in any division algebra: a subalgebra `L` which is a field and
contains everything commuting with it. -/
theorem exists_maximalSubfield :
    ∃ L : Subalgebra F D, IsField L ∧ ∀ y : D, (∀ l ∈ L, Commute l y) → y ∈ L := by
  obtain ⟨S, hcomm, hmax⟩ := exists_maximal_commuting D
  set L := Subalgebra.centralizer F S with hL
  have hmemL : ∀ y : D, y ∈ L ↔ y ∈ S := by
    intro y
    rw [hL, Subalgebra.mem_centralizer_iff]
    exact ⟨fun h => hmax y fun s hs => (h s hs).symm, fun h s hs => hcomm s hs y h⟩
  refine ⟨L, ⟨⟨0, 1, zero_ne_one⟩, fun x y => Subtype.ext ?_, fun {x} hx => ?_⟩, ?_⟩
  · exact (hcomm x ((hmemL x).mp x.property) y ((hmemL y).mp y.property)).eq
  · have hx0 : (x : D) ≠ 0 := fun h => hx (Subtype.ext h)
    have hinv : (x : D)⁻¹ ∈ L := by
      rw [hmemL]
      refine hmax _ fun s hs => ?_
      exact (hcomm _ ((hmemL x).mp x.property) s hs).inv_left₀
    refine ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    simp [hx0]
  · intro y hy
    rw [hmemL]
    exact hmax y fun s hs => (hy s ((hmemL s).mpr hs)).symm

end MaximalSubfield

section FiniteDimensional

variable (F : Type u) {D : Type u} [Field F] [DivisionRing D] [Algebra F D]

/-- **Kaplansky's theorem for division rings, with the crude bound.** A central division
`F`-algebra satisfying a multilinear identity of degree `d` with coefficient `1` at
`x₀x₁⋯x_{d-1}` is finite-dimensional over `F`, of dimension `≤ d²`. -/
theorem finiteDimensional_of_multilinear [Algebra.IsCentral F D] {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → D, evalPI r f = 0) :
    FiniteDimensional F D ∧ Module.finrank F D ≤ d ^ 2 := by
  classical
  obtain ⟨L, hLfield, hLmax⟩ := exists_maximalSubfield F (D := D)
  let _ : Field L := hLfield.toField
  set g : L →ₐ[F] D := L.val
  -- `M = D` as a module over `R = L ⊗[F] D`
  let R := L ⊗[F] D
  let M := BaseChangeModule g
  let of := BaseChangeModule.of g
  have hof1 : ∀ x : D, ((1 : L) ⊗ₜ[F] x : R) • of 1 = of x := by
    intro x
    rw [BaseChangeModule.smul_of, map_one, mul_one, mul_one]
  -- (2) simplicity
  have : IsSimpleModule R M := by
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases hN : N = ⊥
    · exact Or.inl hN
    right
    obtain ⟨m, hmN, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    rw [eq_top_iff]
    intro y _
    set x := of.symm m
    have hx : of x = m := of.apply_symm_apply m
    have hx0 : x ≠ 0 := by
      intro h; apply hm0; rw [← hx, h, map_zero]
    have : y = ((1 : L) ⊗ₜ[F] (of.symm y * x⁻¹) : R) • m := by
      rw [← hx, BaseChangeModule.smul_of, map_one, mul_one, mul_assoc, inv_mul_cancel₀ hx0,
        mul_one, LinearEquiv.apply_symm_apply]
    rw [this]
    exact N.smul_mem _ hmN
  -- (3) endomorphisms are `L`-scalars
  have hEnd : ∀ φ : Module.End R M, ∃ l : L, ∀ m : M, φ m = l • m := by
    intro φ
    set c := of.symm (φ (of 1))
    have hc : φ (of 1) = of c := (of.apply_symm_apply _).symm
    have hφ : ∀ x : D, φ (of x) = of (x * c) := by
      intro x
      rw [← hof1 x, map_smul, hc, BaseChangeModule.smul_of, map_one, mul_one]
    have hcomm : ∀ l ∈ L, Commute l c := by
      intro l hl
      have e1 : ((⟨l, hl⟩ : L) ⊗ₜ[F] (1 : D) : R) • of 1 = of l := by
        rw [BaseChangeModule.smul_of, one_mul, one_mul]; rfl
      have h := hφ l
      rw [← e1, map_smul, hc, BaseChangeModule.smul_of, one_mul] at h
      exact (of.injective h).symm
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : L, (l₀ : D) = c := ⟨⟨c, hLmax c hcomm⟩, rfl⟩
    refine ⟨l₀, fun m => ?_⟩
    rw [← of.apply_symm_apply m, hφ, BaseChangeModule.lsmul_of, ← hl₀]
    rfl
  -- (1)+(3) the identity on `R`
  have hidR : ∀ r : Fin d → R, evalPI r f = 0 := evalPI_tensor_eq_zero hf hid
  have hmax : ∀ v ∈ f.coeff.support, v.toList.length ≤ d := fun v hv => (hf.length_eq hv).le
  -- (4) no `d + 1` elements of `M` are `L`-independent
  have hnot : ∀ u : Fin (d + 1) → M, ¬ LinearIndependent L u := by
    intro u hu
    apply Kaplansky.not_linearIndependent_succ (length_stdWord d) h1 hmax hidR u
    rw [Fintype.linearIndependent_iff] at hu ⊢
    intro c hc i
    choose l hl using fun i => hEnd (c i)
    have : ∑ i, l i • u i = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.smul_def, hl]
    have hli := hu l this i
    ext m
    rw [hl, hli, zero_smul, LinearMap.zero_apply]
  have hrank : Module.rank L M ≤ d := by
    refine rank_le fun s hs => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨e⟩ : Nonempty (Fin (d + 1) ↪ s) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hlt)
    exact hnot _ (hs.comp e e.injective)
  have hMfin : FiniteDimensional L M :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))
  have hMrank : Module.finrank L M ≤ d := by
    have := Module.finrank_eq_rank L M
    exact_mod_cast (this ▸ hrank : (Module.finrank L M : Cardinal) ≤ d)
  -- (5) faithfulness
  have hinj := BaseChangeModule.toEndL_injective g
  let ι : R →ₗ[L] Module.End L M := (BaseChangeModule.toEndL g).toLinearMap
  have : FiniteDimensional L R := Module.Finite.of_injective ι hinj
  have hR : Module.finrank L R ≤ d ^ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := ι) hinj
    rw [Module.finrank_linearMap, ← sq] at h1
    exact h1.trans (Nat.pow_le_pow_left hMrank 2)
  have hbc : Module.rank L R = Cardinal.lift (Module.rank F D) := Module.rank_baseChange
  have hfin : FiniteDimensional F D := by
    have := Module.rank_lt_aleph0 L R
    rw [hbc] at this
    exact Module.rank_lt_aleph0_iff.mp (by simpa using this)
  refine ⟨hfin, ?_⟩
  rw [← Module.finrank_baseChange (R := L)]
  exact hR

/-- **Kaplansky's theorem for division rings.** A division ring satisfying a polynomial identity
is finite-dimensional over its centre (any field `F` over which it is central). -/
theorem finiteDimensional_of_P51 [Algebra.IsCentral F D] (h : P51 D) : FiniteDimensional F D := by
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear h
  exact (finiteDimensional_of_multilinear F hf h1 hid).1

end FiniteDimensional

section Sharp

variable (F : Type u) {A : Type u} [Field F] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
  [IsSimpleRing A] [FiniteDimensional F A]

/-- **The sharp Kaplansky bound.** A finite-dimensional central simple `F`-algebra `A` satisfying a
multilinear identity of degree `d` (coefficient `1` at `x₀⋯x_{d-1}`) has degree `n` with `2n ≤ d`,
so `dim_F A = n² ≤ (d/2)²`. Proof: over an algebraic closure `L`, `L ⊗[F] A ≅ Mₙ(L)`
(`TauCeti.Algebra.isSplittingField_of_isSepClosed`), the identity passes to `L ⊗[F] A`
(`evalPI_tensor_eq_zero`), and `Mₙ(L)` has no multilinear identity of degree `< 2n`
(`two_mul_le_of_matrix`). -/
theorem two_mul_deg_le {d : ℕ} {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → A, evalPI r f = 0) :
    2 * Algebra.deg F A ≤ d := by
  let L := AlgebraicClosure F
  obtain ⟨e⟩ := Algebra.IsSplittingField.nonempty_algEquiv_matrix_deg F A L
    (Algebra.isSplittingField_of_isSepClosed F A L)
  exact two_mul_le_of_matrix (K := L) hf h1
    (evalPI_eq_zero_of_ringEquiv e.toRingEquiv (evalPI_tensor_eq_zero hf hid))

/-- `4 · dim_F A ≤ d²`, i.e. `dim_F A ≤ (d/2)²`. -/
theorem four_mul_finrank_le {d : ℕ} {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → A, evalPI r f = 0) :
    4 * Module.finrank F A ≤ d ^ 2 := by
  have h := two_mul_deg_le F hf h1 hid
  rw [← Algebra.deg_sq F A]
  calc 4 * Algebra.deg F A ^ 2 = (2 * Algebra.deg F A) ^ 2 := by ring
    _ ≤ d ^ 2 := Nat.pow_le_pow_left h 2

end Sharp

end PICentralSimple

end DartLean
