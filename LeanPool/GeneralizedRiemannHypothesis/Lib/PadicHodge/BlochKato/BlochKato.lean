/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Crystalline.PairingDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: The rank formula for the Bloch–Kato finite local condition and the size of its
annihilator. The result is stated on cocycles of a lattice in a potentially crystalline
representation, and the rank is counted from the fundamental exact sequence. Of the duality, only
the count of orders modulo p^m is proved. Source: S. Bloch, K. Kato, L-functions and Tamagawa
numbers of motives, Grothendieck Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An
introduction to the conjecture of Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm
2.1.

This file: Bloch–Kato rank formula for crystalline cocycles; positive weights and cyclotomic twists
as consequences. -/

@[expose] public section

namespace GRH

attribute [-simp] map_eq_zero map_smul
open Function Module IsScalarTower Submodule Multiset Bcris crysCocycles Algebra IsFractionRing
  LinearMap QuotientAddGroup NeZero algebraMap PadicInt Matrix
variable {p} [ThePrime p] {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [𝒥 : OverGp Γ p] {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

/-- Rank–nullity for preimages: for a linear map e of modules over a domain and a submodule N of T',
rk e⁻¹(N) = rk(N ⊓ range e) + rk ker e. -/
lemma rank_comap_eq_add [IsDomain R] [Module R T'] {e : T →ₗ[R] T'} {N} :
  Module.rank R (N.comap e) = Module.rank R ↥(N ⊓ e.range) + Module.rank R e.ker := by
  erw [← (e.domRestrict _).rank_range_add_rank_ker, range_domRestrict, map_comap_eq, inf_comm,
    (comapSubtypeEquivOfLe e.ker_le_comap).rank_eq]

attribute [local simp] funext_iff smul_sub coordAction comp_def mulVec.eq_unfold dotProduct ne
attribute [local simp ←] IsScalarTower.algebraMap_apply

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- If the coboundary `d0 (coordAction ρ ε) x` (g ↦ g x − x, with Γ acting on
`ι → BdRPlus` through the basis `ε` of `T`) of a vector `x` over `BdRPlus` has entries in `ℚ_[p]`,
one power of `p` makes all of them integral. -/
private lemma exists_pow_mul_coboundary_integral {ι : Type} [Fintype ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {c : Γ → ι → ℚ_[p]}
    (hc : ∀ (g : Γ) (i : ι), (c g i : BdRPlus) = d0 (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ‖(p : ℚ_[p]) ^ s * c g i‖ ≤ 1 := by
  classical
  -- The map `thetaBdR` to `ℂ_[p]` bounds the entries in terms of `x` alone, as `Γ` acts by
  -- isometries and integral matrices.
  set M : ℝ := ∑ i : ι, ‖thetaBdR (x i)‖ + ‖thetaBdR ∘ x‖
  have hc_norm (g : Γ) (i : ι) : ‖c g i‖ ≤ M := by
    have h_norm : ‖c g i‖ = ‖∑ j : ι, algebraMap ℤ_[p] ℂ_[p] (repMatrix ρ ε g i j) *
        toGp g • thetaBdR (x j) - thetaBdR (x i)‖ := by
      simpa [coordAction, mulVec.eq_unfold, dotProduct] using
        congrArg (fun b : BdRPlus ↦ ‖thetaBdR b‖) (hc g i)
    unfold M
    grw [h_norm, norm_sub_le, norm_sum_le, ← norm_le_pi_norm _ i]
    gcongr
    all_goals simp [mul_le_of_le_one_left, algebraMap_apply _ ℚ_[p] ℂ_[p], norm_le_one]
  obtain ⟨s, hs⟩ : ∃ n : ℕ, M < p ^ n := pow_unbounded_of_one_lt M (p.one_lt_cast.mpr Fact.out)
  exact ⟨s, fun g i ↦ by simpa [field, pos] using (hc_norm g i).trans hs.le⟩

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- Bounded denominators. Let `Dy : Γ → ι → Bcris` have entries fixed by `φ` that, read in `BdR`,
are the coboundary of a vector `x` over `BdRPlus`. Then one power `p ^ s` makes all entries of
`Dy` integral `p`-adic numbers. -/
private lemma exists_padicInt_eq_pow_smul_of_frobEnd_eq {ι : Type} [Fintype ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {Dy : Γ → ι → Bcris}
    (h_fixed : ∀ (g : Γ) (i : ι), frobEnd (Dy g i) = Dy g i)
    (h_coboundary : ∀ (g : Γ) (i : ι), (Dy g i : BdR) = d0 (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ∃ t : ℤ_[p], (t : Bcris) = (p : ℤ_[p]) ^ s • Dy g i := by
  classical
  -- The entries are `p`-adic numbers `c g i`, with bounded denominators by
  -- `exists_pow_mul_coboundary_integral`.
  have h_padic (g : Γ) (i : ι) : ∃ a : ℚ_[p], (a : Bcris) = Dy g i :=
    exists_padic_eq_of_frobEnd_fixed (h_fixed g i) (h_coboundary g i)
  choose c hc using h_padic
  have hc_coboundary (g : Γ) (i : ι) : (c g i : BdRPlus) = d0 (coordAction ρ ε) x g i :=
    coe_inj.1 (.trans (by simp [← hc, ← IsScalarTower.algebraMap_apply]) (h_coboundary g i))
  obtain ⟨s, hs⟩ := exists_pow_mul_coboundary_integral hc_coboundary
  refine ⟨s, fun g i ↦ ⟨⟨p ^ s * c g i, hs g i⟩, ?_⟩⟩
  -- `(p ^ s * c g i : ℤ_[p])` and `p ^ s • c g i` agree in `Bcris` through `ℚ_[p]`. `erw` is needed
  -- because the coercion of `ℤ_[p]` into `Bcris` matches the one through `ℚ_[p]` only after
  -- unfolding.
  erw [← hc, ← algebraMap.coe_smul]
  exact algebraMap_apply ..

/-- If the submodule A lies in B and every element of B has a nonzero multiple in A, then A and B
have the same rank. -/
private lemma rank_eq_of_le_of_torsion [IsDomain R] [Module R T'] {A B : Submodule R T'}
    (hAB : A ≤ B)
    (h_tors : ∀ y ∈ B, ∃ t ≠ (0 : R), t • y ∈ A) :
    Module.rank R A = Module.rank R B := by
  have h_quot : Module.rank R (B ⧸ A.submoduleOf B) = 0 :=
    rank_eq_zero_iff.mpr <| (mkQ_surjective _).forall.mpr fun ⟨y, hy⟩ ↦
      (h_tors y hy).imp fun t ⟨ht, h_mem⟩ ↦ ⟨ht, (ker_mkQ _).ge h_mem⟩
  simp [← (A.submoduleOf B).rank_quotient_add_rank, h_quot, (submoduleOfEquivOfLe hAB).rank_eq]

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- The side of the coboundaries in the rank count of `crysCocycles.finrank_eq`. In the
coordinates of a basis `ε` of `T`, let `D y = (g ↦ g y - y)` be the coboundary map on vectors over
`Bcris`. The inclusion sends functions `Γ → T` to functions `Γ → ι → Bcris`. The vectors `y`
with integral coboundary `D y` form a module of rank `rk Z_f(T) + rk ker D`. -/
private lemma rank_comap_coboundary_eq {ι : Type} [Fintype ι] (ε : Basis ι ℤ_[p] T) :
    let D : (ι → Bcris) →ₗ[ℤ_[p]] Γ → ι → Bcris := d0 (coordAction (B := Bcris) ρ ε)
    let incl : (Γ → T) →ₗ[ℤ_[p]] Γ → ι → Bcris :=
      ((Algebra.linearMap ℤ_[p] Bcris).compLeft ι ∘ₗ ε.equivFun.toLinearMap).compLeft Γ
    Module.rank ℤ_[p] (incl.range.comap D) =
      Module.rank ℤ_[p] (crysCocycles ρ) + Module.rank ℤ_[p] D.ker := by
  classical
  intro D incl
  -- `D` maps the module onto `crysCocycles ρ`, read in coordinates, with kernel `ker D`.
  have hZ : (crysCocycles ρ).restrictScalars ℤ_[p] = D.range.comap incl := by
    ext
    simp [crysCocycles, D, incl, -coordAction, reindex_equiv (ε.baseChange _).equivFun,
      ↓← equivFun_tensorAction, (ε.baseChange _).ext_elem_iff, eq_comm, smul_def']
  rw [rank_comap_eq_add, ← D.range.map_comap_eq, ← hZ,
    rank_map_eq fun _ ↦ by simp [incl, ε.ext_elem_iff, funext_iff]]
  rfl

/-- The side of the fundamental exact sequence in the rank count of
`crysCocycles.finrank_eq`. Let `k : ι → ℤ` and let `N` be a ℤ_p-linear automorphism of
`ι → BdR` that carries the vectors with entries in `BdRPlus` exactly onto the `b` with each `b i` in
`hodgeFil (-k i)`, as in (c) of `IsPotCrys.exists_hodge_basis`; let `P` be
this image, `u` the map sending a vector over `Bcris` to `N` of its image in `ι → BdR`, and `w` the
inclusion of vectors over `K = localFieldOf Γ` into `ι → BdR`. For a ℤ_p-submodule `Z` of
`ι → Bcris`, the preimage of `Z × (range of w mod P)` under `Φ y = (φ y - y, u y mod P)`, with `φ`
the Frobenius acting entrywise, has ℤ_p-rank `rk Z + rk (K ^ d⁻) + rk (ℚ_p ^ ι)`, where `d⁻` is the
number of `i` with `k i < 0`. -/
private lemma rank_comap_frob_sub_prod_eq {ι : Type} {k : ι → ℤ}
    {N : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR}
    (hP : ∀ b : ι → BdR, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i : ι, b i ∈ hodgeFil (-k i))
    (Z : Submodule ℤ_[p] (ι → Bcris)) :
    let P : Submodule ℤ_[p] (ι → BdR) :=
      (N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] BdRPlus BdR).toLinearMap.compLeft ι).range
    let u : (ι → Bcris) →ₗ[ℤ_[p]] ι → BdR :=
      N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] Bcris BdR).toLinearMap.compLeft ι
    let w : (ι → localFieldOf Γ) →ₗ[ℤ_[p]] ι → BdR :=
      ((toAlgHom ℤ_[p] (PadicAlgCl p) BdR).comp
        ((localFieldOf Γ).val.restrictScalars ℤ_[p])).toLinearMap.compLeft ι
    let Φ : (ι → Bcris) →ₗ[ℤ_[p]] (ι → Bcris) × ((ι → BdR) ⧸ P) :=
      (actionRep ℤ_[p] (ι → Bcris) (.id FrobGal) ⟨.ofAdd 1, 1⟩ - 1).prod (P.mkQ ∘ₗ u)
    Module.rank ℤ_[p] ((Z.prod (P.mkQ ∘ₗ w).range).comap Φ) =
      Module.rank ℤ_[p] Z + Module.rank ℤ_[p] ({i // k i < 0} → localFieldOf Γ) +
        Module.rank ℤ_[p] (ι → ℚ_[p]) := by
  classical
  intro P u w Φ
  -- The fundamental exact sequence: `Φ` is onto with kernel `ι → ℚ_[p]`.
  have hΦ_range : Φ.range = ⊤ := by
    refine range_eq_top.2 ?_
    rintro ⟨c, ⟨b⟩⟩
    simpa [Φ, P, u, Classical.skolem, forall_and, range_comp, ↓Quotient.quot_mk_eq_mk,
      Submodule.Quotient.eq,
      N.symm_apply_eq, funext_iff] using! fun i ↦ fundamental_sequence_surjective (c i) (N.symm b i)
  have hΦ_ker : Φ.ker = ((toAlgHom ℤ_[p] ℚ_[p] Bcris).toLinearMap.compLeft ι).range := by
    ext y
    simp only [MonoidHom.CompTriple.comp_eq, DistribMulAction.toModuleEnd_apply, ker_prod,
      Submodule.mem_inf, mem_ker, LinearMap.sub_apply, DistribSMul.toLinearMap_apply,
      one_apply_eq_self, sub_eq_zero, funext_iff, Pi.smul_apply, coe_comp,
          LinearEquiv.coe_toLinearMap,
      comp_def, Function.comp_apply, mkQ_apply, Quotient.mk_eq_zero, range_comp, range_compLeft,
      mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_pi, Set.mem_univ, compLeft_apply,
      AlgHom.coe_toLinearMap, coe_toAlgHom', LinearMap.mem_range, AlgHom.toLinearMap_apply,
      forall_const, ← forall_and, P, Φ, u]
    refine forall_congr' fun i ↦ ⟨fun ⟨h_phi, x, hx⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · exact exists_padic_eq_of_frobEnd_fixed h_phi hx.symm
    · exact ⟨by simp [← hc], c, by simp [← hc, ← IsScalarTower.algebraMap_apply]⟩
  -- Modulo `P`, the map `w` remembers exactly the coordinates with a negative jump.
  let neg : Z × (ι → localFieldOf Γ) →ₗ[ℤ_[p]] Z × ({i // k i < 0} → localFieldOf Γ) :=
    id.prodMap (funLeft _ _ Subtype.val)
  have h_ker : (Z.subtype.prodMap (P.mkQ ∘ₗ w)).ker = neg.ker := by
    ext
    simpa [neg, P, w, qpBar_mem_hodgeFil_iff, funext_iff] using! fun _ ↦ hP (w _)
  have h_prod : Module.rank ℤ_[p] (Z.prod (P.mkQ ∘ₗ w).range) =
      Module.rank ℤ_[p] (Z × ({i // k i < 0} → localFieldOf Γ)) := by
    rw [← (neg.quotKerEquivOfSurjective _).rank_eq, ← h_ker, (quotKerEquivRange _).rank_eq,
      range_prodMap, Z.range_subtype]
    simp [neg, surjective_id, coe_prodMap, funLeft_surjective_of_injective]
  rw [rank_comap_eq_add, hΦ_range, inf_top_eq, hΦ_ker,
    rank_range_of_injective _ fun _ ↦ by simp [funext_iff], h_prod,
    rank_eq_of_surjective fst_surjective, ker_fst, rank_range_of_injective _ inr_injective]

/-- Bloch–Kato: for a potentially crystalline lattice `T` with Hodge–Tate jumps `J` (`hJ`: the jumps
with multiplicity of `T` over ℤ_p, `overZp ρ`, at the inclusion `ofId ℤ_[p] ℂ_[p]`), the crystalline
cocycles are finitely generated over ℤ_p of rank `d + n d⁻`. Here `d` is the rank of `T`, `n` is the
index of the image of `𝒥.toGp`, and `d⁻` is the number of negative jumps. -/
lemma crysCocycles.finrank_eq (h : IsPotCrys ρ) {J : Multiset ℤ}
    (hJ : HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) J) :
    Module.Finite ℤ_[p] (crysCocycles ρ) ∧
      finrank ℤ_[p] (crysCocycles ρ) = finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0) := by
  classical
  refine (fun H ↦ ⟨(free_finite_of_rank_le (maximalIdeal_eq_span_p.trans span_insert_zero.symm)
    (isHausdorff_of_injective_pi _ (crysCocycles (overZp ρ)).subtype) (by simp) _ H.le).2,
    finrank_eq_of_rank_eq H⟩) ?_
  -- Hodge coordinates: `k` lists the jumps, `N` turns the action on `ι → BdR` into the plain Galois
  -- action (`hN`) and the vectors over `BdRPlus` into `P = ∏ hodgeFil (-k i)` (`hP`).
  let ι : Type := Fin (finrank ℤ_[p] T)
  let ε : Basis ι ℤ_[p] T := finBasis ℤ_[p] T
  obtain ⟨k, N, hk, hN, hP, -⟩ := h.exists_hodge_basis ε
  have hN_coord : ∀ (g : Γ) (y : ι → BdR) (i : ι),
      N (fun j : ι ↦ ∑ l : ι, algebraMap ℤ_[p] BdR (repMatrix ρ ε g j l) * toGp g • y l) i =
        toGp g • N y i := by
    simpa [coordAction, mulVec.eq_unfold, dotProduct, funext_iff] using hN
  let P : Submodule ℤ_[p] (ι → BdR) :=
    (N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] BdRPlus BdR).toLinearMap.compLeft ι).range
  -- `D` is the coboundary map on `ι → Bcris`, `u` reads a vector in Hodge coordinates, `w` includes
  -- the vectors over `K = localFieldOf Γ`, and `Φ y = (φ y - y, u y mod P)`. We compare `A`, the
  -- `y` with `D y` over `ℤ_[p]`, with `B`, the `y` with `φ y - y` invariant and `u y` over `K`
  -- modulo `P`. They have the same rank; rk A = rk Z_f + rk ker D and rk B = rk ker D + n d⁻ + d.
  let D : (ι → Bcris) →ₗ[ℤ_[p]] Γ → ι → Bcris := d0 (coordAction (B := Bcris) ρ ε)
  let u : (ι → Bcris) →ₗ[ℤ_[p]] ι → BdR :=
    N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] Bcris BdR).toLinearMap.compLeft ι
  let w : (ι → localFieldOf Γ) →ₗ[ℤ_[p]] ι → BdR :=
    ((toAlgHom _ _ BdR).comp ((localFieldOf Γ).val.restrictScalars ℤ_[p])).toLinearMap.compLeft ι
  let incl : (Γ → T) →ₗ[ℤ_[p]] Γ → ι → Bcris :=
    ((Algebra.linearMap ℤ_[p] Bcris).compLeft ι ∘ₗ ε.equivFun.toLinearMap).compLeft Γ
  let Φ : (ι → Bcris) →ₗ[ℤ_[p]] (ι → Bcris) × ((ι → BdR) ⧸ P) :=
    (actionRep ℤ_[p] (ι → Bcris) (.id FrobGal) ⟨.ofAdd 1, 1⟩ - 1).prod (P.mkQ ∘ₗ u)
  let A : Submodule ℤ_[p] (ι → Bcris) := incl.range.comap D
  let B : Submodule ℤ_[p] (ι → Bcris) := (D.ker.prod (P.mkQ ∘ₗ w).range).comap Φ
  have hu (y : ι → Bcris) (g : Γ) : u (D y g) = toGp g • u y - u y := by
    simp [D, u, LinearMap.compLeft, ← smul_algebraMap_eq_algebraMap_smul, hN_coord, comp_def,
      coordAction, mulVec.eq_unfold, dotProduct, ← IsScalarTower.algebraMap_apply, ← Pi.sub_def,
      funext_iff]
  -- A vector that is invariant modulo `∏ S i` lies over `K` modulo `∏ S i`.
  have h_fil (y : ι → Bcris) (S : ι → Submodule BdRPlus BdR)
      (hy : ∀ (g : Γ) (i : ι), u (D y g) i ∈ S i) :
      ∃ a : ι → localFieldOf Γ, ∀ i : ι, (u y - w a) i ∈ S i :=
    Classical.skolem.1 fun i ↦ BdR.exists_sub_mem_of_smul_sub_mem Γ (S i) fun g ↦ by
      simpa [hu] using hy g i
  -- `D` commutes with `φ`, so `φ y - y` is invariant iff `φ` fixes the entries of `D y`.
  have hφ (y : ι → Bcris) : frobEnd ∘ y - y ∈ D.ker ↔ (fun g ↦ frobEnd ∘ D y g) = D y := by
    -- In coordinates; `φ` fixes the entries of `repMatrix`, which lie in `ℤ_[p]`.
    simp [D]
    simp [frobEnd]
  have hAB : A ≤ B := by
    -- Entries in `ℤ_[p]` are fixed by `φ` and lie in `BdRPlus`, so `h_fil` applies to `y`.
    rintro y ⟨c, hc⟩
    have h_fixed : (fun g ↦ frobEnd ∘ D y g) = D y := by simp [← hc, incl, frobEnd, funext_iff]
    obtain ⟨a, ha⟩ := h_fil y _ fun g ↦ (hP _).1 ⟨fun i ↦ ε.repr (c g) i, by
      simp [← hc, incl, u, ← IsScalarTower.algebraMap_apply, funext_iff]⟩
    exact ⟨(hφ y).2 h_fixed, a, (eq_iff_sub_mem.2 ((hP _).2 ha)).symm⟩
  -- Conversely `B / A` is torsion, so `A` and `B` have the same rank.
  have h_tors (y : ι → Bcris) (hy : y ∈ B) : ∃ t ≠ (0 : ℤ_[p]), t • y ∈ A := by
    -- Write `u y = w a + N x` with `x` over `BdRPlus`. The entries of `D y` are fixed by `φ` and
    -- lie in `BdRPlus`, so they are `p`-adic numbers with bounded denominators.
    obtain ⟨hy_inv, a, ha⟩ := hy
    obtain ⟨x, hx⟩ := eq_iff_sub_mem.1 ha.symm
    have h_eq (g : Γ) : u (D y g) = N ((↑) ∘ d0 (coordAction ρ ε) x g) := by
      simpa [D, u, w, hN_coord, ← smul_algebraMap_eq_algebraMap_smul, LinearMap.compLeft,
        mem_localFieldOf.1, comp_def, coordAction, mulVec.eq_unfold, dotProduct,
        ← IsScalarTower.algebraMap_apply, ← Pi.sub_def, funext_iff, smul_sub] using
        (congrArg (fun b : ι → BdR ↦ toGp g • b - b) hx).symm
    have hD (g : Γ) (i : ι) : (D y g i : BdR) = d0 (coordAction ρ ε) x g i :=
      congrFun (N.injective (h_eq g)) i
    have h_fixed (g : Γ) (i : ι) : frobEnd (D y g i) = D y g i :=
      congrFun (congrFun ((hφ y).1 hy_inv) g) i
    obtain ⟨s, h_int⟩ := exists_padicInt_eq_pow_smul_of_frobEnd_eq h_fixed hD
    exact ⟨p ^ s, NeZero.ne _, by simpa [A, incl, range_compLeft, ↓map_smul] using h_int⟩
  -- `A` contains `D.ker`, and its image under `D` is `crysCocycles ρ` in coordinates.
  have h_rank_A : Module.rank ℤ_[p] A =
      Module.rank ℤ_[p] (crysCocycles ρ) + Module.rank ℤ_[p] D.ker := rank_comap_coboundary_eq ε
  -- `B` is a preimage under `Φ`, whose rank the fundamental exact sequence gives.
  have h_rank_B : Module.rank ℤ_[p] B = Module.rank ℤ_[p] D.ker +
      Module.rank ℤ_[p] ({i // k i < 0} → localFieldOf Γ) + Module.rank ℤ_[p] (ι → ℚ_[p]) :=
    rank_comap_frob_sub_prod_eq hP D.ker
  -- The invariants `D.ker` embed in the image of `w`; their rank is finite and cancels.
  have h_fin : Module.rank ℤ_[p] D.ker < Cardinal.aleph0 := by
    have h_le : D.ker.map u ≤ w.range := by
      rintro _ ⟨y, hy : D y = 0, rfl⟩
      obtain ⟨a, ha⟩ := h_fil y ⊥ (by simp [hy])
      exact ⟨a, funext fun i ↦ (sub_eq_zero.1 (ha i)).symm⟩
    grw [← rank_map_eq (f := u) fun _ ↦ by simp [u, funext_iff],
      (rank_mono h_le).trans (rank_range_le w), ← rank_right_eq _ ℚ_[p], rank_lt_aleph0]
  have hJ_eq : J = Finset.univ.val.map k := ext' fun u ↦ (hJ u).symm.trans (hk u)
  refine Cardinal.eq_of_add_eq_add_right ?_ h_fin
  rw [← h_rank_A, rank_eq_of_le_of_torsion hAB h_tors, h_rank_B]
  -- `localFieldOf Γ` has degree `n = toGp.range.index` over `ℚ_[p]`, and `d⁻` jumps are negative.
  simp [-Fin.univ_val_map, hJ_eq, ι, countP_map, ← rank_right_eq _ ℚ_[p], finrank_fixedFieldOf,
    ← finrank_eq_rank, Fintype.card_subtype, Module.finrank_pi_fintype]
  ring!

/-- If j: Γ → G_p is a homomorphism with open image and the R[Γ]-module T is finite free over
Z_p and potentially crystalline, then the R-module Z_f(T) of crystalline cocycles is
finitely generated. -/
lemma crysCocycles.fg (h : IsPotCrys ρ) : Module.Finite R (crysCocycles ρ) :=
  (finrank_eq h (IsPotCrys.exists_hasJumps ‹_› _).choose_spec.2).1.of_restrictScalars_finite ..

/-- Let j have open image and T be finite free over Z_p, potentially crystalline, with all
Hodge–Tate jumps over Z_p positive. Then for every crystalline cocycle c there are t ≠ 0 in Z_p and
x in T with t·c(g) = ρ(g)x − x for all g. -/
lemma IsPotCrys.exists_coboundary_eq_smul (h : IsPotCrys ρ) (H : ∀ u, jump (overZp ρ) (ofId ..)
  u ≠ 0 → 0 < u) {c} (hc : c ∈ crysCocycles ρ) : ∃ t ≠ (0 : ℤ_[p]), ∃ x, (ρ · x - x) = t • c := by
  change IsPotCrys (overZp ρ) at h
  cases h.exists_hasJumps _
  let d := codRestrict _ (d0 (overZp ρ)) coboundary_mem
  obtain ⟨⟨⟩, _⟩ := finrank_eq h (by tauto), finrank_range_of_inj (.of_ker d fun x e ↦ by_contra
    fun n ↦ (H 0 (exists_jump_of_jointly_injective (fun _ ↦ h) (ρ := 1) (fun () ↦
    toSpanSingleton _ _ x) (by simp_all [d, d0, Subtype.ext_iff]) (by aesop)
    (by simp [hasJumps_of_cyclotomicGp_zpow 0 ..])).choose_spec).false)
  simpa [← Quotient.mk_smul, Subtype.ext_iff] using! finrank_eq_zero_iff (R := ℤ_[p]).1 (by
    simp_all [finrank_quotient, HasJumps, countP_eq_zero, le_of_lt]) (d.range.mkQ ⟨c, hc⟩)

attribute [local simp] Algebra.smul_def eq_sub_iff_add_eq

/-- Let Γ act on T, finite free over Z_p, through χ^(−a) with a ≥ 0. A crystalline cocycle c
vanishes at every s with ρ(s) = 1, provided j(s) lies in inertia when a = 0. -/
lemma crysCocycles.apply_eq_zero_of_cyclotomicGp {a : ℕ} (h : ∀ g x, ρ g x =
  (χ g ^ (-a : ℤ)).val • x) {c}
  (hc : c ∈ crysCocycles ρ) {s} (e : ρ s = 1) (hs : a = 0 → IsWeilPair (toGp s) 0) : c s = 0 := by
  cases a
  -- a coordinate of `c` is `g y - y`; then `φ y - y` is invariant, so `y ∈ A_inf[1/p]`
  · apply eval_apply_injective ℤ_[p]; ext l
    obtain ⟨y, e⟩ := by
      simpa [reindex_equiv (TensorProduct.rid ..).symm, tensorAction, crysCocycles,
        ← (TensorProduct.rid ..).apply_eq_iff_eq] using
        map hc (σ := .trivial ℤ_[p] ..) l (by simp [h])
    obtain ⟨⟨_, n, w, _⟩, ⟨a⟩, z, _⟩ := exists_witt_ratio (a :=
      frobEnd y - y) (ne 1) (nhds_one_le_map_nearOne Γ (by simp [← e]; simp [frobEnd])),
      BdR.exists_sub_mem_of_smul_sub_mem Γ 1 (x := y) fun g ↦ ⟨l (c g), by simp [← e]⟩
    have ⟨x, hx⟩ := Ainf.exists_frobEnd_sub_xi_pow_mul_eq 0 w
    have ⟨r, hr⟩ := @exists_padic_eq_of_frobEnd_fixed p _ (p ^ n * y - x) (by simp; grind) (p ^ n *
      (z + a) - x) (by aesop)
    simpa [-map_mul] using (congrArg _ ((algebraMap.coe_inj ..).1 (injective_BPlus_Bcris (by
      simpa [← e, mul_add, sub_sub_sub_comm] using! congr(toGp s • $hr - $hr).symm)) :
      ↑(p ^ n * l _) + x = _)).trans (toWittResidue_smul_of_isFrob (hs rfl) x)
  · have ⟨t, n, x, E⟩ := IsPotCrys.exists_coboundary_eq_smul (isAdmissible_of_cyclotomicGp_zpow _ h)
      (by simp [mem_replicate, hasJumps_of_cyclotomicGp_zpow (ρ := overZp ρ) _ h _]) hc
    simpa [*] using congr(-$E s)

end GRH
