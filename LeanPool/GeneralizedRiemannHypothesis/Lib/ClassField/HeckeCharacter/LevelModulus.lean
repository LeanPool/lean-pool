/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.LevelForms
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.CompactLift.BranchingPeriod
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ModularDataDecay
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ThetaIntegralLaws

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Surjective reduction of the level group; tame characters modulo a modulus. Polarisation
of determinant powers through the Fischer pairing, from unitary to all matrices. The modulus M^c Q
built from the chosen places and its support. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Finset Ideal Set AutChar Fint MatMul Matrix Modulus MulChar MvPolynomial NumberField Subgroup
  Ideal.IsPrime

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {𝔪 : Modulus E}

/-- Every g in GL_n(O_E/𝔪) is the reduction modulo 𝔪 of an element of K₀ supported on the places
dividing 𝔪 and their conjugates. -/
lemma exists_reductionK₀_eq (g : GL n 𝔪.ResRing) : ∃ k, ↑k ∈ Gf.supportedOn n 𝔪.places ∧
  𝔪.reductionK₀ k = g := by
  choose M hM using (𝔪.reduction_surjective <| g · ·)
  use ⟨_, (atSplits_mem_Kf (by grind [disjoint_places_star]) _).2 fun w ↦ ⟨(isUnit_of_mapMatrix
    (IsLocalRing.residue _) ⟨g.map (modulusResidue _ (mem_toFinset.1 w.property)), funext₂
    (by simp [← hM]; tauto)⟩).unit, rfl⟩⟩, (by grind [atSplits_mem_supportedOn, coe_toFinset]); ext
  exact hM .. ▸ reduction_congr _ fun w
    h ↦ by
      simpa using! congr($(atPlace_atSplits _ _ ⟨w, by simpa⟩) _ _)

/-- A chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places dividing 𝔪 and their
conjugates. -/
noncomputable def liftMod (g : GL n 𝔪.ResRing) := (exists_reductionK₀_eq g).choose

@[simp] lemma reductionK₀_liftMod (g : GL n 𝔪.ResRing) : 𝔪.reductionK₀ (liftMod g) =
  g := by grind [liftMod]

@[simp] lemma reductionK₀_surjective : Function.Surjective (𝔪.reductionK₀ (n := n)) :=
  (⟨_, reductionK₀_liftMod ·⟩)

/-- The level cut out by a subgroup H of GL_n(O_E/𝔪): the elements of K_0 (`Kf`) whose
reduction modulo 𝔪 lies in H, as a subgroup of G_f. -/
noncomputable abbrev Modulus.levelOfSubgroup 𝔪 H :=
  (Subgroup.comap (reductionK₀ 𝔪) H).map (Kf E n).subtype

lemma Modulus.principalLevel_le_levelOfSubgroup {a} {H : Subgroup (GL n 𝔪.ResRing)} (h :
  a ∈ 𝔪.ideal) : principalLevel n a ≤ 𝔪.levelOfSubgroup H := fun _ k ↦
  ⟨_, H.ker_le_comap _ (map_eq_one_of_principalLevel k (by simpa [← RingHom.mem_ker])), rfl⟩

instance {H : Subgroup (GL n 𝔪.ResRing)} : IsLevel (𝔪.levelOfSubgroup H) :=
  ⟨map_subtype_le _, isOpen_mono (principalLevel_le_levelOfSubgroup 𝔪.ideal.absNorm_mem)
  (isOpen_principalLevel (by simp [ne_bot, absNorm_eq_zero_iff]))⟩

lemma Modulus.stdLevelIndex_levelOfSubgroup {H : Subgroup (GL n 𝔪.ResRing)} :
  stdLevelIndex (𝔪.levelOfSubgroup H) = H.index := by
  simp [relIndex, subgroupOf, comap_map_eq, index_comap_of_surjective]

attribute [local simp] Kf.reduceAt reductionK₀ inv_apply_eq_inv finprod_eq_prod_of_fintype

variable {a : NumberField.RingOfIntegers E} in
lemma Modulus.mem_principalLevel_iff (e : 𝔪.ideal = span {a}) k : k.val ∈ principalLevel n a ↔
  𝔪.reductionK₀ k = 1 := by simpa [principalLevel, *, Kf.map_eq_one, ↓reduction_eq_zero_iff,
  mem_span_singleton, dvd_def, Subtype.ext_iff] using .rfl

/-- The multiplicative character x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪, for characters ψ_w of the
residue fields. -/
@[simps -isSimp] noncomputable def Modulus.charOfTamePart 𝔪 (ψ : ∀ w : FinPlace E, MulChar (ResField
  w) ℂ) := MulChar.mk ⟨⟨fun x ↦ ∏ᶠ w : places 𝔪, ψ _ (modulusResidue _ w.property x), by simp⟩, by
  simp⟩
  (Quot.ind fun _ ↦ (fun ⟨M, _, c⟩ ↦ by simpa [prod_eq_zero_iff, apply_eq_zero_iff] using
  ⟨⟨_, .under .., NeZero.out⟩, le_comap_of_map_le (by simp), algebraMap_ResField_eq_zero.2 c⟩) ∘
  exists_max_ideal_of_mem_nonunits)

/-- 𝔪 ≠ (1), ν has weight e and tame part (ψ_w) nontrivial exactly at the primes w dividing 𝔪,
and χ = ∏ψ_w on O_E/𝔪. -/
def IsTameFor {E : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (ν : AutChar E) e (χ : MulChar 𝔪.ResRing ℂ) :=
  Nonempty 𝔪.places ∧ ∃ ψ, ν.HasWeight e ψ ∧ (∀ w, ψ w ≠ 1 ↔ w ∈ 𝔪.places) ∧ χ = 𝔪.charOfTamePart ψ

lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν : AutChar E} {e :
  InfinitePlace E → ℤ} {s : n → _} {ψ} (a : HasWeight ν e ψ) (b : ∀ w ∉ 𝔪.places, ψ w = 1) k :
  ν.val (detFin s k.val) = 𝔪.charOfTamePart ψ (𝔪.reductionK₀ k).val.det := by
    simp [a.apply_det_eq_prod Subtype.val_injective (by simpa), charOfTamePart, det_apply]

lemma IsTameFor.inv {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν e χ} (h : IsTameFor 𝔪 ν e χ) : IsTameFor 𝔪 ν⁻¹ (-e)
  χ⁻¹ := by aesop (add simp [IsTameFor, charOfTamePart_apply], safe HasWeight.inv)

lemma IsTameFor.mul {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν e χ} (h : IsTameFor 𝔪 ν e χ) {μ d} (a : μ.HasWeight d 1) :
    IsTameFor 𝔪 (ν * μ) (e + d) χ := by grind [IsTameFor, HasWeight.mul]

lemma IsTameFor.apply_det {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ :
  MulChar 𝔪.ResRing ℂ} {s : n → _} (h : IsTameFor 𝔪 ν e χ) k : ν.val (detFin s k.val) =
  χ (𝔪.reductionK₀ k).val.det := by grind [IsTameFor, HasWeight.apply_det_eq_charOfTamePart]

variable {Φ n a S : Type} [Fintype Φ] [Fintype n] [CommRing S] [Algebra ℂ S] [Fintype a]
  {ι : Φ → Type} [∀ τ, Fintype (ι τ)] (Y : Φ → n → a → S) (η : ∀ τ, ι τ → Matrix a n ℂ)

/-- The element ∏_τ ∏_k det(η_{τk} Y_τ) of the ℂ-algebra S, for n×a matrices Y_τ over S and
complex a×n matrices η_{τk}. -/
noncomputable def pairedDetProd := ∏ τ, ∏ k, ((η τ k).map (algebraMap ℂ S) * of (Y τ)).det

/-- Polarisation: suppose M(q(uᵀY)) = K(u) for all tuples u of unitary n×n matrices. Then ⟨q,
∏_τ det(rows r)^{#ι_τ}⟩·M(∏ det(η_{τk}Y_τ)) = ⟨K, ∏ det(η_{τk}X_τ)⟩ in the Fock pairing, X_τ
being the columns r of the generic n×n matrix. -/
lemma fockPairing_polarisation (M : S →ₗ[ℂ] ℂ) {r} q K (h : ∀ u : Φ → USign 1, M (aeval (fun (τ, j,
  k) ↦ ∑ i, (u τ).val.val i j • Y τ i k) q) = eval (fun (τ, i, j) ↦ (u τ).val.val i j) K) :
  fockPairing ℂ q
  (∏ τ, letterMinor τ r id ^ Fintype.card (ι τ)) * M (pairedDetProd Y η) =
  fockPairing ℂ K (pairedDetProd (X ⟨·, ·, r ·⟩) η) := by
  choose t e using (algebraTensorAlgEquiv ℂ S).surjective (linSubst (of fun (σ, j, k)
    (τ, c, i) ↦ ite (σ = τ ∧ j = i) (Y τ c k) 0)ᵀ (MvPolynomial.map (algebraMap ..) q))
  obtain ⟨s, rfl⟩ := t.exists_finset
  have e P x := congr((M (fockPairing S $e (MvPolynomial.map (algebraMap ℂ S) P)),
    M (aeval (algebraMap ℂ S ∘ x) $e)))
  simp only [map_sum, algebraTensorAlgEquiv_tmul, linSubst, ite_and, transpose_apply, of_apply,
    ite_smul, zero_smul, Fintype.sum_prod_type, sum_ite_irrel, sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sum_const_zero, map_smul, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ← map_fockPairing, Algebra.algebraMap_eq_smul_one,
    smul_eq_mul, Algebra.mul_smul_comm, mul_one, aeval_eq_eval, eval_map, ← eval₂_comp,
    ↓← fockPairing_linSubst, sum_ite_eq', comp_aeval_apply, aeval_X, Function.comp_apply,
    Prod.mk.injEq, forall_and, forall_const] at *
  rw [← (sub_eq_zero.1 (funext fun x ↦ .trans ((eval_rename (Prod.rec .mk) ..).symm.trans
    (PolyRep.zariski_dense_unitary (x ⟨·, ·, ·⟩) _ fun u hu ↦ ?_) :) ?_) : ∑ i ∈ s, M i.1 • i.2 =
    K)]
  · simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm (M _), e]
    rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, map_fockPairing, mul_comm,
      ← (fockPairing S).smul_right]
    simp only [letterMinor, pairedDetProd, map_prod, ← card_univ, ← prod_const, ← C_mul',
      RingHom.map_det, ← prod_mul_distrib, ← det_mul, ← (of _).det_transpose]
    simp [det_apply', Matrix.mul_apply]
  · simp only [map_sub, map_sum, map_smul, smul_eval, eval_rename, mul_comm (M _),
      Function.comp_apply, sub_eq_zero, e]
    exact h (U.of (by simp) _ <| by simp [hu ·])
  · simp only [map_zero]

omit [IsCMField E]

lemma prod_places_le_iff {ι} [Fintype ι] {u : ι → FinPlace E} {w} : ∏ i, (u i).asIdeal ≤ w.asIdeal ↔
    ∃ i, u i =
  w := by simp [prod_le, IsMaximal.eq_iff_le, ne_top, (u _).ext_iff]

/-- The modulus M^c·Q, or M^c if b is false, where M and Q are the products of the primes in the
two families of S. -/
noncomputable def LevelPlaces.levelModulus (S : LevelPlaces E) c (b : _ := true) := Modulus.mk
    ((∏ i, (S.chosenPlace i).asIdeal) ^ c * ite b (∏ i, (S.twistPlace i).asIdeal) 1)
  (by
    have chosenNonzero : (∏ i, (S.chosenPlace i).asIdeal) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (S.chosenPlace i).ne_bot
    have twistNonzero : (∏ i, (S.twistPlace i).asIdeal) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (S.twistPlace i).ne_bot
    apply mul_ne_zero (pow_ne_zero _ chosenNonzero)
    split
    · exact twistNonzero
    · exact one_ne_zero)
  (by
    rcases S.apart, c, b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;>
      simp_all [IsPrime.mul_le, pow_le_iff, _root_.GRH.prod_places_le_iff, ne_top] <;> grind)

lemma places_levelModulus [IsCMField E] {S : LevelPlaces E} {c : ℕ} [NeZero c] :
  (S.levelModulus c).places = range (S.chosenPlace ⊕ᵥ S.twistPlace) :=
  Set.ext (·.isPrime.mul_le.trans (by simp [pow_le_iff NeZero.out, _root_.GRH.prod_places_le_iff]))

/-- For a place i among the chosen and twist places, the reduction homomorphism from the residue
ring modulo M^c·Q (c ≥ 1) to the residue field at that place. -/
noncomputable abbrev levelResidueAt {S : LevelPlaces E} {c : ℕ} [NeZero c] i :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)

/-- Chinese remainder theorem: if the ideal of 𝔪 is the product of distinct primes w_i, two
matrices over O_E/𝔪 are equal if and only if their reductions at every w_i are equal. -/
lemma Modulus.matrix_ext_modulusResidue {ι} [Fintype ι] {u : ι → FinPlace E} [IsCMField E] {𝔪 :
  Modulus E} (hu : u.Injective) {a b} {x y : Matrix a b _} (e : 𝔪.ideal = ∏ i, (u i).asIdeal := by
  simp [LevelPlaces.levelModulus]) : x = y ↔ ∀ i, let r := modulusResidue 𝔪 (w := u i) (by simp_all
    [Modulus.places, _root_.GRH.prod_places_le_iff]); x.map r = y.map r := by
  simp only [← ext_iff, map_apply, @forall_comm ι]; congr!; obtain ⟨⟨⟩, ⟨⟩⟩ := x .., y ..
  erw [Ideal.Quotient.eq]; simp [*, mem_prod_finPlace_iff, ← algebraMap_ResField_eq_zero]; rfl

end GRH
