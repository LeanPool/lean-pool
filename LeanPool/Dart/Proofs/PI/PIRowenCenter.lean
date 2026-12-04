/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PICentralPolynomial
public import LeanPool.Dart.Proofs.PI.PISemiprimeNil
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.RingTheory.Flat.Basic
public import LeanPool.Dart.Proofs.Polynomial.PolynomialPrime
public import LeanPool.Dart.Proofs.PI.KaplanskyFull

/-! # Rowen's theorem and Formanek's central coordinates

**Theorem** (`PIRowen.exists_mem_center`; L. H. Rowen, *Some results on the center of a ring with
polynomial identity*, Bull. Amer. Math. Soc. **79** (1973) 219–223; McConnell–Robson,
*Noncommutative Noetherian Rings*, Thm 13.6.4). In a semiprime PI ring every nonzero two-sided ideal
contains a nonzero central element.

**Theorem** (`PIRowen.exists_central_coords`; M–R 13.6.10 for prime rings). A nontrivial semiprime
PI ring has a nonzero central `c`, elements `v₁,…,v_t` and central-valued `φᵢ` with
`c · s = ∑ᵢ φᵢ(s) vᵢ` for all `s`.

Route (M–R 13.5.14–13.6.4, with Razmyslov's polynomial `g = razPoly t` of
`PICentralPolynomial.lean` used directly, no composite polynomial):
* `g(x, y, z)` is alternating in its `t` variables `x` on *every* ring (`razVal_eq_zero_of_eq`;
  pair `σ` with `(i j)σ`), and `K`-multilinear, so it is a `K`-alternating map (`razAlt`).
* On a `K`-algebra of dimension `< t` it vanishes; of dimension `≤ t` it satisfies Cramer's
  identity `∑ᵢ (-1)ⁱ g(u without uᵢ) uᵢ = 0` (`sum_razVal_removeNth_mul`, via Mathlib's
  `alternatizeUncurryFin`); on a central simple algebra of dimension exactly `t` it is central and
  not identically zero (splitting `L ⊗ A ≅ Mₙ(L)` from TauCeti and `evalPI_razPoly_matrix`).
* `exists_core`: in a semiprimitive PI ring `S` (here `R[X]`, `PISemiprimeNil`) with primitive
  factors `S ⧸ ann(S ⧸ M)` (central simple of bounded dimension, `KaplanskyFull`), take `t` the
  largest dimension of a factor not killing the ideal `I`.
-/

@[expose] public section



universe u

namespace DartLean

namespace PIRowen

open P51 CentralPoly Equiv TauCeti
open scoped TensorProduct

variable {t : ℕ}

/-! ### Razmyslov's polynomial is alternating in its `x`-variables -/

/-- Assemble the arguments `(x, y, z)` of `razPoly t`. -/
def razArgs {R : Type*} (v w : Fin t → R) (z : R) : Fin (t + t + 1) → R :=
  Fin.lastCases z (Fin.addCases v w)

theorem evalPI_razArgs {R : Type*} [Ring R] (v w : Fin t → R) (z : R) :
    evalPI (razArgs v w z) (razPoly t) = razVal v w z := by
  rw [evalPI_razPoly]
  congr 1
  · funext i; simp [razArgs, xL]
  · funext i; simp only [razArgs, yL, Fin.lastCases_castSucc, Fin.addCases_right]
  · simp [razArgs, zL]

theorem razArgs_update {R : Type*} [DecidableEq (Fin t)] (v w : Fin t → R) (z : R) (i : Fin t)
    (x : R) : razArgs (Function.update v i x) w z = Function.update (razArgs v w z) (xL i) x := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have : (Fin.last (t + t)) ≠ xL i := fun h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_last, val_xL] at h'
      omega
    simp [razArgs, Function.update_of_ne this]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · by_cases hj : j = i
      · subst hj; simp [razArgs, xL]
      · have : (Fin.castAdd t j).castSucc ≠ xL i := fun h => hj (by
          have h' := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_castAdd, val_xL] at h'
          exact Fin.ext h')
        simp [razArgs, Function.update_of_ne hj, Function.update_of_ne this]
    · have : (Fin.natAdd t j).castSucc ≠ xL i := fun h => by
        have h' := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_natAdd, val_xL] at h'
        omega
      simp only [razArgs, Fin.lastCases_castSucc, Fin.addCases_right, Function.update_of_ne this]

theorem rotVal_mul_perm {R : Type*} [Ring R] (v w : Fin t → R) (z : R) {τ : Perm (Fin t)}
    (hτ : ∀ x, v (τ x) = v x) (σ : Perm (Fin t)) (k : Fin t) :
    rotVal v w z (τ * σ) k = rotVal v w z σ k := by
  have hc : capFac v w (τ * σ) = capFac v w σ := by
    funext j; simp [capFac, Perm.mul_apply, hτ]
  simp only [rotVal, hc, Perm.mul_apply, hτ]

/-- **Razmyslov's polynomial is alternating in `x`**: it vanishes when two `x`-arguments agree. -/
theorem razVal_eq_zero_of_eq {R : Type*} [Ring R] (v w : Fin t → R) (z : R) {i j : Fin t}
    (hv : v i = v j) (hij : i ≠ j) : razVal v w z = 0 := by
  classical
  set τ := swap i j
  have hτ : ∀ x, v (τ x) = v x := by
    intro x
    rcases eq_or_ne x i with rfl | hxi
    · simp [τ, hv]
    rcases eq_or_ne x j with rfl | hxj
    · simp [τ, hv]
    · simp [τ, swap_apply_of_ne_of_ne hxi hxj]
  refine Finset.sum_involution (fun σ _ => τ * σ) (fun σ _ => ?_) (fun σ _ _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun σ _ => ?_)
  · simp only [rotVal_mul_perm v w z hτ, Perm.sign_mul, τ, Perm.sign_swap hij]
    simp
  · intro h
    have : τ = 1 := by simpa using congrArg (· * σ⁻¹) h
    exact hij (by simpa [τ] using (congrArg (· i) this).symm)
  · simp [τ, ← mul_assoc]

/-- Razmyslov's polynomial (with `y`, `z` fixed) as a `K`-alternating map in `x`. -/
noncomputable def razAlt (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (w : Fin t → A) (z : A) : A [⋀^Fin t]→ₗ[K] A where
  toFun v := razVal v w z
  map_update_add' v i x y := by
    obtain ⟨φ, hφ⟩ := exists_linearMap_evalPI_update (A := K) (isMultilinear_razPoly t)
      (razArgs v w z) (xL i)
    simp only [← evalPI_razArgs, razArgs_update, hφ, map_add]
  map_update_smul' v i c x := by
    obtain ⟨φ, hφ⟩ := exists_linearMap_evalPI_update (A := K) (isMultilinear_razPoly t)
      (razArgs v w z) (xL i)
    simp only [← evalPI_razArgs, razArgs_update, hφ, map_smul]
    rfl
  map_eq_zero_of_eq' v i j h hij := razVal_eq_zero_of_eq v w z h hij

@[simp] theorem razAlt_apply (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (v w : Fin t → A) (z : A) : razAlt K w z v = razVal v w z := rfl

/-! ### Razmyslov's polynomial on algebras of small dimension -/

section SmallDim

variable (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- On an algebra of dimension `< t`, the `t`-alternating `razVal` vanishes. -/
theorem razVal_eq_zero_of_finrank_lt (ht : Module.finrank K A < t) (v w : Fin t → A) (z : A) :
    razVal v w z = 0 := by
  refine (razAlt K w z).map_linearDependent v fun hli => ?_
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- The `(t+1)`-alternating map `u ↦ ∑ᵢ (-1)ⁱ razVal(u without uᵢ) · uᵢ`. -/
noncomputable def razCramer (w : Fin t → A) (z : A) : A →ₗ[K] A [⋀^Fin t]→ₗ[K] A where
  toFun u := (LinearMap.mulRight K u).compAlternatingMap (razAlt K w z)
  map_add' a b := by ext v; simp [mul_add]
  map_smul' c a := by ext v; simp

/-- **Cramer's rule for Razmyslov's polynomial** (McConnell–Robson 13.5.14/13.5.15): on an algebra
of dimension `≤ t`, `∑ᵢ (-1)ⁱ razVal(u₀,…,ûᵢ,…,u_t) · uᵢ = 0`. -/
theorem sum_razVal_removeNth_mul (ht : Module.finrank K A ≤ t) (w : Fin t → A) (z : A)
    (u : Fin (t + 1) → A) :
    ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0 := by
  have h := (AlternatingMap.alternatizeUncurryFin (razCramer K w z)).map_linearDependent u
    fun hli => by
      have := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at this
      omega
  rw [AlternatingMap.alternatizeUncurryFin_apply] at h
  simpa [razCramer] using h

end SmallDim

/-! ### Razmyslov's polynomial on central simple algebras of dimension `t` -/

section CSA

variable (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

theorem exists_algEquiv_matrix :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin (Algebra.deg K A)) (Fin (Algebra.deg K A)) L) :=
  ⟨AlgebraicClosure K, inferInstance, inferInstance,
    Algebra.IsSplittingField.nonempty_algEquiv_matrix_deg K A (AlgebraicClosure K)
      (Algebra.isSplittingField_of_isSepClosed K A (AlgebraicClosure K))⟩

omit [FiniteDimensional K A] in
theorem card_mul_card_deg (ht : Module.finrank K A = t) :
    Fintype.card (Fin (Algebra.deg K A)) * Fintype.card (Fin (Algebra.deg K A)) = t := by
  rw [Fintype.card_fin, ← ht, ← Algebra.deg_sq K A, sq]

/-- **Razmyslov's polynomial is central on a central simple algebra of dimension `t`.** -/
theorem razVal_commute (ht : Module.finrank K A = t) (v w : Fin t → A) (z a : A) :
    razVal v w z * a = a * razVal v w z := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := exists_algEquiv_matrix K (A := A)
  let ι : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective K L)
  let φ : A →+* Matrix (Fin (Algebra.deg K A)) (Fin (Algebra.deg K A)) L :=
    e.toRingEquiv.toRingHom.comp ι.toRingHom
  have hφ : Function.Injective φ := e.injective.comp hι
  refine hφ ?_
  have hc : ∀ s, φ (razVal v w z) * s = s * φ (razVal v w z) := by
    intro s
    rw [← evalPI_razArgs, evalPI_map, evalPI_razPoly_matrix (card_mul_card_deg K ht),
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [map_mul, map_mul, hc]

/-- **Razmyslov's polynomial is not an identity of a central simple algebra of dimension `t`.** -/
theorem exists_razVal_ne_zero [Nontrivial A] (ht : Module.finrank K A = t) :
    ∃ (v w : Fin t → A) (z : A), razVal v w z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, _, _, ⟨e⟩⟩ := exists_algEquiv_matrix K (A := A)
  have hid : ∀ r : Fin (t + t + 1) → A, evalPI r (razPoly t) = 0 := fun r => by
    rw [evalPI_razPoly]; exact hcon _ _ _
  have hL := evalPI_tensor_eq_zero (F := K) (L := L) (isMultilinear_razPoly t) hid
  have hM := evalPI_eq_zero_of_ringEquiv e.toRingEquiv hL
  have hpos : 0 < Algebra.deg K A := by
    have h1 : 0 < Module.finrank K A := Module.finrank_pos
    rw [← Algebra.deg_sq K A] at h1
    exact Nat.pos_of_ne_zero fun h => by simp [h] at h1
  obtain ⟨r, hr⟩ := exists_evalPI_razPoly_eq_one (A := L) (card_mul_card_deg K ht) ⟨0, hpos⟩
  rw [hM r] at hr
  have : Nonempty (Fin (Algebra.deg K A)) := ⟨⟨0, hpos⟩⟩
  exact zero_ne_one hr

end CSA

/-! ### Transport along ring homomorphisms -/

theorem map_razArgs {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (v w : Fin t → R) (z : R) :
    (fun i => φ (razArgs v w z i)) = razArgs (fun i => φ (v i)) (fun i => φ (w i)) (φ z) := by
  funext j
  refine Fin.lastCases ?_ (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) j <;>
    simp only [razArgs, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.addCases_left,
      Fin.addCases_right]

theorem map_razVal {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (v w : Fin t → R) (z : R) :
    φ (razVal v w z) = razVal (fun i => φ (v i)) (fun i => φ (w i)) (φ z) := by
  rw [← evalPI_razArgs, evalPI_map, map_razArgs, evalPI_razArgs]

/-- `razVal` lies in every two-sided ideal containing its `z`-argument. -/
theorem razVal_mem {R : Type*} [Ring R] {I : TwoSidedIdeal R} (v w : Fin t → R) {z : R}
    (hz : z ∈ I) : razVal v w z ∈ I := by
  refine sum_mem fun σ _ => zsmul_mem (sum_mem fun k _ => ?_) _
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hz)

/-! ### Simple PI rings: the four facts over the centre -/

section SimplePI

variable {Q : Type u} [Ring Q] [IsSimpleRing Q]

/-- The dimension of a ring over its centre. -/
noncomputable abbrev cdim (Q : Type*) [Ring Q] : ℕ := Module.finrank (Subring.center Q) Q

theorem razVal_eq_zero_of_cdim_lt (h : P51 Q) (ht : cdim Q < t) (v w : Fin t → Q) (z : Q) :
    razVal v w z = 0 := by
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  have := PICentralSimple.isCentral_center Q
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center Q) h
  exact razVal_eq_zero_of_finrank_lt (Subring.center Q) ht v w z

theorem razVal_commute_of_cdim_eq (h : P51 Q) (ht : cdim Q = t) (v w : Fin t → Q) (z a : Q) :
    razVal v w z * a = a * razVal v w z := by
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  have := PICentralSimple.isCentral_center Q
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center Q) h
  exact razVal_commute (Subring.center Q) ht v w z a

theorem exists_razVal_ne_zero_of_cdim_eq (h : P51 Q) (ht : cdim Q = t) :
    ∃ (v w : Fin t → Q) (z : Q), razVal v w z ≠ 0 := by
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  have := PICentralSimple.isCentral_center Q
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center Q) h
  exact exists_razVal_ne_zero (Subring.center Q) ht

theorem sum_razVal_removeNth_mul_of_cdim_le (h : P51 Q) (ht : cdim Q ≤ t) (w : Fin t → Q)
    (z : Q) (u : Fin (t + 1) → Q) :
    ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0 := by
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  have := PICentralSimple.isCentral_center Q
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center Q) h
  exact sum_razVal_removeNth_mul (Subring.center Q) ht w z u

theorem four_mul_cdim_le (h : P51 Q) {d : ℕ} {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → Q, evalPI r f = 0) :
    4 * cdim Q ≤ d ^ 2 := by
  let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
  have := PICentralSimple.isCentral_center Q
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center Q) h
  exact PICentralSimple.four_mul_finrank_le (Subring.center Q) hf h1 hid

end SimplePI

/-! ### The core: semiprimitive PI rings -/

section Core

variable {S : Type u} [Ring S]

/-- The primitive factor `S ⧸ ann(S ⧸ M)` attached to a maximal left ideal `M`. -/
abbrev Prim (M : Ideal S) := S ⧸ Module.annihilator S (S ⧸ M)

/-- The quotient map onto a primitive factor. -/
noncomputable abbrev prim (M : Ideal S) : S →+* Prim M :=
  Ideal.Quotient.mk (Module.annihilator S (S ⧸ M))

theorem prim_surjective (M : Ideal S) : Function.Surjective (prim M) :=
  Ideal.Quotient.mk_surjective

theorem prim_eq_zero {M : Ideal S} {x : S} :
    prim M x = 0 ↔ x ∈ Module.annihilator S (S ⧸ M) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem one_notMem_annihilator {M : Ideal S} (hM : M.IsMaximal) :
    (1 : S) ∉ Module.annihilator S (S ⧸ M) := fun h => by
  have := Module.mem_annihilator.mp h (Submodule.Quotient.mk 1)
  rw [one_smul, Submodule.Quotient.mk_eq_zero] at this
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)

theorem P51_prim (h51 : P51 S) (M : Ideal S) : P51 (Prim M) :=
  P51.P51_of_surjective _ (prim_surjective M) h51

/-- Detect zero in a semiprimitive PI ring through its simple Artinian primitive factors. -/
theorem eq_zero_of_forall_prim (h51 : P51 S) (hJ : Ring.jacobson S = ⊥) {x : S}
    (hx : ∀ M : Ideal S, M.IsMaximal → IsSimpleRing (Prim M) → prim M x = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨M, hM, hxM, hP4⟩ := PISemiprimeNil.exists_P4_quotient_of_jacobson_eq_bot h51 hJ hx0
  exact hxM (prim_eq_zero.mp (hx M hM hP4.1))

/-- **The Rowen–Razmyslov core, relative form.**  As `exists_core`, but the Cramer
identity is stated for every `z ∈ I` (not only for `I = ⊤`): primitive factors killing `I` kill
every `razVal _ _ z`, and the others have dimension `≤ t`. -/
theorem exists_core_rel (h51 : P51 S) (hJ : Ring.jacobson S = ⊥) (I : TwoSidedIdeal S)
    (hI : I ≠ ⊥) :
    ∃ t : ℕ, (∃ (v w : Fin t → S) (z : S), z ∈ I ∧ razVal v w z ≠ 0) ∧
      (∀ (v w : Fin t → S) (z : S), z ∈ I → ∀ s, razVal v w z * s = s * razVal v w z) ∧
      (∀ (w : Fin t → S) (z : S), z ∈ I → ∀ u : Fin (t + 1) → S,
        ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0) := by
  classical
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear h51
  set T : Set ℕ := {k | ∃ M : Ideal S, M.IsMaximal ∧ IsSimpleRing (Prim M) ∧
    (∃ x ∈ I, prim M x ≠ 0) ∧ cdim (Prim M) = k} with hT
  have hbdd : BddAbove T := by
    refine ⟨d ^ 2, ?_⟩
    rintro k ⟨M, -, hs, -, rfl⟩
    have hidM : ∀ r : Fin d → Prim M, evalPI r f = 0 := fun r => by
      obtain ⟨r', hr'⟩ : ∃ r' : Fin d → S, (fun i => prim M (r' i)) = r :=
        ⟨fun i => (prim_surjective M (r i)).choose,
          funext fun i => (prim_surjective M (r i)).choose_spec⟩
      rw [← hr', ← evalPI_map, hid, map_zero]
    have := four_mul_cdim_le (P51_prim h51 M) hf h1 hidM
    nlinarith
  have hne : T.Nonempty := by
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot S).mpr (hcon x hx))
    obtain ⟨M, hM, hxM, hP4⟩ := PISemiprimeNil.exists_P4_quotient_of_jacobson_eq_bot h51 hJ hx0
    exact ⟨_, M, hM, hP4.1, ⟨x, hxI, fun h => hxM (prim_eq_zero.mp h)⟩, rfl⟩
  set t := sSup T
  have hle : ∀ M : Ideal S, M.IsMaximal → IsSimpleRing (Prim M) → (∃ x ∈ I, prim M x ≠ 0) →
      cdim (Prim M) ≤ t := fun M hM hs hx => le_csSup hbdd ⟨M, hM, hs, hx, rfl⟩
  obtain ⟨M₀, hM₀, hs₀, hx₀, hdim₀⟩ := Nat.sSup_mem hne hbdd
  refine ⟨t, ?_, ?_, ?_⟩
  · -- nonvanishing: in the factor `M₀` the image of `I` is everything
    let J : TwoSidedIdeal (Prim M₀) := TwoSidedIdeal.mk' (prim M₀ '' I)
      ⟨0, I.zero_mem, map_zero _⟩
      (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add _ _ _⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, map_neg _ _⟩)
      (by
        rintro x _ ⟨a, ha, rfl⟩
        obtain ⟨x, rfl⟩ := prim_surjective M₀ x
        exact ⟨x * a, I.mul_mem_left _ _ ha, map_mul _ _ _⟩)
      (by
        rintro _ y ⟨a, ha, rfl⟩
        obtain ⟨y, rfl⟩ := prim_surjective M₀ y
        exact ⟨a * y, I.mul_mem_right _ _ ha, map_mul _ _ _⟩)
    have hJ : J = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top J with hJ | hJ
      · obtain ⟨x, hxI, hx⟩ := hx₀
        refine absurd ?_ hx
        have : prim M₀ x ∈ J := by
          simp only [J]
          exact ⟨x, hxI, (sub_zero _).symm⟩
        rwa [hJ, TwoSidedIdeal.mem_bot] at this
      · exact hJ
    obtain ⟨v, w, z, hz⟩ := exists_razVal_ne_zero_of_cdim_eq (P51_prim h51 M₀) hdim₀
    have hzJ : z ∈ J := by rw [hJ]; trivial
    simp only [J] at hzJ
    obtain ⟨z', hz'I, hz'⟩ := hzJ
    rw [sub_zero] at hz'
    subst hz'
    obtain ⟨v', rfl⟩ : ∃ v' : Fin t → S, (fun i => prim M₀ (v' i)) = v :=
      ⟨fun i => (prim_surjective M₀ (v i)).choose,
        funext fun i => (prim_surjective M₀ (v i)).choose_spec⟩
    obtain ⟨w', rfl⟩ : ∃ w' : Fin t → S, (fun i => prim M₀ (w' i)) = w :=
      ⟨fun i => (prim_surjective M₀ (w i)).choose,
        funext fun i => (prim_surjective M₀ (w i)).choose_spec⟩
    refine ⟨v', w', z', hz'I, fun h0 => hz ?_⟩
    rw [← map_razVal, h0, map_zero]
  · -- centrality
    intro v w z hz s
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_prim h51 hJ fun M hM hs => ?_
    rw [map_sub, map_mul, map_mul, map_razVal, sub_eq_zero]
    by_cases hrel : ∃ x ∈ I, prim M x ≠ 0
    · rcases (hle M hM hs hrel).lt_or_eq with hlt | heq
      · rw [razVal_eq_zero_of_cdim_lt (P51_prim h51 M) hlt, zero_mul, mul_zero]
      · exact razVal_commute_of_cdim_eq (P51_prim h51 M) heq _ _ _ _
    · push Not at hrel
      have : prim M (razVal v w z) = 0 := hrel _ (razVal_mem v w hz)
      rw [← map_razVal, this, zero_mul, mul_zero]
  · -- Cramer, for every `z ∈ I`
    intro w z hz u
    refine eq_zero_of_forall_prim h51 hJ fun M hM hs => ?_
    by_cases hrel : ∃ x ∈ I, prim M x ≠ 0
    · have := sum_razVal_removeNth_mul_of_cdim_le (P51_prim h51 M) (hle M hM hs hrel)
        (fun i => prim M (w i)) (prim M z) (fun i => prim M (u i))
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_mul, map_razVal]
      rfl
    · push Not at hrel
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul, map_mul, hrel _ (razVal_mem _ w hz), zero_mul, smul_zero]

/-- **The Rowen–Razmyslov core** (McConnell–Robson 13.6.4, proof). Let `S` be a semiprimitive PI
ring and `I ≠ 0` a two-sided ideal. Let `t` be the largest dimension (over the centre) of a
primitive factor of `S` not killing `I`. Then Razmyslov's polynomial `razPoly t` (alternating in
its `t` variables `x`) takes, at arguments with `z ∈ I`, only central values, some of them nonzero.
If `I = S`, then also every primitive factor has dimension `≤ t`, so the Cramer identity
`∑ᵢ (-1)ⁱ g(u without uᵢ) uᵢ = 0` holds in `S`. -/
theorem exists_core (h51 : P51 S) (hJ : Ring.jacobson S = ⊥) (I : TwoSidedIdeal S)
    (hI : I ≠ ⊥) :
    ∃ t : ℕ, (∃ (v w : Fin t → S) (z : S), z ∈ I ∧ razVal v w z ≠ 0) ∧
      (∀ (v w : Fin t → S) (z : S), z ∈ I → ∀ s, razVal v w z * s = s * razVal v w z) ∧
      (I = ⊤ → ∀ (w : Fin t → S) (z : S) (u : Fin (t + 1) → S),
        ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0) := by
  obtain ⟨t, h1, h2, h3⟩ := exists_core_rel h51 hJ I hI
  exact ⟨t, h1, h2, fun hI w z u => h3 w z (hI ▸ trivial) u⟩

end Core

/-! ### Rowen's theorem and Formanek's embedding -/

section Semiprime

open Polynomial

variable {R : Type u} [Ring R]

/-- A multilinear identity of `R` is an identity of `R[X]`. -/
theorem evalPI_polynomial_eq_zero {d : ℕ} {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    (hid : ∀ r : Fin d → R, evalPI r f = 0) (p : Fin d → R[X]) : evalPI p f = 0 := by
  apply Polynomial.coe_injective (R := R)
  have key : (Polynomial.coeToPowerSeries.ringHom (R := R)) (evalPI p f)
      = evalPI (fun i => (Polynomial.coeToPowerSeries.ringHom (R := R)) (p i)) f :=
    evalPI_map _ p f
  rw [evalPI_powerSeries_eq_zero f hf hid] at key
  simpa using key

/-- **Rowen's theorem** (L. H. Rowen 1973; McConnell–Robson, *Noncommutative Noetherian Rings*,
Thm 13.6.4): in a semiprime PI ring every nonzero two-sided ideal contains a nonzero central
element. -/
theorem exists_mem_center (hR : P11 R) (hpi : P51 R) {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ≠ 0 ∧ c ∈ Subring.center R := by
  classical
  set I' := twoSidedPolynomialIdeal I
  have hI' : I' ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot R).mpr (hcon x hx))
    intro h
    have : C x ∈ I' := C_mem_twoSidedPolynomialIdeal.mpr hxI
    rw [h, TwoSidedIdeal.mem_bot, C_eq_zero] at this
    exact hx0 this
  obtain ⟨t, ⟨v, w, z, hz, hne⟩, hcen, -⟩ :=
    exists_core (P51.P51_polynomial hpi) (PISemiprimeNil.jacobson_polynomial_eq_bot hR hpi) I' hI'
  set p := razVal v w z
  have hpI : p ∈ I' := razVal_mem v w hz
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (AddMonoidAlgebra.ext <| Finsupp.ext fun k => by simpa using hcon k)
  refine ⟨p.coeff k, mem_twoSidedPolynomialIdeal.mp hpI k, hk,
    Subring.mem_center_iff.mpr fun a => ?_⟩
  have := congrArg (fun q => q.coeff k) (hcen v w z hz (C a))
  simp only [coeff_mul_C, coeff_C_mul] at this
  exact this.symm

/-- **Formanek's embedding** (McConnell–Robson 13.6.10, via Razmyslov's polynomial and the Cramer
identity 13.5.15): a nontrivial semiprime PI ring `R` has a nonzero central element `c`, elements
`v₁,…,v_t`, and central-valued functions `φᵢ` with `c · s = ∑ᵢ φᵢ(s) vᵢ` for all `s`. -/
theorem exists_central_coords [Nontrivial R] (hR : P11 R) (hpi : P51 R) :
    ∃ (t : ℕ) (c : R) (v : Fin t → R) (φ : R → Fin t → R), c ≠ 0 ∧ c ∈ Subring.center R ∧
      (∀ s i, φ s i ∈ Subring.center R) ∧ ∀ s, c * s = ∑ i, φ s i * v i := by
  classical
  obtain ⟨t, ⟨v₀, w₀, z₀, -, hne⟩, hcen, hcr⟩ :=
    exists_core (P51.P51_polynomial hpi) (PISemiprimeNil.jacobson_polynomial_eq_bot hR hpi) ⊤
      (by simp)
  -- the polynomial is not an identity of `R`
  obtain ⟨v, w, z, hc⟩ : ∃ (v w : Fin t → R) (z : R), razVal v w z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne ?_
    rw [← evalPI_razArgs]
    exact evalPI_polynomial_eq_zero (isMultilinear_razPoly t)
      (fun r => by rw [evalPI_razPoly]; exact hcon _ _ _) _
  have hcenR : ∀ v' : Fin t → R, (razVal v' w z) ∈ Subring.center R := fun v' =>
    Subring.mem_center_iff.mpr fun a => C_injective (by
      rw [map_mul, map_mul, map_razVal]
      exact (hcen _ _ _ trivial (C a)).symm)
  have hcrR : ∀ u : Fin (t + 1) → R,
      ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0 :=
    fun u => C_injective (by
      have := hcr rfl (fun i => C (w i)) (C z) (fun i => C (u i))
      rw [map_zero, ← this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_mul, map_razVal]
      rfl)
  refine ⟨t, razVal v w z, v, fun s j => (-1 : ℤ) ^ (j : ℕ) •
      razVal (Fin.removeNth j.succ (Fin.cons s v : Fin (t + 1) → R)) w z,
    hc, hcenR v, fun s j => Subring.zsmul_mem _ (hcenR _) _, fun s => ?_⟩
  have h := hcrR (Fin.cons s v)
  rw [Fin.sum_univ_succ] at h
  have h0 : Fin.removeNth 0 (Fin.cons s v : Fin (t + 1) → R) = v := by
    simp [Fin.removeNth_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ,
    h0] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, smul_mul_assoc]

end Semiprime

end PIRowen

end DartLean
