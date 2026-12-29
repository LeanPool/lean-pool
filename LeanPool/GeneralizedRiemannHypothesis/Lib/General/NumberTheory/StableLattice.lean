/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.Algebra.Ring.Subring.IntPolynomial
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.PeriodRings.CpIntegers
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.FittingDuality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a lattice
(known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Integer rings of finite Galois extensions of Q_ℓ: DVR, compact, directed; length versus
cardinality. Compact groups in GL_n of l-adic closure stabilise a lattice; integral characteristic
polynomials. -/

@[expose] public section

namespace GRH

open IsLocalRing Module Nat Filter InfiniteGalois IntermediateField IsDiscreteValuationRing Matrix
  PadicInt Prod Set Subalgebra Units minpoly

attribute [instance 10] Subalgebra.instSMulSubtypeMem Subalgebra.instMulActionSubtypeMem moduleLeft
  Subalgebra.instDistribMulActionSubtypeMem Subalgebra.instSMulWithZeroSubtypeMem
  Subalgebra.instMulActionWithZeroSubtypeMem

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type}

lemma card_eq_pow_length (ℓ : ℕ) [ThePrime ℓ] {X : Type} [CommRing R] [f : PadicIntegerRing R ℓ]
  [AddCommGroup X] [Module R X] h : Nat.card X = .card (ResidueField R) ^ (length R X).lift h := by
  induction length_ne_top_iff.1 h.ne
  · simp [card_unique]
  expose_names
  let ⟨_, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 inst_6
  simp_all [length_eq_add_of_exact _ _ (by simp) N.mkQ_surjective (LinearMap.exact_subtype_mkQ N),
    card_congr e.toEquiv, N.card_eq_card_quotient_mul_card, isMaximal_iff]
  tauto

lemma length_le_of_card_dvd_or_le [CommRing R] [f : PadicIntegerRing R ℓ] [AddCommGroup X] [Module R
  X] [AddCommGroup Y] [Module R Y] (d : Nat.card X ∣ .card Y ∨ Nat.card X ≤ .card Y ∧ Finite X) :
  length R X ≤ length R Y := have : Finite (ResidueField R) :=
      f.toHasFiniteQuotients.finiteQuotient (not_a_field R)
  by by_contra! H; by_cases Finite X <;> simp_all [card_eq_zero_of_infinite,
    @card_eq_pow_length R, H.ne_top, ← not_le, length_ne_top,
    NeZero.ne, pow_dvd_pow_iff_le_right, pow_le_pow_iff_right₀, ↓Finite.one_lt_card]

/-- Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚBar_ℓ`. -/
abbrev CoeffRing : Type := range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, ((norm_algebraMap' ..).trans_le ·.property)⟩ ⊓
    K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} (x : ↑O)

instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans _ ℚ_[ℓ] _

@[simp] lemma CoeffRing.norm_le_one : ‖x.val‖ ≤ 1 := by aesop

instance : Module.Finite ℤ_[ℓ] O := O.property.rec fun K e ↦
    .of_fg (((IsIntegralClosure.finite _ ℚ_[ℓ] K
    _).fg_top.map ((K.val.restrictScalars _).comp (integralClosure ..).val).toLinearMap).of_le
    (S := O.val.toSubmodule) (e ▸ fun x m ↦ have := monic (IsGalois.integral _ x); ⟨⟨⟨x, m.2⟩,
  coe_isIntegral_iff.1 ⟨_, Subtype.ext ‹_›, Polynomial.int_eval₂_eq (subring ℓ) _
  ((spectralValue_le_one_iff ‹_›).1 m.1) x ▸ aeval ..⟩⟩, ⟨⟩, rfl⟩))

lemma CoeffRing.dvd_iff_norm_le (y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := let ⟨_, K, rfl⟩ := O;
    ⟨fun ⟨c,
    h⟩ ↦ by simp [h, mul_le_of_le_one_right], fun _ ↦
      ⟨⟨_, show ‖_‖ ≤ 1 by simp only [norm_div]; bound, by
               aesop⟩, Subtype.ext (mul_div_cancel_of_imp' (by aesop)).symm⟩⟩

instance : DVR O := have := IsNoetherianRing.of_finite ℤ_[ℓ] O
  have : ValuationRing O := .iff_dvd_total.2 ⟨by simp [O.dvd_iff_norm_le, le_total]⟩
  {not_a_field' := Ideal.ne_bot_of_liesOver_of_ne_bot (not_a_field ℤ_[ℓ]) _}

lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) : ∃ O : CoeffRing ℓ, ∀ x ∈
  adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.val := ⟨⟨_, .adjoin .., rfl⟩,
      fun _ a ↦ (⟨·, le_normalClosure _ a⟩)⟩

instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := (subring ℓ).continuousSMul _

instance : CompactSpace O := Module.Finite.compactSpace ℤ_[ℓ] _

instance : IsDirectedOrder (CoeffRing ℓ) :=
    (monotone_const.inf (by tauto)).directed_le.directedOn_range.isDirectedOrder

lemma CoeffRing.eventually_mem {x} (a : ‖x‖ ≤ 1) : ∀ᶠ O : CoeffRing ℓ in .atTop, x ∈ O.val :=
  eventually_atTop.2 ((exists_mem_of_mem_adjoin {x}).imp (by bound))

variable {n : Type} [Fintype n] {G : Type} [Group G] {O : CoeffRing ℓ} (r :
  G →* GL n (PadicAlgCl ℓ))

/-- The O-valued u is an integral form of r: there is P in GL_n(ℚBar_ℓ) with u(g) = P⁻¹r(g)P for
all g in G. -/
def IsLatticeIn (u : G →* Matrix n n O) := ∃ P, ∀ g, ↑(P⁻¹ * r g * P) = (u g).map O.val.val

lemma IsLatticeIn.charpoly_eq_map {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} (h :
  IsLatticeIn r u) g :
  (r g).val.charpoly = (u g).charpoly.map O.val.val := by
      erw [← charpoly_map, ← h.choose_spec]; simp

/-- A continuous representation of a compact group G on ℚBar_ℓ^n is conjugate to one with entries
in O, for every large enough ring of integers O of a finite extension of ℚ_ℓ. -/
lemma eventually_exists_isLatticeIn {r :
  G →* GL n (PadicAlgCl ℓ)} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (hr : Continuous r) : ∀ᶠ O in atTop, ∃ u, IsLatticeIn (O := O) r u := by
  choose c z e hm using exists_auerbach (Pi.basisFun ..) (fun x : Σ _, G ↦ .proj x.1 ∘ₗ
    (r x.2).val.toLin') (fun _ h ↦ funext (by simpa using h ⟨·, 1⟩)) (.id _) (by
      simp only [LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply, Function.eval,
        toLin'_apply', mulVecLin_apply, RingHom.id_apply, continuous_sigma_iff]
      fun_prop)
  let P : GL n (PadicAlgCl ℓ) := mkOfMulEqOne _ (of z)ᵀ
    (.trans (Matrix.ext (congr($(e ·) <| z ·).symm)) z.toMatrix_self)
  let s : G →* GL n (PadicAlgCl ℓ) := (MulAut.conj P).toMonoidHom.comp r
  have hn g p : ‖s g (fst p) p.2‖ ≤ 1 := by simpa using! hm ⟨_, _ * g⟩ _
  have hs p : Continuous (s · (fst p) p.2) := by
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      Function.comp_apply, MulAut.conj_apply, val_mul, coe_units_inv, s]
    fun_prop
  choose D hD hc using (hs · |> isCompact_range |>.isSeparable)
  choose O _ using CoeffRing.exists_mem_of_mem_adjoin
  choose _ _ _ using fun g p ↦ exists_finset_of_mem_adjoin ((fixedField_fixingSubgroup _).le fun σ
    ↦ EqOn.closure (σ.property ⟨·, subset_adjoin ℚ_[ℓ] _ ·⟩) (by
    fun_prop) continuous_id (hc p ⟨g, rfl⟩))
  choose m u using @nonempty_interior_of_iUnion_of_closed _ _ _ _ _ (countable_pi (hD · |>
    countable_ofPred_finite_subset |>.preimage Finset.coe_injective)) _
      (fun m ↦ isClosed_iInter fun p
    ↦ (isCompact_range (f := (O (m.val p)).val.val) (by fun_prop)).isClosed.preimage (hs p)) (by
    aesop)
  choose t g a b using by
    simpa [subset_def] using compact_covered_by_mul_left_translates isCompact_univ u
  filter_upwards [Eventually.all (mem_atTop ∘' O ∘ m.val), t.eventually_all.2 fun g _ ↦
    .all (CoeffRing.eventually_mem ∘' hn g⁻¹)] with O' h h'
  have integral (x : G) (i j : n) : s x i j ∈ O'.val := by
    have productIntegral : (s (g x)⁻¹).val * (s (g x * x)).val ∈ O'.val.matrix :=
      O'.val.matrix.mul_mem (fun i j ↦ h' _ (a x) (i, j))
        (fun i j ↦ h (i, j) (by
          rw [map_mul]
          change ((s (g x)).val * (s x).val) i j ∈ (O (m.val (i, j))).val
          exact b x i j))
    change (s (g x)⁻¹ * s (g x * x)).val ∈ O'.val.matrix at productIntegral
    rw [← map_mul, _root_.inv_mul_cancel_left] at productIntegral
    exact productIntegral i j
  let u : G →* Matrix n n O' :=
    { toFun x := of fun i j ↦ ⟨s x i j, integral x i j⟩
      map_one' := by
        ext i j
        by_cases hi : i = j <;> simp [hi]
      map_mul' x y := by
        ext i j
        simp [Matrix.mul_apply] }
  exact ⟨u, P⁻¹, fun x ↦ by ext i j; simp [u, s]⟩

end GRH
