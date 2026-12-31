/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.RingTheory.PiTensorProduct
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.Pseudocharacter.FibreSum
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Crystalline.GoodCriterion

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Characters with finite image on inertia are potentially crystalline of weight 0 (known
result; see Lib.PadicHodge.Characters.LocalCharacters).

Set-up used by: Characters with finite image on inertia are potentially crystalline of weight 0.

This file: Algebra lemma: killing polynomials in all positive degrees give one in degree zero.
Finite type, weights, killing polynomials pass to retracts and along open embeddings. Twisting by a
character keeps goodness, shifts weights, rescales killing polynomials. Potentially unramified
characters are potentially crystalline, with jumps and Frobenius; Lang for GL_1. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Polynomial Finset Ideal Quotient PiTensorProduct Matrix Topology Multiset

/-- Let S, T in a ring A commute with the image of a field K, and α_i, a_i ∈ K with a_i ≠ 0. If
∏(T − a_i) = 0 and ∏(ST^k − α_i a_i^k) = 0 for all k ≥ 1, then ∏(S − α_i) = 0. -/
lemma eval₂_eq_zero_of_pos_pow {K A n} [Field K] [Ring A] {g : K →+* A} {α a : Fin n → K}
    (S T : Subring.centralizer (.range g)) (u : (∏ i, (X - C (a i))).eval₂ g T = 0) (o : ∀ i,
    a i ≠ 0) (h : ∀ k > 0, (∏ i, (X - C (α i * a i ^ k))).eval₂ g (S.val * T ^ k) = 0) :
    (∏ i, (X - C (α i))).eval₂ g S = 0 := by
  let Z := Subring.centralizer (.range g)
  let := (g.codRestrict Z ?_).toAlgebra' ?_
  · norm_cast at *
    simp_all only [↓← show ∀ P (x : Z), aeval x P = eval₂ g x P from (hom_eval₂ · _ Z.subtype),
      ZeroMemClass.coe_eq_zero, ne_eq, not_false_eq_true, implies_true, gt_iff_lt, map_mul, map_pow,
      ZeroMemClass.coe_zero]
    set q := ∏ i, (X - C (a i))
    obtain ⟨y, _⟩ :=
      (((isUnit_of_dvd_unit (map_dvd (mk (span {q})) q.X_dvd_sub_C) (by
        simp [q, o, IsUnit.map, Finset.prod_eq_zero_iff, coeff_zero_prod, -map_prod])).map
        (Pi.constRingHom (Fin n) _)).map (tprodMonoidHom K)).mem_nonZeroDivisors,
      (monic_prod_X_sub_C a univ).finite_quotient
    let ⟨p, m, z⟩ :=
      (IsAlgebraic.of_finite K _).exists_coeff_ne_zero_and_aeval_eq_zero y
    simp_rw [aeval_eq_sum_range, ← map_pow] at z
    apply_fun lift (.mkPiAlgebraFin ..) ∘ₗ PiTensorProduct.map fun i ↦
      .coprod .id (Algebra.linearMap K Z) ∘ₗ .mulLeft K (S, -α i) ∘ₗ AlgHom.toLinearMap {
        toRingHom := lift _ (aeval (T, a i)).toRingHom (by
          simp [*, q, mem_span_singleton', aeval_prod_apply, eval_prod,
            Finset.prod_eq_zero (mem_univ i)])
        commutes' := aeval_C _ } at z
    simp_all [sum_range_succ', ← List.prod_ofFn, map_list_prod, Function.comp_def, sub_eq_add_neg]
  all_goals simp_all [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm, Subtype.ext_iff]

/-- Suppose r'(g)P = P r(φg) for g in a neighbourhood S of 1, P'P = 1, and the open embedding φ
is conjugation by c ∈ Aut Ω. Then finite type, killing polynomials on S, and (if PP' = 1)
jumps pass from r' at c⁻¹A to r at A. -/
lemma local_clauses_of_retract {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E E' m m'} [Fintype m] [Fintype m']
  {P : Matrix m' m (PadicAlgCl ℓ)} {P' : Matrix m m' (PadicAlgCl ℓ)} [Field E] [Algebra E Ω]
  [Field E'] [EmbeddedNumberField E'] {r : GalRep ℓ E m} {r' : _ →* GL m' _} {A} (c :
  Ω ≃+* Ω) i (hi : ∀ x, c (algebraMap E' Ω (i x)) = algebraMap E Ω x) {φ : _ →* Gal(Ω/E)} (hφ :
  ∀ g x, φ g (c x) = c (g x)) (he : IsOpenEmbedding φ) {S} (hS : S ∈ 𝓝 1) (h : ∀ g ∈ S,
  (r' g).val * P = P * (r (φ g)).val) (q : P' * P = 1) : let A' := A.comap c;
  (IsFiniteTypeAt r' A' →
    IsFiniteTypeAt r A) ∧ (P * P' = 1 → ∀ {R J}, JumpsRelAt r' A' R (J <| ·.comp i) →
    JumpsRelAt r A R J) ∧ ∀ s ∈ S, ∀ {Q}, PolyKillsAt r' A' s Q → PolyKillsAt r A (φ s) Q := by
  have hD {g} : φ g ∈ decompGroup _ A ↔ g ∈ decompGroup _ (A.comap c : ClosurePlace) := by
    simpa [↓mem_decompGroup_iff, ← hφ] using (reindex_equiv c).1
  simp only [IsFiniteTypeAt, isEquiv_comap.eq_one_iff_eq_one, Valuation.comap_apply, map_natCast,
    and_imp, PolyKillsAt, MulAction.mem_stabilizer_iff]
  have M := by simpa [ext_iff_mulVec, ← mulVec_mulVec] using (h · · |>.symm)
  have I x (h : Unit → P.toLin'.restrictScalars ℤ_[ℓ] x = 0) := by
    simpa [q] using congr(P' *ᵥ $(h ()))
  use fun G H ↦ ⟨fun v ↦ map_one φ ▸ he.map_nhds_eq _ ▸ (G v).mp (.mono hS fun g b a d ↦ by
    simpa [← P'.mul_assoc, q, a (d.imp hD.1 (by simp_all [← hφ, val_comap_lt_one]))] using
    congr(P' * $(h g b)).symm), @fun a ↦ ?_⟩, fun p R J H a γ τ t ↦ ?_, fun s hs Q G H ↦
    ⟨fun v ↦ by simpa [*, ← P'.mul_assoc] using congr(P' * $(aeval_semiconj (h s hs).symm Q)),
    @fun a b k d ↦ ?_⟩ <;> (
    obtain @⟨a, e, ⟨⟨⟩, k⟩, u⟩ := a
    have l : InducesPlace E' _ (e.comp c) (a.toGp.comp (φ.restrict fun _ ↦ hD.2)) :=
      (exists_inducesPlace _ _ (by rfl)).rec fun J l ↦ (J.ext fun g ↦ eq_of_smul_eq_smul
      ((denseRange_emb_padicAlgCl (e.comp c)).eq (by simpa [k, ← hφ] using! l.1.2 g))).subst l
    let J := OverGp.mk _ ⟨l.2.1.isOpen_range⟩
    obtain ⟨H, n, o⟩ := @H ⟨_, l⟩, map_nearOne _ u.1.toIsEmbedding.injective J.isOpen_range,
      (nearOne_eq_nhds_one l.2.1 ▸ continuousAt_subtypeVal.eventually_mem hS).mono (M ·))
  · simp only [IsPotCrys, ← n, ← isAdmissible_comp_iff _ J.isOpen_range]
    exact .of_jointly_injective le_rfl (by tauto) _ (by tauto) I
  · convert H t
    · aesop
    · rw! [jump, hodgeTateMaps, ← n]
      exact (jump_baseChange (φ := 1) (ρ := decompRep (r.comp φ) _) _ _ _
        (symm ∘' (Pi.basisFun ..).map_apply (toLin'OfInv q p)) o).symm
  · simp only [IsKilledBy, IsPotCrys, ← n, ← isAdmissible_comp_iff _ J.isOpen_range, linearFrob,
      Dpcris,
      MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, Units.coeHom_apply,
      DistribMulAction.toModuleEnd_apply]
    exact IsKilledBy.of_jointly_injective ‹_› _ (by tauto) I le_rfl (fun _ ↦ @H (hD.1 b) _ d)
      Q.map_id (by simp)

section

open Function Filter LinearMap Module TensorProduct

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

omit [PadicIso ℓ] in
private lemma twist_value_one (h : ∀ g, (r' g).val = (μ g).val • (r g).val) {g : Gal(Ω/E)}
    (rOne : r g = 1) (charOne : ((GeneralLinearGroup.scalar (Fin 1)).comp μ) g = 1) : r' g = 1 := by
  have scalarOne : (μ g).val = 1 := by simpa [GeneralLinearGroup.ext_iff] using charOne
  exact Units.ext (by rw [h, rOne, scalarOne, one_smul])

private noncomputable def characterPairing (ℓ : ℕ) [ThePrime ℓ] (m : Type*) :
    (Fin 1 → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (m → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (m → PadicAlgCl ℓ) :=
  (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (m → PadicAlgCl ℓ)).toLinearMap ∘ₗ LinearMap.proj 0

omit [PadicIso ℓ] in
private lemma characterPairing_equivariant (h : ∀ g, (r' g).val = (μ g).val • (r g).val)
    (g : decompGroup Gal(Ω/E) A) (u : Fin 1 → PadicAlgCl ℓ) (x : m → PadicAlgCl ℓ) :
    characterPairing ℓ m
        (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A g u) (decompRep r A g x) =
      decompRep r' A g (characterPairing ℓ m u x) := by
  simp [h, characterPairing, mul_comm]

omit [PadicIso ℓ] in
private lemma admissible_character_twist [OverGp (decompGroup Gal(Ω/E) A) ℓ]
    {F : Filter (decompGroup Gal(Ω/E) A)}
    (h : ∀ g, (r' g).val = (μ g).val • (r g).val) (a : IsAdmissible (decompRep r A) F)
    (b : IsAdmissible (decompRep ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A) F) :
    IsAdmissible (decompRep r' A) F :=
  b.of_bilinear (characterPairing ℓ m) (characterPairing_equivariant h) a
    (fun x ↦ ⟨1 ⊗ₜ x, by simp [characterPairing]⟩)

private lemma jumps_character_twist (h : ∀ g, (r' g).val = (μ g).val • (r g).val)
    {R J} {u : (E →+* ℂ) → ℤ} (a : JumpsRelAt r A R J)
    (b : HasJumpsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A ({u ·})) :
    JumpsRelAt r' A R (fun τ ↦ (J τ).map (· + u τ)) := by
  intro i γ τ t v
  obtain ⟨f, ⟨x, hx⟩, hf, -⟩ := by simpa [jump, finrank_eq_one_iff', DFunLike.ext_iff] using
    (@b i _ _ t _ ▸ count_singleton_self _ :)
  rw [← sub_add_cancel v, count_map_eq_count' _ _ (add_left_injective _),
    jump_twist_of_period _ hx ((hf x).mp _)] <;> aesop

omit [PadicIso ℓ] in
private lemma kills_character_twist (h : ∀ g, (r' g).val = (μ g).val • (r g).val)
    {s : Gal(Ω/E)} {Q : (PadicAlgCl ℓ)[X]} {c : PadicAlgCl ℓ}
    (a : PolyKillsAt r A s (Q.comp (C c * X)))
    (b : PolyKillsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A s (X - C c)) :
    PolyKillsAt r' A s Q := by
  refine ⟨fun w ↦ ?_, fun {L} hs k w ↦ ?_⟩
  · have scalarValue : (μ s).val = c := by simpa [funext_iff, algebraMap, sub_eq_zero] using b.1 w
    simpa [h, scalarValue, aeval_comp, Algebra.smul_def] using a.1 w
  · obtain ⟨ar, p⟩ := a.2 w
    obtain ⟨ac, q⟩ := b.2 w
    have ad := admissible_character_twist h ar ac
    refine ⟨ad, ?_⟩
    let B := characterPairing ℓ m
    have K := characterPairing_equivariant (A := A) h
    have eq := congr($(linearFrob_baseChangePairing ar w ac B K ad) (1 ⊗ₜ 1)).symm
    have scalar (x : Bcris ⊗[ℤ_[ℓ]] (m → PadicAlgCl ℓ)) :
        LinearMap.baseChange Bcris (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (m → PadicAlgCl ℓ) c) x =
          coefEnd (PadicAlgCl ℓ) (m → PadicAlgCl ℓ) c x := rfl
    convert (hom_eval₂ _ C (eval₂RingHom' _ _ (commute_coefEnd_linearFrob ar w)) _).symm.trans p <;>
      clear * - B q eq scalar <;>
        simp_all [DFunLike.ext_iff, B, characterPairing, Lift.baseChangePairing]

/-- For r' = μ ⊗ r at A: finite type and unramified (crystalline above ℓ) pass from r and μ to
r', and the jump of μ shifts the jumps. If X − c kills s on μ and Q(cX) on r, then Q kills s
on r'. -/
lemma local_clauses_twist {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m} [Field E] [Algebra E Ω] [Fintype m]
  {r r' : GalRep ℓ E m} A {μ} (h : ∀ g, (r' g).val = (μ g).val • (r g).val) : let ν :=
    ((GeneralLinearGroup.scalar (Fin 1)).comp μ); (IsFiniteTypeAt r A → IsFiniteTypeAt ν A →
    IsFiniteTypeAt r' A) ∧ (IsGoodAt r A → IsGoodAt ν A → IsGoodAt r' A) ∧ (∀ {R J} {u : _ → ℤ},
    JumpsRelAt r A R J → HasJumpsAt ν A ({u ·}) → JumpsRelAt r' A R fun τ ↦ (J τ).map (· + u τ)) ∧
    ∀ {s Q c}, PolyKillsAt r A s (Q.comp (C c * X)) → PolyKillsAt ν A s (X - C c) →
    PolyKillsAt r' A s Q := by
  refine ⟨?_, ?_, fun a b ↦ jumps_character_twist h a b, fun a b ↦ kills_character_twist h a b⟩
  · intro a b
    refine ⟨fun l ↦ ?_, admissible_character_twist h a.2 b.2⟩
    filter_upwards [a.1 l, b.1 l] with g ag bg i
    exact twist_value_one h (ag i) (bg i)
  · exact fun a b ↦ ⟨fun l g i ↦ twist_value_one h (a.1 l g i) (b.1 l g i),
      admissible_character_twist h a.2 b.2⟩

end

open Filter Function Algebra TensorProduct Module Multiplicative IsScalarTower Subgroup LinearMap
  IsAdicComplete PadicComplex
variable {p} [ThePrime p] {Γ T} [Group Γ] [TopologicalSpace Γ] [CommRing T] [Algebra ℤ_[p] T]
  [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

attribute [local simp] smul_tmul' Finset.smul_sum pow_mul frobEnd smul_sub

attribute [local simp ←] tmul_sub mul_assoc

noncomputable instance : MulSemiringAction FrobGal (Ainf ⊗[ℤ_[p]] T) :=
  ⟨by simp [TensorProduct.one_def],
  fun m ↦ (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom ℤ_[p] _ m) (.id _ T)).map_mul⟩

/-- The operator `φ - 1` of `A_inf`, tensored with `T`, is `φ - 1` on `A_inf ⊗ T`. -/
private lemma rTensor_frobenius_sub_id_apply (z : Ainf ⊗[ℤ_[p]] T) :
    (DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id).rTensor T z =
      ((ofAdd 1, 1) : FrobGal) • z - z := by aesop

/-- The map `φ - 1` is onto on `A_inf ⊗ T`, with `φ` the Frobenius of `A_inf`. -/
private lemma exists_frobenius_smul_sub_eq (v : Ainf ⊗[ℤ_[p]] T) :
    ∃ x : Ainf ⊗[ℤ_[p]] T, ((ofAdd 1, 1) : FrobGal) • x - x = v := by
  -- On `A_inf` itself this is `exists_frobEnd_sub_xi_pow_mul_eq`; tensor with `T`.
  let d : Ainf →ₗ[ℤ_[p]] Ainf := DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id
  have d_surj : Surjective d := fun c : Ainf ↦ by
    change ∃ x : Ainf, frobEnd x - x = c
    simpa only [pow_zero, one_mul] using c.exists_frobEnd_sub_xi_pow_mul_eq 0
  simpa only [d, rTensor_frobenius_sub_id_apply] using d.rTensor_surjective T d_surj v

/-- For a flat `ℤ_p`-algebra `T`, an element of `A_inf ⊗ T` fixed by the Frobenius lies in `T`. -/
private lemma exists_one_tmul_eq_of_frobenius_smul_eq [Flat ℤ_[p] T] {z : Ainf ⊗[ℤ_[p]] T}
    (hz : ((ofAdd 1, 1) : FrobGal) • z = z) : ∃ o : T, 1 ⊗ₜ o = z := by
  -- The kernel of `φ - 1` on `A_inf` is `ℤ_p`, and tensoring with `T` keeps exactness.
  let d : Ainf →ₗ[ℤ_[p]] Ainf := DistribSMul.toLinearMap ℤ_[p] Ainf ((ofAdd 1, 1) : FrobGal) - .id
  have hz_ker : d.rTensor T z = 0 := by rw [rTensor_frobenius_sub_id_apply, hz, sub_self]
  have h_exact : Exact (Algebra.linearMap ℤ_[p] Ainf) d := fun c : Ainf ↦ by
    refine ⟨fun hc ↦ exists_algebraMap_eq_of_frobenius_eq c ?_, by aesop⟩
    have hc_fixed : frobEnd c = c := sub_eq_zero.1 hc
    exact (frobEnd_eq_frobenius c).symm.trans hc_fixed
  simpa [(TensorProduct.lid ℤ_[p] T).symm.surjective.exists, hz_ker] using
    Flat.rTensor_exact T h_exact z

/-- For a Weil pair `(s, k)`, the action of `φ ^ k s` on `A_inf ⊗ T` disappears after reducing the
Witt coordinates of `A_inf` to the residue field by `toWittResidue`. -/
private lemma map_toWittResidue_smul_of_isWeilPair {s : Gp p} {k : ℕ} (hs : IsWeilPair s k)
    (z : Ainf ⊗[ℤ_[p]] T) :
    map toWittResidue (.id ℤ_[p] T) (((ofAdd k, s) : FrobGal) • z) =
      map toWittResidue (.id ℤ_[p] T) z := by
  induction z with
  | tmul c o => simp [toWittResidue_smul_of_isFrob hs, smul_tmul']
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- If `1 - a` is nilpotent modulo `p`, then `A_inf ⊗ T` has a unit `y` with `(1 ⊗ a) φ y = y`. -/
private lemma exists_unit_frob_equation [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, ↑p ∣ (1 - a) ^ e) :
    ∃ y : Ainf ⊗[ℤ_[p]] T, IsUnit y ∧ 1 ⊗ₜ a * ((ofAdd 1, 1) : FrobGal) • y = y := by
  -- With `α = 1 ⊗ a`, solve `α φ x - x = 1` by successive approximation and put
  -- `y = (1 - α) x + 1`.
  obtain ⟨e, b, hb⟩ := h_nilp
  let φ : FrobGal := (ofAdd 1, 1)
  let α : Ainf ⊗[ℤ_[p]] T := 1 ⊗ₜ a
  have α_fixed (m : FrobGal) : m • α = α := by simp [α, smul_tmul']
  -- `α φ - 1` is onto modulo every power of `1 - α`, hence modulo `p`, hence onto.
  have approx (k : ℕ) (v : Ainf ⊗[ℤ_[p]] T) :
      ∃ n w : Ainf ⊗[ℤ_[p]] T, v = α * φ • n - n + (1 - α) ^ k * w := by
    induction k with
    | zero => exact ⟨0, v, by simp⟩
    | succ k ih =>
      obtain ⟨n, w, hv⟩ := ih
      obtain ⟨x, rfl⟩ := exists_frobenius_smul_sub_eq w
      refine ⟨n + (1 - α) ^ k * x, φ • x, ?_⟩
      simp only [hv, smul_add, smul_mul', smul_pow', smul_sub, smul_one, α_fixed]
      ring
  have h_pow : (1 - α) ^ e = (p : Ainf) • (1 ⊗ₜ b) := by
    simp [α, TensorProduct.one_def, hb, ← nsmul_eq_mul, ← tmul_sub, smul_tmul']
  have complete : IsAdicComplete (span {(p : Ainf)}) (Ainf ⊗[ℤ_[p]] T) := isAdicComplete_of_free _
  obtain ⟨x, hx⟩ : ∃ x : Ainf ⊗[ℤ_[p]] T, α * φ • x - x = 1 := by
    let f : Ainf ⊗[ℤ_[p]] T →+ Ainf ⊗[ℤ_[p]] T :=
      α • (frobEnd (A := Ainf ⊗[ℤ_[p]] T)).toAddMonoidHom - .id _
    refine mem_range_of_approx f (map_natCast_smul f Ainf Ainf p) _root_.id (fun v ↦ ?_) 1
    obtain ⟨n, w, hv⟩ := approx e v
    exact ⟨n, 1 ⊗ₜ b * w, by rwa [h_pow, smul_mul_assoc] at hv⟩
  refine ⟨(1 - α) * x + 1, ?_, ?_⟩
  · -- `(1 - α) ^ e` lies in `(p)`, so `1 - α` lies in the Jacobson radical
    apply Ring.mem_jacobson_iff.1 _ x
    rw [← Ideal.jacobson_bot]
    refine isRadical_jacobson _ ⟨e, ?_⟩
    rw [Ideal.jacobson_bot]
    apply ((map_algebraMap_iff ..).2 complete).le_jacobson
    simp [h_pow, Algebra.smul_def, mem_span_singleton, Ideal.map_span]
  · rw [smul_add, smul_mul', smul_sub, smul_one, α_fixed]
    linear_combination (1 - α) * hx

/-- Let O be a finite free commutative Z_p-algebra, a ∈ O with 1 − a nilpotent mod p. Some unit
y of A_inf⊗O has φ^n g·y ∈ O·y for all n ≥ 0, g ∈ G_p, and φ^k s·y = y, s·y = a^k y for Weil
pairs (s, k). -/
lemma exists_unramified_period [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T) (h : ∃ e : ℕ,
  ↑p ∣ (1 - a) ^ e) : ∃ y : Ainf ⊗[ℤ_[p]] T, IsUnit y ∧ (∀ m : FrobGal, ∃ o, m • y = 1 ⊗ₜ o * y) ∧
  ∀ s k, IsWeilPair s k → (ofAdd k, s) • y = y ∧ s • y = 1 ⊗ₜ a ^ k * y := by
  let φ : FrobGal := (ofAdd 1, 1)
  let α : Ainf ⊗[ℤ_[p]] T := (1 : Ainf) ⊗ₜ a
  obtain ⟨y, hy, equation⟩ := exists_unit_frob_equation a h
  have B : α * φ • y = y := equation
  have G k m : α ^ k * (φ ^ k * m) • y = m • y := k.rec (by simp) fun k e ↦ by
    simpa [α, φ, smul_smul, pow_succ, Prod.mul_def, mul_right_comm] using congr(_ * _ • $B).trans e
  have E (m : FrobGal) : ∃ o : T, m • y = 1 ⊗ₜ o * y := by
    obtain ⟨z, hz⟩ : y ∣ m • y := hy.dvd
    have fixed : φ • z = z := by
      simpa [mul_smul, hz, B, hy.mul_right_inj, ← mul_assoc] using G 1 m
    obtain ⟨o, ho⟩ := exists_one_tmul_eq_of_frobenius_smul_eq fixed
    exact ⟨o, by rw [hz, ho, mul_comm]⟩
  exact ⟨y, hy, E, fun s k w ↦ (E (ofAdd k,
    s)).rec fun o h ↦ let R := Algebra.TensorProduct.map toWittResidue (.id ℤ_[p] T)
    by simpa [(Flat.tensorProduct_mk_injective _ _ _ (by simpa [R, (hy.map _).mul_eq_right] using!
      (congr(R $h).symm.trans (y.exists_finset.elim (by simp_all [R,
      toWittResidue_smul_of_isFrob w])) : _ = R y)) :
      o = 1), h, φ, α, ← TensorProduct.one_def, ← ofAdd_nsmul] using! (G k (1, s)).symm⟩

/-- Let j be an open embedding, ν: Γ → QBar_p^× a continuous character trivial on inertia near 1,
acting by scalars on a commutative QBar_p-algebra T. Then T is potentially crystalline, has
the jumps of the trivial action, and X − ν(s) kills (s, k) for Weil pairs (j(s), k).

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. -/
lemma isPotCrys_of_unramified_char [Algebra (PadicAlgCl p) T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T]
  (hj : IsOpenEmbedding 𝒥.toGp) (c : Continuous ν) (hI : ∀ᶠ g in 𝓝 1, IsWeilPair (toGp g) 0 →
  ν g = 1) {ρ : Γ →* End _ T} (e : ∀ g x, ρ g x = (ν g).val • x) : IsPotCrys ρ ∧ jump ρ = jump
  (1 : Γ →* End _ T) ∧ ∀ s k, IsWeilPair (toGp s) k → IsKilledBy ρ s k (X - C (ν s).val) := by
  have ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ (mem_comap'.1 (nearOne_eq_nhds_one hj ▸
    hI.and (Metric.continuous_iff'.1 (Units.continuous_val.comp c) 1 1 one_pos)))
  have ⟨L, ⟨_, f, n, _⟩, _⟩ := IsLocalGalois.of_finite (U ⊓ ⟨_, 𝒥.isOpen_range.out⟩)
  obtain ⟨⟨⟨_, u, φ, rfl⟩, hφ⟩, F, -⟩ := L.frobenius_spec
  -- `φ` is a Frobenius of `U`, of degree `f`, and `a ≡ 1` is an `f`-th root of `ν φ`
  have ⟨a, b, h⟩ : ∃ a, a ^ f = (ν φ).val ∧ ‖1 - a‖ < 1 := by_contra fun _ ↦ (hU u rfl).2.not_ge (by
    simpa [dist_eq_norm', (right_ne_zero_of_mul (n.1 ▸ index_ne_zero_of_finite)).pos] using
   pow_le_norm_aeval (X ^ f - C (ν φ).val :) (ν 1).val zero_le_one (by simp_all))
  have ⟨O, hO⟩ := (CoeffRing.eventually_mem h.le).exists
  obtain ⟨y, hy, E, W⟩ := exists_unramified_period (1 - ⟨_, hO⟩ : ↑O) (by simpa [O.dvd_iff_norm_le]
    using (exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : ↑O))) h).imp (by bound))
  let Θ γ := productMap ((thetaBPlus.restrictScalars _).comp (toAlgHom _ Ainf _))
      (.comp γ O.val.val)
  -- `g⁻¹ • y = ν g * y` on `U`: after `θ` this is a closed condition, true on `φ ^ k` times inertia
  have K : ∀ᶠ g in nearOne Γ, ∃ o, toGp g • y = 1 ⊗ₜ o * y ∧ o.val = (ν g⁻¹).val :=
      ⟨_, U.mem_nhds_one,
    fun g _ ↦ (E _).imp fun o h ↦ ⟨h, by simpa [h, Θ, (hy.map _).ne_zero, ← map_inv₀, coe_eq] using
    (hj.isClosed_iff'.1 (isClosed_eq (y.exists_finset.rec (by simp_intro .. [Θ]; fun_prop))
    (by fun_prop) : IsClosed {g | Θ (toAlgHom ..) (toGp g⁻¹ • y) = ν g * Θ (toAlgHom ..) y}) _
    (Set.MapsTo.closure (by rintro _ ⟨⟨k, ⟨_, u, i, rfl⟩, hi⟩, rfl⟩; exact ⟨φ ^ k * i, by simp [↓W
    (toGp (φ ^ k * i))⁻¹ (f * k)
    (by simpa [IsWeilPair, residueCard_padic, ↓n] using! (hφ.pow k).mul_iff.2 hi), Θ,
    b, (hU u _).1 (inv_mem hi), coe_eq]⟩) continuous_subtypeVal (F hφ ⟨toGp g⁻¹, by simpa⟩)))⟩⟩
  let Φ := Algebra.TensorProduct.map (toAlgHom ℤ_[p] Ainf Bcris) ((toAlgHom _ _ T).comp O.val.val)
  have P (m : FrobGal) h g x y : tensorAction _ m (ρ g) (1 ⊗ₜ x * Φ y) =
    coefEnd _ _ (ν h).val (1 ⊗ₜ ρ (h⁻¹ *
    g) x * Φ (m • y)) := y.exists_finset.rec (by simp_intro .. [Φ, tensorAction, e, Finset.mul_sum])
  have D x : 1 ⊗ₜ x * Φ y ∈ Dpcris ρ := K.mono fun g ⟨o, h, k⟩ ↦ by
    erw [P _ 1, h]; simp [Φ, *, algebraMap_eq_smul_one]
  have Z : Surjective (mulRight Bcris _) := (hy.map Φ).unit.mulRight_bijective.2
  have S : IsPotCrys ρ := (Submodule.ker_mkQ _).symm.trans (ker_eq_top.2 ((cancel_right Z).1
    (by ext; simp [Submodule.mem_span_of_mem, D])))
  use S, ?_, fun s k w ↦ ⟨S, (cancel_right Z).1 ?_⟩ <;> ext γ
  · simpa using y.exists_finset.elim fun S Y ↦ (exists_gp_eq_algHom γ).elim fun s r ↦
      (jump_twist_of_period (v := 0) (ν ·⁻¹ |>.val) (hy.map (Θ γ)).ne_zero
          (K.mp ((S.eventually_all.2
      fun i _ ↦ eventually_nearOne_apply_eq Γ (s i.2)).mono fun g l ⟨o, h, k⟩ ↦ by
      simpa +contextual [Θ, *] using congr(Θ γ $h).symm)) (by simp [e])).symm
  · simp [linearFrob_apply, P _ s, *]

end GRH
