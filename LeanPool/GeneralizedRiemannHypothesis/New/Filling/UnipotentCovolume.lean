/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.FundamentalDomains
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.BesselOrthonormal
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.BoxPartition

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Explicit covolume of the level-g arithmetic unipotent group in scaled real
coordinates. -/

@[expose] public section

namespace GRH

open ENNReal Finset Fintype Function Matrix MeasureTheory NumberField Sum

attribute [-instance] Pi.instMeasurableConstSMul Pi.measurableSMul

attribute [-simp] Complex.ofReal_div Nat.cast_mul

attribute [local grind] IsFreeEntry

attribute [local simp] FI.level Filling.frameScaleSq prod_eq_zero_iff prod_pow Matrix.mul_apply
  vecMul_fromBlocks div_pow funext_iff mul_assoc mul_sub pow_mul' sub_mul tsub_add_eq_tsub_tsub_swap

namespace Filling

private lemma freeEntryCovolume {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (a : Fin 𝔰.ϱ) :
    (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
        (S.g : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
        (1 / (S.N : ℝ) ^ numInfPlaces E) /
        volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      ((∏ v : InfinitePlace E, (S.g : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
  -- `↓` splits the product and the count over the three blocks before they are simplified.
  simp [div_pow, prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Fintype.card_subtype, card_filter, basisScale, ↓prod_sum_type,
    ← prod_subtype _ mem_filter_univ, ↓sum_sum_type, prod_filter, filter_lt_eq_Ioi, mul_pow,
    pow_right_comm _ _ 2, prod_ite]
  field

/-- The number `S.unipCovolume` is the product, over the rows e_a, of the covolumes of the
lattice of free entries and of the lattice of imaginary parts at e*_a. -/
private lemma unipCovolume_eq_prod {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) :
    S.unipCovolume =
      (∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, (S.g : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
        ∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, |S.g / S.frameScaleSq v a|) *
          √√|NumberField.discr E|) := by
  have h_exponent (k : ℕ) (a : Fin 𝔰.ϱ) :
      k + 2 * (𝔰.ϱ - a) = a.rev + (k + 1) + a.rev + 1 := by grind
  rw [unipCovolume, ← sum_range_reflect, sum_range, frameScaleProd, prod_comm,
    Fin.prod_univ_castSucc]
  simp [div_pow, pow_mul', prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Finset.sum_add_distrib, abs_div, pow_right_comm _ _ 2,
    pow_succ _ (_ + _), prod_pow_eq_pow_sum, h_exponent]
  field

end Filling

private abbrev unipCoordinateSpaces (𝔰 : Shape) (E : Type) [Field E] :
    Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → AddGrpCat :=
  (fun a ↦ .of ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ)) ⊕ᵥ
    fun _ ↦ .of (InfinitePlace E → ℝ)

private abbrev unipRowDegree {𝔰 : Shape} : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → ℕ :=
  (2 * ·.rev) ⊕ᵥ (2 * ·.rev + 1)

private abbrev unipRowCoordinates {E} [Field E] {𝔰 : Shape}
    (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    ∀ i, unipCoordinateSpaces 𝔰 E i :=
  Sum.rec (fun a j v ↦ (u v).val.val (inl a) j.val)
    (fun a v ↦ (freeEntries IsFreeEntry (u v).val.val.val).2 a)

private lemma mul_row_of_lower_coordinates {E} [Field E] {𝔰 : Shape}
    {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {i : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ}
    (h : ∀ k, unipRowDegree (𝔰 := 𝔰) k < unipRowDegree i →
      unipRowCoordinates u k = unipRowCoordinates (fun _ ↦ 1) k)
    (v : InfinitePlace E) (x : (𝔰.middleGram (1 : ℂ)).besselU) {a : Fin 𝔰.ϱ}
    {j : 𝔰.BesselIndex} (d : i = inr a ∧ j = eStar a ∨ i = inl a ∧ IsFreeEntry (a, j)) :
    (x * u v).val.val (inl a) j = (u v).val.val (inl a) j + x.val.val (inl a) j := by
  have lower :
      (∀ (a : Fin 𝔰.ϱ), 2 * (𝔰.ϱ - 1 - ↑a) < unipRowDegree i →
        (∀ (b : Fin 𝔰.ϱ), a < b → ∀ v, (u v).val.val (inl a) (inl b) = if a = b then 1 else 0) ∧
          ((∀ (b : 𝔰.κ) v, (u v).val.val (inl a) (inr (inl (inl b))) = 0) ∧
            ∀ (b : Unit) v, (u v).val.val (inl a) (inr (inl (inr b))) = 0) ∧
          ∀ (b : Fin 𝔰.ϱ), a < b → ∀ v, (u v).val.val (inl a) (eStar b) = 0) ∧
      ∀ (b : Fin 𝔰.ϱ), 2 * (𝔰.ϱ - 1 - ↑b) + 1 < unipRowDegree i →
        ∀ v, ((u v).val.val (inl b) (eStar b)).im = 0 := by
    simpa [unipRowCoordinates, unipRowDegree] using h
  clear h
  have r k l : (∀ b, k = inl b → a < b ∨ j = eStar b) → (∀ d, l ≠ eStar d) →
      (u v).val.val k l = ite (k = l) 1 0 := by
          simp; grind [by simpa using mem_besselU.1 (u v).property]
  simpa [(by grind : inl a ≠ j), sub_eq_iff_eq_add'] using (sum_eq_zero fun k _ ↦
      mul_eq_zero.2 (or_not.imp (sub_eq_zero_of_eq ∘ x.property _ k) fun n ↦ by
    have A c (_ : j = eStar c) :=
      congrFun₂ (U.coe_inv IsHermInvolution.mul_self (u v).val ▸ (u v).val.val.mul_inv) k j
    simp +contextual -dsimp [splitGram, r] at A
    rcases j, k with ⟨_ | _ | _, _ | _ | _⟩ <;> simp at n <;> simp [r, n] at A <;> simp [*]
    grind [Complex.conj_eq_iff_im]) : ((x.val.val.val - 1) * (_ - 1)) (inl a) j = 0)

/-- Under the standing hypotheses, for every class c and archimedean point y, the integral of
the cutoff β_c(uy) over u in 𝐔_∞, for the product Haar measure, equals the covolume ν, which
does not depend on c. -/
lemma Filling.lintegral_classCutoff_eq_unipCovolume {E} [Field E] [CMType E] [StablyUnram E] {𝔰}
  (S : Filling E 𝔰) c [S.IsAdmissible] (y : _ → _) :
  ∫⁻ u, S.classCutoff c fun v ↦ u v * y v ∂(.pi fun _ ↦ 𝔰.besselHaar) = .ofReal S.unipCovolume := by
  let φ := MonoidHom.mk' (fun (γ : S.classUnip c) v ↦
    (⟨S.ratToInf γ.val v, Membership.mem.ratToInf_mem_unitriangularOn γ.property.1 v⟩ : besselU))
        (by
      intro γ γ'
      funext v
      apply Subtype.ext
      change S.ratToInf (γ.val * γ'.val) v = _
      rw [map_mul]
      rfl)
  have n a (j : Subtype (@IsFreeEntry 𝔰 ⟨a, ·⟩)) : inl a ≠ j.val ∧ j.val ≠ eStar a := by grind
  let b := (classBasis c).val
  have ⟨M, e, u⟩ : ∃ m, b = fromBlocks 1 0 0 (fromBlocks m 0 0 1) ∧
    genIndex m.det = 1 / S.N ^ numInfPlaces E := by
    use ?_, by simp [b, classBasis, toBesselH, besselLatticeBasis]; rfl
    obtain _ := congr(genIndex $(c.out.property).det), congr(genIndex $S.piBar_mul_star),
      genIndex_pos c.out.val.det, genIndex_pos S.piBar
    simp_all [genIndex_natCast, ← sq, le_of_lt]
    grind
  let m a := (b.toBlock (IsFreeEntry ⟨a, ·⟩) (IsFreeEntry ⟨a, ·⟩))ᵀ
  have d a : (m a).det = b.det := by
    rw [show (m a).det = (b.toBlock (IsFreeEntry ⟨a, ·⟩) (IsFreeEntry ⟨a, ·⟩)).det from
      det_transpose _]
    simp [b.twoBlockTriangular_det (IsFreeEntry ⟨a, ·⟩) (by simp [e]; omega),
      (by simp [← ext_iff, e] :
        b.toBlock (¬IsFreeEntry ⟨a, ·⟩) (¬IsFreeEntry ⟨a, ·⟩) = 1)]
  have B a l j : (m a *ᵥ l ∘ (↑)) j = (l ᵥ* b) j :=
    sum_of_injective _ Subtype.val_injective _ _ (by revert j; simp [e]; lia) (mul_comm _ <| l ·)
  choose F hF vF uF using fun a ↦ exists_fundamental_domain_classLattice (fun j v ↦
    S.g / S.basisScale v (inl a) * S.basisScale v j.val)
    (by simp [Pi.isUnit_iff]) (.mk'' (m a) (by simp [d, b]))
  choose F' hF' vF' uF' using fun a ↦
    exists_fundamental_domain_im_skew (S.g / S.frameScaleSq · (Fin.val a)) (by simp)
  have p := ((((measurePreserving_sigma (.symm (.subtypeProdEquivSigmaSubtype
    (@IsFreeEntry 𝔰 ⟨·, ·⟩)))).comp measurePreserving_flip).prod measurePreserving_flip).comp
    (measurePreserving_arrowProdEquivProdArrow ..)).comp
    (measurePreserving_pi _ _ fun _ : InfinitePlace E ↦ measurePreserving_freeEntries_besselHaar)
  have hB := (MeasurableSet.univ_pi hF).prod (.univ_pi hF')
  have o := existsUnique_mul_mem_box (V := unipCoordinateSpaces 𝔰 E)
    (unipRowDegree (𝔰 := 𝔰)) unipRowCoordinates
    (fun _ _ e ↦ funext fun v ↦ injective_freeEntries_besselU
      congr((($e (inl _) ⟨_, ·.property⟩ v), swap ($e <| inr ·) v)))
    φ.range (Sum.rec _ _) (Sum.rec _ _) (Sum.rec uF uF') (by
    rintro (a | a) l ⟨x, hx⟩
    · rw [← extend_comp Subtype.val_injective x 0] at hx
      have ⟨γ, H⟩ := exists_eichler_classUnip c a (@extend_val_apply' _ _ _ x 0) (fun j ↦ by
        by_cases h : IsFreeEntry (a, j)
        · exact B a _ ⟨j, h⟩ ▸ torsionClass_eq_zero.1 hx.1 _
        · revert j
          simp +contextual [b, e]) 0
      use ⟨_, γ, rfl⟩, by simp [← hx.2, φ, basisScale, field, *]
      rintro (b | b) k l <;> simp (disch := clear * - l k; grind) [φ, ite_eq_right, H]
    · have ⟨γ, H⟩ := exists_eichler_classUnip c a (l := 0) (by simp) (by simp) ⟨x, hx.1⟩
      use ⟨_, γ, rfl⟩, by simp [← hx.2, φ, basisScale, field, *]
      rintro (b | b) k l <;> simp (disch := clear * - l k; grind) [φ, ite_eq_right, H]) (by
    rintro ⟨u, γ, G⟩ i h
    have R a j : (finAdeleMat ((S.g : E)⁻¹ • (γ.val.val.val - 1)) (inl a) ᵥ* b) j ∈ Ô E := by
      rw [← mul_apply_eq_vecMul, show _ * _ = b * S.gIdele⁻¹ • ((S.termPosition c ..).val - 1) by
        simp [b, coe_termPosition, Matrix.map_sub]; rfl]
      simpa [e] using (S.principalLevel_eq_unitaryLevel.le (x := termPosition ..) γ.property.2).2 _
        j
    have w v x ⦃a j⦄ (d : i = inr a ∧ j = eStar a ∨ i = inl a ∧ IsFreeEntry (a, j)) :=
      mul_row_of_lower_coordinates h v x d
    obtain ⟨rfl, a | a⟩ := G, i
    · use ⟨_, torsionClass_eq_zero.2 (B a _ · ▸ R a _), by simp [φ, n, field]⟩,
        fun _ ↦ funext₂ fun j ↦ (w · _ (.inr ⟨rfl, j.property⟩))
    · use ⟨IsIntegralClosure.mk' _ (_ * _ : E) (algebraMap_mem_Ô.1 (by
      simpa [e] using! R a (eStar a))), RingOfIntegers.ext ((Φ Classical.ofNonempty).injective (by
      simpa [φ, basisScale, Complex.ext_iff, self_eq_neg, ← two_mul] using (w Classical.ofNonempty
        (φ γ Classical.ofNonempty)⁻¹ (.inl ⟨rfl, rfl⟩)).trans
        congr(_ + $(U.coe_inv IsHermInvolution.mul_self _) _ _))),
      by simp [φ, basisScale, field]⟩, fun x ↦ funext (congr($(w · _ (by simp)).im)))
  have := φ.rangeRestrict_surjective.countable
  apply ((toReal_eq_toReal_iff ..).1 _).resolve_right (by simp [unipCovolume_pos])
  rw [(IsFundamentalDomain.mk' (p.measurable hB).inv.nullMeasurableSet
      (((Equiv.inv _).existsUnique_congr fun
    _ ↦ Sum.forall).1 <| o ·⁻¹)).lintegral_eq_tsum'', ← lintegral_tsum (by fun_prop),
    lintegral_congr fun u ↦ ((φ.ofInjective fun _ ↦ by simp [φ, ← SetLike.coe_eq_coe,
    GeneralLinearGroup.ext_iff, (RingHom.injective _).eq_iff]).tsum_eq _).symm.trans (congr(∑' _,
    S.classCutoff c $(mul_assoc ..)).trans (tsum_classCutoff_eq_one ..)),
    toReal_ofReal S.unipCovolume_pos.le]
  have freeVolume a : volume.real (F a) =
      ((∏ v : InfinitePlace E, (S.g : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
    rw [vF a, GeneralLinearGroup.val_mk'', d a]
    have determinant : genIndex b.det = 1 / S.N ^ numInfPlaces E := by
      simpa [e] using u
    rw [determinant]
    exact freeEntryCovolume S a
  simp only [setLIntegral_one, Measure.measure_inv, p.measure_preimage hB.nullMeasurableSet,
    Measure.prod_prod, volume_pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod, ← measureReal_def,
    freeVolume, vF', unipCovolume_eq_prod]

end GRH
