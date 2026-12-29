/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Finset.Functor
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.GlobalSieve
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.TopFloor
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.AmplitudeSums

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Dictionary between global data and the places in T; phase sums as local integrals. -/

@[expose] public section

namespace GRH

open Complex Subgroup  ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued

namespace Filling

attribute [-instance] NumberField.IsCMField.of_isAbelianGalois

attribute [-simp] Filter.eventually_atTop splitGram_eq_ite_oppositeIndex coe_units_inv
  Nat.card_eq_fintype_card Nat.cast_mul
  Sum.forall Unitary.mul_star_self_of_mem inv_mul_cancel₀ star_ofNat

variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))

/-- The element x of the finite adelic unitary group and its inverse have entries integral at
every place outside T. -/
abbrev IsIntegralOff (x : S.GFin) := x.val ∈ intGL _ (integralOff T)

/-- The sum of the amplitudes of uγu'⁻¹ over rational u, u' in 𝐔 with uγu'⁻¹ a term over (c, s,
c') and h_c⁻¹uh_c integral off T. -/
noncomputable def cosetAmplitude {σ : Side} c s c' γ := ∑' x : besselU .. × besselU ..,
  ite (S.IsIntegralOff T (S.termPosition c c x.1.val) ∧
  x.1.val * γ * x.2.val⁻¹ ∈ S.termsOver c s c') (S.amplitude (σ := σ) c c' (x.1.val * γ *
  x.2.val⁻¹)) 0

variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)

/-- The homomorphism from the finite adelic unitary group (lattice basis) to the unitary group
over the product of the completions at T, taking components at T. -/
noncomputable def toPlaces :=
  U.map (evalPlaces T) (star_evalPlaces T · |>.symm) (S.map_splitGram_latMiddle _)

/-- F is a standard level on ∏_{w∈T} E_w (3ϱ+6 further hyperbolic pairs, orthonormal part of
size |κ| − 6ϱ − 13) with modulus g, and P has the character `Filling.charOnPlaces`. -/
class IsFillingLevel [P : IntegralPlace (LocProd T)] (F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) : Prop extends P.IsStdLevel F where
  psi_eq : P.ψ = S.charOnPlaces T
  g_eq : F.g = S.gIdele.map (evalPlaces T)

/-- A finite adele is integral off T for all sufficiently large finite sets T of finite places. -/
lemma eventually_mem_integralOff (a : 𝔸f E) : ∀ᶠ T in .atTop, a ∈ integralOff T :=
  Filter.eventually_atTop.2 ⟨a.property.toFinset, by simp [integralOff, compl_subset_comm]; tauto⟩

/-- A point of the finite adelic unitary group is, with its inverse, integral off T for all
sufficiently large finite sets T of finite places. -/
lemma eventually_isIntegralOff : ∀ᶠ T in .atTop,
  S.IsIntegralOff T x := by simp [mem_intGL, eventually_mem_integralOff]

/-- For finite T₀ ⊂ E^×, there are arbitrarily large finite conjugation-stable sets T of finite
places off which all t^{±1} (t ∈ T₀), 1/g, 1/N, and the lattice basis matrix `Filling.latBasis`
and its inverse are integral. -/
lemma exists_places_integralOff (T₀ : Finset Eˣ) : ∃ᶠ T in .atTop, T.StarStable ∧
  (∀ t ∈ T₀, ↑t ∈ ratIntegralOff T ∧ ↑t⁻¹ ∈ ratIntegralOff T) ∧ Fact (↑S.gIdele⁻¹ ∈ integralOff T) ∧
  S.latBasis ∈ intGL _ (integralOff T) ∧ (S.N : E)⁻¹ ∈ ratIntegralOff T :=
  (Filter.frequently_atTop.2 fun T ↦ ⟨T ∪ T.image star, by simp, ⟨by aesop⟩⟩).and_eventually
  (by simp [mem_intGL, eventually_mem_integralOff, fact_iff])

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

lemma ratToInf_weylElem_mul {σ p} v : S.ratToInf (weylElem 𝔰.ϱ p * σ) v = weylElem 𝔰.ϱ (fun i ↦
  unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v := by
  simp only [map_mul, Pi.mul_apply, mul_left_inj]
  ext i (_ | (_ | _) | _) <;>
    simp [weylElem, weylOn, FI.level, basisScale, frameScaleSq, unitOrOne, two_mul,
  pow_add, Nat.add_sub_assoc] <;> split <;> simp [field, ← Complex.ofReal_pow, *]

/-- Every element y of the unitary group over the completions at T is the projection of a finite
adelic element x integral off T, with x in 𝐔 if y is, and in 𝐇 if y is. -/
lemma exists_toPlaces_eq y : ∃ x, S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
  (y ∈ besselU → x ∈ besselU) ∧ (y ∈ besselH →
  x ∈ besselH) := let f : GL 𝔰.BesselIndex _ →* _ :=
    unitsMapNonUnital ⟨⟨(Matrix.map · (adeleOfLocal T)), by simp⟩, by simp, by aesop⟩
  ⟨⟨f y, have ⟨z, k⟩ := add_left_surjective 1 y.val.val
    by
      simpa [mem_U, ← k, ← S.map_splitGram_latMiddle (evalPlaces T), mul_add, add_mul, add_assoc,
        f, ← ext_iff, Matrix.mul_apply, map_sum, adeleOfLocal_evalPlaces_mul, adeleOfLocal_star,
        mul_comm (star _), -Fintype.sum_sum_type] using!
        congr(Matrix.map $(mem_U.1 y.property) (adeleOfLocal T))⟩, by
      ext : 3; change evalPlaces T (_ + adeleOfLocal T _) = _; simp, mem_intGL.2
    (by constructor <;> exact IsIntMatrix.one.add fun _ _ ↦ adeleOfLocal_mem_integralOff T _), by
       constructor <;> simpa [mem_besselU, mem_floorGroup, f] using!
         (congrArg (adeleOfLocal T) <| · · · ·)⟩

lemma mem_unitaryLevel_iff {u} (h : ↑u⁻¹ ∈ integralOff T) : x ∈ unitaryLevel (Ô E) u _ ↔
  S.IsIntegralOff T x ∧ S.toPlaces T x ∈ unitaryLevel O (u.map (evalPlaces T)) _ := by
  have i (k : x.val ∈ _) := (k.isIntMatrix.sub .one).smul h
  simp [unitaryLevel, mem_intGL, IsIntMatrix, mem_Ô_iff T, Units.smul_def, forall_and] at i ⊢; tauto

lemma mem_latStabilizer_iff : x ∈ S.latStabilizer ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈
  unitaryLevel O 1 _ := by simp [latStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

private lemma exists_local_plancherel [WeilData E] (T : Finset (FinPlace E)) [T.StarStable]
    {ψ : AddChar (LocProd T) ℂ}
    (dual : ∀ a : LocProd T, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) :
    ∃ G : LocProd T → ℝ, Continuous G ∧ Integrable G ∧ 0 ≤ G ∧ G 0 = 1 ∧
      ∫⁻ z : LocProd T, ‖∫ v : LocProd T, G v * ψ (star v * z)‖ₑ ≤ 1 := by
  let G : LocProd T → ℝ := (O : Subring (LocProd T)).carrier.indicator 1
  have transform (z : LocProd T) : ∫ v : LocProd T, G v * ψ (star v * z) = G z := by
    have starDual : (∀ v ∈ O, ψ (star v * z) = 1) ↔ z ∈ O :=
      ⟨fun h ↦ (dual z).1 fun r hr ↦ by simpa using h _ (IsStarStable.star_mem hr),
        fun h v hv ↦ (dual z).2 h _ (IsStarStable.star_mem hv)⟩
    calc
      _ = ∫ v in (O : Subring (LocProd T)), ψ (star v * z) := by
        simp [G, ← integral_indicator isCompact_O.measurableSet, indicator_apply,
          apply_ite Complex.ofReal]
      _ = if ∀ v ∈ O, ψ (star v * z) = 1 then 1 else 0 := by
        simpa [Measure.real_def, volume_O] using setIntegral_char (ν := volume)
          (M := O.toAddSubgroup) isOpen_O (χ := fun v ↦ ψ (star v * z))
          (by simp [add_mul, AddChar.map_add_eq_mul])
      _ = G z := by simp [G, starDual, indicator_apply, apply_ite Complex.ofReal]
  refine ⟨G, IsClopen.continuous_indicator ⟨isCompact_O.isClosed, isOpen_O⟩ continuous_one, ?_,
    fun _ ↦ indicator_nonneg (by simp) _, by simp [G], ?_⟩
  · simp [G, integrable_indicator_iff, isCompact_O.measurableSet, Pi.one_def, volume_O]
  · calc
      _ = ∫⁻ z : LocProd T, (O : Subring (LocProd T)).carrier.indicator 1 z := by
        simp_rw [transform]
        simp [G, indicator_apply, apply_ite ENorm.eNorm, apply_ite Complex.ofReal]
      _ ≤ 1 := (lintegral_indicator_one_le _).trans_eq volume_O

private lemma exists_integralPlaceAt [WeilData E] (S : Filling E 𝔰)
    (T : Finset (FinPlace E)) [T.StarStable] :
    ∃ P : IntegralPlace (LocProd T), P.ψ = S.charOnPlaces T := by
  obtain ⟨y, a, τ, b, e, s, t⟩ := IsAdelic.exists_skew_unit (A := LocProd T)
  let B := {b : skewAdjoint (LocProd T) | b.val ∈ O}
  let ν := Measure.addHaarMeasure ⟨⟨B, isCompact_O.preimage_val isClosed_skewAdjoint⟩, 0,
    isOpen_O.preimage_val.interior_eq.ge (show (0 : LocProd T) ∈ O from O.zero_mem)⟩
  let := TraceOne.mk τ t
  have sp := (map_restrict_addHaar_eq (ν.prod ν) volume (.mk' (fun p ↦ τ * y * p.1.val +
      p.2.val) (by
    simp; grind)) (by measurability) .univ (fun x ↦ ⟨(skewPart (-y * x), skewPart (star τ * x)), by
    simp; grind⟩) isCompact_O.measurableSet (C :=
    B ×ˢ B) (Set.ext fun ⟨a, b⟩ ↦ let x := τ * y * a + b
    by simp; grind [(by simp [x]; grind : -y * (x + star x) = a), mul_mem, IsStarStable.star_mem,
          add_mem_cancel_left])).1
  have n : ν B = 1 := Measure.addHaarMeasure_self
  have sp' : Measure.map (fun p : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) ↦
      τ * y * p.1.val + p.2.val) (ν.prod ν) = (volume : Measure (LocProd T)) := by
    simpa [volume_O, n] using sp
  have d a : (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O := .trans
    (by simp [locProd_O_eq_map_evalPlaces, charOnPlaces, adeleOfLocal_evalPlaces_mul, -map_mul])
    ((S.forall_selfDualChar_mul_eq_one_iff (adeleOfLocal T a)).trans (by simp [mem_Ô_iff T]))
  choose _ m i using fun x : LocProd T ↦ (locallyIntegrable_sqrt_inv_norm _ <| x ·)
  refine ⟨IntegralPlace.mk (toPlace :=
    ⟨.mkOfMulEqOne _ _ e, ν, ⟨⟨fun x ↦ (.ofReal (genIndex x))⁻¹, by simp⟩,
    by simp [↓map_mul, ENNReal.mul_inv, genIndex_eq_inv_prod_norm, Finset.prod_nonneg]⟩,
    S.charOnPlaces T, 1, continuous_ψf.subtypeVal.comp ((continuous_adeleOfLocal T).const_mul
    _), by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, measurable_inv_iff, genIndex_eq_inv_prod_norm]
      fun_prop, by simp [s], ⟨by fun_prop, sp'⟩, by
    simp; simp [genIndex_eq_inv_prod_norm], fun _ _ g u ↦ (map_smul_eq_inv_distribHaarChar_smul
    (GeneralLinearGroup.mk'' g u)).trans (by simp [distribHaarChar_GL_eq_det isOpen_O isCompact_O
    valPair]), by simpa [Pi.isUnit_iff, -Subtype.forall] using! (Measure.ae_eval_ne _ · _), ⟨_, fun
    x ↦ ⟨_, by simp [set_pi_mem_nhds, m], (Integrable.fintype_prod_dep (i x)).mono_measure
    (Measure.restrict_pi_pi ..).le⟩, fun _ ↦ by
    erw [inv_inv, genIndex_eq_inv_prod_norm, ← eNorm_pow, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]; clear * -
    grw [← Real.ofReal_le_eNorm]; gcongr; grind [Real.sqrt_nonneg]⟩, by simp [charOnPlaces],
    exists_local_plancherel T d⟩) ⟨b, neg_mem a, a, rfl, n⟩ d (congrFun rfl), rfl⟩

private lemma isMulLeftInvariant_haar_inv [WeilData E] (T : Finset (FinPlace E)) [T.StarStable]
    [P : IntegralPlace (LocProd T)] :
    (Measure.haar (G := (S.latMiddle (LocProd T)).G)).inv.IsMulLeftInvariant := by
  obtain ⟨k, hk, hkJ⟩ := exists_orthonormal_Ô (E := E) S.isUnimodular_latMiddle.splitGram
  let c : Gf E 𝔰.BesselIndex ≃* S.GFin := U.conj k hkJ
  have continuousC : Continuous c := .subtype_mk (by fun_prop) _
  let projection : Gf E 𝔰.BesselIndex →* (S.latMiddle (LocProd T)).G :=
    (S.toPlaces T).comp c.toMonoidHom
  let integralPoints : Set (Gf E 𝔰.BesselIndex) := {g | S.IsIntegralOff T (c g)}
  have isOpenU : IsOpen integralPoints :=
    (isOpen_intGL (isOpen_integralOff T)).preimage_val.preimage continuousC
  have lifts (y : (S.latMiddle (LocProd T)).G) :
      ∃ g, (∀ x, (g * x ∈ integralPoints ↔ x ∈ integralPoints) ∧
        (x * g ∈ integralPoints ↔ x ∈ integralPoints)) ∧ projection g = y := by
    obtain ⟨x, h, hx, -⟩ := S.exists_toPlaces_eq (T := T) y
    exact ⟨c.symm x, by simp [integralPoints, projection, IsIntegralOff, mul_mem_cancel_left,
      mul_mem_cancel_right, h, hx]⟩
  have intPoints :
      projection ⁻¹' unitaryLevel P.R 1 (S.latMiddle (LocProd T)).splitGram ∩ integralPoints =
        (Kf E 𝔰.BesselIndex : Set _) := by
    ext g
    exact (and_comm.trans (S.mem_latStabilizer_iff (T := T) (x := c g)).symm).trans
      (Subgroup.le_normalizer hk _).symm
  have continuousProjection : Continuous projection :=
    (U.continuous_map : Continuous (S.toPlaces T)).comp continuousC
  simpa using (map_restrict_haar_eq volume Measure.haar projection
    continuousProjection.measurable isOpenU.measurableSet lifts P.measurableSet_unitaryLevel
    intPoints).2

/-- For every conjugation-stable finite set T of finite places of E, the product ∏_{w∈T} E_w
carries the structure of a finite place with character `Filling.charOnPlaces` and a standard level
of modulus g, as in `Filling.IsFillingLevel`. -/
lemma exists_isFillingLevel [WeilData E]
    (T : Finset (FinPlace E)) [T.StarStable] :
    ∃ _ : IntegralPlace (LocProd T),
      ∃ F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latMiddle (LocProd T))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5), S.IsFillingLevel T F := by
  obtain ⟨P, hψ⟩ := exists_integralPlaceAt S T
  have rank := S.ϱ_le_k
  have cardLevel : 𝔰.k = Fintype.card (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) +
      2 * (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5) + 1 := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨F, lattice, hg⟩ :
      ∃ F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latMiddle (LocProd T))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
      P.IsLatticeLevel F ∧ F.g = S.gIdele.map (evalPlaces T) :=
    P.exists_isLatticeLevel (by simp) (by simp [gIdele_val]) cardLevel
  refine ⟨P, F, IsFillingLevel.mk (toIsStdLevel :=
    ⟨lattice, ⟨?_, ?_, ?_⟩, Measure.haar.inv, ?_, inferInstance⟩) hψ hg⟩
  · grw [idealZeta_locProd_le, idealZeta_intAdeles_pow_le _ S.degree_le]
  · change 𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 4 < 9 * (𝔰.ϱ + 1)
    omega
  · change 13 * (𝔰.ϱ + 1) ≤ Fintype.card (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
    rw [Fintype.card_fin]
    omega
  · exact { toIsMulLeftInvariant := S.isMulLeftInvariant_haar_inv T }

attribute [local simp] classBasis coe_termPosition besselLatticeBasis frameGram entrywise
  toBesselH in
private lemma termPosition_mem_floorGroup {σ} (u : σ ∈ GT 𝔰.ϱ) c c' :
    S.termPosition c c' σ ∈ GT 𝔰.ϱ := by
  have entries := floorGroup_apply u
  simp only [Sum.forall] at entries
  simp [mem_floorGroup, Sum.forall, entries]

attribute [local simp] classBasis coe_termPosition besselLatticeBasis frameGram entrywise
  toBesselH in
private lemma orbitPoint_termPosition {σ} (u : σ ∈ GT 𝔰.ϱ) c c' :
    let φ := algebraMap E (𝔸f E)
    let ω j := σ.val.val (𝔰.indexX₀ j) 𝔰.z
    orbitPoint 𝔰.top (S.termPosition c c' σ)⁻¹ =
      tailVector S.piBar (φ (S.frameProducts σ 𝔰.top 𝔰.top)) (c.out⁻¹.val.val *ᵥ φ ∘ ω) := by
  have entries := floorGroup_apply u
  simp only [Sum.forall] at entries
  simp [orbitPoint, tailVector, ← mulVec_mulVec, -mulVec_single, -besselLatticeBasis]
  congr
  simp [funext_iff, Sum.forall, splitGram, middleGram, mulVec, ← piBar_mul_star,
    ← mul_assoc, ← star_mul, entries]

attribute [local simp] classBasis coe_termPosition besselLatticeBasis frameGram entrywise
  toBesselH in
private lemma frameProducts_diagonal_of_mem_floorGroup {σ} (u : σ ∈ GT 𝔰.ϱ) :
    let ω j := σ.val.val (𝔰.indexX₀ j) 𝔰.z
    let t := S.frameProducts σ 𝔰.top 𝔰.top
    S.N * star ω ⬝ᵥ ω = t * star t - S.N ^ 2 := by
  have entries := floorGroup_apply u
  simp only [Sum.forall] at entries
  have diagonal := congr(diag $(σ.property) 𝔰.z)
  simp_all [middleGram, splitGram]
  grind

attribute [local simp] classBasis coe_termPosition besselLatticeBasis frameGram entrywise
  toBesselH in
private lemma termPosition_weylElem_mul {σ : S.G E} c c' (p : ℕ → Eˣ) :
    S.termPosition c c' (weylElem 𝔰.ϱ p * σ) =
      weylElem 𝔰.ϱ (Units.map (algebraMap E (𝔸f E)) ∘ p) * S.termPosition c c' σ := by
  simp only [weylElem, weylOn, isUnit_iff_ne_zero, ne_eq, Units.ne_zero, not_false_eq_true,
    and_true, and_self, ↓inverse_star_unit, Units.val_inv_eq_inv_val, star_inv₀,
    Pi.star_apply, star_eq_zero, star_star, Ring.inverse_invertible, invOf_eq_inv,
    Function.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, isUnit_map_iff,
    Units.coe_map_inv, star_algebraMap_finAdele, Subtype.ext_iff, coe_termPosition,
    classBasis, toBesselH, MonoidHom.codRestrict_apply, MonoidHom.coe_comp, coe_subtype,
    besselLatticeBasis, diagonal_classical, _root_.mul_inv_rev, Units.val_mul,
    Units.coe_star_inv, Units.inv_mk, Subgroup.coe_mul, map_mul, ← mul_assoc,
    mul_left_inj, Units.ext_iff, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_multiply,
    mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one,
    fromCols_mul_fromBlocks, zero_add, GeneralLinearGroup.val_map_apply, entrywise,
    map_apply, of_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, ite_mul, one_mul, zero_mul, floorOf.eq_1, Fin.is_lt, ↓reduceIte,
    oppositeIndex.eq_1, oppositeIndex.eq_3, ite_self, floorOf.eq_3, add_lt_iff_neg_left,
    _root_.not_lt_zero, floorOf.eq_4, lt_self_iff_false, floorOf.eq_2, oppositeIndex.eq_2,
    fromBlocks_apply₁₁, Matrix.one_apply, mul_ite, mul_zero, fromBlocks_apply₂₁,
    Matrix.zero_apply, Finset.sum_const_zero, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
    fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr,
    Finset.sum_ite_irrel, Sum.forall, reduceCtorEq, map_zero, Sum.inr.injEq,
    Finset.sum_ite_eq', Finset.mem_univ, Sum.inl.injEq,
    MonoidWithZeroHom.map_ite_one_zero, map_one, forall_const, implies_true,
    Finset.sum_ite_eq, true_and]
  bound

lemma termPosition_floorGroup_spec {σ} (u :
  σ ∈ GT 𝔰.ϱ) c c' : let L := S.termPosition c c' σ; let φ := algebraMap E (𝔸f E)
    let ω j := σ.val.val (𝔰.indexX₀ j) 𝔰.z
    let t := S.frameProducts σ 𝔰.top 𝔰.top; L ∈ GT 𝔰.ϱ ∧ orbitPoint 𝔰.top L⁻¹ = tailVector S.piBar
      (φ t) (c.out⁻¹.val.val *ᵥ φ ∘ ω) ∧ S.N * star ω ⬝ᵥ ω = t * star t - S.N ^ 2 ∧ ∀ p,
      S.termPosition c c' (weylElem 𝔰.ϱ p * σ) = weylElem 𝔰.ϱ (Units.map φ ∘ p) * L :=
  ⟨S.termPosition_mem_floorGroup u c c', S.orbitPoint_termPosition u c c',
    S.frameProducts_diagonal_of_mem_floorGroup u, S.termPosition_weylElem_mul c c'⟩

/-- Suppose all terms over (c,s,c') have nonzero leading minors and the block `Filling.termsOfLink`
Λ is nonzero. Then s lifts to K, Λ = link(w₁σ) with σ fixing all e_a, e*_a, t = h(z,σz) ≠ 0,
|t|_v > N at every infinite place v, and the block is ∑_p lim_T `Filling.cosetAmplitude`(w_pσ). -/
lemma exists_hasSum_cosetAmplitude [WeilData E] [S.IsAdmissible] {π : Side} {c s c' Λ} (h :
  S.amplitudeSum (σ := π) (S.termsOfLink Λ) c s c' ≠ 0) (hs : ∀ γ ∈ S.termsOver c s c', ∀ l,
    leadingMinor
  (S.frameProducts γ) l ≠ 0) : ∃ (t : Eˣ) (σ : S.G E), ∃ k, (σ ∈ GT 𝔰.ϱ ∧ S.frameProducts σ 𝔰.top
  𝔰.top = t ∧ (∀ v, S.N ^ 2 < ‖Φ v t.val‖ ^ 2) ∧ S.reduction k = s ∧ Λ = link (weylElem 𝔰.ϱ 1 *
  σ)) ∧
  ∃ L, HasSum L (S.amplitudeSum (σ := π) (S.termsOfLink Λ) c s c') ∧ ∀ p : Fin 𝔰.ϱ → _,
    Filter.Tendsto
  (fun T ↦ S.cosetAmplitude (σ := π) T c s c' (weylElem 𝔰.ϱ (padTuple p t) * σ)) .atTop
    (nhds (L p)) := by
  obtain ⟨γ₀, ⟨h₀, l⟩, h⟩ := not_isEmpty_iff.1 (h ∘ by apply @tsum_empty)
  obtain ⟨v, m, v', n, r, σ, hσ, e⟩ := exists_big_cell_decomp (hs _ h)
  have L p : Λ = link (weylElem 𝔰.ϱ p * σ) :=
    l ▸ by simp [link_besselU_mul, link_big_cell_eq_iff, *]
  have T := e ▸ hs _ h ⊤
  simp only [↓leadingMinor_frameGram_besselU_mul, leadingMinor, Fin.val_top, Nat.add_one_sub_one,
    ↓frameGram_weylElem_mul hσ, Fin.castLE_rfl, submatrix_id_id, det_diagonal, Fin.prod_snoc, ne_eq,
    mul_eq_zero, not_or, frameDisc_frameGram_besselU_mul, ↓frameDisc_weylElem_mul hσ,
    star_prod, m, n, e] at T h₀
  let t := Units.mk0 _ T.2
  let δ (i : (Fin 𝔰.ϱ → _) × besselU × besselU) :=
    i.2.1.val * (weylElem 𝔰.ϱ (padTuple i.1 t) * σ) * i.2.2.val⁻¹
  have A : HasSum ((S.termsOfLink Λ ∩ S.termsOver c s c').indicator (S.amplitude (σ := π) c
    c') ∘ δ) _ :=
    (Injective.hasSum_iff (fun _ _ ↦
    (by simpa [Prod.ext_iff, funext_iff, padTuple] using big_cell_unique hσ ·))
    fun γ n ↦ ite_eq_right fun o ↦ ?_).2 (hasSum_subtype_iff_indicator.1
      (summable_amplitude (side := π) ..).hasSum)
  · have D i : δ i ∈ S.termsOfLink Λ := by
      change S.termDisc (i.2.1.val * (weylElem 𝔰.ϱ (padTuple i.1 t) * σ) * i.2.2.val⁻¹) ≠ 0 ∧
        link (i.2.1.val * (weylElem 𝔰.ϱ (padTuple i.1 t) * σ) * i.2.2.val⁻¹) = Λ
      rw [← inv_inv i.2.1.val, termDisc, frameDisc_frameGram_besselU_mul, link_besselU_mul,
        frameDisc_weylElem_mul] <;> simp [Finset.prod_eq_zero_iff, ← L, *]
    refine ⟨t, σ, _, ⟨hσ, rfl, fun v ↦ by simpa [mul_conj', sq] using! (((map_ne_zero (Φ v)).2
      h₀.2).lt_of_le' ((termPosition_floorGroup_spec hσ c
      c').2.2.1 ▸ by
        simp only [dotProduct, Pi.star_apply, map_mul, map_natCast, map_sum, map_star_complex,
          RCLike.star_def, conj_mul']
        positivity)).1,
      h.choose_spec.1, L _⟩, _, A.prod_fiberwise (A.summable.prod_factor · |>.hasSum), fun p ↦
      tendsto_tsum_of_dominated_convergence (A.summable.prod_factor p).norm (fun q ↦
      tendsto_const_nhds.congr' ((S.eventually_isIntegralOff (S.termPosition c c q.1)).mono ?_))
      (.of_forall fun _ q ↦ ?_)⟩ <;> clear * - D <;> grind -ac [indicator, D (p, q), norm_zero]
  obtain ⟨w, hw, w', hw', p, τ, hτ, rfl⟩ := exists_big_cell_decomp (hs _ o.2)
  cases (link_big_cell_eq_iff hτ hσ).1 (L 1 ▸ link_besselU_mul hw hw' ▸ o.1.2)
  exact n ⟨((p ·), ⟨w, hw⟩⁻¹,
    ⟨w', hw'⟩⁻¹), by
      simp only [δ, InvMemClass.coe_inv, inv_inv, mul_left_cancel_iff, mul_right_cancel_iff]
      ext
      simp [weylElem, weylOn, padTuple]
      grind⟩

lemma tailVector_evalPlaces t (x : 𝔰.κ → _) : tailVector (S.piBar.map (evalPlaces T)) (evalPlaces T
  t) (evalPlaces T ∘ x) = evalPlaces T ∘ tailVector S.piBar t x := funext (by simp [Sum.forall,
  tailVector, besselLatticeBasis, middleBaseChange, mulVec, dotProduct, Matrix.diagonal,
  apply_ite (evalPlaces T), ← star_evalPlaces, -Units.val_inv_eq_inv_val])

variable [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F] [hT :
  Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (k l : S.latStabilizer)

lemma _root_.GRH.IntegralPlace.md_evalPlaces_rpow_half {x : Eˣ} (h : ↑x ∈ ratIntegralOff T ∧
  ↑x⁻¹ ∈ ratIntegralOff T) : P.md (evalPlaces T x) ^ (2⁻¹ : ℝ) = (∏ v, ‖Φ v x.val‖ₑ)⁻¹ := by
  let u := x.map (ratToPlaces T).toMonoidHom
  erw [inv_eq_iff_eq_inv.1 (P.inv_md_eq_sqrt_genIndex_sq u),
    (sqrt_genIndex_le_prod_norm T ⟨x.ne_zero, h.1⟩).antisymm (by
    simpa [u, genIndex_eq_inv_prod_norm] using
      inv_anti₀ (Real.sqrt_pos.2 (genIndex_pos u⁻¹)) (sqrt_genIndex_le_prod_norm T ⟨by simp, h.2⟩))]
  simp [inv_rpow, ← rpow_natCast_mul, ofReal_prod_of_nonneg]

lemma IsFillingLevel.mem_principalLevel_iff : x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧
  S.toPlaces T x ∈ F.congGroup := by
      rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hT.out,
  ← hF.g_eq]

lemma IsFillingLevel.reduction_eq_iff : S.reduction k = S.reduction l ↔
  (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congGroup := by
  obtain ⟨l, rfl⟩ := mul_left_surjective k l
  simpa [principalLevel, mem_latStabilizer_iff.1 l.property] using hF.mem_principalLevel_iff (x :=
      l)

lemma IsFillingLevel.psi_simpleRootSum_eq_unipotentChar (h : S.IsIntegralOff T x) :
  P.ψ (F.g⁻¹ * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x := .trans (by simp
  [hF.g_eq, hF.psi_eq, simpleRootSum, toPlaces, U.map])
  (S.charOnPlaces_evalPlaces T (mul_mem hT.out (sum_mem fun _ _ ↦ h.isIntMatrix _ _)) :)

lemma IsFillingLevel.md_g : P.md F.g = (S.g ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by
  simpa [hF.g_eq, gIdele_val, ↓rpow_inv_rpow, ← ofReal_norm] using congr($(P.md_evalPlaces_rpow_half
    ⟨((mem_Ô_iff T).1 S.gIdele_mem).2, hT.out⟩) ^ (2 : ℝ))

lemma IsFillingLevel.g_pow_mul_unipotentMass : S.unipOrder * F.unipotentMass = 1 := by
  let g : ℝ≥0∞ := S.g ^ numInfPlaces E
  have half : (g⁻¹ ^ (2 : ℕ)) ^ (2⁻¹ : ℝ) = g⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have factor (l : ℕ) :
      F.floorModulus l = g⁻¹ ^ (2 * (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))) + 1) := by
    rw [Level.floorModulus, hF.md_g]
    change (g⁻¹ ^ (2 : ℕ)) ^ _ * (g⁻¹ ^ (2 : ℕ)) ^ (2⁻¹ : ℝ) = _
    rw [half, ← pow_mul, pow_succ]
  have exponent (r : ℕ) :
      ∑ l ∈ Finset.range r, (2 * (𝔰.k + 1 + 2 * (r - (l + 1))) + 1) =
        r * (2 * 𝔰.k + 2 * r + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, add_tsub_cancel_right]
      rw [ih]
      ring
  simp only [Level.unipotentMass, factor]
  rw [Finset.prod_pow_eq_pow_sum, exponent]
  change ((S.g ^ _ : ℕ) : ℝ≥0∞) * _ = 1
  rw [Nat.cast_pow, pow_mul]
  change g ^ _ * g⁻¹ ^ _ = 1
  rw [← mul_pow, ENNReal.mul_inv_cancel] <;> simp [g]

/-- Let 1/g be integral off T, and let μ be s-finite, right invariant under the T-components of
a subgroup B, and carried by T-components of elements of B integral off T. Then |image of B
∩ K in Gq|·μ(K(g)) = μ(K), both groups read at T. -/
lemma IsFillingLevel.card_reducedImage_mul {B μ} [SFinite μ] (a : ∀ᵐ z ∂μ, ∃ x ∈ B, S.toPlaces T x =
  z ∧ S.IsIntegralOff T x) (r : ∀ x ∈ B, μ ∗ₘ .dirac (S.toPlaces T x) = μ) : Nat.card
  (S.reducedImage B) * μ F.congGroup = μ (unitaryLevel P.R 1 (S.latMiddle _).splitGram) := by
  choose k c b using fun s : S.reducedImage B ↦ s.property
  refine .trans ?_ ((measure_iUnion (fun s t n ↦ disjoint_left.2 fun z u v ↦ n (by
    ext1; simpa [← b, hF.reduction_eq_iff] using mul_mem (inv_mem u.out) v)) fun s ↦
    measurable_mul_const (S.toPlaces T (k s)) (P.measurableSet_unitaryLevel (g := F.g))).symm.trans
    (measure_congr (a.mono fun | _, ⟨x, a, rfl, o⟩ => (mem_iUnion.trans ⟨fun ⟨s, n⟩ ↦
    (mul_mem_cancel_right (mem_latStabilizer_iff.1 (k s).property).2).1
        (P.unitaryLevel_le_unitaryLevel_one
    n), fun n ↦ ⟨_, by simpa using (hF.reduction_eq_iff ..).1 (b ⟨_,
    ⟨x, mem_latStabilizer_iff.2 ⟨o, n⟩⟩⁻¹, inv_mem a, rfl⟩).symm⟩⟩))))
  simp_all [← (measurableEmbedding_mulRight _).map_apply, ← μ.mconv_dirac, Nat.card_eq_fintype_card]

variable [WeilData E]

/-- The image of the Bessel subgroup in the finite level group has order |image of
H|·`unipOrder`. -/
lemma card_reducedImage_besselS : .card (S.reducedImage besselS) =
  .card (S.reducedImage besselH) * S.unipOrder := by
  obtain ⟨T, _, -, _, -⟩ := (S.exists_places_integralOff ∅).exists; obtain ⟨P, F, hF⟩ :=
    S.exists_isFillingLevel T
  have := hF.card_reducedImage_mul (B := besselU ..) (ae_ascConv_mem_unipotentBelow.mono fun z h ↦
    (exists_toPlaces_eq z).imp (by
    simp_all [unipotentBelow_eq_besselU])) fun _ h ↦ (ascConv_heisenbergMeasure_invariant
    ((unipotentBelow_eq_besselU le_rfl).ge (Membership.mem.map_mem_unitriangularOn _ h))).1
  simp [-Finset.prod_mul_distrib, hF.ascConv_unitaryLevel, hF.integral_data,
    Level.floorModulus] at this
  erw [← Nat.card_eq_of_bijective _ ⟨(mul_injective_of_disjoint (disjoint_def.2 ?_)).codRestrict fun
    ⟨p, q⟩ ↦ mul_mem (map_mono (comap_mono fun _ ↦ mem_unitriGroup_of_mem_besselU) p.property)
    (map_mono (comap_mono fun _ ↦
    mem_unitriGroup_of_mem_floorGroup) q.property), ?_⟩, Nat.card_prod, mul_comm]
  · congr
    exact_mod_cast (F.unipotentMass_ne_zero_and_ne_top.elim ENNReal.mul_left_inj).1
      (this.trans hF.g_pow_mul_unipotentMass.symm)
  · rintro _ ⟨u, a, _⟩ ⟨k, b, rfl⟩
    simpa [← principalLevel_eq_unitaryLevel, principalLevel] using mem_unitaryLevel_of_besselU_mul
      (inv_mem a) b (S.principalLevel_eq_unitaryLevel.le ⟨u⁻¹ * k, by simp_all⟩)
  rintro ⟨_, ⟨_, m⟩, j, rfl⟩; obtain ⟨u, a, h, b, rfl⟩ := mem_besselS.1 j
  lift h to S.latStabilizer using (mem_unitaryLevel_of_besselU_mul a b (unitaryLevel_one.ge m)).1
  use ⟨⟨_, ⟨_, m⟩ / h, by simpa, rfl⟩, _, h, b, rfl⟩; ext1; simp

omit [WeilData E] in
private lemma reduction_orbit_iff {u v x δ : S.GFin} (k : S.latStabilizer)
    (h : u * x ∈ S.principalLevel) :
    (∃ y : S.latStabilizer, S.reduction y = S.reduction k ∧ y.val = u * δ * v⁻¹) ↔
      v * (δ⁻¹ * x * k.val) ∈ S.principalLevel := by
  rw [principalLevel, Subgroup.mem_map] at h ⊢
  obtain ⟨a, ha, value⟩ := h
  change S.reduction a = 1 at ha
  change a.val = u * x at value
  constructor
  · rintro ⟨y, hy, hyValue⟩
    refine ⟨y⁻¹ * a * k, ?_, ?_⟩
    · change S.reduction (y⁻¹ * a * k) = 1
      simp [hy, ha]
    · change y.val⁻¹ * a.val * k.val = _
      rw [hyValue, value]
      group
  · rintro ⟨b, hb, hbValue⟩
    change S.reduction b = 1 at hb
    change b.val = v * (δ⁻¹ * x * k.val) at hbValue
    refine ⟨a * k * b⁻¹, by simp [ha, hb], ?_⟩
    change a.val * k.val * b.val⁻¹ = _
    rw [value, hbValue]
    group

omit [WeilData E] in
private lemma IsFillingLevel.phase_eq_inv_unipotentChar {c}
    {u : ↥((S.ratMiddle E).besselU)} {x : S.GFin} (t : S.IsIntegralOff T x)
    (h : S.termPosition c c u * x ∈ S.principalLevel) :
    P.phase F.g (S.toPlaces T x) = (S.unipotentChar (S.ratToFin u.val))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    obtain ⟨d, h⟩ := hF.mem_principalLevel_iff.1 h
    have j := Membership.mem.termPosition_mem_besselU c u.property
    rw [unipotentChar_eq_of_mem_principalLevel j (ratToFin_mem_besselU.2 u.property) c.out
      (by simp [termPosition, mul_assoc]), ← hF.psi_simpleRootSum_eq_unipotentChar
      ((mul_mem_cancel_right t).1 d),
      ← P.phase_besselU_mul (Membership.mem.map_mem_unitriangularOn _ j),
      P.phase_eq (one_mem _) (by simpa using h)]; simp [simpleRootSum_eq_zero_of_mem_besselH])

private noncomputable def cutoffTerm (c : S.Classes) (x : S.GFin) (u : S.G E)
    (y : type_of% (S.ratToInf u)) :=
  ite (S.termPosition c c u * x ∈ S.principalLevel) (S.classCutoff c (S.ratToInf u * y)) 0

private lemma IsFillingLevel.tsum_cutoffTerm_eq_one [S.IsAdmissible] {c x}
    (t : S.IsIntegralOff T x) (h : P.phase F.g (S.toPlaces T x) ≠ 0) y :
    ∑' u : ↥((S.ratMiddle E).besselU), cutoffTerm (S := S) c x u.val y = 1 := by
  have ⟨u, hu, h⟩ := P.exists_besselU_of_phase_ne_zero h; obtain ⟨u, rfl, s, d⟩ :=
    exists_toPlaces_eq u
  obtain ⟨v, hv, d, -⟩ := exists_rat_approx_unipotentChar_eq c (d.1 hu)
  erw [← tsum_classCutoff_eq_one c ((S.ratToInf v)⁻¹ * y),
    tsum_subtype _ (cutoffTerm (S := S) c x · y),
    tsum_subtype _ (S.classCutoff c <|
    S.ratToInf · * _), ← (Equiv.mulRight v⁻¹).tsum_eq]; congr with w
  simp [indicator, cutoffTerm, classUnip, mul_mem_cancel_right, hv, termPosition, mul_assoc,
    ite_and, by
    simpa [termPosition, mul_assoc] using
      mul_mem_cancel_right (y := S.termPosition c c w) (mul_mem (inv_mem d)
    (by simp [hF.mem_principalLevel_iff, IsIntegralOff, mul_mem, *] : u⁻¹ * x ∈ _))]

include hF in
private lemma IsFillingLevel.tsum_cutoffKernel [S.IsAdmissible] {side : Side}
    {c c' : S.Classes} {γ : S.G E} {Z : F.IntermediateGroup} {k : S.latStabilizer}
    (o : S.IsIntegralOff T (S.termPosition c c' γ)) {a b : Z.Cosets}
    (e : (S.toPlaces T k)⁻¹ * a.out.val * b.out.val⁻¹ ∈ F.congGroup)
    {x : S.GFin} (t : S.IsIntegralOff T x)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) (i : S.BesselCoord × S.BesselCoord) :
    let δ (w : besselU × besselU) := w.1.val * γ * w.2.val⁻¹
    let Q (w : besselU × besselU) := S.IsIntegralOff T (S.termPosition c c w.1) ∧
      δ w ∈ S.termsOver c (S.reduction k) c'
    let h (w : besselU × besselU) y := ite (Q w)
      ((S.classCutoff c y * S.classCutoff c' ((S.ratToInf (δ w))⁻¹ * y)).toReal •
        S.besselKernel (σ := side) (δ w) y) 0
    let r := (Z.besselVector (S.toPlaces T x * a.out.val)).ofLp a *
      star ((Z.besselVector ((S.toPlaces T (S.termPosition c c' γ))⁻¹ *
        (S.toPlaces T x * a.out.val))).ofLp b) *
      (S.besselFn (σ := side) y i.1 * star (S.besselFn (σ := side) ((S.ratToInf γ)⁻¹ * y) i.2))
    ∑' w : besselU × besselU, ((((S.toPlaces T (S.termPosition c c w.1) * ·) ⁻¹' F.congGroup) ×ˢ
      univ).indicator (fun v ↦ h w (S.ratToInf w.1 * v.2)) (S.toPlaces T x, y)).ofLp i = r := by
  intro δ Q h r
  let ξ := (S.termPosition c c' γ)⁻¹ * x * k
  let B := cutoffTerm (S := S)
  have s : ξ.val ∈ _ := mul_mem (mul_mem (inv_mem o) t) (mem_latStabilizer_iff.1 k.property).1
  have principal (w : ↥(S.ratMiddle E).besselU × ↥(S.ratMiddle E).besselU) :
      S.toPlaces T (S.termPosition c c w.1) * S.toPlaces T x ∈ F.congGroup ∧
        S.IsIntegralOff T (S.termPosition c c w.1) ↔
      S.termPosition c c w.1 * x ∈ S.principalLevel := by
    rw [← map_mul, hF.mem_principalLevel_iff, and_comm]
    exact and_congr_left' ((mul_mem_cancel_right t).symm)
  have C (w : ↥(S.ratMiddle E).besselU × ↥(S.ratMiddle E).besselU) :
      S.toPlaces T (S.termPosition c c w.1) * S.toPlaces T x ∈ F.congGroup ∧ Q w ↔
        S.termPosition c c w.1 * x ∈ S.principalLevel ∧
          S.termPosition c' c' w.2 * ξ ∈ S.principalLevel := by
    change _ ∧ (_ ∧ _ ) ↔ _
    rw [← and_assoc, principal w]
    apply and_congr_right
    intro L
    have position :
        S.termPosition c c' (δ w) = S.termPosition c c w.1 *
          S.termPosition c c' γ * (S.termPosition c' c' w.2)⁻¹ := by
      simp only [δ, termPosition, map_mul, map_inv]
      group
    simpa only [termsOver, Set.mem_ofPred_eq, position, ξ] using S.reduction_orbit_iff k L
  have j := P.phase_mul_of_mem_unitaryLevel (y := S.toPlaces T ξ) e
  conv_lhs at j => simp [ξ, mul_assoc]
  rw [tsum_congr (g := fun w ↦
    (B c x w.1 y * B c' ξ w.2 ((S.ratToInf γ)⁻¹ * y)).toReal • r) fun w ↦ by
    simp only [indicator, Set.mem_prod, mem_preimage, SetLike.mem_coe, mem_univ, and_true,
      toReal_mul, ← ite_and, C, cutoffTerm, mul_ite, ite_mul, zero_mul, mul_zero, real_smul, h, B]
    split_ifs with q q'
    · simp [δ, ↓besselKernel_besselU_mul, hF.phase_eq_inv_unipotentChar t q.1,
        hF.phase_eq_inv_unipotentChar s q.2, r, Level.IntermediateGroup.besselVector,
        j, besselKernel, mul_assoc, unipotentChar, inv_eq_conj]
    · exact (q' ⟨q.2, q.1⟩).elim
    · rename_i positive
      exact (q ⟨positive.2, positive.1⟩).elim
    · simp]
  by_cases zero : r = 0
  · simp [zero]
  have nonzeroX : P.phase F.g (S.toPlaces T x) ≠ 0 := by
    intro hx
    apply zero
    simp [r, Level.IntermediateGroup.besselVector, hx, mul_assoc, zero_mul]
  have nonzeroXi : P.phase F.g (S.toPlaces T ξ) ≠ 0 := by
    intro hx
    apply zero
    simp [r, Level.IntermediateGroup.besselVector, j, hx, mul_assoc, zero_mul]
  apply tsum_toReal_smul_of_tsum_eq_one
  rw [tsum_prod']
  calc
    _ = ∑' w : ↥((S.ratMiddle E).besselU), B c x w.val y := by
      apply tsum_congr
      intro w
      change (∑' v : ↥((S.ratMiddle E).besselU),
        B c x w.val y * cutoffTerm (S := S) c' ξ v.val ((S.ratToInf γ)⁻¹ * y)) = B c x w.val y
      rw [ENNReal.tsum_mul_left,
        hF.tsum_cutoffTerm_eq_one (c := c') s nonzeroXi ((S.ratToInf γ)⁻¹ * y), mul_one]
    _ = 1 := hF.tsum_cutoffTerm_eq_one t nonzeroX y

/-- Unfolding: let σ fix all e_a, e*_a, γ = w_pσ, h_c⁻¹γh_c' and 1/g be integral off T, k ∈ K,
k_T⁻¹ab⁻¹ ∈ K(g). Then entry (a,b) of `Level.correlation` at (h_c⁻¹σh_c')_T⁻¹, times the
archimedean `besselCorrelation` at γ, equals κ_ϱ(p,1)·M(K(g))·`Filling.cosetAmplitude`
over (c, kBar, c'), cut off at T. -/
lemma IsFillingLevel.correlation_smul_eq_cosetAmplitude [S.IsAdmissible] {side : Side}
  {σ p c c'} {Z : F.IntermediateGroup} {k : S.latStabilizer} (u : σ ∈ GT 𝔰.ϱ) (o : S.IsIntegralOff T
  (S.termPosition c c' (weylElem 𝔰.ϱ p * σ))) {a b : Z.Cosets} (e : (S.toPlaces T k)⁻¹ * a.out.val *
  b.out.val⁻¹ ∈ F.congGroup) : let q := Units.map (ratToPlaces T) ∘ p; let γ := weylElem 𝔰.ϱ p * σ
    F.correlation Z q (S.toPlaces T (S.termPosition c c' σ))⁻¹ (a, b) • besselCorrelation volume
      (.toLp 2 <| S.besselFn (σ := side) ·) (S.ratToInf γ) = (F.headDensity 𝔰.ϱ q 1).toReal •
      F.groupMeasure.real F.congGroup • S.cosetAmplitude (σ := side) T c (S.reduction k) c' γ := by
  intro q γ
  let δ (x : besselU × besselU) := x.1.val * γ * x.2.val⁻¹
  let Q x := S.IsIntegralOff T (S.termPosition c c x.1) ∧ δ x ∈ S.termsOver c (S.reduction k) c'
  let h x y := ite (Q x) ((S.classCutoff c y * S.classCutoff c' ((S.ratToInf (δ x))⁻¹ * y)).toReal •
    S.besselKernel (σ := side) (δ x) y) 0
  let g x := (((S.toPlaces T (S.termPosition c c x.1) * ·) ⁻¹' F.congGroup) ×ˢ univ).indicator
    fun w ↦ h x (S.ratToInf x.1 * w.2)
  have floorPosition : weylElem 𝔰.ϱ q * (S.toPlaces T (S.termPosition c c' σ)) =
      S.toPlaces T (S.termPosition c c' γ) := by
    simp only [termPosition_floorGroup_spec u c, map_mul, mul_left_inj, γ]
    ext : 3
    simp [toPlaces, U.map, weylElem, weylOn, apply_ite (evalPlaces T),
      -star_algebraMap_finAdele, -Units.val_inv_eq_inv_val]
    rfl
  rw [Level.correlation, inv_inv, floorPosition,
    PiLp.smul_apply, smul_assoc, cosetAmplitude, ← tsum_const_smul'',
    tsum_congr (g := (∫ w, g · w ∂F.groupMeasure.prod volume)) fun x ↦ by
    rw [integral_indicator ((measurable_const_mul _ P.measurableSet_unitaryLevel).prod .univ),
      ← Measure.restrict_prod_eq_prod_univ, integral_fun_snd (h x <| _ * ·),
      integral_mul_left_eq_self]; split <;> simp [h, Q, amplitude, δ, Measure.real, *]]
  congr 1 with i; rw [tsum_integral_apply fun x ↦ .indicator (by unfold h; split <;> fun_prop)
    ((measurable_const_mul _ P.measurableSet_unitaryLevel).prod .univ)]
  · simp only [besselCorrelation, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_mul_right_eq_self _ a.out.val, ← integral_prod_mul]
    congr with ⟨z, y⟩; obtain ⟨x, rfl, t, -⟩ := exists_toPlaces_eq z
    exact (hF.tsum_cutoffKernel (side := side) o e t y i).symm
  grw [← mul_lt_top ((amplitudeAbs_lt_top_and_cut_le univ c _).1 c').2
    (hF.groupMeasure_ne_top P.unitaryLevel_le_unitaryLevel_one).lt_top, tsum_subtype,
    ← tsum_comp_le_tsum_of_injective fun _ _ e ↦ (big_cell_unique u e).2, ← ENNReal.tsum_mul_right]
  · gcongr with x
    simp only [eNorm_indicator_eq_indicator_eNorm, subset_univ, inf_of_le_right]
    grw [lintegral_indicator_le, ← Measure.prod_restrict, lintegral_prod_le]
    simp only [Measure.restrict_univ, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
      subset_univ, inf_of_le_right, measure_preimage_mul, lintegral_mul_left_eq_self (‖h x ·‖ₑ)]
    unfold h
    split_ifs with q
    · grw [enorm_toReal_smul_le, indicator_of_mem q.2, amplitudeAbs]
    · simp

end Filling

end GRH
