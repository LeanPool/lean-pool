/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.BesselExistence
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.AmplitudeSums
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.GradingsOfY

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Also holds known results stated on this proof's data: Poincaré series along a Bessel subgroup,
unfolding; unipotent strong approximation (known result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Poincaré series from cut-off Bessel function: convergence, being a form, unfolding, inner
products. -/

@[expose] public section

namespace GRH

noncomputable section

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace Filling

variable {E 𝔰 ε} [Field E] [CMType E] [p : Frame 𝔰 ε] (S : Filling E 𝔰) (V :
  Space E _ ε)

/-- V fits S: the Bessel systems have types (l v, kw v), `typeKernel` l is an idempotent
kernel, Y is
standardly indexed, η is central in U(X₀)(𝔸_f), and x_f = idele × η × lattice basis ×
integral matrix ≡ 1 at the chosen places. -/
structure Fits (l kw : _ → _) (Y : Grading V S.N _ _) (η : Gf E 𝔰.κ) where
  isBessel v : IsBessel (S.besselSys v) (l v) (kw v)
  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv
  isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)
  point_eq : ∃ k, (∀ i (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
    ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH _ ↑S.N η).val * S.latBasis * k.val
  central a : Commute η a

/-- The principal level at the chosen places above g, as an open subgroup of the finite adelic
unitary group in orthonormal local bases. -/
def stdPrincipalLevel : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (·.2 : Sigma (S.chosenPlaces ·) → _) ⊥, isOpen_levelOf⟩

namespace Fits

variable {S V l kw Y η} (X : S.Fits V l kw Y η) (a a' : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : _root_.GRH.G E ε)
attribute [local simp] mul_assoc termPosition Set.subset_def map_splitGram_ratMiddle

include X in lemma J_eq_ratGram : V.J = S.ratGram := by simp [Y.gram_eq, X.index_eq, ← ext_iff,
  gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev]; lia

/-- The isomorphism from the rational points of the unitary group of S onto the discrete
subgroup Γ of V, given by `Space.ratEmbed`. -/
def ratEquiv : S.G E ≃* V.Γ :=
  .trans (.subgroupCongr (X.J_eq_ratGram ▸ rfl)) (V.ratEmbed.ofInjective V.ratEmbed_injective)

/-- The isomorphism, given by the point of V, from the standard adelic group of signs ε onto the
adelic points of the unitary group of S. -/
def adelicEquiv : _root_.GRH.G E ε ≃* S.G (𝔸 E) :=
  V.toRatCoords.trans (.subgroupCongr (by simp [X.J_eq_ratGram]))

lemma adelicEquiv_ratEquiv γ : X.adelicEquiv (X.ratEquiv γ) =
  S.ratToAdelic γ := by erw [V.toRatCoords.trans_apply, V.toRatCoords.apply_symm_apply]; rfl

/-- The homeomorphism from G_∞ onto ∏_v G₁, g_v ↦ d_v⁻¹x_v g_v p⁻¹, with x the point of V, d_v =
`Filling.basisScaleGL` v and p the fixed frame `Frame`. -/
def realHomeo := Homeomorph.piCongrRight fun v ↦ frameEquiv.symm.toHomeomorph.trans
  (.mulLeft ⟨_ * .map (evalInf v) V.x * _, gram_mul_of_gram_eq
  (gram_mul_of_gram_eq (gram_inv_of_gram_eq (S.gram_basisScaleGL v)) (by simpa [X.J_eq_ratGram,
  stdForm] using! congr((map $V.gram_point (evalInf v))))) (gram_inv_of_gram_eq p.gram_eq)⟩)

lemma realHomeo_mul g' : X.realHomeo (g * g').1 =
  S.adelicToInf (X.adelicEquiv g) * X.realHomeo g'.1 := by
  ext : 2
  change _ * (_ * _) = _ * (_ * (_ * _))
  simp [adelicToInf, adelicEquiv, U.map, U.conj, Space.toRatCoords]; rfl

/-- The isomorphism g ↦ η⁻¹(x_f g x_f⁻¹)η from the standard finite adelic unitary group onto
that of S, written in the lattice basis; x_f is the finite point of V. -/
def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin :=
  (U.conj V.xFin (by simpa [X.J_eq_ratGram, map_splitGram_ratMiddle] using V.gram_xFin)).trans
    (S.toLatBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))

lemma finiteEquiv_eq_adelicToFin : X.finiteEquiv g.2 =
  (S.inclHFin η)⁻¹ * S.adelicToFin (X.adelicEquiv g) * S.inclHFin η := by
  simp only [finiteEquiv, adelicToFin, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass, mul_assoc]
  congr 3
  ext : 2
  change V.ratCoordMatrixFin g.2 = (V.ratCoordMatrix g).map Prod.snd
  exact V.ratCoordMatrixFin_snd g

private lemma exists_finiteEquiv_conjugation :
    ∃ l : intGL 𝔰.BesselIndex (Ô E),
      (∀ i (w : S.chosenPlaces i), intGL.map (reduceAt w) l = 1) ∧
      ∀ k : Gf E 𝔰.BesselIndex, (X.finiteEquiv k).val = l * k * l⁻¹ := by
  obtain ⟨l, a, u, e⟩ := X.point_eq
  refine ⟨l, a, fun k ↦ ?_⟩
  simp [finiteEquiv, inclHFin, Filling.toLatBasis, U.conj, e, Units.ext_iff]

lemma reduction_finiteEquiv_iff (k : Gf E 𝔰.BesselIndex) (s : S.GRes) :
    (∃ h, S.reduction ⟨X.finiteEquiv k, h⟩ = s) ↔ ∃ h,
      Kf.reduceFamily _ ⟨k, h⟩ = Sigma.uncurry s := by
  obtain ⟨l, a, conjugation⟩ := X.exists_finiteEquiv_conjugation
  have conjugate := conjugation k
  have integral : X.finiteEquiv k ∈ S.latStabilizer ↔ k ∈ Kf E 𝔰.BesselIndex :=
    (conjugate ▸ le_normalizer l.property _).symm
  have reduction (h : X.finiteEquiv k ∈ S.latStabilizer) (h' : k ∈ Kf E 𝔰.BesselIndex)
      (i : Fin 2) (w : S.chosenPlaces i) :
      S.reduction ⟨X.finiteEquiv k, h⟩ i w =
        Kf.reduceFamily (fun w : Σ i, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h'⟩ ⟨i, w⟩ := by
    have eq : (⟨X.finiteEquiv k, h⟩ : intGL 𝔰.BesselIndex (Ô E)) = l * ⟨k, h'⟩ * l⁻¹ :=
      Subtype.ext conjugate
    simpa [a i w] using! congrArg (intGL.map (reduceAt w)) eq
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨integral.1 h, ?_⟩, fun ⟨h, hs⟩ ↦ ⟨integral.2 h, ?_⟩⟩
  · exact funext fun ⟨i, w⟩ ↦ (reduction h _ i w).symm.trans (congrFun₂ hs i w)
  · exact funext₂ fun i w ↦ (reduction _ h i w).trans (congrFun hs ⟨i, w⟩)

lemma mem_stdPrincipalLevel_iff {k} : k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈
  S.principalLevel := mem_levelOf.trans (by simp [principalLevel, reduction_finiteEquiv_iff])

/-- For a = (c, i), the function of adelic g equal to β_c(g_∞) W_i(g_∞) if f⁻¹(h_c⁻¹η) g_f lies
in the level `Filling.stdPrincipalLevel`, and 0 otherwise; f = `Filling.Fits.finiteEquiv`. -/
def cutBessel := if X.finiteEquiv.symm ((S.h a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
  (S.classCutoff a.1 (X.realHomeo g.1)).toReal • S.besselFn (σ := .full) (X.realHomeo g.1) a.2
    else 0

lemma cutBessel_ratEquiv_mul γ : X.cutBessel a
  (X.ratEquiv γ * g) = let y := S.ratToInf γ * X.realHomeo g.1; if (S.h a.1)⁻¹ * (S.ratToFin γ *
    (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel then (S.classCutoff a.1 y).toReal •
    S.besselFn (σ := .full) y a.2 else 0 := by simp [cutBessel, X.mem_stdPrincipalLevel_iff,
  finiteEquiv_eq_adelicToFin, ↓realHomeo_mul, adelicEquiv_ratEquiv, ratToFin, ratToInf]

/-- The Poincaré series of φ over a subgroup Δ (by default Γ): g ↦ ∑_a φ_a ∑_{γ∈Δ}
`Filling.Fits.cutBessel` a (γg), a running over pairs (class, coordinate). -/
@[local simp] def poincare (Δ := V.Γ) g := ∑ a, φ a * ∑' γ : Δ, X.cutBessel a (γ * g)

variable {X} [S.IsAdmissible]

@[fun_prop] lemma measurable_cutBessel [StablyUnram E] : Measurable (X.cutBessel a) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

/-- For a = (c, i) and adelic y, the sum over u ∈ 𝐔_c(g) of the cut-off function of a at uy
equals W_i(y_∞) if h_c⁻¹ η f(y_f) ∈ K(g), and 0 otherwise; f = `Filling.Fits.finiteEquiv`. -/
lemma tsum_cutBessel_classUnip [StablyUnram E] : ∑' u : S.classUnip a.1,
  X.cutBessel a (X.ratEquiv u * g) = if (S.h a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2)
  ∈ S.principalLevel then S.besselFn (σ := .full) (X.realHomeo g.1) a.2 else 0 := by
  convert tsum_toReal_smul_of_tsum_eq_one (S.tsum_classCutoff_eq_one _ (X.realHomeo g.1)) _ with u
  simp [cutBessel_ratEquiv_mul, besselFn_mul_of_mem_classUnip,
    ← S.principalLevel.mul_mem_cancel_left u.property.2 (y := _ * (_ * X.finiteEquiv _))]

omit [S.IsAdmissible] in
private lemma enorm_cutBessel_ratEquiv_mul_le (γ : S.G E) :
    ‖X.cutBessel a (X.ratEquiv γ * g)‖ₑ ≤
      S.classCutoff a.1 (S.ratToInf γ * X.realHomeo g.1) *
        ∏ v, ‖(S.besselSys v).W .full ((S.ratToInf γ * X.realHomeo g.1) v)‖ₑ := by
  rw [cutBessel_ratEquiv_mul]
  split
  · grw [enorm_toReal_smul_le]
    have smaller (v : NumberField.InfinitePlace E) :
        ‖((S.besselSys v).W .full ((S.ratToInf γ * X.realHomeo g.1) v)) (a.2 v)‖ₑ ≤
          ‖(S.besselSys v).W .full ((S.ratToInf γ * X.realHomeo g.1) v)‖ₑ := by
      exact ENNReal.coe_le_coe.2 (PiLp.nnNorm_apply_le _ (a.2 v))
    simpa [besselFn, ENorm.eNorm] using (mul_le_mul_right (Fintype.prod_mono smaller)
      (S.classCutoff a.1 (S.ratToInf γ * X.realHomeo g.1)))
  · simp

/-- The sum over γ ∈ Γ of |cutBessel a (γg)| is bounded uniformly in g. -/
lemma tsum_cutBessel_le [StablyUnram E] :
    ∃ M : NNReal, ∀ g, ∑' γ : V.Γ, ‖X.cutBessel a (γ * g)‖ₑ ≤ M := by
  obtain ⟨M, hM⟩ := ((amplitudeAbs_lt_top_and_cut_le (side := .full)
    (Set.univ : Set (S.G E)) a.1 1).1 a.1).1
  refine ⟨M, fun g ↦ ?_⟩
  let terms := Set.univ ∩ S.termsOver a.1 1 a.1
  let inLevel (δ : S.G E) : Prop :=
    (S.h a.1)⁻¹ * (S.ratToFin δ * (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel
  have zero (δ : S.G E) (hδ : ¬inLevel δ) : X.cutBessel a (X.ratEquiv δ * g) = 0 :=
    (X.cutBessel_ratEquiv_mul a g δ).trans (ite_eq_right hδ)
  rw [← X.ratEquiv.toEquiv.tsum_eq]
  by_cases ex : ∃ δ, inLevel δ
  · obtain ⟨δ, hδ⟩ := ex
    have support (γ : S.G E) (hγ : inLevel (γ⁻¹ * δ)) : γ ∈ terms := by
      have level := mul_mem hδ (inv_mem hγ)
      have product : S.termPosition a.1 a.1 γ ∈ S.principalLevel := by
        simpa [inLevel, termPosition, mul_assoc] using level
      exact ⟨Set.mem_univ _, product.imp (by simp)⟩
    calc
      _ = ∑' γ : S.G E, ‖X.cutBessel a (X.ratEquiv (γ⁻¹ * δ) * g)‖ₑ :=
        ((Equiv.divLeft δ).symm.tsum_eq _).symm
      _ = ∑' γ : terms, ‖X.cutBessel a (X.ratEquiv (γ.val⁻¹ * δ) * g)‖ₑ := by
        refine (tsum_subtype_eq_of_support_subset fun γ hγ ↦ support γ (by_contra fun h ↦ ?_)).symm
        exact hγ (by simp only [zero _ h, eNorm_zero])
      _ ≤ M := by
        refine le_trans (tsum_le_tsum fun γ ↦ ?_) (hM (S.ratToInf δ * X.realHomeo g.1))
        simpa only [map_mul S.ratToInf, map_inv, mul_assoc] using
          (X.enorm_cutBessel_ratEquiv_mul_le a g (γ.val⁻¹ * δ))
  · simp [zero _ (fun h ↦ ex ⟨_, h⟩)]

/-- Unfolding, under `Filling.IsAdmissible`: for a form y on V and a subgroup Δ ≤ Γ, y times the
Poincaré series of φ over Δ is integrable on Δ∖G, with integral ∑_a φ_a ∫_G
y·`Filling.Fits.cutBessel` a.

Known result: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation. -/
lemma integral_poincare [StablyUnram E]
    {Δ q y} (h : Δ ≤ V.Γ) (k : V.IsForm q y) : let F := y * X.poincare φ Δ
  Integrable F Δ.qms ∧ integral Δ.qms F = ∑ a, φ a * ∫ g, y g * X.cutBessel a g :=
  have {a} := inf_eq_right.2 h ▸ integral_quotMeasure_tsum (Γ :=
    _ ⊓ Δ) (k.isBoundedMeasurable.integrable_mul_comp (c := X.cutBessel a)
    ⟨by fun_prop, (lintegral_orbitMeasure_lintegral (by fun_prop)).ge.trans_lt
    (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal V.quotMeasure (by
    simp_rw [lintegral_count]; apply tsum_cutBessel_le))⟩ id)
  by simp_all [Pi.mul_def, mul_comm (y _), sum_mul, integral_finsetSum, integrable_finsetSum,
    Integrable.const_mul, tsum_mul_right, k.rat_mul, @h _]

private lemma realConv_tsum_cutBessel [StablyUnram E] (δ : GRH.G E ε) :
    realConv (typeKernel l ε)
      (fun x : GRH.G E ε ↦ ∑' u : S.classUnip a.1,
        X.cutBessel a ((X.ratEquiv u : GRH.G E ε) * (δ * x))) g =
       ∑' u : S.classUnip a.1, X.cutBessel a ((X.ratEquiv u : GRH.G E ε) * (δ * g)) := by
  have sum (x : GInf E ε) :
      (∑' u : S.classUnip a.1,
        X.cutBessel a ((X.ratEquiv u : GRH.G E ε) * (δ * (g * (x, 1))))) =
        if (S.h a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv (δ * g).2) ∈ S.principalLevel then
          S.besselFn (σ := .full) (X.realHomeo ((δ * g).1 * x)) a.2 else 0 := by
    simp [tsum_cutBessel_classUnip, mul_assoc]
  simp only [realConv, sum, tsum_cutBessel_classUnip]
  split
  · simp only [besselFn]
    rw [← funext (X.isBessel · |>.kernel_fix ..), ← integral_fintype_prod_volume_eq_prod]
    simp [realHomeo]
  · simp only [mul_zero, integral_zero]

/-- The Poincaré series φ ↦ `Filling.Fits.poincare` φ as a linear map into the forms on V of type
`typeKernel` l fixed by the level `Filling.stdPrincipalLevel`. -/
def poincareMap [StablyUnram E] :
    {Q : _ →ₗ[ℂ] levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel // ∀ φ,
  (Q φ).val.val = X.poincare φ} := by
  choose _ h using X.tsum_cutBessel_le
  choose y e using fun a ↦ let o := (cosetProdEquiv (S.classUnip a.1)).trans X.ratEquiv.toEquiv
    have e g := (o.tsum_eq (X.cutBessel a <| · * g)).symm.trans
      (o.summable_iff.2 (.of_eNorm ((h a g).trans_lt (by simp)).ne)).tsum_prod
    (V.exists_form_eq_tsum (ι := Quotient _) X.isIdempotentKernel S.stdPrincipalLevel (by fun_prop)
      (by simp_all [cutBessel, ← mul_assoc, mul_mem_cancel_right]) e (by simp) (h a · |>.trans' (by
      grw [← o.tsum_eq, tsum_prod', eNorm_tsum_le_tsum_eNorm]; rfl))).imp fun _ h g ↦
      (e g).trans (.symm (congr($h g).trans (tsum_congr fun q ↦ by
      simpa [o, mul_assoc] using X.realConv_tsum_cutBessel a g (X.ratEquiv q.out⁻¹))))
  use (basisFun ..).constr ℂ y; intro; ext
  simp only [e, Module.Basis.constr_apply_fintype, basisFun_equivFun, WithLp.linearEquiv_apply,
    AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, poincare]
  erw [Submodule.coe_sum]
  simp
  rfl

/-- Unfolding. Under `Filling.IsAdmissible`, for coordinate columns a = (c, i), a' = (c', i') and k
in K₀ with reduction s, the Petersson product ⟨k𝒫a', 𝒫a⟩ is the volume of
`Filling.stdPrincipalLevel` times entry (i, i') of the amplitude sum over all rational terms over
(c, s, c'). -/
lemma petersson_poincare [StablyUnram E] {k s} (hs : Kf.reduceFamily _ k = Sigma.uncurry s) :
  inner ℂ (V.formRep _ k (X.poincareMap.val (.single a' 1)).val) (X.poincareMap.val (.single a 1)) =
  volume.real S.stdPrincipalLevel.carrier * S.amplitudeSum (σ := .full) .univ a.1 s a'.1 (a.2,
    a'.2) :=
  ((X.poincareMap.property _).symm ▸
  (integral_poincare _ le_rfl ((X.poincareMap.val _).val.property.comp_mul_right k).conj).2 :).trans
  (by
  erw [tsum_integral_apply (by fun_prop)
    (by grw [enorm_toReal_smul_le]; use ((amplitudeAbs_lt_top_and_cut_le ..).1 _).2)]
  conv_lhs =>
    simp [X.poincareMap.property, ← ((Equiv.inv _).trans X.ratEquiv.toEquiv).tsum_eq, conj_tsum,
      cutBessel_ratEquiv_mul, -map_inv]
  rw [mul_comm, ← integral_indicator_one S.stdPrincipalLevel.isOpen'.measurableSet,
    ← integral_complex_ofReal, ← integral_mul_left_eq_self _
    (X.finiteEquiv.symm ((S.h a.1)⁻¹ * S.inclHFin η)), ← ((volume_preserving_pi
    fun _ ↦ measurePreserving_frameEquiv.comp (measurePreserving_mul_left ..)).symm
    X.realHomeo.symm.toMeasurableEquiv).integral_comp', ← integral_prod_mul]
  congr with g
  conv_lhs =>
    simp [cutBessel, Set.indicator, X.mem_stdPrincipalLevel_iff, ← tsum_mul_right]
  conv_rhs =>
    simp [cutBessel, Set.indicator, X.mem_stdPrincipalLevel_iff, ← tsum_mul_right]
  split <;> simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, tsum_zero]
  obtain ⟨⟨m, _⟩, n, _⟩ := ‹_›, (X.reduction_finiteEquiv_iff ..).2 ⟨_, hs⟩
  rw [← tsum_subtype_eq_of_support_subset]
  · congr with γ
    rw [ite_eq_left (.imp' (·⁻¹ * m * ⟨_, n⟩) (by simp_all) γ.property.2)]
    simp [besselKernel]
    ring
  simp only [Function.support_mul, Set.subset_def, Set.mem_inter_iff, Function.mem_support,
    ne_eq, map_eq_zero, ite_eq_right_iff, mul_eq_zero, ofReal_eq_zero, not_imp, not_or,
    Set.mem_univ, true_and, and_imp, Subtype.forall]
  intros
  refine .imp' (m * ⟨_, n⟩ * ·⁻¹) ?_ ‹_ ∈ S.principalLevel›
  simp_all)

end Fits

end Filling

end

end GRH
