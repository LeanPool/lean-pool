/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.IntegralModel.NeatLevel
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.FrameNorm
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.GramLiouville
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.StableCells

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Lemmas on lattices, strong approximation, freeness and frame data used for near terms.

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). Here it is stated for lattices in
the genus of the standard hermitian lattice over a CM field containing the 5040th roots of unity. A
subspace is cut out by lattice vectors whose norms have product bounded by its discriminant, with a
crude constant in the degree, the codimension and the root discriminant. Source: E. Bombieri, J.
Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

This file: Siegel's lemma for hermitian lattices; convergence of height zeta function of subspaces.
Unipotent strong approximation, and its use with freeness on the filling data. Norm identity for
frames, integrality and size of minors of near terms, numerics. -/

@[expose] public section

namespace GRH

section

open Module ENNReal Fintype MatMul Matrix NumberField Prod Space

/-- Siegel's lemma: a subspace T of E^κ of codimension s is the orthogonal of s nonzero vectors
X_i of E^κ ∩ uÔ^κ with (∏‖X_i‖)^(2f) ≤ (8fs·rd_E)^(fs)·d, ‖·‖ Euclidean over all f infinite
places, d the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). -/
lemma Filling.siegel_lemma {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ] u {T : Submodule
  E _} {s} (hs : finrank E T + s = card κ) : ∃ X : Matrix (Fin s) κ E, Xᵀᴴ.mulVecLin.ker = T ∧
  (∀ i, X i ∈ ((stdSpace ..).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
  (∏ i, ‖((stdSpace ..).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
  (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
      sublatticeDisc u.val.val_inv T := by
  rw [sublatticeDisc]; obtain ⟨m, ⟨hm, p, o, hp⟩, x, b, ⟨k⟩, hx, e⟩ :=
      sublatticeBasis u.val.val_inv T
  obtain ⟨_, h₁, y, a, ⟨l, hl⟩, hy, rfl⟩ := sublatticeBasis u.val.val_inv _ (s :=
      s) (add_left_cancel
    (xᴴ.mulVecLin.finrank_range_add_finrank_ker.trans (by
    rw [LinearMap.range_eq_top.2 (⟨kᴴ *ᵥ ·, _⟩)] <;> simp_all [← conjTranspose_mul])))
  obtain ⟨Z, f, t, w⟩ := congr($(mul_eq_zero_of_range_le_ker hy.le)ᴴ), exists_mul_add_mul_eq hy.ge
  have := (jacobi_perp_discriminant (by simp [GRH.IsUnimodular]) hm h₁
    ((U.gram_invariant u⁻¹ ..).trans
    (by simpa [e, finAdeleMat_conjTranspose] using congr(b.valᴴ * finAdeleMat $Zᴴ * a.val))) (by
    aesop)
    (diagonal 0) 1 rfl (by tauto)).2
  choose r _ hr using fun v ↦ exists_orthonormal_mul id ⟨_, by simpa using congr($(hl).map (Φ v))⟩
  choose B z g H using minkowski_second (mkAdelicGL (r, a))
  have j := h₁.1.mul (N := a.inv * finAdeleMat Bᵀ) fun j i ↦ snd_sum.subst ((g.2 i).1 j)
  have c v := congr(‖det $(hr v)‖)
  simp only [conjTranspose_mul, ← map_conjTranspose, Matrix.mul_assoc, ← (yᴴ.map _).mul_assoc,
    ← Matrix.map_mul, ← RingHom.mapMatrix_apply, det_mul, det_conjTranspose, RCLike.star_def,
    ← RingHom.map_det, Complex.norm_mul, RCLike.norm_conj, det_one, norm_one, fieldEq,
    Units.inv_eq_val_inv, coe_units_inv, ← finAdeleMat_conjTranspose, inv_one, diagonal_zero',
    mul_zero, conjTranspose_zero, mul_one, smul_zero, add_zero, Matrix.mul_one,
    by simpa using (U.gram_invariant u⁻¹ (b := Fin ·) (diagonal 1)), map_mul, genIndex_star,
    genIndex_algebraMap, Units.val_one, map_one, one_pow,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,
    mul_fromCols, fromRows_mul, Matrix.zero_mul, Matrix.mul_zero, ← fromRows_zero,
    fromCols_fromRows_eq_fromBlocks, one_smul, fromBlocks_add, zero_add, det_fromBlocks_one₂₂',
    sub_zero, card_fin, fieldLe, isUnits_det_units, mul_nonsing_inv_cancel_left,
    conjTranspose_conjTranspose] at c this H hp j Z
  use (y *ᵥ B ·), hx ▸ le_antisymm (a := (y * Bᵀ)ᴴ.mulVecLin.ker) (fun v h ↦ ⟨tᴴ *ᵥ v, by
    simpa [g] using congr($wᴴ *ᵥ v - fᴴ *ᵥ Bᵀᴴ⁻¹ *ᵥ $h)⟩) (by simp [LE.le, Z]), fun i ↦ ⟨(by
    simpa [↓move_vecAtPoint, mulVec, Space.vecAtPoint, dotProduct, snd_sum] using! j · i), fun z ↦
    g.1 (det_eq_zero_of_row_eq_zero i (by simpa [hl] using congr((l *ᵥ $z) ·)))⟩
  grw [← H, mul_right_comm, ← le_mul_of_one_le_left (by positivity), ← zpow_natCast 2, zpow_comm,
    zpow_sum_of_ne_zero (by simp), zpow_natCast, ← (g.2 _).2]
  · gcongr
    simpa [archCoords, ↓move_vecAtPoint, Space.vecAtPoint, PiLp.norm_eq_of_L2, sum_prod_type,
      mulVec_eq_sum, fst_sum, -coe_units_inv, ↓mulVec_mulVec] using!
      congr(√(∑ v, $(sum_norm_sq_mulVec_of_isometry (hr v) ((r v).inv *ᵥ _)))).le
  erw [← this, ideleAbs_det_mkAdelicGL, genIndex_eq_inv_finIdeleAbs a.det]
  simpa [field, c, ← Finset.prod_mul_distrib, Real.sqrt_prod, abs_norm_eq_prod_norm_sq,
    finIdeleAbs] using (AddSubgroup.relIndex_eq_one.2 fun v ↦ (by simpa [hp] using o.mulVec ·)).ge

/-- For finite adelic unitary u let d(T) be the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.
Over all subspaces T of E^κ of codimension s, ∑d(T)^(−(k+1)) ≤ (200fk·rd_E)^(f(k+1)s), where k =
|κ| and f is the number of infinite places. -/
lemma Filling.tsum_sublatticeDisc_inv_le {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ]
  (u : Gf E κ) s : ∑' T : Submodule E _, ite (finrank E T + s =
  card κ) (ENNReal.ofReal (sublatticeDisc u.val.val_inv T ^ (card κ + 1))⁻¹) 0 ≤ .ofReal
  ((200 * (numInfPlaces E * card κ) * rootDiscr E) ^ (numInfPlaces E * (card κ + 1) * s)) := by
  have O (x : {x ∈ ((stdSpace ..).move (1, u)).baseLattice | x ≠ 0}) :=
    (one_le_firstMinimum).trans (x.property.rec firstMinimum_le)
  choose a b using tsum_inv_pow_le_of_separated one_pos (fun x y _ ↦ by
    simpa using O ⟨x - y, by aesop⟩) O
  have discriminantNonnegative := (rootDiscr_pos E).le
  grw [(by ring : 200 = (5 / 1 : ℝ) ^ 2 * 8), mul_assoc, mul_assoc, pow_mul, mul_pow,
    ← pow_mul, ofReal_pow, ← b, ← tsum_mul_right, ofReal_tsum_of_nonneg _ ((a _).mul_right _), ←
    Fin.prod_const, ← tsum_prod_le_prod_tsum, ← tsum_fiberwise _ fun X ↦
    (Subtype.val ∘ X)ᵀᴴ.mulVecLin.ker]
  · gcongr
    split_ifs with hs
    · choose X e h H using siegel_lemma u hs
      have := Finset.univ.one_le_prod₀ fun i _ ↦ O ⟨_, h i⟩
      grw [← le_tsum _ ⟨(⟨_, h ·⟩), e⟩, ← ofReal_prod_of_nonneg, ← one_div,
        sublatticeDisc, div_le_of_le_mul₀] <;> try positivity
      · simp only [ne_eq, Set.mem_ofPred_eq, fieldLe, Subtype.forall, and_imp,
          finrank_real_of_complex, finrank_euclideanSpace, card_prod, inv_pow, div_one,
          sublatticeDisc, Units.inv_eq_val_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
          Finset.prod_pow, Finset.prod_const, Finset.card_univ, card_fin] at *
        grw [← mul_assoc, pow_mul, H, s.le_add_left, hs]
        ring_nf
        simp
      · intros
        positivity
    · positivity
  all_goals first | positivity | (intros; positivity) |
    simp [finrank_real_of_complex, finrank_euclideanSpace, card_prod, mul_add, NeZero.one_le]

section

variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {𝔰 : Shape}

noncomputable instance : TraceOne (𝔸f E) := ⟨(2⁻¹ : E), by norm_num [← map_add]⟩

/-- Strong approximation for the unipotent group 𝐔 of the form H^ϱ ⊥ T, with T invertible
hermitian over E: every open set of matrices containing a finite adelic point of 𝐔 contains
a rational point of 𝐔. -/
lemma besselU_dense {T : 𝔰.Form E} [IsHermUnit T] {T' : 𝔰.Form (𝔸f E)} (e : T.splitGram.map (↑) =
  T'.splitGram) : besselU ≤ (T.besselU.map (U.map _ (h :=
  e))).topologicalClosure := have : IsHermUnit T'.splitGram := e ▸ ⟨Matrix.IsHermitian.map
    IsHermUnit.conjTranspose_eq _ fun _ ↦ by simp, IsHermUnit.isUnit.map (RingHom.mapMatrix _)⟩
  (unipotentBelow_eq_besselU .refl).ge.trans (unipotentBelow_induction (C := fun _ x ↦
    x ∈ _) (by simp) (fun l x c _ i ↦ by
    obtain h | h := le_or_gt 𝔰.ϱ l
    · simpa [eq_one_of_mem_floorGroup_inf c (.inr h)]
    · obtain ⟨p, rfl⟩ := exists_eq_heisenbergElem_of_mem (a := ⟨l, h⟩) c
      exact mul_mem (map_mem_closure
        ((U.isClosedEmbedding_mat IsHermUnit.isUnit).continuous_iff.2 (by
        simp only [Function.comp_def, TraceOne.heisenbergElem, eichlerMap, star_neg,
          mulVec_mulVec, Pi.star_single, star_one, single_vecMul, one_smul, U.val_of_coe]
        fun_prop))
        ((DenseRange.piMap fun _ ↦ denseRange_algebraMap_finAdele).prodMap
        ((show Function.Surjective
        skewPart from (⟨TraceOne.τ * ·.val, by simp [skewPart, ← add_mul]⟩)).denseRange.comp
        denseRange_algebraMap_finAdele (by fun_prop)) _) fun _ ⟨q, k⟩ ↦
        k ▸ ⟨_, unipotentBelow_le_besselU
          (heisenbergElem_mem_floorUnipotent _ (q.1, skewPart q.2)).2,
        by ext; simp [inclMatrix, U.map, TraceOne.heisenbergElem, eichlerMap, ← e, Matrix.vecMulVec,
        Matrix.vecMul, entrywise, apply_ite (algebraMap ..), apply_ite star,
        TraceOne.τ, -Fintype.sum_sum_type, -splitGram_eq_ite_oppositeIndex]⟩) i) _)

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

end

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

@[simp] lemma Filling.unipotentChar_one : S.unipotentChar 1 = 1 := by simp [unipotentChar,
  simpleRootSum_eq_zero_of_mem_besselH]

/-- Strong approximation for 𝐔: for x ∈ 𝐔(𝔸_f) and any y in the finite adelic unitary group,
some rational u ∈ 𝐔 has y⁻¹ x⁻¹ u y ∈ K(g). -/
lemma Filling.exists_besselU_approx {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) :
    ∃ u : S.G E, u ∈ besselU ∧ y⁻¹ * (x⁻¹ * S.ratToFin u) * y ∈ S.principalLevel := by
  -- In rational coordinates `x` lies in the closure of the rational points of `besselU`, and `V` is
  -- an open neighbourhood of it.
  let f (z : S.G (𝔸f E)) : S.GFin := y⁻¹ * (x⁻¹ * S.toLatBasis z) * y
  let V : Set (S.G (𝔸f E)) := f ⁻¹' S.principalLevel
  have h_open : IsOpen V := by
    refine IsOpen.preimage (f := f) (.subtype_mk ?_ _) ?_
    · change Continuous (fun z : S.G (𝔸f E) ↦
        (y⁻¹ * (x⁻¹ * S.toLatBasis z) * y).val)
      change Continuous (fun z : S.G (𝔸f E) ↦
        y.val⁻¹ * (x.val⁻¹ * (S.latBasis⁻¹ * z.val * S.latBasis)) * y.val)
      fun_prop
    · rw [S.principalLevel_eq_unitaryLevel]
      exact (isOpen_intGL isOpen_Ô).preimage_val.and isOpen_Ô.matrix.preimage_of_continuous
  have hxV : S.toLatBasis.symm x ∈ V := by simp [V, f, one_mem]
  have hx_bes : S.toLatBasis.symm x ∈ besselU :=
    toLatBasis_mem_besselU.1 (by simpa using hx)
  let φ : S.G E →* S.G (𝔸f E) :=
    U.map (algebraMap E (𝔸f E)) (h := S.map_splitGram_ratMiddle E (algebraMap E (𝔸f E)))
  obtain ⟨_, hzV, u, hu, rfl⟩ : (V ∩ besselU.map φ).Nonempty :=
    mem_closure_iff.1 (besselU_dense (S.map_splitGram_ratMiddle E _) hx_bes) V h_open hxV
  have h_map : S.ratToFin u = S.toLatBasis (φ u) := by
    apply S.toLatBasis.symm.injective
    ext
    simp [φ, ratToFin, adelicToFin, ratToAdelic, U.map]
  exact ⟨u, hu, by simpa [V, f, h_map] using hzV⟩

/-- If u, v ∈ 𝐔 and h ∈ H are finite adelic points with u⁻¹ h⁻¹ v h ∈ K(g), then the character
`Filling.unipotentChar` takes the same value at u and v. -/
lemma Filling.unipotentChar_eq_of_mem_principalLevel {u v} (hu : u ∈ besselU) (hv : v ∈ besselU) g
    (hk : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) : S.unipotentChar v =
  S.unipotentChar u := by erw [← mul_one (S.unipotentChar u), ← S.selfDualChar_eq_one_of_mem _
  (inv_mul_simpleRootSum_mem (S.principalLevel_eq_unitaryLevel.le hk)),
  ← S.selfDualChar.map_add_eq_mul, ← mul_add, ← simpleRootSum_mul] <;> grind [unipotentChar,
  simpleRootSum_mul, mul_mem, inv_mem, mem_unitriGroup_of_mem_besselU,
  mem_unitriGroup_of_mem_floorGroup, mul_inv_cancel_left, inclHFin_mem_besselH]

/-- Under the standing hypotheses, a rational element γ of the Bessel subgroup S that is a term
over (c, 1, c') forces c = c' and lies in 𝐔_c(g). -/
lemma Filling.eq_and_mem_classUnip_of_besselS [ok : S.IsAdmissible] {c d γ} (h : γ ∈ besselS) (o :
  S.termPosition c d γ ∈ S.principalLevel) : c = d ∧ γ ∈ S.classUnip c :=
  have ⟨_, u, η, _⟩ := exists_besselU_mul_toBesselH h; fun _ : c = d ∧ η = 1 ↦ by simp_all
    [classUnip] (eq_and_eq_one_of_doubleCoset_rep (·.out_eq) ((map_eq_one_iff _ Fact.out).1 <|
    (aut_columnLevel ..).le ⟨⟨·, rfl⟩, ·⟩) η (by
    simp_all [ok.columnLevel_eq, principalLevel_eq_unitaryLevel,
    ↓mem_unitaryLevel_of_besselU_mul (GRH.Membership.mem.termPosition_mem_besselU c u)
      (inclHFin_mem_besselH _)]))

lemma Filling.exists_rat_approx_unipotentChar_eq c {u} (hu : u ∈ besselU) :
    ∃ u₀ ∈ besselU, u⁻¹ * S.termPosition c c u₀ ∈ S.principalLevel ∧
  S.unipotentChar (S.ratToFin u₀) = S.unipotentChar u := (exists_besselU_approx
  ((besselS_le_normalizer_besselU (mem_unitriGroup_of_mem_floorGroup (inclHFin_mem_besselH c.out))
  _).1 hu) (S.h c)).imp (by simp_all [unipotentChar_eq_of_mem_principalLevel hu _ c.out])

lemma Filling.exists_besselS_mem_termsOver [ok : S.IsAdmissible] c {σ} :
    σ ∈ S.reducedImage besselS → ∃ d, ∃ γ ∈ besselS, γ ∈ S.termsOver c σ d := fun ⟨k, hk, _⟩ ↦ by
  obtain ⟨u, hu, _, ⟨g, ⟨⟩⟩, e⟩ := S.range_inclHFin ▸ mem_besselS.1
    (mul_mem (mem_unitriGroup_of_mem_floorGroup (inclHFin_mem_besselH c.out)) hk)
  obtain ⟨⟨x, hx, l⟩, d, η, a, rfl⟩ := exists_besselU_approx hu (S.inclHFin g),
    exists_eq_map_mul_rep_mul stdEmbFin S.columnLevel (·.out_eq) g
  exact ⟨d, x * toBesselH _ _ η, mem_besselS.2 ⟨_, hx, _, toBesselH_mem η, rfl⟩,
      (div_mem l (ok.columnLevel_eq.le
    a.property)).imp' (k * ·) (by
    simp_all [division_def, ← mul_inv_eq_of_eq_mul e, ratToFin_toBesselH η])⟩

/-- Freeness: for rank n ≤ |κ|, a rational element γ of the
standard unitary group U(n) is 1 if, for some finite adelic g, g⁻¹γg is integral and
congruent to 1 modulo every chosen place above the prime q_i. -/
lemma Filling.eq_one_of_reduceAt_eq_one [StablyUnram E] {n} [Fintype.{0} n] (hn : Fintype.card n ≤
  𝔰.k) i {γ g} hk (h : ∀ w : S.chosenPlaces i,
  Kf.reduceAt w ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) : γ = 1 := by
  apply (map_eq_one_iff _ Fact.out).1 ((classAut_eq_bot _ _ le_rfl g).le ⟨⟨_, rfl⟩, _, funext h,
    rfl⟩)
  · exact Subtype.val_injective
  simp only [finrank_eq_two_mul_card_infinitePlace, pow_mul, Subtype.coe_prop,
    S.chosenPlaces_q i, Finset.prod_const, Finset.card_univ, S.card_chosenPlaces]
  rify
  gcongr
  grw [hn, ← le_levelPrime, ← k_le_b, ← S.ϱ_le_k.dest.choose_spec]; norm_cast; lia

end

namespace Filling

open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin  Nat
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)

lemma frameImage_mul : frameImage (s * s') = s.val.val * frameImage s'.val.val := rfl

lemma frameImage_mul_of_mem_besselU0 : u ∈ besselU0 → frameImage (γ * u).val.val =
  frameImage γ := by simp_all [mem_besselU0_iff, submatrix_mul_besselFrame]

lemma frameImage_inv_mul_eq_iff : frameImage (s⁻¹ * s').val.val = frameImage 1 ↔
    frameImage s.val.val =
  frameImage s' := s.val.inv_val ▸ comm.trans s⁻¹.val.val.mul_right_inj_of_invertible

attribute [local simp] frameBox frameDisc funext_iff classBasis toBesselH forall_fin_succ'
  besselLatticeBasis Matrix.mul_apply mul_conj'
  Finset.sum_eq_zero_iff_of_nonneg frameImage_one_mulVec mulVec dotProduct Ne.pos splitGram

attribute [local simp ←] pow_add pow_mul mulVec_mulVec

lemma star_mul_last_eq_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y) :
  star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by simpa [↓frameImage_one_mulVec,
  middleGram, field] using (e ▸ frameImage_mulVec γ y ▸ U.form_mulVec_mulVec ..:)

lemma frameProducts_mulVec_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y) :
  S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  simp [frameGram_eq_frameImage, ← e, middleGram]

lemma eq_zero_of_ratMiddle_form_eq_zero (hv : v (.inr ()) = 0) (h : star v ⬝ᵥ S.ratMiddle E *ᵥ
  v = 0) : v = 0 := by simpa [middleGram, *, conj_mul'] using congr(Φ Classical.ofNonempty $h)

/-- Let t = γf·y be orthogonal to e₁, …, e_ϱ, with h(z, t) = D. Then t has no e*-part,
z-coordinate −D/N, and X₀-part t₀ with N|t₀|_v² = |D|_v² − N²|y_z|_v² at each infinite v; if
this is ≤ 0 somewhere, t lies in the span of f. -/
lemma norm_sq_middle_part_eq {D t} (h : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (e :
  frameImage γ.val.val *ᵥ y = t) : ((∀ a, t (eStar a) = 0) ∧ -(S.N * t 𝔰.z) = D) ∧
  ∀ v, let s := S.N * ∑ i, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2
  s = ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 ∧ (s ≤ 0 → ∃ x, frameImage 1 *ᵥ x = t) := by
  have := (congr(Φ · $(frameImage_mulVec γ y ▸ U.form_mulVec_mulVec ..)))
  simp_all only [frameGram_eq_frameImage, conjTranspose_submatrix, conjTranspose_one, splitGram,
    middleGram, ← mulVec_mulVec, ↓e, funext_iff, mulVec, dotProduct, submatrix_apply,
    Matrix.one_apply,
    id_eq, Fintype.sum_sum_type, univ_unique, PUnit.default_eq_unit, sum_singleton, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, Pi.single_apply, forall_fin_succ',
    besselFrame_castSucc,
    fromBlocks_apply₁₁, Matrix.zero_apply, sum_const_zero, fromBlocks_apply₁₂, fromCols_apply_inl,
    add_zero, fromCols_apply_inr, zero_add, castSucc_ne_last, besselFrame_last, fromBlocks_apply₂₁,
    fromRows_apply_inl, fromBlocks_apply₂₂, of_apply, neg_mul, @eq_comm _ _ D, Pi.star_apply,
    mul_zero, mul_neg, sum_neg_distrib, star_zero, fromRows_apply_inr, map_add, map_sum, map_mul,
    map_star_complex, RCLike.star_def, map_neg, map_natCast, ↓frameImage_one_mulVec, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, Finset.sum_const, card_singleton, one_smul, implies_true, and_self,
    norm_neg, Complex.norm_mul, RCLike.norm_natCast, ← ofReal_inj, ofReal_mul, ofReal_natCast,
    ofReal_sum, ofReal_pow, ofReal_sub, Sum.forall, and_true, true_and]
  use fun _ ↦ ⟨by grind [conj_mul'], (⟨t ∘ 𝔰.besselFrame, by
    simpa [init, @eq_comm E] using ·.antisymm (by positivity)⟩)⟩

lemma map_termDisc_eq_norm : Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := eq_coe_norm_of_nonneg (by
  choose y e l using exists_mulVec_eq_single_det (S.frameProducts γ)
  simpa [l, mul_pow] using
    zero_le_real.2 (((norm_sq_middle_part_eq e rfl).2 v).1.subst (by positivity)))

lemma hasLevel_last (h : S.termDisc γ ≠ 0) : S.HasLevel (last _) γ := ⟨⟨1, by simp; lia⟩, fun e ↦ by
  have := map_termDisc_eq_norm (γ := γ) Classical.ofNonempty
  simp_all [leadingMinor, neg_eq_self], by grind⟩

lemma gramDiscReal_realFrameGram_ratToInf : gramDiscReal (realFrameGram (S.ratToInf γ v)) = (∏ a :
  Fin 𝔰.n, S.frameScaleSq v a) ^ 2 * ‖Φ v (S.termDisc γ)‖ := congrArg _ (by simp [↓ofReal_mul,
  ↓← map_termDisc_eq_norm, leadingMinor, ↓det_submatrix_realFrameGram_ratToInf, frameScaleSq,
  prod_univ_add, pow_add, field] : frameDisc 1 ((realFrameGram _).submatrix id id) = ofReal _)

lemma ratToInf_mem_besselU0 (h : u ∈ besselU0) v : S.ratToInf u v ∈ besselU0 :=
  ⟨GRH.Membership.mem.ratToInf_mem_unitriangularOn h.1 v,
    GRH.Membership.mem.ratToInf_mem_unitriangularOn h.2 v⟩

lemma mul_mem_boxedPoints_iff {u} (hu : ∀ v, u v ∈ besselU0) : u * y ∈ S.boxedPoints ↔
  y ∈ S.boxedPoints := by simp_all [boxedPoints,
  besselSize_besselS_mul (mem_unitriGroup_of_mem_besselU (hu _).1), frameVector_mul, mem_sup_left]

lemma _root_.GRH.IsNormalForm.ratToInf {j} : IsNormalForm j γ → IsNormalForm j (S.ratToInf γ v)
  | ⟨_, hc, h⟩ => ⟨_, by simpa using congr(Φ v $hc), fun a ↦ (by
  choose x y e h using h a ·; let d := (S.basisScale v (𝔰.besselFrame a) / S.basisScale v ·)
  refine ⟨d ∘ 𝔰.besselFrame * Φ v ∘ x,
    d ∘ 𝔰.besselFrame * Φ v ∘ y, ?_, ?_⟩; convert congr(d * Φ v ∘ $e)
  all_goals simp [mulVec_eq_sum, mul_sum]; grind [basisScale_ne_zero])⟩

lemma termsOver.isIntMatrix_termPosition : γ ∈ S.termsOver c r c' →
  IsIntMatrix (Ô E) (S.termPosition c c' γ).val.val | ⟨k, _, e⟩ => e ▸ k.property.isIntMatrix

lemma classCoord_conj_splitGram c : (S.classCoord c)ᴴ * (S.latMiddle _).splitGram * S.classCoord c =
  (S.ratMiddle _).splitGram := gram_inv_of_gram_eq
  (gram_mul_of_gram_eq (toBesselH _ _ _).property (gram_besselLatticeBasis _ _ S.piBar_mul_star))

lemma frameImage_termPosition : frameImage (S.termPosition c c' γ) = S.classCoord c * finAdeleMat
  (frameImage γ.val.val) := coe_termPosition c .. ▸ frameImage_mul_of_mem_agreeWithOneOn (by simp) _

lemma frameGram_termPosition : (S.latMiddle _).frameGram (S.termPosition c c' γ) =
  finAdeleMat (S.frameProducts γ) := by
  simp [frameGram_eq_frameImage, frameImage_termPosition, ← classCoord_conj_splitGram c,
    ← Matrix.mul_assoc, map_splitGram_ratMiddle, -splitGram]
  congr; simp [classCoord, ← ext_iff]

lemma IsNear.mul_of_mem_besselU0 {u'} (h : S.IsNear γ) (hu : u ∈ besselU0) (hu' : u' ∈ besselU0) :
  S.IsNear (u * γ * u') := h.imp' (S.ratToInf u * ·) (by simp_all [mul_assoc,
  mul_mem_boxedPoints_iff, ratToInf_mem_besselU0])

variable (k : γ ∈ S.termsOver c r c') (l : Fin (𝔰.ϱ + 1 + 1))
  (w : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)) (b : Fin (𝔰.ϱ + 1))

/-- An isometry s lies in the Bessel subgroup S if and only if, for every vector f_a of the
frame (e₁, …, e_ϱ, z), the difference s f_a − f_a lies in the span of the earlier frame
vectors. -/
lemma mem_besselS_iff_frameImage : s ∈ besselS ↔ ∀ i a, a.val ≤ FI.level i →
    frameImage s.val.val i a =
  frameImage 1 i a := by
  rw [mem_unitriGroup]
  constructor
  · intro h i a ha
    exact h i (𝔰.besselFrame a) (by rwa [level_besselFrame])
      (.inl (by rw [floorOf_besselFrame, level_besselFrame, max_self]; exact a.isLt))
  · intro h i j hji hj
    have column : floorOf j ⊔ FI.level j < 𝔰.n :=
      hj.resolve_right (lt_irrefl _)
    obtain ⟨a, rfl⟩ : ∃ a : Fin (𝔰.ϱ + 1), 𝔰.besselFrame a = j := by
      rcases j with j | ((j | ⟨⟩) | j)
      · exact ⟨j.castSucc, by simp⟩
      · simp [floorOf] at column
      · exact ⟨Fin.last 𝔰.ϱ, by simp⟩
      · simp [FI.level] at column
        omega
    exact h i a (by rwa [level_besselFrame] at hji)

lemma pow_le_tailScale {e} (h : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) : S.b ^ e ≤ S.tailScale := by
  rify at h; grw [tailScale, ← rpow_natCast, ← S.pow_le_k,
    rpow_le_rpow_left_iff] <;> grind [thousand_le_b]

lemma tailScale_pow_four : S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E) := by
  erw [← rpow_mul_natCast, ← rpow_natCast] <;> grind [thousand_le_b]

lemma of_size_bounds {p : Prop} (h : 2 ≤ S.g → 2 ≤ S.tailScale → 1000 ≤ S.b → 2 ≤ S.b → 0 ≤
  S.besselEnergy → 0 ≤ S.mainEnergy → 0 < S.N →
  0 < S.unipCovolume → 0 < S.b → 1 ≤ S.b → 0 < .card (S.reducedImage besselS) → p) : p := by
  have : 0 ≤ S.mainEnergy := div_nonneg (by simp) (mul_pos S.besselDegree_pos (mass_pos ..)).le
  apply h <;> simp [this, besselEnergy, field, two_le_iff,
    Nat.Prime.ne_one, unipCovolume_pos] <;> grind [S.pow_le_tailScale NeZero.one_le, thousand_le_b]

lemma IsNear.norm_frameProducts_le [S.IsAdmissible] : S.IsNear γ → ‖Φ w (S.frameProducts γ a b)‖ ≤
  S.b ^ (5 * 𝔰.n ^ 2) | ⟨y, h, k⟩ => (by
  obtain ⟨t⟩ := norm_realFrameGram_le_mul (S.ratToInf γ w) (y w) a b, S.thousand_le_b
  simp only [boxedPoints, frameBox, boxSize, Set.mem_ofPred_eq, ge_iff_le, forall_and,
    Pi.mul_apply, Pi.inv_apply, realFrameGram_ratToInf, ← pow_add, ofReal_div, ofReal_pow,
    ofReal_natCast, Complex.norm_mul, Complex.norm_div, norm_pow, norm_real, norm_eq_abs,
    RCLike.norm_natCast] at *
  nth_grw 1 [← one_le_abs_kappa, h.1, k.1, N_le] at t <;>
    simp only [fieldLe, forall_fin_succ', one_pow, one_div, ← pow_add, cast_pos, ne_eq,
      N_prime, Nat.Prime.ne_zero, not_false_eq_true, Ne.pos] at *
  grw [t]; gcongr <;> nlinarith [S.ϱ_le])

lemma IsNear.norm_map_leadingMinor_le [S.IsAdmissible] (h : S.IsNear γ) : ‖Φ w
  (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤ S.b ^ (11 * 𝔰.n ^ 3) := have := S.one_le_b; by
  grw [← place_apply, leadingMinor, det_le (by bound [h.norm_frameProducts_le]), factorial_le_pow]
  simp only [Fintype.card_fin, ← pow_mul, nsmul_eq_mul, cast_pow]
  grw [l.is_le, S.succ_le_b, sq]
  simp only [← pow_add]
  gcongr
  nlinarith [S.ϱ_le, l.isLt]

include k

lemma termsOver.eq_and_mem_classUnip₀ [S.IsAdmissible]
    {d} (h : u ∈ S.termsOver c r d) (e : frameImage γ =
  frameImage u.val.val) : c' = d ∧ γ⁻¹ * u ∈ S.classUnip₀ c' := eq_and_mem_classUnip_of_besselS (by
  simp [mem_besselS_iff_frameImage, ↓frameImage_inv_mul_eq_iff.2 e]) (by simpa using! mul (inv k) h)
    |>.imp_right fun b ↦ ⟨b, b.1, fun i _ ⟨a, h⟩ ↦ h ▸ congrFun₂ (frameImage_inv_mul_eq_iff.2 e) ..⟩

lemma isIntegral_frameProducts : IsIntegral ℤ (S.frameProducts γ a b) := by
  simpa using congr($frameGram_termPosition a b).subst
    (S.isUnimodular_latMiddle.splitGram.isIntMatrix.mul (termsOver.isIntMatrix_termPosition k) _ _)

end Filling

end GRH
