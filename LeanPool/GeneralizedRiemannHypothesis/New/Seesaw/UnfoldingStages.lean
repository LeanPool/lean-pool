/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Columns.TwistedHeckeType
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.StandardLatticeLevel
public import LeanPool.GeneralizedRiemannHypothesis.New.Trace.LabelRigidity
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.FillingAdmissible
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.LinesStep

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Function left after k unfoldings: coefficient of the definite chain; its support. -/

@[expose] public section

namespace GRH

namespace Data

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Space Grading stdLattice Prod Modulus
variable {P} {D : Data P} (ϑ : D.TameChar) (φ : D.Column) (ξ : ∀ k, GInf D.E (D.signsY k))
  (y : ∀ k, Gf D.E (D.Y k))

/-- The function P_k on U(Y_k)(𝔸): P₀ = 𝐖_φ is the Poincaré series of φ over the rational points
of the Bessel subgroup, and P_{k+1} comes from P_k by the unfolding step
`Grading.unfoldStep` at the point (ξ_k, y_k). -/
noncomputable def unfoldStage : ∀ k ≤ 2 * D.ϱ + 2, ∀ {X s} [Fintype X],
    Grading (D.spaceY k) D.N X s → _root_.GRH.G D.E (D.signsY k) → ℂ
  | 0, _ => (D.filling_fits.poincare (D.columnCoords φ) ·.ratBessel)
  | k + 1, _ => ((D.gradingY k).unfoldStep · (rankTwist (D.chainChar ϑ (k + 1)))
      (datumY ϑ k) (unfoldStage k (by lia) (D.gradingY k)) (ξ k, y k))

lemma unfoldStage_update {l} s t k hk (h : k ≤ l) : @unfoldStage _ D ϑ φ (update ξ l s) (update y l
  t) k hk = @unfoldStage _ D ϑ φ ξ y k hk := by induction k <;> simp (disch := lia) [unfoldStage, *]

lemma isGeneric_unfoldStage : ∀ k l,
  (D.gradingY k l).IsGeneric (unfoldStage ϑ φ ξ y k l.step (D.gradingY k))
  | 0, _ => D.filling_fits.isGeneric_poincare _ (by simp [gradingY, filling, gProd, field])
  | _ + 1, _ => isGeneric_unfoldStep (isGeneric_unfoldStage ..) rfl

private lemma unfoldStage_pair_of_previous i (h : 2 * i < 2 * D.ϱ + 1) {X q s}
    [Fintype X] [Fintype q] {Y : Grading _ _ X s}
    (R : ArrowPair _ q (D.gradingY _ h.le) (D.gradingY _ h) Y) (e : D.pairEvalY i = R.finEval)
    (x : GInf D.E (D.signsY (2 * i + 2))) {t}
    (previous : ∀ (ϑ : D.TameChar) (φ : D.Column) (y : ∀ k, Gf D.E (D.Y k)),
      y 0 ∈ D.chosenLevel → ∀ g : GInf D.E 1 × Gf D.E (D.X (2 * i)),
        unfoldStage ϑ φ ξ y (2 * i) (by omega) (D.gradingY (2 * i) h.le)
          ((D.gradingY (2 * i) h.le).inclX g * (ξ (2 * i), y (2 * i))) =
        algFormCoeff 1 t (chain₂ (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) g) :
    ∃ t, ∀ ϑ φ y, y 0 ∈ D.chosenLevel → ∀ g,
  unfoldStage ϑ φ ξ y (2 * i + 2) (by lia) Y (Y.inclX g * (x, y
  _)) = algFormCoeff 1 t (chain₂ (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ) (R.embX g) := by
  choose u hu using (zeroTermFin_spec R.splitting).2
  choose z hz using R.integral_constTermAtT_mul
  have L {i : ℕ} : IsThetaLift D.κ (D.lastEntry i) (D.lastEntry (i + 1))
      (fun o : D.TameChar ↦ rankTwist (D.chainChar o (i + 1)))
      (fun o ↦ (D.liftKernel o i).lift) := by
    unfold Data.liftKernel
    exact isThetaLift_thetaKernel (by simp)
  refine .imp (fun _ H o φ y b g ↦
    .trans ?_ (H o ..)) (integral_theta_eq_lift₂ (@L (2 * i)) L (z • ?v) t)
  on_goal 1 =>
    simp_rw [evaluatedDatum, e, R.arrowTensor_finEval]
    conv =>
      simp +instances [unfoldStage, Grading.unfoldStep, hu, hz, isGeneric_unfoldStage,
        constTermAtT, ← integral_mul_const, ← mk_mul_mk, arrowProduct,
        pairWeil_integrated_all (ξ _), Std.map_integrated, boxProd_integrated]
  refine .trans congr(∫ g, $(previous o φ y b g) * _ ∂_) (by rfl)

/-- Let i ≤ ϱ, R a pair of steps with evaluation `Data.pairEvalY` i, and ξ, x real points. Some
linear form t gives, for all ϑ, columns φ, y with y₀ in K(g) and g in U(X): `Data.unfoldStage`
2i + 2 at g·(x, y_{2i+2}) is the matrix coefficient at t, at the point R.embX g, of i + 1 paired
lifts of φ with data `Data.evaluatedDatum`. -/
lemma unfoldStage_even i (h : 2 * i < 2 * D.ϱ + 1) {X q s} [Fintype X] [Fintype q]
    {Y : Grading _ _ X s} (R : ArrowPair _ q (D.gradingY _ h.le) (D.gradingY _ h) Y) (e :
  D.pairEvalY i = R.finEval) x : ∃ t, ∀ ϑ φ y, y 0 ∈ D.chosenLevel → ∀ g,
  unfoldStage ϑ φ ξ y (2 * i + 2) (by lia) Y (Y.inclX g * (x, y
  _)) = algFormCoeff 1 t (chain₂ (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ) (R.embX g) := by
  induction i using Nat.strongRec generalizing X q s with
  | ind i H =>
    have previous : ∃ t, ∀ (ϑ : D.TameChar) (φ : D.Column) (y : ∀ k, Gf D.E (D.Y k)),
        y 0 ∈ D.chosenLevel → ∀ g : GInf D.E 1 × Gf D.E (D.X (2 * i)),
          unfoldStage ϑ φ ξ y (2 * i) (by omega) (D.gradingY (2 * i) h.le)
            ((D.gradingY (2 * i) h.le).inclX g * (ξ (2 * i), y (2 * i))) =
          algFormCoeff 1 t (chain₂ (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) g := by
      cases i with
      | zero =>
        exact ⟨(dotProductBilin ℂ ℂ).flip _ ∘ₗ D.filling_fits.weylBesselEquiv.val.toLinearMap,
          fun ϑ φ y a g ↦ by
            simpa [simpleRootSum_eq_zero_of_mem_besselH] using!
              (D.filling_fits.poincare_bessel_normal_form
                (D.centralRep (D.latticeScale 0) φ) (one_mem _) g (x := (_, _)) a).trans
                congr(_ * D.filling_fits.weylBesselEquiv.val (conjWeylRep _ _ _
                  (φ.val.val $(inv_mul_cancel_right ..))) ⬝ᵥ _)⟩
      | succ i =>
        exact H i i.lt_succ_self (by omega) _ (dite_eq_left (by omega)) _
    obtain ⟨t, previous⟩ := previous
    exact unfoldStage_pair_of_previous ξ i h R e x previous

lemma evaluatedDatum_out : evaluatedDatum ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) =
  evaluatedDatum ϑ y := by
  choose u e using (QuotientGroup.mk_out_eq_mul (levelY ϑ _) <| y ·)
  funext k
  conv_lhs => simp [evaluatedDatum, translatedUpsilon, e, ← mk_mul_mk]
  conv_rhs => simp [evaluatedDatum, translatedUpsilon, e, ← mk_mul_mk]
  congr! <;> simp [thetaKernelY_omega_upsilonY ϑ _ (mem_levelOf.1 (u _).property).2
    (mem_levelOf.1 (u _).property).2 fun _ ↦ (@Matrix.mul_one _ _ _ _ _ (_) _).symm]

private lemma multiplicity_prod_Q (ϑ : D.TameChar)
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E)) :
    multiplicity w.asIdeal (∏ i ∈ ϑ.Q, i.asIdeal) =
      Multiset.count w.asIdeal (ϑ.Q.val.map fun i ↦ i.asIdeal) := by
  rw [← Ideal.count_normalizedFactors_eq_multiplicity]
  simp only [Finset.prod]
  rw [normalizedFactors_prod_of_prime]
  · intro p hp
    rw [Multiset.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    exact i.prime

/-- Let φ be a ramified column and y₀ of principal level above g. If the stage-k function is
non-zero at a point of U(Y_k), the lines of its lattice move at most k steps above Q and not
elsewhere (`Grading.HasNearLines`). -/
lemma hasNearLines_of_unfoldStage_ne_zero (φ : D.ramifiedColumns) (y₀ :
  y 0 ∈ chosenLevel) k hk g (e : unfoldStage ϑ φ ξ y k hk.step (gradingY k hk) g ≠ 0) :
  (D.gradingY k).HasNearLines D.ideleA ϑ.Q ((D.m - k + 1) / 2) k g.2 := by
  induction k with
  | zero =>
    exact hasNearLines_zero _ (D.spansLattice_gradingY ..) levelOf_le_Kf
      (D.filling_fits.exists_besselFin_mul_mem_of_ne_zero _ e)
  | succ k ih =>
    let 𝔪 := D.𝔪 ϑ 1
    refine (exists_ne_zero_of_integral_ne_zero e).rec fun r l ↦
      (ih _ _ (left_ne_zero_of_mul l)).step
      (by clear * - hk; grind) (by omega) D.valuation_shift_const_eq_ideleA_norm
      (right_ne_zero_of_mul l) 𝔪.generator (fun w ↦ ?_)
      (fun x o ↦ ?_) (·.ideleLogVal_add_rev_nonpos D.piIdele_spec fun o n m w H ↦ e ?_)
    · erw [ideleLogVal, ideleLogVal, 𝔪.valued_generator,
        multiplicity_mul w.prime (.of_prime_left w.prime 𝔪.ne_bot), ← span_piGBar,
        ← Ideal.count_normalizedFactors_eq_multiplicity,
        ϑ.Q.prod_coe_sort,
        Finset.prod]
      simp only [star_div, pow_one, Ideal.count_normalizedFactors_eq_multiplicity, ↓reduceIte,
        Finset.prod_map_val, Nat.cast_add, neg_add_rev, WithZero.exp_add, ne_eq,
        WithZero.exp_ne_zero, not_false_eq_true, WithZero.log_mul, WithZero.log_exp]
      rw [multiplicity_prod_Q ϑ w]
      have hnodup : (ϑ.Q.val.map fun i ↦ i.asIdeal).Nodup :=
        ϑ.Q.nodup.map (fun _ _ h ↦ asIdeal_injective h)
      rw [Multiset.count_eq_of_nodup hnodup]
      by_cases hw : w ∈ ϑ.Q
      · have hmem : w.asIdeal ∈ ϑ.Q.val.map (fun i ↦ i.asIdeal) :=
          Multiset.mem_map.mpr ⟨w, hw, rfl⟩
        simp [ideleA, chosenIdele, valued_generator, hmem, hw]
      · have hnot : w.asIdeal ∉ ϑ.Q.val.map (fun i ↦ i.asIdeal) := by
          intro hmem
          obtain ⟨x, hx, hEq⟩ := Multiset.mem_map.mp hmem
          apply hw
          exact asIdeal_injective hEq ▸ hx
        simp [ideleA, chosenIdele, valued_generator, hnot, hw]
    · obtain ⟨z, a, d⟩ : IsAdmissibleComb _ _ 1 _ _ 0 (upsilonY ϑ k).val :=
        isAdmissibleComb_name _ _ (g := 0) (by simp) (by simp
        [ite_mem]) id (projOn_vacElem _) ⟨⟨_, 𝔪.generator_spec.1⟩, by simp [𝔪, generator_spec]⟩
      rw [d, map_finsuppSum, Finsupp.sum_congr fun t e ↦ ?_]
      simp [finHeisOp_comm, finHeisOp_vacElem
        (smul_mem_stdLattice 𝔪.generator_spec.1 o), by simpa using (mem_stdLattice_iff_psi₀.1
        o (star 𝔪.generator.val • t) fun i ↦ mem_Ô.2 (a.support_subset t e i ·
            (mod_cast Ideal.one_notMem _)))]
    obtain ⟨⟨j, rfl⟩ : Odd k, ⟨u, hu, a, d⟩, ψ, f⟩ := ⟨k / 2, o.elim (by omega)⟩,
      exists_unipotent_mul_inclX _ (inv_mem (x := (1, n)) m),
          D.exists_eq_sub_centralGen w φ.property
    choose t ht using unfoldStage_even (update ξ _ g.1) j _ _ (dite_eq_left (by omega)) g.1
    replace ht := by simpa only [unfoldStage_update, update_self, le_rfl,
      ← evaluatedDatum_out _ (update _ _ _),
      (apply_update fun _ ↦ QuotientGroup.mk)] using fun ψ x ↦ ht ϑ ψ (update y (2 * j + 2) x) y₀
    have := by simpa [twoKernelAction, liftKernel_ω, pairWeilFinite_scalarFin,
      (D.charUnramifiedAt_rankTwist_of_N_mem _ _ _ _ (D.isSplitLevel_piPlaces.natCast_mem _
      w.property)).det_maxCompactAt_eq_one (D.isSplitLevel_piPlaces.star_notMem
      _ w.property <| ·.symm ▸ w.property) (D.scalarFin_centralGen_mem ..)] using
      chain₂_equivariant (liftKernel ϑ) fun _ ↦ scalarFin _ (D.centralGen w)
    rw [← inv_mul_cancel_left _ g, d, mul_assoc,
      (isGeneric_unfoldStage ..).unipotent_mul _ u hu (hasDegreeGe_two_of_odd _ o hu)]
    simpa [middlePair, algFormCoeff_apply, inclX_inr, mul_assoc, mul_def _ g, *,
      ← QuotientGroup.eq.2
      (maxCompactAt_le_levelOf (by
        conv => simp [levelPlaces, range_chosen]
        clear * - w
        grind [not_isChosen_of_N_mem, D.isSplitLevel_piPlaces.natCast_mem_iff, →
          levelNorm_mem_and_notMem_of_mem_Q])
        (H _ (D.scalarFin_centralGen_mem ..)) : _ ∈ levelY ϑ _)]
      using! (ht ψ (n * g.2) (a * (1, scalarFin _ (D.centralGen w))) :)

end Data

end GRH
