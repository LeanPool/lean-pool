/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.FiveTermClock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Quotient Site Transversality

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.QuotientSiteTransversality
open Polynomial Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
  RecurrenceCountableAtlas
  NativeUpperHalfClock MeasuredLiftHyperbolicArea DeckPairNullSaturation FourHostOriginalFitSections
  QuadraticClockSameMeasurement QuotientPortPairDescent FiveTermClock PrincipalComplexHost
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] upperBorel surfaceBorel

private def splitL : Coord 4 ≃ₗ[ℝ] (Coord 3 × ℝ) where
  toFun z := (![z 0,z 1,z 3],z 2)
  invFun p := ![p.1 0,p.1 1,p.2,p.1 2]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_add' a b := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_smul' a b := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

private def reduced (s : Coord 4) : Coord 3 := ![s 0,s 1,s 3]
private def siteR (A : GL (Fin 2) ℝ) (r : Coord 3) : ℝ :=
  (zact A 0 1 ![r 0,r 1,0,r 2]).re
private theorem siteR_meas (A : GL (Fin 2) ℝ) : Measurable (siteR A) := by
  let f := fun r : Coord 3 => (r 0 : ℂ)+(r 1 : ℂ)*Complex.I
  have h : Measurable f := by dsimp [f]; fun_prop
  have hn : Measurable (fun r => UpperHalfPlane.num A (f r)) := (measurable_const.mul h).add
    measurable_const
  have hd : Measurable (fun r => UpperHalfPlane.denom A (f r)) := (measurable_const.mul h).add
    measurable_const
  exact Complex.continuous_re.measurable.comp ((UpperHalfPlane.σ A).continuous.measurable.comp
    (hn.div hd))

private theorem siteR_lift (A : GL (Fin 2) ℝ) (p : ℍ × ℍ) :
    siteR A (reduced (liftCoord p)) = (A • p.1).re :=
  congrArg (fun z : Coord 4 => z 0) (action4_lift A 1 p)

/-- Horizontal planes/variable graphs have zero four-dimensional outer
Haar measure. There is no assumption on a conditional y-coordinate law. -/
private theorem graph_null (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] (f : Coord 3 → ℝ)
    (hf : Measurable f) : μ {w | w 2=f (reduced w)}=0 := by
  let E := splitL.toContinuousLinearEquiv
  let m : Measure (Coord 3) := addHaar
  let G := {p : Coord 3 × ℝ | p.2=f p.1}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hz : (m.prod volume) G=0 := measure_prod_null_of_ae_null hG (Filter.Eventually.of_forall fun
    x => by
    change (volume : Measure ℝ) {t | t=f x}=0
    simpa only [ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (f x)))
  have hac : μ.map E ≪ m.prod volume := absolutelyContinuous_isAddHaarMeasure _ _
  exact preimage_null_of_map_null E.continuous.measurable.aemeasurable (hac hz)

private theorem deck_count (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] : Countable Γ
  := by
  let o := UpperHalfPlane.I
  let T (n : ℕ) := {g : Γ | ((g • ·) '' {o} ∩ compactCovering ℍ n).Nonempty}
  have hf (n : ℕ) : (T n).Finite :=
    finite_disjoint_inter_image (Γ := Γ) isCompact_singleton (isCompact_compactCovering ℍ n)
  apply countable_univ_iff.mp
  apply (countable_iUnion (fun n => (hf n).countable)).mono
  intro g _
  obtain ⟨n,hn⟩ := exists_mem_compactCovering (g • o)
  exact mem_iUnion.mpr ⟨n,g • o,⟨o,mem_singleton _,rfl⟩,hn⟩

private local instance : BorelSpace ℍ := ⟨borel_comap.symm⟩
private local instance (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (Surface Γ) := ⟨rfl⟩
private local instance (Γ : Subgroup PGL(2, ℝ)) : ContinuousConstSMul Γ ℍ where
  continuous_const_smul g := by
    obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective g.val
    have he : (fun x : ℍ => g • x) = fun x => A • x := by
      funext x
      change g.val • x = A • x
      rw [← hA,UpperHalfPlane.pglMk_smul]
    rw [he]
    exact continuous_const_smul A
private local instance (Γ : Subgroup PGL(2, ℝ)) : SecondCountableTopology (Surface Γ) :=
  ContinuousConstSMul.secondCountableTopology (Γ := Γ) (T := ℍ)
private local instance : SFinite portArea := by
  have hb : MeasurableEmbedding UpperHalfPlane.coe :=
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
  have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
    .comap' _ UpperHalfPlane.continuous_coe hb
  have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
  unfold portArea
  infer_instance

theorem quotient_all_actual_sites_transverse (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ
  ℍ]
    (D₁ D₂ : Set ℍ) : ∀ᵐ z ∂((restrictedPortArea Γ D₁).prod (restrictedPortArea Γ D₂)),
      ∀ u w : ℍ, project Γ u=z.1 → project Γ w=z.2 → ∀ k : Fin 13 → Γ,
        let p := fun i => (k i)⁻¹ • u
        (∀ i, w.re ≠ (p i).re) ∧ (∀ i j, w.re ≠ ((p i).re+(p j).re)/2) ∧
        (Function.Injective (fun i => dist u (k i • w)) → Function.Injective p) := by
  classical
  let : Countable Γ := deck_count Γ
  choose A hA using fun a : Γ => ProjGenLinGroup.mk_surjective a.val
  let F (a : Γ × Γ) (r : Coord 3) := (siteR (A a.1) r+siteR (A a.2) r)/2
  let N := ⋃ a, {z : Coord 4 | z 2=F a (reduced z)}
  let m : Measure (Coord 4) := addHaar
  have hn : m N=0 := measure_iUnion_null fun a =>
    graph_null m (F a) (((siteR_meas _).add (siteR_meas _)).div_const 2)
  obtain ⟨S,_,hs,hSat⟩ := saturated_hull Γ m hn
  have hgood : ∀ᵐ p ∂(portArea.prod portArea), liftCoord p ∉ S :=
    (native_hyperbolic_pair_lift_quasi m).ae (show ∀ᵐ x ∂m, x ∉ S from compl_mem_ae_iff.mpr hs)
  have hc : Continuous (project Γ) := continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)
  unfold restrictedPortArea
  rw [map_prod_map _ _ hc.measurable hc.measurable]
  apply ae_push_continuous _ _ (hc.prodMap hc)
  rw [Measure.prod_restrict]
  apply ae_restrict_of_ae
  filter_upwards [hgood] with q hq
  intro u w hu hw k
  dsimp only
  obtain ⟨a,ha⟩ : ∃ a : Γ, a • q.1=u :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) u q.1 hu)
  obtain ⟨b,hb⟩ : ∃ b : Γ, b • q.2=w :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) w q.2 hw)
  have hN : liftCoord (u,w) ∉ N := by simpa only [ha,hb] using hSat q hq a b
  have hEval (c : Γ) : siteR (A c) (reduced (liftCoord (u,w)))=(c • u).re := by
    rw [siteR_lift]
    change (A c • u).re=(c.val • u).re
    rw [← hA c,UpperHalfPlane.pglMk_smul]
  have hmid (i j : Fin 13) : w.re ≠ (((k i)⁻¹ • u).re+((k j)⁻¹ • u).re)/2 := by
    intro he
    apply hN
    apply mem_iUnion.mpr
    refine ⟨((k i)⁻¹,(k j)⁻¹),?_⟩
    change w.re=(siteR _ _+siteR _ _)/2
    simpa only [hEval] using he
  refine ⟨fun i h => hmid i i (by rw [h]; ring),hmid,?_⟩
  intro hi i j he
  apply hi
  have hD (k' : Γ) : dist u (k' • w)=dist ((k')⁻¹ • u) w := by
    change dist u (k'.val • w)=dist (k'.val⁻¹ • u) w
    rw [← projective_distance k'.val (k'.val⁻¹ • u) w,smul_inv_smul]
  calc dist u (k i • w) = dist ((k i)⁻¹ • u) w := hD _
       _ = dist ((k j)⁻¹ • u) w := congrArg (fun x : ℍ => dist x w) he
       _ = dist u (k j • w) := (hD _).symm

private theorem native_at_lifts (g : PGL(2, ℝ)) (u w : ℍ) :
    nativeDist g (liftCoord (u,w))=dist u (g • w) := by
  have hp : positive (liftCoord (u,w)) := ⟨u.im_pos,w.im_pos⟩
  have hu : point 0 1 (liftCoord (u,w)) hp.1=u := UpperHalfPlane.ext (Complex.re_add_im u)
  have hw : point 2 3 (liftCoord (u,w)) hp.2=w := UpperHalfPlane.ext (Complex.re_add_im w)
  rw [nativeDist,dite_eq_left hp,hu,hw]

private theorem strict_eval (Q : ℝ[X]) (hQ : Q.natDegree ≤ 2)
    (dQ : ∀ r, 0 ≤ r → 0 < Q.derivative.eval r) : StrictMonoOn (fun t => Q.eval t) (Ici 0) := by
  obtain ⟨h₁,h₂⟩ := monotone_clock_coefficients Q hQ dQ
  have hform : Q = C (Q.coeff 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2 :=
    (Q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)).trans (by simp [Finset.sum_range_succ])
  have e (x : ℝ) : Q.eval x = Q.coeff 0+Q.coeff 1*x+Q.coeff 2*x^2 := by
    calc Q.eval x = (C (Q.coeff 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2).eval x :=
           congrArg (fun T : ℝ[X] => T.eval x) hform
         _ = _ := by simp
  intro x hx y hy hxy
  have hs : x^2≤y^2 := (sq_le_sq₀ hx hy).mpr hxy.le
  change Q.eval x < Q.eval y
  rw [e,e]
  linarith only [mul_lt_mul_of_pos_left hxy h₁,mul_le_mul_of_nonneg_left hs h₂]

/-- One conull set of *quotient pairs* supplies the inverse-site branch
separations required by the host-independence chain together with all
pre-Ax data, at the original measured winding. Site injectivity and
positive host reads are derived rather than supplied. -/
theorem quotient_original_fit_and_site_separations (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (D₁ D₂ : Set ℍ) :
    ∀ᵐ z ∂((restrictedPortArea Γ D₁).prod (restrictedPortArea Γ D₂)), ∀ (u w : ℍ),
      project Γ u=z.1 → project Γ w=z.2 → ∀ (k : Fin 13 → Γ) (y : Fin 13 → ℝ) (τ : ℝ) (P Q : ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ r, 0≤r → 0<Q.derivative.eval r) →
        (∀ i, 0≤y i) → StrictMono y → (∀ i, P.eval (dist u (k i • w))=Q.eval (y i)) →
        (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) →
        let p := fun i => (k i)⁻¹ • u
        (∀ i, w.re ≠ (p i).re) ∧ (∀ i j, w.re ≠ ((p i).re+(p j).re)/2) ∧
          Function.Injective p ∧ OriginalGerms (fun i => (k i).val) u w y P Q := by
  filter_upwards [quotient_all_actual_sites_transverse Γ D₁
    D₂,quotient_original_quadratic_clock_germs Γ D₁ D₂]
    with z ht hg
  intro u w hu hw k y τ P Q hP hQ dQ hy hstrict hm hr
  obtain ⟨ha,hmid,hsep⟩ := ht u w hu hw k
  have hI : Function.Injective (fun i => dist u (k i • w)) := by
    intro i j he
    apply hstrict.injective
    exact (strict_eval Q hQ dQ).injOn (hy i) (hy j) ((hm i).symm.trans ((congrArg P.eval he).trans
      (hm j)))
  have hD (i : Fin 13) : 0<nativeDist (k i).val (liftCoord (u,w)) := by
    rw [native_at_lifts]
    apply dist_pos.mpr
    intro he
    have h0 : u=k i • w := he
    have he' : (k i)⁻¹ • u=w := by rw [h0,inv_smul_smul]
    exact ha i (congrArg UpperHalfPlane.re he'.symm)
  refine ⟨ha,hmid,hsep hI,hg u w hu hw k y τ P Q hD hP hQ dQ hy hstrict ?_ hr⟩
  intro i
  rw [native_at_lifts]
  exact hm i

end C179Analytic.QuotientSiteTransversality
