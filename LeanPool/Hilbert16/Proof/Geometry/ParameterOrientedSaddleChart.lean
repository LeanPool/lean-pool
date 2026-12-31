/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Geometry.ScalarBackwardSign

/-! # Parameter Oriented Saddle Chart -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

private def secondAxisSignChange (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  have hεmul (x : ℝ) : ε * (ε * x) = x := by rcases hε with rfl | rfl <;> ring
  exact
    { toFun := fun z ↦ (z.1, ε * z.2)
      invFun := fun z ↦ (z.1, ε * z.2)
      left_inv := fun z ↦ by simp [hεmul]
      right_inv := fun z ↦ by simp [hεmul]
      map_add' := fun z z' ↦ by ext <;> simp [mul_add]
      map_smul' := fun t z ↦ by ext <;> simp [smul_eq_mul]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private theorem secondAxisSignChange_maps_square (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (d : ℝ) :
    MapsTo (secondAxisSignChange ε hε) (Ioo (-d) d ×ˢ Ioo (-d) d)
      (Ioo (-d) d ×ˢ Ioo (-d) d) := by
  intro z hz
  change (z.1, ε * z.2) ∈ Ioo (-d) d ×ˢ Ioo (-d) d
  refine ⟨hz.1, ?_⟩
  rcases hε with rfl | rfl
  · simpa only [one_mul] using hz.2
  · rw [neg_one_mul]
    exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩

private theorem planar_eigenvector_basis (D : Plane →L[ℝ] Plane)
    (mu lambda : ℝ) (hmu : mu < 0) (hlambda : 0 < lambda) (w ray : Plane)
    (hw : w ≠ 0) (hray : ray ≠ 0)
    (hwEigen : D w = mu • w) (hrayEigen : D ray = lambda • ray) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] Plane,
      (∀ z : ℝ × ℝ, L z = z.1 • w + z.2 • ray) ∧
      ∀ z : ℝ × ℝ, D (L z) = L (mu * z.1, lambda * z.2) := by
  classical
  let rates : Fin 2 → ℝ := ![mu, lambda]
  let vectors : Fin 2 → Plane := ![w, ray]
  have hind : LinearIndependent ℝ vectors := by
    apply Module.End.eigenvectors_linearIndependent' D.toLinearMap rates
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [rates] <;> linarith [hlambda]
    · intro i
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hwEigen, hw⟩
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hrayEigen, hray⟩
  let basis := basisOfPiSpaceOfLinearIndependent hind
  let L : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    basis.equivFun.symm.toContinuousLinearEquiv
  have hL (z : ℝ × ℝ) : L z = z.1 • w + z.2 • ray := by
    simp [L, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, basis, vectors]
  refine ⟨L, hL, fun z ↦ ?_⟩
  rw [hL, map_add, map_smul, map_smul, hwEigen, hrayEigen, hL]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

private theorem affine_chart_derivative {F : Plane → Plane} {D : Plane →L[ℝ] Plane} {a : Plane}
    (L : (ℝ × ℝ) ≃L[ℝ] Plane) (hD : HasFDerivAt F D a) :
    HasFDerivAt (fun z ↦ L.symm (F (L z + a)))
      (L.symm.toContinuousLinearMap.comp (D.comp L.toContinuousLinearMap)) 0 := by
  have hD' : HasFDerivAt F D (L 0 + a) := by simpa using hD
  exact L.symm.hasFDerivAt.comp 0 (hD'.comp 0 (L.hasFDerivAt.add_const a))

private theorem unstable_tangent_vertical (E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {lambda μ ν : ℝ} (hlambda : 0 < lambda) (hμ : 0 < μ)
    (heig : M (0, 1) = lambda • (0, 1))
    (hEdiag : ∀ z : ℝ × ℝ, M (E z) = E (-μ * z.1, ν * z.2)) :
    (E (0, 1)).1 = 0 ∧ (E (0, 1)).2 ≠ 0 := by
  let z := E.symm (0, 1)
  have hrel := hEdiag z
  rw [ContinuousLinearEquiv.apply_symm_apply, heig] at hrel
  have heq : lambda • z = (-μ * z.1, ν * z.2) := E.injective (by
    rw [map_smul, show E z = (0, 1) from E.apply_symm_apply _]
    exact hrel)
  have hzfst : z.1 = 0 := by
    have hfst := congrArg Prod.fst heq
    change lambda * z.1 = -μ * z.1 at hfst
    nlinarith
  have hzsnd : z.2 ≠ 0 := by
    intro hz
    have hz0 : z = 0 := Prod.ext hzfst hz
    have hh : (0, 1) = (0 : ℝ × ℝ) := by
      simpa only [z, ContinuousLinearEquiv.apply_symm_apply, map_zero] using congrArg E hz0
    exact one_ne_zero (congrArg Prod.snd hh)
  have hEz : z.2 • E (0, 1) = (0, 1) := by
    rw [← map_smul]
    have hz : z.2 • ((0 : ℝ), (1 : ℝ)) = z := by ext <;> simp [hzfst]
    rw [hz]
    exact E.apply_symm_apply _
  constructor
  · have hh := congrArg Prod.fst hEz
    change z.2 * (E (0, 1)).1 = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hzsnd
  · intro hz
    have hh := congrArg Prod.snd hEz
    simp [hz] at hh

/-- An unstable saddle chart oriented toward a prescribed constant unit eigenray.
Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3 lines 232–250,
§2.4 lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG: G11D_ParameterOrientedSaddleChart. Agent expansion of the local chart adapter.

Proof: identify Q with Fin (finrank ℝ Q) → ℝ by a continuous linear equivalence,
and identify Plane with ℝ × ℝ. At parameter zero choose the opposite-sign eigenvector
and ray as a basis (distinct eigenvalues give independence). Their signed rates are
negative and positive, respectively, so parameter_saddle_charts applies to the
transported field with constant equilibrium. Transport its chart back to Plane.
Restrict to a connected parameter ball containing zero. Its unstable tangent is a
nonzero eigenvector with positive eigenvalue. In dimension two the supplied ray spans
this eigenspace: expansion in the two eigenvectors kills the negative coefficient.
Thus the tangent is k(q) times ray. A coordinate of ray which is nonzero expresses
k(q) as a coordinate of the tangent divided by that fixed coordinate, so k is continuous
and nowhere zero. Reflect the unstable chart coordinate if k(0)<0. Connectedness then
gives k(q)>0 throughout the ball. Shrink the common chart square if needed.

For a positive axis coordinate x, use the unstable scalar trajectories of G09A
(with negative initial coordinate before reflection when necessary). Scalar ODE
uniqueness prevents a trajectory from meeting zero at any finite negative time:
otherwise uniqueness on the finite interval from that time to zero identifies it
with the constant solution, contradicting x>0. Continuity and the intermediate value
theorem give positivity on the whole negative half-line. G09A's estimate becomes
0<v(t)≤x exp(ct). The exponential tends to zero at minus infinity, so squeezing
gives v(t)→0. The physical derivative follows from G09A's trajectory clause and the
linear coordinate transport. The backward-confinement clause also transports directly;
reflection does not change the stable coordinate. The source square is symmetric,
and all coordinate changes are linear and smooth. No section or reference orbit is used.
The scalar paths are total functions with ordinary derivatives at time zero as in G09A. -/
theorem parameterOrientedSaddleChart
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) Ω)
    (a : Plane) (hend : ∀ q ∈ U, (q, a) ∈ Ω)
    (hequilibrium : ∀ q ∈ U, X q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (_hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (X q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w) :
    ∃ (W : Set Q) (d c : ℝ) (k : Q → ℝ)
      (H : Q → OpenPartialHomeomorph (ℝ × ℝ) Plane),
      let B := Ioo (-d) d ×ˢ Ioo (-d) d
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < d ∧ 0 < c ∧
      (∀ q ∈ W, B ⊆ (H q).source ∧ H q 0 = a) ∧
      ContDiffOn ℝ ∞ (fun p : Q × (ℝ × ℝ) ↦ H p.1 p.2) (W ×ˢ B) ∧
      (∀ q ∈ W, 0 < k q ∧ HasDerivAt (fun v : ℝ ↦ H q (0, v)) (k q • ray) 0) ∧
      (∀ q ∈ W, ∀ x ∈ Ioo 0 d, ∃ v : ℝ → ℝ,
        v 0 = x ∧ Tendsto v atBot (𝓝 0) ∧
        ∀ t ≤ 0, 0 < v t ∧ v t ≤ x * Real.exp (c * t) ∧
          HasDerivAt (fun s ↦ H q (0, v s)) (X q (H q (0, v t))) t) ∧
      (∀ q ∈ W, ∀ path : ℝ → Plane,
        (∀ t ≤ 0, path t ∈ H q '' B ∧ HasDerivAt path (X q (path t)) t) →
          ((H q).symm (path 0)).1 = 0) := by
  classical
  have hray : ray ≠ 0 := by intro hz; simp [hz] at hunit
  obtain ⟨mu, w, hmu, hw, hwEigen⟩ := hopposite 0 hzero
  obtain ⟨L, hL, hLdiag⟩ := planar_eigenvector_basis (fderiv ℝ (X 0) a)
    mu (rate 0) hmu (hpositive 0 hzero) w ray hw hray hwEigen (heigenvector 0 hzero)
  let A := (Module.finBasis ℝ Q).equivFun.toContinuousLinearEquiv
  let Y : (Fin (Module.finrank ℝ Q) → ℝ) → (ℝ × ℝ) → ℝ × ℝ :=
    fun p z ↦ L.symm (X (A.symm p) (L z + a))
  let D := {p : (Fin (Module.finrank ℝ Q) → ℝ) × (ℝ × ℝ) |
    (A.symm p.1, L p.2 + a) ∈ Ω}
  have hD : IsOpen D := hΩ.preimage
    ((A.symm.continuous.comp continuous_fst).prodMk
      ((L.continuous.comp continuous_snd).add continuous_const))
  have hY : ContDiffOn ℝ ∞ (fun p ↦ Y p.1 p.2) D :=
    L.symm.contDiff.comp_contDiffOn (hX.comp
      (((A.symm.contDiff.comp contDiff_fst).prodMk
        ((L.contDiff.comp contDiff_snd).add contDiff_const)).contDiffOn) (fun _ hz ↦ hz))
  have hdX (q : Q) (hq : q ∈ U) : HasFDerivAt (X q) (fderiv ℝ (X q) a) a := by
    have hh := (hX.contDiffAt (hΩ.mem_nhds (hend q hq))).comp a
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  have hdY (p : Fin (Module.finrank ℝ Q) → ℝ) (hp : A.symm p ∈ U) :
      HasFDerivAt (Y p)
        (L.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (X (A.symm p)) a).comp L.toContinuousLinearMap)) 0 := by
    exact affine_chart_derivative L (hdX _ hp)
  have hdiag (z : ℝ × ℝ) : fderiv ℝ (Y 0) 0 z = (mu * z.1, rate 0 * z.2) := by
    rw [(hdY 0 (by simpa using hzero)).fderiv]
    apply L.injective
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_zero] using hLdiag z
  obtain ⟨V, r, d, c, μ, ν, H, f, g, hchart⟩ := parameter_saddle_charts
    (A.symm ⁻¹' U) (hU.preimage A.symm.continuous) 0 (by simpa using hzero)
    D hD Y hY (fun _ ↦ 0) contDiffOn_const
    (by intro p hp; simpa [D] using hend _ hp)
    (by intro p hp; simp [Y, hequilibrium _ hp])
    ⟨-mu, rate 0, by linarith, hpositive 0 hzero,
      ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), by intro z; simpa using hdiag z⟩
  dsimp only at hchart
  obtain ⟨hV, h0V, hVU, hr, hPV, hd, hc, hμ, hν, hpos, hsource,
    hdomain, hH, hinv, hf, hg, hfg0, hbound, hconj, hframe, huniq,
    hbounds, hstable, hunstable, hforward, hbackward, hsections⟩ := hchart
  let B := Ioo (-d) d ×ˢ Ioo (-d) d
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simpa using hd, hd⟩, ⟨by simpa using hd, hd⟩⟩
  have hHs (p) (hp : p ∈ V) : ContDiffAt ℝ ∞ (H p) (0 : ℝ × ℝ) := by
    have hh : ContDiffAt ℝ ∞ (fun q ↦ H q.1 q.2) (p, (0 : ℝ × ℝ)) :=
      hH.contDiffAt ((hV.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hp, hB0⟩)
    exact hh.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  let k₀ : (Fin (Module.finrank ℝ Q) → ℝ) → ℝ :=
    fun p ↦ (fderiv ℝ (H p) 0 (0, 1)).2
  have htangent (p) (hp : p ∈ V) :
      k₀ p ≠ 0 ∧ fderiv ℝ (H p) 0 (0, 1) = (0, k₀ p) := by
    obtain ⟨E, hEder, hEdiag⟩ := hframe p hp
    have heig : fderiv ℝ (Y p) 0 (0, 1) = rate (A.symm p) • (0, 1) := by
      rw [(hdY p (hVU hp)).fderiv]
      apply L.injective
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, map_smul]
      simp only [hL, zero_smul, one_smul, zero_add, heigenvector _ (hVU hp)]
    obtain ⟨hfst, hsnd⟩ := unstable_tangent_vertical E _ (hpositive _ (hVU hp))
      (hpos p hp).1 heig hEdiag
    simpa only [k₀, hEder, ContinuousLinearEquiv.coe_coe] using ⟨hsnd, Prod.ext hfst rfl⟩
  have hkcont : ContinuousOn k₀ V := by
    intro p hp
    have hh : ContDiffAt ℝ ∞ (fun q ↦ H q.1 q.2) (p, (0 : ℝ × ℝ)) :=
      hH.contDiffAt ((hV.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hp, hB0⟩)
    have hdcont : ContinuousAt (fun p ↦ fderiv ℝ (H p) 0) p :=
      (hh.fderiv (m := 0) contDiffAt_const (by simp)).continuousAt
    exact (hdcont.clm_apply continuousAt_const).snd.continuousWithinAt
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * k₀ 0 := by
    rcases lt_or_gt_of_ne (htangent 0 h0V).1 with hn | hp
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa⟩
  have hεmul (x : ℝ) : ε * (ε * x) = x := by rcases hε with rfl | rfl <;> ring
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- Continuity permits restriction to the open set with the chosen orientation.
  let W₀ := V ∩ (fun p ↦ ε * k₀ p) ⁻¹' Ioi 0
  have hW₀ : IsOpen W₀ := (continuousOn_const.mul hkcont).isOpen_inter_preimage hV isOpen_Ioi
  have h0W₀ : (0 : Fin (Module.finrank ℝ Q) → ℝ) ∈ W₀ := ⟨h0V, hεpos⟩
  let W := A ⁻¹' W₀
  let R := secondAxisSignChange ε hε
  have hR (z : ℝ × ℝ) : R z = (z.1, ε * z.2) := rfl
  have hRB : MapsTo R B B := secondAxisSignChange_maps_square ε hε d
  let J : (ℝ × ℝ) ≃ₜ Plane := L.toHomeomorph.trans (Homeomorph.addRight a)
  let K : Q → OpenPartialHomeomorph (ℝ × ℝ) Plane := fun q ↦
    (R.toHomeomorph.transOpenPartialHomeomorph (H (A q))).trans J.toOpenPartialHomeomorph
  have hK (q : Q) (z : ℝ × ℝ) : K q z = L (H (A q) (R z)) + a := rfl
  have hKaxis (q : Q) (x : ℝ) : K q (0, ε * x) = L (H (A q) (0, x)) + a := by
    rw [hK, hR, hεmul]
  have hKW (q : Q) (hq : q ∈ W) : A q ∈ V := hq.1
  have hKsource (q : Q) (hq : q ∈ W) : B ⊆ (K q).source ∧ K q 0 = a := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ⟨(hsource _ (hKW q hq)).1 (hRB hz), mem_univ _⟩
    · rw [hK, map_zero, (hsource _ (hKW q hq)).2, map_zero, zero_add]
  refine ⟨W, d, c, (fun q ↦ ε * k₀ (A q)), K,
    hW₀.preimage A.continuous, by simpa [W] using h0W₀,
    (fun q hq ↦ by simpa using hVU (hKW q hq)), hd, hc, hKsource, ?_, ?_, ?_, ?_⟩
  · exact (L.contDiff.comp_contDiffOn (hH.comp (s := W ×ˢ B)
      ((A.contDiff.comp contDiff_fst).prodMk
        (R.contDiff.comp contDiff_snd)).contDiffOn
      (fun q hq ↦ ⟨hKW _ hq.1, hRB hq.2⟩))).add contDiffOn_const
  · intro q hq
    refine ⟨hq.2, ?_⟩
    have haxis : HasDerivAt (fun x : ℝ ↦ ((0 : ℝ), ε * x)) (0, ε) 0 := by
      simpa using (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id 0).const_mul ε)
    have hdH := ((hHs _ (hKW q hq)).differentiableAt (by simp)).hasFDerivAt
    have ht : fderiv ℝ (H (A q)) 0 (0, ε) = (0, ε * k₀ (A q)) := by
      have hh : ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hh, map_smul, (htangent _ (hKW q hq)).2]
      simp
    have hdH' := hdH
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), ε * 0) by simp only [mul_zero]; rfl] at hdH'
    have hh := (L.hasFDerivAt.comp_hasDerivAt 0
      (hdH'.comp_hasDerivAt 0 haxis)).add_const a
    simpa only [hK, hR, Function.comp_def, mul_zero,
      show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, ht, ContinuousLinearEquiv.coe_coe,
      hL, zero_smul, zero_add] using hh
  · intro q hq x hx
    have hx' : ε * x ∈ Ioo (-d) d := by
      rcases hε with h | h <;> simp only [h, one_mul, neg_one_mul]
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨u, hu0, hu, hulim⟩ := hunstable _ (hKW q hq) _ hx'
    let b : ℝ → ℝ := fun t ↦ ν (A q) + g (A q) (0, u t)
    have hub : ContinuousOn u (Iic 0) := fun t ht ↦
      (hu t ht).2.1.continuousAt.continuousWithinAt
    have hb : ContinuousOn b (Iic 0) := continuousOn_const.add
      (hg.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.prodMk hub))
        (fun t ht ↦ ⟨hKW q hq, ⟨⟨by linarith, hd⟩, (hu t ht).1⟩⟩))
    have hvd (t : ℝ) (ht : t ≤ 0) :
        HasDerivAt (fun s ↦ ε * u s) ((ε * u t) * b t) t := by
      simpa only [b, mul_assoc] using (hu t ht).2.1.const_mul ε
    have hvpos := scalarBackwardSign (fun t ↦ ε * u t) b hb hvd
      (by rw [hu0, hεmul]; exact hx.1)
    have hvbound (t : ℝ) (ht : t ≤ 0) : ε * u t ≤ x * Real.exp (c * t) := by
      calc
        ε * u t = |ε * u t| := (abs_of_pos (hvpos t ht)).symm
        _ = |u t| := by rw [abs_mul, hεabs, one_mul]
        _ ≤ |ε * x| * Real.exp (c * t) := (hu t ht).2.2.2
        _ = x * Real.exp (c * t) := by rw [abs_mul, hεabs, one_mul, abs_of_pos hx.1]
    refine ⟨fun t ↦ ε * u t, by simp only [hu0, hεmul], ?_, ?_⟩
    · apply squeeze_zero' ((eventually_le_atBot 0).mono (fun t ht ↦ (hvpos t ht).le))
        ((eventually_le_atBot 0).mono (fun t ht ↦ hvbound t ht))
      have hh := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
      simpa using hh.const_mul x
    · intro t ht
      refine ⟨hvpos t ht, hvbound t ht, ?_⟩
      have hh := (L.hasFDerivAt.comp_hasDerivAt t (hu t ht).2.2.1).add_const a
      simpa only [hKaxis, Function.comp_def, Y, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using hh
  · intro q hq path hpath
    let z : ℝ → ℝ × ℝ := fun t ↦ L.symm (path t - a)
    have hz : ∀ t ≤ 0, z t ∈ H (A q) '' B ∧ HasDerivAt z (Y (A q) (z t)) t := by
      intro t ht
      obtain ⟨y, hy, heq⟩ := (hpath t ht).1
      refine ⟨⟨R y, hRB hy, ?_⟩, ?_⟩
      · dsimp only [z]
        rw [← heq, hK, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      · simpa only [z, Y, Function.comp_def, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
          sub_add_cancel] using
          L.symm.hasFDerivAt.comp_hasDerivAt t ((hpath t ht).2.sub_const a)
    exact hbackward _ (hKW q hq) z hz

end Hilbert16.SeparatrixGap
