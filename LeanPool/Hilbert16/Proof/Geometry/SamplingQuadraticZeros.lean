/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BandSampling
public import LeanPool.Hilbert16.Proof.Analysis.PositiveSquareZero

/-! Quadratic sample zeros in every regular edge coordinate, source §2.3 line 227.
DAG node `G04Q_EdgeQuadraticZeros`. -/

@[expose] public section

namespace Hilbert16.SamplingData
open Set
open scoped Topology ContDiff

private theorem regular_curve_has_nonzero_coordinate_derivative
    (γ : ℝ → ℝ × ℝ) (t₀ : ℝ)
    (dx : HasDerivAt (fun t ↦ (γ t).1) (deriv (fun t ↦ (γ t).1) t₀) t₀)
    (dy : HasDerivAt (fun t ↦ (γ t).2) (deriv (fun t ↦ (γ t).2) t₀) t₀)
    (hregular : deriv γ t₀ ≠ 0) :
    ¬ (deriv (fun t ↦ (γ t).1) t₀ = 0 ∧ deriv (fun t ↦ (γ t).2) t₀ = 0) := by
  rintro ⟨hx0, hy0⟩
  apply hregular
  have hd := (dx.prodMk dy).deriv
  change deriv γ t₀ = _ at hd
  rw [hx0, hy0] at hd
  exact hd

private theorem concentration_formula (s : ℕ) (p : ℝ × ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) (Z s) =
      (ChebyshevData.A s p ^ 2 + (∏ i : Fin s, (p.2 - d s i)) ^ 2) *
        (ChebyshevData.B s p ^ 2 + (∏ i : Fin (s + 1), (p.2 - e s i)) ^ 2) *
          (ChebyshevData.C p ^ 2 + p.1 ^ 2) := by
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then p.1 else p.2
  have heval (P : Polynomial ℝ) (i : Fin 2) :
      MvPolynomial.eval v (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval (v i) := by
    have he : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℝ := by
      ext r
      simp
    rw [Polynomial.hom_eval₂, he, MvPolynomial.eval_X]
    rfl
  have hqeval : MvPolynomial.eval v (qPolynomial s) = ChebyshevData.q s p.1 := by
    simp [qPolynomial, heval, v, ChebyshevData.q, ChebyshevData.f,
      div_eq_mul_inv, mul_comm]
  change MvPolynomial.eval v (Z s) = _
  simp [Z, PerturbationFamily.concentrationPolynomial, APolynomial, BPolynomial,
    CPolynomial, heightProductA, heightProductB, hqeval, heval, v,
    ChebyshevData.A, ChebyshevData.B, ChebyshevData.C, ChebyshevData.H]

/-- The source concentration polynomial has a positive quadratic zero in every regular
C² parameter at every sample. Source: §2.3 line 227.

Proof: use bandSampling to find the unique active factor on E and its strictly negative
inactive factors. At an A sample y=d_i, the restriction of Z to the edge is g²h with
g(t)=∏j(γ(t).2-d_j) and h=(B²+U_B²)(C²+x²) evaluated on γ. The latter is positive
at the sample. The d_j are distinct, so the derivative of the height product at d_i
is ∏j≠i(d_i-d_j)≠0. Differentiate A∘γ=0 to obtain q'(x)x'+2y*y'=0. Here q'(x)≠0
by the row theorem. If y'=0 then x'=0, contradicting deriv γ≠0. Thus g'≠0.
For B use g(t)=∏j(γ(t).2-e_j), h=(A²+U_A²)(C²+x²), and the tangent identity
q'(x)x'+H'(y)y'=0. The same argument gives y'≠0, and distinct e_j gives g'≠0.
For C the sample is (0,c₀); the identity C∘γ=0 gives y'=0, hence x'≠0. Take
g(t)=γ(t).1 and h=(A²+U_A²)(B²+U_B²), which is positive at the sample.

In all three cases g and h are C² on U because they are polynomial expressions in γ.
Apply positiveSquareZero to g,h,t₀,U. On U its squared product equals the restriction
of Z, so values and first and second derivatives agree at t₀ by neighborhood equality,
and the punctured quotient limits agree. The radius lies inside U; transfer the two
bounds there. Take c=g'(t₀)²h(t₀)>0. This proves the full statement, including arbitrary
orientation and both samples of a two-sample B edge, without assuming a global inverse
for γ or choosing new geometric objects. The tangent argument is the chain-rule
expansion of the regular-coordinate argument already given in G04_EdgeSamples steps 5–7.
-/
theorem samplingQuadraticZeros (s : ℕ) (hs : 2 ≤ s)
    (E : Set (ℝ × ℝ)) (hE : E ∈ openEdges s)
    (γ : ℝ → ℝ × ℝ) (t₀ : ℝ) (U : Set ℝ)
    (hU : IsOpen U) (ht : t₀ ∈ U) (hγ : ContDiffOn ℝ 2 γ U)
    (hmap : MapsTo γ U E) (hsample : γ t₀ ∈ edgeSamples s E)
    (hregular : deriv γ t₀ ≠ 0) :
    let z : ℝ → ℝ := fun t ↦
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (γ t).1 else (γ t).2) (Z s)
    ∃ c : ℝ, 0 < c ∧ z t₀ = 0 ∧ deriv z t₀ = 0 ∧
      deriv (deriv z) t₀ = 2 * c ∧
      Filter.Tendsto (fun t ↦ z t / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 c) ∧
      ∃ η : ℝ, 0 < η ∧ Ioo (t₀ - η) (t₀ + η) ⊆ U ∧
        ∀ t, |t - t₀| < η →
          c / 2 * (t - t₀) ^ 2 ≤ z t ∧ z t ≤ 2 * c * (t - t₀) ^ 2 := by
  classical
  -- Transfer the scalar square-zero conclusion through equality on the open edge chart.
  let z : ℝ → ℝ := fun t ↦
    MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (γ t).1 else (γ t).2) (Z s)
  change ∃ c : ℝ, 0 < c ∧ z t₀ = 0 ∧ deriv z t₀ = 0 ∧
    deriv (deriv z) t₀ = 2 * c ∧ _
  have finish (g h : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U)
      (hg0 : g t₀ = 0) (hgd : deriv g t₀ ≠ 0) (hh0 : 0 < h t₀)
      (heq : ∀ t ∈ U, z t = (g t) ^ 2 * h t) :
      ∃ c : ℝ, 0 < c ∧ z t₀ = 0 ∧ deriv z t₀ = 0 ∧
        deriv (deriv z) t₀ = 2 * c ∧
        Filter.Tendsto (fun t ↦ z t / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 c) ∧
        ∃ η : ℝ, 0 < η ∧ Ioo (t₀ - η) (t₀ + η) ⊆ U ∧
          ∀ t, |t - t₀| < η →
            c / 2 * (t - t₀) ^ 2 ≤ z t ∧ z t ≤ 2 * c * (t - t₀) ^ 2 := by
    obtain ⟨hc, hz, hd, hdd, _, hlim, η, hη, hηU, hb⟩ :=
      (positiveSquareZero g h t₀ U hU ht hg hh hg0 hgd hh0).1
    have hevent : z =ᶠ[𝓝 t₀] (fun t ↦ (g t) ^ 2 * h t) := by
      filter_upwards [hU.mem_nhds ht] with t ht using heq t ht
    refine ⟨_, hc, (heq t₀ ht).trans hz, hevent.deriv_eq.trans hd,
      hevent.deriv.deriv_eq.trans hdd, ?_, η, hη, hηU, ?_⟩
    · apply hlim.congr'
      filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with t he
      rw [he]
    · intro t hnear
      have htu : t ∈ U := hηU (by
        obtain ⟨hl, hr⟩ := abs_lt.mp hnear
        constructor <;> linarith)
      rw [heq t htu]
      exact ⟨(hb t hnear).1, (hb t hnear).2.1⟩
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let y : ℝ → ℝ := fun t ↦ (γ t).2
  let a : ℝ → ℝ := fun t ↦ ChebyshevData.A s (γ t)
  let b : ℝ → ℝ := fun t ↦ ChebyshevData.B s (γ t)
  let c : ℝ → ℝ := fun t ↦ ChebyshevData.C (γ t)
  let ua : ℝ → ℝ := fun t ↦ ∏ i : Fin s, (y t - d s i)
  let ub : ℝ → ℝ := fun t ↦ ∏ i : Fin (s + 1), (y t - e s i)
  have hx : ContDiffOn ℝ 2 x U := hγ.fst
  have hy : ContDiffOn ℝ 2 y U := hγ.snd
  have hq : ContDiff ℝ 2 (ChebyshevData.q s) :=
    (((ChebyshevData.T s).contDiff_aeval (𝕜 := ℝ) 2).div_const 2).pow 2
  have hH : ContDiff ℝ 2 (ChebyshevData.H s) :=
    (contDiff_id.pow 2).add (contDiff_const.mul
      ((ChebyshevData.R s).contDiff_aeval (𝕜 := ℝ) 2))
  have ha : ContDiffOn ℝ 2 a U :=
    ((hq.comp_contDiffOn hx).add (hy.pow 2)).sub contDiffOn_const
  have hb : ContDiffOn ℝ 2 b U :=
    ((hq.comp_contDiffOn hx).add (hH.comp_contDiffOn hy)).sub contDiffOn_const
  have hc : ContDiffOn ℝ 2 c U := contDiffOn_const.sub hy
  have hua : ContDiffOn ℝ 2 ua U :=
    contDiffOn_prod (fun _ _ ↦ hy.sub contDiffOn_const)
  have hub : ContDiffOn ℝ 2 ub U :=
    contDiffOn_prod (fun _ _ ↦ hy.sub contDiffOn_const)
  have dx : HasDerivAt x (deriv x t₀) t₀ :=
    (hx.differentiableOn (by decide) t₀ ht |>.differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have dy : HasDerivAt y (deriv y t₀) t₀ :=
    (hy.differentiableOn (by decide) t₀ ht |>.differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have dqx : HasDerivAt (fun t ↦ ChebyshevData.q s (x t))
      (deriv (ChebyshevData.q s) (x t₀) * deriv x t₀) t₀ :=
    ((hq.differentiable (by decide)).differentiableAt.hasDerivAt).comp t₀ dx
  have dHy : HasDerivAt (fun t ↦ ChebyshevData.H s (y t))
      (deriv (ChebyshevData.H s) (y t₀) * deriv y t₀) t₀ :=
    ((hH.differentiable (by decide)).differentiableAt.hasDerivAt).comp t₀ dy
  have hxy := regular_curve_has_nonzero_coordinate_derivative γ t₀ dx dy hregular
  have hzformula (t : ℝ) :
      z t = (a t ^ 2 + ua t ^ 2) * (b t ^ 2 + ub t ^ 2) * (c t ^ 2 + x t ^ 2) :=
    concentration_formula s (γ t)
  have bands := bandSampling s hs
  obtain ⟨F, hF, _⟩ := bands.unique_component E hE
  have hactive (t : ℝ) (ht : t ∈ U) : componentValue s F (γ t) = 0 :=
    hF.2.2 (hmap ht)
  rcases hsample.2 with (hsa | hsb) | hsc
  · obtain ⟨⟨i, hi⟩, hai⟩ := hsa
    have hsign := bands.a_sample_signs (γ t₀) ⟨⟨i, hi⟩, hai⟩
    have hact : ∀ t ∈ U, a t = 0 := by
      cases F with
      | A => exact hactive
      | B => exact False.elim ((ne_of_lt hsign.2.1) (hactive t₀ ht))
      | C => exact False.elim ((ne_of_lt hsign.2.2) (hactive t₀ ht))
    have hqne : deriv (ChebyshevData.q s) (x t₀) ≠ 0 :=
      ((bands.a_rows i).2.2 (x t₀) (by simpa only [← hi] using hai)).2
    have hda : deriv a t₀ = 0 := by
      have heq : a =ᶠ[𝓝 t₀] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds ht] with t ht using hact t ht
      simpa only [deriv_const] using heq.deriv_eq
    have hyne : deriv y t₀ ≠ 0 := by
      intro hy0
      have hd := ((dqx.add (dy.pow 2)).sub_const 1).deriv
      change deriv a t₀ = _ at hd
      rw [hda, hy0] at hd
      simp only [mul_zero, add_zero] at hd
      exact hxy ⟨(mul_eq_zero.mp hd.symm).resolve_left hqne, hy0⟩
    -- Isolate the selected linear factor; the remaining height product is nonzero.
    let r : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase i, (y t - d s j)
    have hr : ContDiffOn ℝ 2 r U :=
      contDiffOn_prod (fun _ _ ↦ hy.sub contDiffOn_const)
    have hr0 : r t₀ ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      rw [show y t₀ = d s i from hi]
      exact fun he ↦ (Finset.mem_erase.mp hj).1 ((bands.distinct_heights.1 he).symm)
    have huaf (t : ℝ) : ua t = (y t - d s i) * r t :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    refine finish (fun t ↦ y t - d s i)
      (fun t ↦ r t ^ 2 * (b t ^ 2 + ub t ^ 2) * (c t ^ 2 + x t ^ 2))
      (hy.sub contDiffOn_const)
      (((hr.pow 2).mul ((hb.pow 2).add (hub.pow 2))).mul ((hc.pow 2).add (hx.pow 2))) ?_ ?_ ?_ ?_
    · exact sub_eq_zero.mpr hi
    · simpa only [(dy.sub_const (d s i)).deriv] using hyne
    · exact mul_pos (mul_pos (sq_pos_of_ne_zero hr0)
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.1)) (sq_nonneg _)))
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.2)) (sq_nonneg _))
    · intro t ht
      rw [hzformula, hact t ht, huaf]
      ring
  · obtain ⟨⟨i, hi⟩, hbi⟩ := hsb
    have hsign := bands.b_sample_signs (γ t₀) ⟨⟨i, hi⟩, hbi⟩
    have hact : ∀ t ∈ U, b t = 0 := by
      cases F with
      | A => exact False.elim ((ne_of_lt hsign.2.1) (hactive t₀ ht))
      | B => exact hactive
      | C => exact False.elim ((ne_of_lt hsign.2.2) (hactive t₀ ht))
    have hqne : deriv (ChebyshevData.q s) (x t₀) ≠ 0 :=
      ((bands.b_rows i).2.2 (x t₀) (by simpa only [← hi] using hbi)).2
    have hdb : deriv b t₀ = 0 := by
      have heq : b =ᶠ[𝓝 t₀] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds ht] with t ht using hact t ht
      simpa only [deriv_const] using heq.deriv_eq
    have hyne : deriv y t₀ ≠ 0 := by
      intro hy0
      have hd := ((dqx.add dHy).sub_const 1).deriv
      change deriv b t₀ = _ at hd
      rw [hdb, hy0] at hd
      simp only [mul_zero, add_zero] at hd
      exact hxy ⟨(mul_eq_zero.mp hd.symm).resolve_left hqne, hy0⟩
    -- Isolate the selected linear factor; the remaining height product is nonzero.
    let r : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase i, (y t - e s j)
    have hr : ContDiffOn ℝ 2 r U :=
      contDiffOn_prod (fun _ _ ↦ hy.sub contDiffOn_const)
    have hr0 : r t₀ ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      rw [show y t₀ = e s i from hi]
      exact fun he ↦ (Finset.mem_erase.mp hj).1 ((bands.distinct_heights.2.1 he).symm)
    have hubf (t : ℝ) : ub t = (y t - e s i) * r t :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    refine finish (fun t ↦ y t - e s i)
      (fun t ↦ r t ^ 2 * (a t ^ 2 + ua t ^ 2) * (c t ^ 2 + x t ^ 2))
      (hy.sub contDiffOn_const)
      (((hr.pow 2).mul ((ha.pow 2).add (hua.pow 2))).mul ((hc.pow 2).add (hx.pow 2))) ?_ ?_ ?_ ?_
    · exact sub_eq_zero.mpr hi
    · simpa only [(dy.sub_const (e s i)).deriv] using hyne
    · exact mul_pos (mul_pos (sq_pos_of_ne_zero hr0)
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.1)) (sq_nonneg _)))
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.2)) (sq_nonneg _))
    · intro t ht
      rw [hzformula, hact t ht, hubf]
      ring
  · have hsign := bands.c_sample_signs (γ t₀) hsc
    have hact : ∀ t ∈ U, c t = 0 := by
      cases F with
      | A => exact False.elim ((ne_of_lt hsign.2.1) (hactive t₀ ht))
      | B => exact False.elim ((ne_of_lt hsign.2.2) (hactive t₀ ht))
      | C => exact hactive
    have hdc : deriv c t₀ = 0 := by
      have heq : c =ᶠ[𝓝 t₀] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds ht] with t ht using hact t ht
      simpa only [deriv_const] using heq.deriv_eq
    have hy0 : deriv y t₀ = 0 := by
      have hd := (dy.const_sub ChebyshevData.bottomLevel).deriv
      change deriv c t₀ = _ at hd
      rw [hdc] at hd
      linarith
    refine finish x (fun t ↦ (a t ^ 2 + ua t ^ 2) * (b t ^ 2 + ub t ^ 2)) hx
      (((ha.pow 2).add (hua.pow 2)).mul ((hb.pow 2).add (hub.pow 2))) ?_ ?_ ?_ ?_
    · exact congrArg Prod.fst (show γ t₀ = (0, ChebyshevData.bottomLevel) from hsc)
    · exact fun hx0 ↦ hxy ⟨hx0, hy0⟩
    · exact mul_pos
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.1)) (sq_nonneg _))
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt hsign.2.2)) (sq_nonneg _))
    · intro t ht
      rw [hzformula, hact t ht]
      ring

end Hilbert16.SamplingData
