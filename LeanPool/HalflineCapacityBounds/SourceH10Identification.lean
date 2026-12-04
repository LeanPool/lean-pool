/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.WeakDerivativeGraphConverse

/-! The source's conventional H¹₀ domain, as the closure of C_c^∞(0,∞)
in the state/CLASSICAL-DERIVATIVE L² graph norm. This definition contains
neither a maximal weak-domain condition nor the weighted Dirichlet graph.
The unchanged compact-C¹ weighted graph is identified with the finite-coordinate
part of this conventional smooth Sobolev closure below. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ComplexConjugate ContDiff
namespace CXS6105f.DirichletCore

/-- An ambient half-line L² pair for an orbital and its weak derivative. -/
abbrev SobolevGraphPoint := HL2 × HL2

/-- Literal smooth positive-interior core, with actual classical derivative.
Product L² topology is the Sobolev graph topology (equivalently the usual H¹ norm).
Every compact support inside the positive half-line fits in such an interval. -/
def compactSmoothSobolevCore : Set SobolevGraphPoint := {p | ∃ a b : ℝ,
  0 < a ∧ a ≤ b ∧ ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
    (∀ x, x ∉ Ioo a b → f x = 0) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.1 x = f x) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.2 x = deriv f x)}

/-- Literal C_c^∞(0,∞), with the compact support itself inside the open half-line. -/
def literalCompactSmoothSobolevCore : Set SobolevGraphPoint := {p | ∃ f : ℝ → ℂ,
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0 : ℝ) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.1 x = f x) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.2 x = deriv f x)}

/-- The interval presentation represents ALL literal compact interior supports. -/
theorem compactSmoothSobolevCore_eq_literal :
    compactSmoothSobolevCore = literalCompactSmoothSobolevCore := by
  ext p
  constructor
  · rintro ⟨a,b,ha,hab,f,hf,hz,h0,h1⟩
    have hs : Function.support f ⊆ Icc a b := support_subset_closed_interval hz
    have hts : tsupport f ⊆ Icc a b := closure_minimal hs isClosed_Icc
    exact ⟨f,hf,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
      fun x hx => ha.trans_le (hts hx).1,h0,h1⟩
  · rintro ⟨f,hf,hc,hpos,h0,h1⟩
    by_cases hs : (tsupport f).Nonempty
    · obtain ⟨a,ha,hmin⟩ := hc.isCompact.exists_isMinOn hs continuous_id.continuousOn
      obtain ⟨b,hb,hmax⟩ := hc.isCompact.exists_isMaxOn hs continuous_id.continuousOn
      have ha0 : 0 < a := hpos ha
      have hab : a ≤ b := hmin hb
      refine ⟨a/2,b+1,by linarith,by linarith,f,hf,?_,h0,h1⟩
      intro x hx
      apply Function.notMem_support.mp
      intro hn
      have hxt := subset_tsupport f hn
      have hl : a ≤ x := hmin hxt
      have hr : x ≤ b := hmax hxt
      exact hx ⟨by linarith,by linarith⟩
    · refine ⟨1,1,by norm_num,le_rfl,f,hf,?_,h0,h1⟩
      intro x hx
      apply Function.notMem_support.mp
      intro hn
      exact hs ⟨x,subset_tsupport f hn⟩

/-- Conventional H¹₀ represented together with its L² derivative; defined by
completion of the genuine smooth compact core, not by a weak-domain equation. -/
def H10Graph : Set SobolevGraphPoint := closure compactSmoothSobolevCore

theorem H10Graph_eq_literal_smooth_closure :
    H10Graph = closure literalCompactSmoothSobolevCore := by
  rw [H10Graph,compactSmoothSobolevCore_eq_literal]

/-- The comparable unweighted compact-C¹ core, keeping the saved regularity. -/
def compactC1SobolevCore : Set SobolevGraphPoint := {p | ∃ a b : ℝ,
  0 < a ∧ a ≤ b ∧ ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ Continuous (deriv f) ∧
    (∀ x, x ∉ Ioo a b → f x = 0) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.1 x = f x) ∧
    (∀ᵐ x ∂HalflineGround.halfline, p.2 x = deriv f x)}

lemma compactSmoothSobolevCore_subset_C1 :
    compactSmoothSobolevCore ⊆ compactC1SobolevCore := by
  rintro p ⟨a,b,ha,hab,f,hf,hz,h0,h1⟩
  exact ⟨a,b,ha,hab,f,hf.differentiable (by simp),hf.continuous_deriv (by simp),hz,h0,h1⟩

lemma zeroExtend_ae_of_core_rep {F : HL2} {f : ℝ → ℂ}
    (he : ∀ᵐ x ∂HalflineGround.halfline, F x = f x)
    (hz : ∀ x, x ≤ 0 → f x = 0) : zeroExtend F =ᵐ[volume] f := by
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), F x = f x at he
  rw [ae_restrict_iff' measurableSet_Ioi] at he
  filter_upwards [he] with x hx
  by_cases hp : x ∈ Ioi (0 : ℝ)
  · simpa only [zeroExtend, indicator_of_mem hp] using hx hp
  · simp only [zeroExtend, indicator_of_notMem hp]
    exact (hz x (le_of_not_gt hp)).symm

/-- A compact positive C¹ function and its actual classical derivative obey the
full-line weak identity, derived from already proved classical integration by parts. -/
lemma compactC1_fullLineWeakDerivative (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) : FullLineWeakDerivative f (deriv f) := by
  obtain ⟨g,hg,hgc,h0,h1,h2⟩ := smooth_core_has_graph_point a b ha hab f hf hdf hz
  have hz0 : ∀ x, x ≤ 0 → f x = 0 := by
    intro x hx
    apply hz x
    intro hi
    linarith [hi.1]
  have hdz := derivative_zero_outside_interval (fun x => (hf x).hasDerivAt) hz
  have hd0 : ∀ x, x ≤ 0 → deriv f x = 0 := by
    intro x hx
    apply hdz x
    intro hi
    linarith [hi.1]
  exact (graph_zeroExtend_fullLineWeakDerivative hgc).congr_ae
    (zeroExtend_ae_of_core_rep h0 hz0) (zeroExtend_ae_of_core_rep h2 hd0)

/-- SAME-kernel mollification proves density in the genuine smooth Sobolev core.
No coordinate integrability is needed for this unweighted statement. -/
theorem compact_weak_pair_mem_H10Graph
    {U V : ℝ → ℂ} (hU : MemLp U 2 volume) (hV : MemLp V 2 volume)
    (hweak : FullLineWeakDerivative U V)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ x, x ∉ Ioo a b → U x = 0) :
    (fullLineRestrictLp (hU.toLp U), fullLineRestrictLp (hV.toLp V)) ∈ H10Graph := by
  let c : ℝ := a/2
  have hc : 0 < c := by dsimp [c]; linarith
  let φ : ℕ → ContDiffBump (0 : ℝ) := smallBump c hc
  let f : ℕ → ℝ → ℂ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] U
  let d : ℕ → ℝ → ℂ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] V
  have hf (n : ℕ) : MemLp (f n) 2 volume := bump_convolution_memLp_fun (φ n) hU
  have hd (n : ℕ) : MemLp (d n) 2 volume := bump_convolution_memLp_fun (φ n) hV
  have ht := fullLineRestrictLp_tendsto
    (bumpMollifiedL2Fun_tendsto φ (smallBump_rOut_tendsto c hc) hU)
  have hdt := fullLineRestrictLp_tendsto
    (bumpMollifiedL2Fun_tendsto φ (smallBump_rOut_tendsto c hc) hV)
  apply isClosed_closure.mem_of_tendsto (ht.prodMk_nhds hdt)
  apply Eventually.of_forall
  intro n
  apply subset_closure
  have he : (φ n).rOut ≤ a/2 := smallBump_rOut_le c hc n
  have hep : 0 < (φ n).rOut := smallBump_rOut_pos c hc n
  refine ⟨a-(φ n).rOut,b+(φ n).rOut,by linarith,by linarith,f n,
    weak_derivative_convolution_smooth (hU.locallyIntegrable (by norm_num))
      ((φ n).normed volume) (φ n).hasCompactSupport_normed (φ n).contDiff_normed,
    convolution_zero_outside_interval U ((φ n).normed volume) a b (φ n).rOut
      (smallBump_normed_zero_outside c hc n) hz,?_,?_⟩
  · exact (fullLineRestrictLp_coeFn ((hf n).toLp (f n))).trans
      (ae_restrict_of_ae (MemLp.coeFn_toLp (hf n)))
  · filter_upwards [fullLineRestrictLp_coeFn ((hd n).toLp (d n)),
      ae_restrict_of_ae (MemLp.coeFn_toLp (hd n))] with x hx hy
    exact hx.trans (hy.trans (weak_derivative_hasDerivAt_convolution
      (hU.locallyIntegrable (by norm_num)) hweak ((φ n).normed volume)
      (φ n).hasCompactSupport_normed (φ n).contDiff_normed x).deriv.symm)

/-- Every literal compact-C¹ pair is in the C∞ Sobolev closure. The derivative
approximant is proved to be the classical derivative of the same mollified state. -/
theorem compactC1SobolevCore_subset_H10Graph : compactC1SobolevCore ⊆ H10Graph := by
  rintro p ⟨a,b,ha,hab,f,hf,hdf,hz,h0,h1⟩
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (support_subset_closed_interval hz)
  have hF : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hD : MemLp (deriv f) 2 volume := hdf.memLp_of_hasCompactSupport hs.deriv
  have h := compact_weak_pair_mem_H10Graph hF hD
    (compactC1_fullLineWeakDerivative a b ha hab f hf hdf hz) a b ha hab hz
  have he0 : fullLineRestrictLp (hF.toLp f) = p.1 := by
    apply Lp.ext
    exact ((fullLineRestrictLp_coeFn _).trans
      (ae_restrict_of_ae (MemLp.coeFn_toLp hF))).trans (EventuallyEq.symm h0)
  have he1 : fullLineRestrictLp (hD.toLp (deriv f)) = p.2 := by
    apply Lp.ext
    exact ((fullLineRestrictLp_coeFn _).trans
      (ae_restrict_of_ae (MemLp.coeFn_toLp hD))).trans (EventuallyEq.symm h1)
  simpa only [he0,he1] using h

/-- The conventional smooth closure equals the literal compact-C¹ graph closure;
this is a density theorem, not a definitional identification. -/
theorem H10Graph_eq_C1_closure : H10Graph = closure compactC1SobolevCore := by
  apply le_antisymm
  · exact closure_mono compactSmoothSobolevCore_subset_C1
  · exact closure_minimal compactC1SobolevCore_subset_H10Graph isClosed_closure

/-- Forgetting the coordinate component sends the UNCHANGED weighted graph
into the genuine smooth H¹₀ state/derivative graph. -/
theorem dirichletGraph_mem_H10Graph {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    (g.1,g.2.2) ∈ H10Graph := by
  have hc : IsClosed {g : GraphPoint | (g.1,g.2.2) ∈ H10Graph} :=
    isClosed_closure.preimage (continuous_fst.prodMk continuous_snd.snd)
  apply closure_minimal (s := smoothCoreGraph) (t := {g : GraphPoint | (g.1,g.2.2) ∈ H10Graph})
    ?_ hc hg
  rintro p ⟨a,b,ha,hab,f,hf,hdf,hz,h0,h1,h2⟩
  exact compactC1SobolevCore_subset_H10Graph ⟨a,b,ha,hab,f,hf,hdf,hz,h0,h2⟩

/-- Continuous L² pairings pass classical compact-core IBP to the conventional
smooth H¹₀ graph. Tests may cross zero: the boundary condition is retained. -/
theorem H10Graph_weak_derivative_compact_test {p : SobolevGraphPoint} (hp : p ∈ H10Graph)
    (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hcφ : HasCompactSupport φ) :
    (∫ x, p.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, p.1 x * deriv φ x ∂HalflineGround.halfline) := by
  obtain ⟨ht,hdt⟩ := compact_c1_test_memLp φ hφ hdφ hcφ
  let t : HL2 := (memLp_conjugate ht).toLp (fun x => conj (φ x))
  let dt : HL2 := (memLp_conjugate hdt).toLp (fun x => conj (deriv φ x))
  have hc : IsClosed {p : SobolevGraphPoint | inner ℂ t p.2 = -(inner ℂ dt p.1)} :=
    isClosed_eq (continuous_const.inner continuous_snd)
      ((continuous_const.inner continuous_fst).neg)
  have hcore : compactSmoothSobolevCore ⊆
      {p : SobolevGraphPoint | inner ℂ t p.2 = -(inner ℂ dt p.1)} := by
    rintro p ⟨a,b,ha,hab,f,hf,hz,h0,h1⟩
    change inner ℂ t p.2 = -(inner ℂ dt p.1)
    rw [l2_inner_conjugate_test p.2 φ ht,l2_inner_conjugate_test p.1 (deriv φ) hdt]
    rw [integral_congr_ae (h1.mono fun x hx => congrArg (fun z : ℂ => z*φ x) hx),
      integral_congr_ae (h0.mono fun x hx => congrArg (fun z : ℂ => z*deriv φ x) hx)]
    exact compact_state_integration_by_parts a b ha hab f φ
      (hf.differentiable (by simp)) (hf.continuous_deriv (by simp)) hz hφ hdφ
  have h := closure_minimal hcore hc hp
  change inner ℂ t p.2 = -(inner ℂ dt p.1) at h
  rwa [l2_inner_conjugate_test p.2 φ ht,l2_inner_conjugate_test p.1 (deriv φ) hdt] at h

/-- Genuine full-line weak derivative of a conventional smooth-core H¹₀ state.
Derived from closure, not used in the definition of H10Graph. -/
theorem H10Graph_zeroExtend_fullLineWeakDerivative {p : SobolevGraphPoint}
    (hp : p ∈ H10Graph) : FullLineWeakDerivative (zeroExtend p.1) (zeroExtend p.2) := by
  intro φ hφ hdφ hcφ
  have hφc : Differentiable ℝ (fun x => (φ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hφ
  have hderiv : deriv (fun x => (φ x : ℂ)) = fun x => ((deriv φ : ℝ → ℝ) x : ℂ) := by
    funext x
    simpa only [Complex.ofRealCLM_apply] using ((hφ x).hasDerivAt.ofReal_comp).deriv
  have hdφc : Continuous (deriv (fun x => (φ x : ℂ))) := by
    rw [hderiv]
    exact Complex.continuous_ofReal.comp hdφ
  have hcφc : HasCompactSupport (fun x => (φ x : ℂ)) :=
    hcφ.comp_left (show Complex.ofReal 0 = 0 from rfl)
  obtain ⟨ht,hdt⟩ := compact_c1_test_memLp (fun x => (φ x : ℂ)) hφc hdφc hcφc
  have hi0 := zeroExtend_integrable_mul_test p.2 (fun x => (φ x : ℂ)) ht
  have hi1 := zeroExtend_integrable_mul_test p.1 (deriv (fun x => (φ x : ℂ))) hdt
  have he : (∫ x, zeroExtend p.2 x * (φ x : ℂ)) =
      -(∫ x, zeroExtend p.1 x * deriv (fun x => (φ x : ℂ)) x) := by
    rw [zeroExtend_integral_mul_test,zeroExtend_integral_mul_test]
    exact H10Graph_weak_derivative_compact_test hp _ hφc hdφc hcφc
  simpa only [hderiv,Complex.real_smul,mul_comm] using And.intro hi0 (And.intro hi1 he)

/-- Exact identification of the unchanged weighted C¹ graph with the source's
conventional H¹₀ domain and a finite literal coordinate-weighted L² component. -/
theorem dirichletGraph_iff_H10Graph_weighted (g : GraphPoint) :
    g ∈ dirichletGraph ↔ (g.1,g.2.2) ∈ H10Graph ∧
      (∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • g.1 x) := by
  constructor
  · intro hg
    exact ⟨dirichletGraph_mem_H10Graph hg,graph_weighted_component hg⟩
  · rintro ⟨hp,hw⟩
    have hweak := (H10Graph_zeroExtend_fullLineWeakDerivative hp).congr_ae
      (EventuallyEq.refl _ _) (zeroExtendLp_coeFn g.2.2).symm
    have h := zeroExtend_weak_derivative_mem_dirichletGraph g.1 g.2.1
      (zeroExtendLp g.2.2) hw hweak
    simpa only [fullLineRestrict_zeroExtend] using h

/-- The source domain "H¹₀ and xF∈L²", with derivative D fixed, is exactly
existence of a coordinate component in the saved weighted graph. -/
theorem source_form_pair_domain_iff (F D : HL2) :
    (∃ W : HL2, (F,W,D) ∈ dirichletGraph) ↔
      (F,D) ∈ H10Graph ∧ MemLp (fun x => x • F x) 2 HalflineGround.halfline := by
  constructor
  · rintro ⟨W,hg⟩
    obtain ⟨hp,hw⟩ := (dirichletGraph_iff_H10Graph_weighted (F,W,D)).mp hg
    exact ⟨hp,(Lp.memLp W).ae_eq hw⟩
  · rintro ⟨hp,hw⟩
    refine ⟨hw.toLp (fun x => x • F x),?_⟩
    exact (dirichletGraph_iff_H10Graph_weighted _).mpr ⟨hp,MemLp.coeFn_toLp hw⟩

end CXS6105f.DirichletCore
