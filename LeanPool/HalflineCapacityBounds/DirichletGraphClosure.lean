/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletIntervalUncertainty
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-! The actual positive-half-line C1 Dirichlet graph and its L2 closure.
No identification with a physical weak-derivative/Fourier form is assumed. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore
/-- Complex L² for Lebesgue measure restricted to the positive half-line. -/
abbrev HL2 := Lp ℂ 2 HalflineGround.halfline
/-- An ambient triple of L² values for an orbital, its position multiple, and its derivative. -/
abbrev GraphPoint := HL2 × HL2 × HL2

lemma l2_norm_squared (F : HL2) :
    ‖F‖^2 = ∫ x, ‖F x‖^2 ∂HalflineGround.halfline := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) F, L2.inner_def (𝕜 := ℂ),
    ← integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) F F)]
  simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.re (((‖F x‖ : ℝ) : ℂ)^2) = ‖F x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Actual L2 representatives: state, coordinate-weighted state, classical
 derivative. C1 functions vanish outside a compact interval inside (0,∞). -/
def smoothCoreGraph : Set GraphPoint := {g | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
  ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ Continuous (deriv f) ∧
    (∀ x, x ∉ Ioo a b → f x = 0) ∧
    (∀ᵐ x ∂HalflineGround.halfline, g.1 x = f x) ∧
    (∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • f x) ∧
    (∀ᵐ x ∂HalflineGround.halfline, g.2.2 x = deriv f x)}

/-- Weighted L2 graph closure of the literal smooth Dirichlet core. -/
def dirichletGraph : Set GraphPoint := closure smoothCoreGraph


/-- Each literal C1 compact-core function and its actual derivative and
 coordinate-weighted function are genuinely square-integrable. -/
theorem smooth_core_memLp (a b : ℝ) (_ha : 0 < a) (_hab : a ≤ b)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) :
    MemLp f 2 HalflineGround.halfline ∧
    MemLp (fun x => x • f x) 2 HalflineGround.halfline ∧
    MemLp (deriv f) 2 HalflineGround.halfline := by
  have hc := hf.continuous
  let : IsFiniteMeasureOnCompacts HalflineGround.halfline := by
    unfold HalflineGround.halfline
    infer_instance
  have hsup := support_subset_closed_interval hz
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup
  have hwsup : Function.support (fun x => x • f x) ⊆ Icc a b := by
    intro x hx
    by_contra hn
    apply hx
    change x • f x = 0
    rw [hz x (fun hi => hn ⟨hi.1.le,hi.2.le⟩), smul_zero]
  have hd := derivative_zero_outside_interval (fun x => (hf x).hasDerivAt) hz
  have hdsup : Function.support (deriv f) ⊆ Icc a b := by
    intro x hx
    by_contra hn
    exact hx (hd x hn)
  exact ⟨hc.memLp_of_hasCompactSupport hcompact,
    (continuous_id.smul hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hwsup),
    hdf.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hdsup)⟩

/-- Nonempty literal smooth core embeds into its closure with actual L2
 representatives; integrability is derived, not a new input requirement. -/
theorem smooth_core_has_graph_point (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hz : ∀ x, x ∉ Ioo a b → f x = 0) :
    ∃ g : GraphPoint, g ∈ smoothCoreGraph ∧ g ∈ dirichletGraph ∧
      (∀ᵐ x ∂HalflineGround.halfline, g.1 x = f x) ∧
      (∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • f x) ∧
      (∀ᵐ x ∂HalflineGround.halfline, g.2.2 x = deriv f x) := by
  obtain ⟨h0,h1,h2⟩ := smooth_core_memLp a b ha hab f hf hdf hz
  let g : GraphPoint := (h0.toLp f, h1.toLp (fun x => x • f x), h2.toLp (deriv f))
  have hg : g ∈ smoothCoreGraph := ⟨a,b,ha,hab,f,hf,hdf,hz,
    MemLp.coeFn_toLp h0, MemLp.coeFn_toLp h1, MemLp.coeFn_toLp h2⟩
  exact ⟨g,hg,subset_closure hg,MemLp.coeFn_toLp h0,
    MemLp.coeFn_toLp h1,MemLp.coeFn_toLp h2⟩

lemma core_oscillator_lower_bound {g : GraphPoint} (hg : g ∈ smoothCoreGraph)
    (k : ℝ) : 3*k*‖g.1‖^2 ≤ ‖g.2.2‖^2+k^2*‖g.2.1‖^2 := by
  obtain ⟨a,b,ha,hab,f,hf,hdf,hz,h0,h1,h2⟩ := hg
  have hc : Continuous f := hf.continuous
  have hdz := derivative_zero_outside_interval (fun x => (hf x).hasDerivAt) hz
  have hzf : ∀ x, x ∉ Icc a b → f x = 0 :=
    fun x hx => hz x (fun hi => hx ⟨hi.1.le,hi.2.le⟩)
  have hn : ‖g.1‖^2 = ∫ x in a..b, ‖f x‖^2 := by
    rw [l2_norm_squared]
    have he := integral_congr_ae (h0.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
    rw [he, HalflineGround.halfline]
    exact halfline_integral_eq_interval ha hab _ (fun x hx => by simp [hzf x hx])
  have he : ‖g.2.1‖^2 = ∫ x in a..b, x^2*‖f x‖^2 := by
    rw [l2_norm_squared]
    have hpoint : ∀ᵐ x ∂HalflineGround.halfline,
        ‖g.2.1 x‖^2 = x^2*‖f x‖^2 := by
      filter_upwards [h1] with x hx
      rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hpoint, HalflineGround.halfline]
    exact halfline_integral_eq_interval ha hab _ (fun x hx => by simp [hzf x hx])
  have hq : ‖g.2.2‖^2 = ∫ x in a..b, ‖deriv f x‖^2 := by
    rw [l2_norm_squared]
    have he := integral_congr_ae (h2.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
    rw [he, HalflineGround.halfline]
    exact halfline_integral_eq_interval ha hab _ (fun x hx => by simp [hdz x hx])
  rw [hn,he,hq]
  exact complex_dirichlet_oscillator_lower_bound a b k ha hab f (deriv f)
    (fun x _ => (hf x).hasDerivAt) hdf.continuousOn (hz a (by simp)) (hz b (by simp))

/-- The source ground-state inequality survives actual graph closure because
 all three L2 norms are continuous, including unnormalized approximants. -/
theorem graph_oscillator_lower_bound {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (k : ℝ) : 3*k*‖g.1‖^2 ≤ ‖g.2.2‖^2+k^2*‖g.2.1‖^2 := by
  have hclosed : IsClosed {p : GraphPoint |
      3*k*‖p.1‖^2 ≤ ‖p.2.2‖^2+k^2*‖p.2.1‖^2} :=
    isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
      ((continuous_snd.snd.norm.pow 2).add
        (continuous_const.mul (continuous_snd.fst.norm.pow 2)))
  exact (closure_minimal (fun p hp => core_oscillator_lower_bound hp k) hclosed) hg

/-- Actual normalized graph-closure states obey EQ>=9/4. Positivity of the
 coordinate resource is derived from the all-k oscillator inequality. -/
theorem normalized_graph_resource_product {g : GraphPoint}
    (hg : g ∈ dirichletGraph) (hn : ‖g.1‖ = 1) :
    0 < ‖g.2.1‖^2 ∧ (9 : ℝ)/4 ≤ ‖g.2.1‖^2*‖g.2.2‖^2 := by
  let E := ‖g.2.1‖^2
  let Q := ‖g.2.2‖^2
  have hb : ∀ k : ℝ, 3*k ≤ Q+k^2*E := by
    intro k
    simpa only [hn,one_pow,mul_one] using graph_oscillator_lower_bound hg k
  have hE : 0 < E := by
    by_contra h
    have hz : E = 0 := le_antisymm (le_of_not_gt h) (sq_nonneg _)
    have h := hb (Q+1)
    rw [hz,mul_zero,add_zero] at h
    have hQ : 0 ≤ Q := sq_nonneg _
    nlinarith
  have h := mul_le_mul_of_nonneg_left (hb (3/(2*E))) (by positivity : 0 ≤ 4*E)
  have hl : 4*E*(3*(3/(2*E))) = 18 := by field_simp; norm_num
  have hr : 4*E*(Q+(3/(2*E))^2*E) = 4*E*Q+9 := by field_simp; ring
  rw [hl,hr] at h
  exact ⟨hE, by change (9 : ℝ)/4 ≤ E*Q; nlinarith⟩


lemma core_weighted_component {g : GraphPoint} (hg : g ∈ smoothCoreGraph) :
    ∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • g.1 x := by
  obtain ⟨a,b,ha,hab,f,hf,hdf,hz,h0,h1,h2⟩ := hg
  filter_upwards [h0,h1] with x hx0 hx1
  rw [hx0,hx1]

/-- The weighted component in the graph closure is still literally x*f.
 Derived using common a.e. convergent subsequences of genuine L2 limits. -/
theorem graph_weighted_component {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    ∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • g.1 x := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hg
  have h0 : Tendsto (fun n => (u n).1) atTop (𝓝 g.1) := (continuous_fst.tendsto g).comp ht
  obtain ⟨ns,hns,hlim0⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  have h1 : Tendsto (fun n => (u (ns n)).2.1) atTop (𝓝 g.2.1) :=
    (continuous_snd.fst.tendsto g).comp (ht.comp hns.tendsto_atTop)
  obtain ⟨ms,hms,hlim1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂HalflineGround.halfline, ∀ n, (u n).2.1 x = x • (u n).1 x := by
    rw [ae_all_iff]
    exact fun n => core_weighted_component (hu n)
  filter_upwards [hlim0,hlim1,hae] with x hx0 hx1 hxe
  have hf : Tendsto (fun n => x • (u (ns (ms n))).1 x) atTop (𝓝 (x • g.1 x)) :=
    (hx0.comp hms.tendsto_atTop).const_smul x
  have he : (fun n => (u (ns (ms n))).2.1 x) =
      (fun n => x • (u (ns (ms n))).1 x) := funext (fun n => hxe _)
  rw [he] at hx1
  exact tendsto_nhds_unique hx1 hf

/-- Actual state coordinate second moment and actual graph derivative
 squared norm on the positive half-line, after graph closure. Weak derivative
 identification/physical Fourier transport are still separate. -/
theorem normalized_graph_halfline_uncertainty {g : GraphPoint}
    (hg : g ∈ dirichletGraph) (hn : ‖g.1‖ = 1) :
    (9 : ℝ)/4 ≤ (∫ x, x^2*‖g.1 x‖^2 ∂HalflineGround.halfline)*
      (∫ x, ‖g.2.2 x‖^2 ∂HalflineGround.halfline) := by
  have hw : ‖g.2.1‖^2 = ∫ x, x^2*‖g.1 x‖^2 ∂HalflineGround.halfline := by
    rw [l2_norm_squared]
    apply integral_congr_ae
    filter_upwards [graph_weighted_component hg] with x hx
    rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hp := (normalized_graph_resource_product hg hn).2
  rwa [hw,l2_norm_squared g.2.2] at hp


lemma l2_integrable_squared_norm (F : HL2) :
    Integrable (fun x => ‖F x‖^2) HalflineGround.halfline :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)

/-- Actual integrabilities survive closure; no totalized divergent integral
 is used to obtain the uncertainty inequality. -/
theorem graph_resource_integrable {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    Integrable (fun x => ‖g.1 x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => x^2*‖g.1 x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => ‖g.2.2 x‖^2) HalflineGround.halfline := by
  refine ⟨l2_integrable_squared_norm g.1,?_,l2_integrable_squared_norm g.2.2⟩
  apply (l2_integrable_squared_norm g.2.1).congr
  filter_upwards [graph_weighted_component hg] with x hx
  rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

/-- Source-facing normalized integral certificate on the literal weighted
 Dirichlet graph closure. The derivative remains the graph-limit component;
 weak-derivative/physical-form identification is not silently presumed. -/
theorem normalized_graph_halfline_certificate {g : GraphPoint}
    (hg : g ∈ dirichletGraph)
    (hn : (∫ x, ‖g.1 x‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    Integrable (fun x => ‖g.1 x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => x^2*‖g.1 x‖^2) HalflineGround.halfline ∧
    Integrable (fun x => ‖g.2.2 x‖^2) HalflineGround.halfline ∧
    (9 : ℝ)/4 ≤ (∫ x, x^2*‖g.1 x‖^2 ∂HalflineGround.halfline)*
      (∫ x, ‖g.2.2 x‖^2 ∂HalflineGround.halfline) := by
  obtain ⟨h0,h1,h2⟩ := graph_resource_integrable hg
  have hnorm : ‖g.1‖ = 1 := by
    rw [← l2_norm_squared] at hn
    have hp := norm_nonneg g.1
    nlinarith
  exact ⟨h0,h1,h2,normalized_graph_halfline_uncertainty hg hnorm⟩

end CXS6105f.DirichletCore
