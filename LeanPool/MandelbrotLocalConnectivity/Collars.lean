/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.ContinuousMap.Units
public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.FirstVariation
public import LeanPool.MandelbrotLocalConnectivity.MovingC
public import LeanPool.MandelbrotLocalConnectivity.Loop

/-!
# Collars at real multipliers and levels at growing scales

Sections 17.1 to 17.4 of [Jas26b]: Lemmas 17.1 to 17.8 and Proposition 17.9.

The real multiplier `μ = e^{-1/J}` is `s = sJ J = log (1 - μ) + iπ` in the coordinate `s = log (μ
- 1)` of Section 15.
"For large `k` and `J`" is always a cutoff for `k` and a cutoff for `J` that are chosen before the
component, the edge and the point
(`Cyc.lim`, `Cyc.real_cutoff`, `Cyc.eventually_sat`). The scale `J/U → ∞` is a cutoff `J ≥ K U`.

* `Cyc.par Z i s ω` is the point of the collar with parameter `ω = χ + iλ` in the chart of the
  edge `(w_i, w_{i+h})`: it lies on the curve
  of level `λ`, `Cyc.curve`. `Cyc.inside` is the inside `Δ` of a curve, defined by bounded
  components of the complement (`fill`).
* `Cyc.collars_real`: Lemma 17.1, `Cyc.lemma_17_2_b`, `Cyc.lemma_17_2_c`, `Cyc.lemma_17_2_d`:
  Lemma 17.2.
* `change_of_scale`, `Cyc.lemma_17_3`: Lemma 17.3, `Cyc.lemma_17_4`: Lemma 17.4, `Cyc.loops`,
  `transport`: Lemma 17.5 and its use.
* `Cyc.lemma_17_6`, `Cyc.prop_17_7`, `Cyc.lemma_17_8`, `Cyc.prop_17_9`, `Cyc.prop_17_9_c`.

Hypotheses. ACCEPTED: `Schottky`, `Slodkowski`, the structures `Rays`, `Mov`, `Disks`, `Mid`
(rays, implicit functions, universal coverings).
NEW: `Vert` (Lemma 15.1), `InjDisks` (Lemma 6.5), `OneRay` (Proposition 11.3(b)). No Jordan curve
theorem is assumed.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-! ## The filled curve -/

/-- `Γ` together with the bounded components of its complement: the closed inside of `Γ`. -/
def fill (Γ : Set ℂ) : Set ℂ := {z | Bornology.IsBounded (connectedComponentIn Γᶜ z)}

lemma subset_fill (Γ : Set ℂ) : Γ ⊆ fill Γ := fun z hz => by
  rw [fill, mem_ofPred_eq, connectedComponentIn_eq_empty (by simpa using hz)]
  exact Bornology.isBounded_empty

lemma fill_conn {Γ S : Set ℂ} (hS : IsPreconnected S) (hd : S ⊆ Γᶜ) {z : ℂ} (hz : z ∈ S)
    (h : z ∈ fill Γ) :
    S ⊆ fill Γ := fun y hy => by
  have h1 := hS.subset_connectedComponentIn hz hd hy
  rw [fill, mem_ofPred_eq, ← connectedComponentIn_eq h1]; exact h

lemma fill_mono {Γ Γ' : Set ℂ} (h : Γ ⊆ fill Γ') : fill Γ ⊆ fill Γ' := fun z hz => by
  by_contra hcon
  have hz' : z ∈ Γ'ᶜ := fun h0 => hcon (subset_fill _ h0)
  have h1 : connectedComponentIn Γ'ᶜ z ⊆ Γᶜ := fun y hy hyΓ => by
    refine hcon ?_
    have h2 := h hyΓ
    rw [fill, mem_ofPred_eq, ← connectedComponentIn_eq hy] at h2; exact h2
  have hz2 : Bornology.IsBounded (connectedComponentIn Γᶜ z) := hz
  exact hcon (hz2.subset
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn
        hz') h1))

lemma not_isBounded_compl_closedBall (a : ℂ) (r : ℝ) : ¬ Bornology.IsBounded (closedBall a r)ᶜ :=
    fun h => by
  have h1 := h.union (isBounded_closedBall (x := a) (r := r))
  rw [compl_union_self] at h1
  exact NormedSpace.unbounded_univ ℝ ℂ h1

lemma fill_ball {Γ : Set ℂ} {a : ℂ} {r : ℝ} (h : Γ ⊆ closedBall a r) : fill Γ ⊆ closedBall a r :=
    fun z hz => by
  by_contra hcon
  have hz2 : Bornology.IsBounded (connectedComponentIn Γᶜ z) := hz
  exact not_isBounded_compl_closedBall a r (hz2.subset
    ((Sides.compl_closedBall a r).isPreconnected.subset_connectedComponentIn hcon
        (compl_subset_compl.2 h)))

lemma isClosed_fill {Γ : Set ℂ} (hΓ : IsClosed Γ) : IsClosed (fill Γ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hz' : z ∈ Γᶜ := fun h0 => hz (subset_fill _ h0)
  filter_upwards [(hΓ.isOpen_compl.connectedComponentIn (x := z)).mem_nhds
      (mem_connectedComponentIn hz')] with y hy h
  rw [fill, mem_ofPred_eq, ← connectedComponentIn_eq hy] at h; exact hz h

lemma isCompact_fill {Γ : Set ℂ} (hΓ : IsCompact Γ) : IsCompact (fill Γ) := by
  obtain ⟨r, hr⟩ := hΓ.isBounded.subset_closedBall 0
  exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_fill hΓ.isClosed)
      (fill_ball hr)

/-- the frontier of a component of the complement lies on `Γ` -/
lemma frontier_comp {Γ : Set ℂ} (hΓ : IsClosed Γ) (z : ℂ) : frontier (connectedComponentIn Γᶜ z)
    ⊆ Γ := fun y hy => by
  by_contra hcon
  have ho : IsOpen (connectedComponentIn Γᶜ y) := hΓ.isOpen_compl.connectedComponentIn
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy.1 _ ho (mem_connectedComponentIn hcon)
  have h1 := connectedComponentIn_eq hx1
  have h2 := connectedComponentIn_eq hx2
  have hyz : y ∈ connectedComponentIn Γᶜ z := by rw [h2, ← h1]; exact mem_connectedComponentIn hcon
  have ho' : IsOpen (connectedComponentIn Γᶜ z) := hΓ.isOpen_compl.connectedComponentIn
  rw [ho'.frontier_eq] at hy
  exact hy.2 hyz

/-- a component of the complement of a nonempty closed set comes close to the set -/
lemma exists_frontier {Γ : Set ℂ} (hΓ : IsClosed Γ) (hne : Γ.Nonempty) {z : ℂ} (hz : z ∉ Γ) :
    ∃ p ∈ Γ, p ∈ closure (connectedComponentIn Γᶜ z) := by
  have h1 : (frontier (connectedComponentIn Γᶜ z)).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← isClopen_iff_frontier_eq_empty]
    intro hc
    rcases isClopen_iff.1 hc with h | h
    · have := mem_connectedComponentIn (F := Γᶜ) (x := z) hz
      rw [h] at this; exact this
    · obtain ⟨y, hy⟩ := hne
      have : y ∈ connectedComponentIn Γᶜ z := by rw [h]; trivial
      exact connectedComponentIn_subset _ _ this hy
  obtain ⟨p, hp⟩ := h1
  exact ⟨p, frontier_comp hΓ z hp, hp.1⟩

/-- **Images of filled curves**: this replaces the argument principle in Lemma 17.2(c). -/
lemma fill_map {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hnc : ¬ ∃ w, ∀ z, G z = w) {Γ : Set ℂ}
    (hΓ : IsCompact Γ) :
    G '' fill Γ ⊆ fill (G '' Γ) := by
  rintro _ ⟨z, hz, rfl⟩
  by_contra hcon
  have hzΓ : z ∉ Γ := fun h => hcon (subset_fill _ (mem_image_of_mem _ h))
  have hopen : IsOpenMap G := by
    rcases AnalyticOnNhd.is_constant_or_isOpenMap (g := G) (fun x _ => hG.analyticAt x) with h | h
    · exact absurd h hnc
    · exact h
  set U := connectedComponentIn Γᶜ z
  set O := connectedComponentIn (G '' Γ)ᶜ (G z)
  have hO : IsOpen O := (hΓ.image hG.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hzO : G z ∈ O := mem_connectedComponentIn fun h => hcon (subset_fill _ h)
  have hUo : IsOpen U := hΓ.isClosed.isOpen_compl.connectedComponentIn
  have hK : IsCompact (closure U) := Bornology.IsBounded.isCompact_closure hz
  have hcl : closure U ⊆ U ∪ Γ := fun y hy => by
    by_cases h : y ∈ U
    · exact Or.inl h
    · exact Or.inr (frontier_comp hΓ.isClosed z ⟨hy, by rwa [hUo.interior_eq]⟩)
  have hsub : O ⊆ G '' closure U := by
    refine (isPreconnected_connectedComponentIn (F := (G '' Γ)ᶜ) (x := G
        z)).subset_of_closure_inter_subset
      (u := G '' U) (hopen _ hUo) ⟨G z, hzO, mem_image_of_mem _ (mem_connectedComponentIn hzΓ)⟩
          ?_ |>.trans
      (image_mono subset_closure)
    rintro y ⟨hy1, hy2⟩
    have h1 : y ∈ G '' closure U := closure_minimal (image_mono subset_closure) (hK.image
        hG.continuous).isClosed hy1
    obtain ⟨x, hx, rfl⟩ := h1
    rcases hcl hx with h | h
    · exact mem_image_of_mem _ h
    · exact absurd (mem_image_of_mem G h) (connectedComponentIn_subset _ _ hy2)
  exact hcon ((hK.image hG.continuous).isBounded.subset hsub)

/-! ## The two sides of a curve -/

/-! ## A zero inside a curve -/

lemma exists_antideriv (P : Polynomial ℂ) : ∃ Q : Polynomial ℂ, Polynomial.derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [Polynomial.derivative_add, hp, hq]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    have : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Polynomial.derivative_monomial]; simp only [Nat.add_sub_cancel]; congr 1; push_cast;
        field_simp

/-- a polynomial without zeros in the filled curve has an approximate inverse that is a polynomial
(Runge) -/
lemma exists_approx_inv {Γ : Set ℂ} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) {g : Polynomial ℂ}
    (hg : ∀ z ∈ fill Γ, g.eval z ≠ 0) : ∃ P : Polynomial ℂ, ∀ z ∈ Γ, ‖P.eval z * g.eval z - 1‖ ≤ 1
        / 2 := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ
  have : Nonempty Γ := hne.to_subtype
  let x : C(Γ, ℂ) := ⟨fun z => z, continuous_subtypeVal⟩
  let S := (Algebra.adjoin ℂ {x}).topologicalClosure
  have hSc : IsClosed (S : Set C(Γ, ℂ)) := Subalgebra.isClosed_topologicalClosure _
  have : IsClosed (S : Set C(Γ, ℂ)) := hSc
  have : CompleteSpace S := hSc.completeSpace_coe
  let xS : S := ⟨x, Subalgebra.le_topologicalClosure _ (Algebra.self_mem_adjoin_singleton ℂ x)⟩
  have hspec : spectrum ℂ x = Γ := by
    rw [ContinuousMap.spectrum_eq_range]; exact Subtype.range_coe
  have h1 : ∀ q ∈ spectrum ℂ xS, q ∈ fill Γ := fun q hq => by
    have := Subalgebra.isBounded_connectedComponentIn_spectrum_compl S xS hq
    rwa [show ((xS : S) : C(Γ, ℂ)) = x from rfl, hspec] at this
  have h2 : IsUnit (Polynomial.aeval xS g) := by
    rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval_of_nonempty xS g
        (spectrum.nonempty xS)]
    rintro ⟨q, hq, hq0⟩
    exact hg q (h1 q hq) hq0
  obtain ⟨b, hb⟩ := h2.exists_left_inv
  have hbS : (b : C(Γ, ℂ)) ∈ closure ((Algebra.adjoin ℂ {x} : Subalgebra ℂ C(Γ, ℂ)) : Set C(Γ, ℂ))
      := by
    rw [← Subalgebra.topologicalClosure_coe]; exact b.property
  let G : C(Γ, ℂ) := Polynomial.aeval x g
  have hbG : (b : C(Γ, ℂ)) * G = 1 := by
    have := congrArg (Subtype.val) hb
    have e : ((Polynomial.aeval xS g : S) : C(Γ, ℂ)) = G := (Polynomial.aeval_algHom_apply S.val
        xS g).symm
    rwa [MulMemClass.coe_mul, e] at this
  obtain ⟨y, hy, hby⟩ := Metric.mem_closure_iff.1 hbS (1 / (2 * (‖G‖ + 1))) (by positivity)
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  have hev : ∀ (Q : Polynomial ℂ) (z : Γ), (Polynomial.aeval x Q : C(Γ, ℂ)) z = Q.eval (z : ℂ) :=
      fun Q z => by
    have := (Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ z) x Q)
    rw [show (ContinuousMap.evalAlgHom ℂ ℂ z) x = (z : ℂ) from rfl] at this
    rw [show (Polynomial.aeval x Q : C(Γ, ℂ)) z = (ContinuousMap.evalAlgHom ℂ ℂ z)
        (Polynomial.aeval x Q) from rfl, ← this]
    simp
  refine ⟨P, fun z hz => ?_⟩
  have h3 := congrArg (fun φ : C(Γ, ℂ) => φ ⟨z, hz⟩) hbG
  simp only [mul_apply, one_apply] at h3
  have h4 : ‖(b : C(Γ, ℂ)) ⟨z, hz⟩ - P.eval z‖ ≤ 1 / (2 * (‖G‖ + 1)) := by
    have := (ContinuousMap.norm_coe_le_norm ((b : C(Γ, ℂ)) - Polynomial.aeval x P) ⟨z, hz⟩)
    rw [sub_apply, hev] at this
    rw [dist_eq_norm_sub] at hby
    exact this.trans hby.le
  have h5 : ‖G ⟨z, hz⟩‖ ≤ ‖G‖ := ContinuousMap.norm_coe_le_norm G ⟨z, hz⟩
  have h6 : G ⟨z, hz⟩ = g.eval z := hev g ⟨z, hz⟩
  rw [h6] at h3 h5
  rw [← h3, show P.eval z * g.eval z - (b : C(Γ, ℂ)) ⟨z, hz⟩ * g.eval z
    = -(((b : C(Γ, ℂ)) ⟨z, hz⟩ - P.eval z) * g.eval z) by ring, norm_neg, norm_mul]
  calc _ ≤ 1 / (2 * (‖G‖ + 1)) * ‖G‖ := by gcongr
    _ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- **A transversal field has a zero inside.** If `-g` points into the filled curve along `Γ`,
then the polynomial `g` has a
zero in the filled curve. This replaces the winding number in Lemma 17.1(a). -/
lemma exists_zero_fill {Γ : Set ℂ} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (g : Polynomial ℂ)
    (hin : ∀ z ∈ Γ, ∀ᶠ t : ℝ in 𝓝[>] 0, z - t * g.eval z ∈ fill Γ) : ∃ z ∈ fill Γ, g.eval z = 0 :=
        by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP⟩ := exists_approx_inv hΓ hne hcon
  obtain ⟨Q, hQ⟩ := exists_antideriv P
  have hre : ∀ z ∈ Γ, 1 / 2 ≤ (P.eval z * g.eval z).re := fun z hz => by
    have := (abs_le.1 ((abs_re_le_norm _).trans (hP z hz))).1
    rw [sub_re, one_re] at this; linarith
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_fill hΓ).exists_isMinOn (hne.mono (subset_fill Γ))
    (f := fun z => (Q.eval z).re) (continuous_re.comp Q.continuous).continuousOn
  have hmin' : ∀ y ∈ fill Γ, (Q.eval z₁).re ≤ (Q.eval y).re := fun y hy => hmin hy
  by_cases hz₁Γ : z₁ ∈ Γ
  · -- at the curve the real part decreases inwards
    have hd : HasDerivAt (fun t : ℝ => (Q.eval (z₁ - t * g.eval z₁)).re) (-(P.eval z₁ * g.eval
        z₁).re) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => Q.eval (z₁ - t * g.eval z₁)) (-(P.eval z₁ * g.eval z₁))
          ((0 : ℝ) : ℂ) := by
        have h2 : HasDerivAt (fun t : ℂ => z₁ - t * g.eval z₁) (-(g.eval z₁)) ((0 : ℝ) : ℂ) := by
          simpa using ((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const (g.eval z₁)).const_sub z₁
        have h3 := (Q.hasDerivAt (z₁ - ((0 : ℝ) : ℂ) * g.eval z₁)).comp ((0 : ℝ) : ℂ) h2
        rw [hQ, ofReal_zero, zero_mul, sub_zero] at h3
        simpa [Function.comp_def] using h3
      simpa using h1.real_of_complex
    have h1 := hd.tendsto_slope_zero_right
    have h2 : (0 : ℝ) ≤ -(P.eval z₁ * g.eval z₁).re := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hin z₁ hz₁Γ, self_mem_nhdsWithin] with t ht ht0
      have h3 := hmin' _ ht
      rw [mem_Ioi] at ht0
      simp only [zero_add, ofReal_zero, zero_mul, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht0.le) (by linarith)
    linarith [hre z₁ hz₁Γ]
  · -- inside, the open mapping theorem
    have hdeg : Q.natDegree ≠ 0 := fun h0 => by
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h0
      obtain ⟨z, hz⟩ := hne
      have := hre z hz
      rw [← hQ, ← hc, Polynomial.derivative_C] at this
      simp at this; linarith
    have hopen := (Polynomial.isOpenQuotientMap_eval Q hdeg).isOpenMap
    have hU : IsOpen (connectedComponentIn Γᶜ z₁) := hΓ.isClosed.isOpen_compl.connectedComponentIn
    have hUf : connectedComponentIn Γᶜ z₁ ⊆ fill Γ := fill_conn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hz₁Γ) hz₁
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hopen _ hU) (Q.eval z₁)
      (mem_image_of_mem _ (mem_connectedComponentIn hz₁Γ))
    obtain ⟨y, hy, hye⟩ := hball (show Q.eval z₁ - (r / 2 : ℝ) ∈ ball (Q.eval z₁) r by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_real, Real.norm_of_nonneg (by
          positivity)]; linarith)
    have h1 := hmin' y (hUf hy)
    simp only at hye
    rw [hye, sub_re, ofReal_re] at h1
    linarith

/-- joining two moving points off a moving compact set is an open condition -/
lemma joined_stable {T : Type*} [TopologicalSpace T] {a b : T → ℂ} {Γ : T → Set ℂ} {t₀ : T}
    (hΓ₀ : IsCompact (Γ t₀)) (ha : ContinuousAt a t₀) (hb : ContinuousAt b t₀)
    (hΓ : ∀ η > 0, ∀ᶠ t in 𝓝 t₀, Γ t ⊆ thickening η (Γ t₀)) (h0 : a t₀ ∉ Γ t₀)
    (h : b t₀ ∈ connectedComponentIn (Γ t₀)ᶜ (a t₀)) :
    ∀ᶠ t in 𝓝 t₀, a t ∉ Γ t ∧ b t ∈ connectedComponentIn (Γ t)ᶜ (a t) := by
  have hU : IsOpen (connectedComponentIn (Γ t₀)ᶜ (a t₀)) :=
      hΓ₀.isClosed.isOpen_compl.connectedComponentIn
  have hUc : IsConnected (connectedComponentIn (Γ t₀)ᶜ (a t₀)) :=
    ⟨⟨_, mem_connectedComponentIn h0⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 hUc).joinedIn _
      (mem_connectedComponentIn h0) _ h
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hdisj : Disjoint (range γ) (Γ t₀) := Set.disjoint_left.2 fun z ⟨u, hu⟩ hz =>
    (connectedComponentIn_subset _ _ (hu ▸ hγ u : z ∈ connectedComponentIn (Γ t₀)ᶜ (a t₀))) hz
  obtain ⟨η, hη, hηd⟩ := hdisj.exists_thickenings hK hΓ₀.isClosed
  filter_upwards [hΓ η hη, Metric.tendsto_nhds.1 ha η hη, Metric.tendsto_nhds.1 hb η hη]
      with t h1 h2 h3
  let S : Set ℂ := range γ ∪ (ball (a t₀) η ∪ ball (b t₀) η)
  have hSsub : S ⊆ (Γ t)ᶜ := fun z hz hzΓ => by
    refine Set.disjoint_left.1 hηd ?_ (h1 hzΓ)
    rcases hz with hz | hz | hz
    · exact self_subset_thickening hη _ hz
    · exact mem_thickening_iff.2 ⟨_, ⟨0, γ.source⟩, hz⟩
    · exact mem_thickening_iff.2 ⟨_, ⟨1, γ.target⟩, hz⟩
  have hSc : IsPreconnected S := by
    have h4 : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have h5 := h4.union (a t₀) (show a t₀ ∈ range γ from ⟨0, γ.source⟩) (mem_ball_self hη)
        (isPreconnected_ball (x := a t₀) (r := η))
    have h6 := h5.union (b t₀) (Or.inl ⟨1, γ.target⟩) (mem_ball_self hη) (isPreconnected_ball (x
        := b t₀) (r := η))
    rwa [union_assoc] at h6
  have haS : a t ∈ S := Or.inr (Or.inl h2)
  exact ⟨hSsub haS, hSc.subset_connectedComponentIn haS hSsub (Or.inr (Or.inr h3))⟩

/-- a bounded connected open set on which all iterates stay bounded does not contain two
attracting fixed points -/
lemma one_attracting {G : ℂ → ℂ} (hG : Differentiable ℂ G) {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) {R : ℝ}
    (hb : ∀ m : ℕ, ∀ z ∈ U, ‖G^[m] z‖ ≤ R) {p q μ : ℂ} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q)
        (hGp : G p = p)
    (hGq : G q = q) (hd : HasDerivAt G μ p) (hμ : ‖μ‖ < 1) : False := by
  -- attraction near `p`
  obtain ⟨r, hr, hatt⟩ : ∃ r > 0, ∀ z ∈ ball p r, Tendsto (fun m : ℕ => G^[m] z) atTop (𝓝 p) := by
    obtain ⟨ρ, h1, h2⟩ := exists_between hμ
    have hρ : 0 ≤ ρ := (norm_nonneg μ).trans h1.le
    have h3 := hasDerivAt_iff_isLittleO.1 hd
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.def (sub_pos.2 h1))
    have h5 : ∀ z ∈ ball p r, ‖G z - p‖ ≤ ρ * ‖z - p‖ := fun z hz => by
      have h6 := h4 z hz
      rw [hGp] at h6
      have h7 := norm_add_le (G z - p - (z - p) • μ) ((z - p) • μ)
      rw [sub_add_cancel, norm_smul (z - p) μ] at h7
      nlinarith
    refine ⟨r, hr, fun z hz => ?_⟩
    have h6 : ∀ m : ℕ, ‖G^[m] z - p‖ ≤ ρ ^ m * ‖z - p‖ := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h7 : G^[m] z ∈ ball p r := by
          rw [mem_ball_iff_norm] at hz ⊢
          exact (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ h2.le))).trans_lt
              hz
        rw [Function.iterate_succ_apply']
        calc _ ≤ ρ * ‖G^[m] z - p‖ := h5 _ h7
          _ ≤ ρ * (ρ ^ m * ‖z - p‖) := by gcongr
          _ = _ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) h6 ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ h2).mul_const ‖z - p‖
  let B : Set ℂ := {z | Tendsto (fun m : ℕ => G^[m] z) atTop (𝓝 p)}
  have hdiff : ∀ m : ℕ, Differentiable ℂ (G^[m]) := fun m => hG.iterate m
  -- points close to each other in `U` have the same behaviour
  have key : ∀ x ∈ U, ∃ e > 0, ∀ y ∈ ball x e, ∀ y' ∈ ball x e, y ∈ B → y' ∈ B := fun x hx => by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hR : 0 ≤ R := (norm_nonneg _).trans (hb 0 x hx)
    refine ⟨min (ρ / 4) (r * ρ / (16 * (R + 1))), by positivity, fun y hy y' hy' hyB => ?_⟩
    rw [mem_ball_iff_norm] at hy hy'
    have hyρ : ball y (ρ / 2) ⊆ U := fun z hz => hball (by
      rw [mem_ball_iff_norm] at hz ⊢
      have := norm_add_le (z - y) (y - x)
      rw [sub_add_sub_cancel] at this; linarith [hy.trans_le (min_le_left _ _)])
    have hyy : ‖y' - y‖ < ρ / 2 := by
      have := norm_sub_le (y' - x) (y - x)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hy.trans_le (min_le_left _ _), hy'.trans_le (min_le_left _ _)]
    have hclose : ∀ m : ℕ, ‖G^[m] y' - G^[m] y‖ ≤ r / 2 := fun m => by
      have h1 := osc (g := G^[m]) (a := y) (z := y') (ρ := ρ / 2) (C := R) (hdiff
          m).differentiableOn
        (fun z hz => hb m z (hyρ hz)) (mem_ball_iff_norm.2 hyy)
      refine h1.trans ?_
      have h2 := norm_sub_le (y' - x) (y - x)
      rw [sub_sub_sub_cancel_right] at h2
      have h3 : ‖y' - y‖ ≤ 2 * (r * ρ / (16 * (R + 1))) := by
        linarith [hy.trans_le (min_le_right _ _), hy'.trans_le (min_le_right _ _)]
      calc _ ≤ 2 * R / (ρ / 2) * (2 * (r * ρ / (16 * (R + 1)))) := by gcongr
        _ = r / 2 * (R / (R + 1)) := by field_simp; ring
        _ ≤ r / 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = r / 2 := mul_one _
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hyB (r / 2) (by positivity))
    have h4 := hm m le_rfl
    rw [dist_eq_norm_sub] at h4
    have h5 : G^[m] y' ∈ ball p r := by
      rw [mem_ball_iff_norm]
      have := norm_add_le (G^[m] y' - G^[m] y) (G^[m] y - p)
      rw [sub_add_sub_cancel] at this; linarith [hclose m]
    refine (tendsto_add_atTop_iff_nat m).1 ((hatt _ h5).congr fun j => ?_)
    rw [← Function.iterate_add_apply]
  have hpB : p ∈ B := hatt p (mem_ball_self hr)
  have hsub : U ⊆ interior B := by
    refine hUc.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · obtain ⟨e, he, h⟩ := key p hp
      exact ⟨p, hp, mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds _ he) fun y hy =>
        h p (mem_ball_self he) y hy hpB)⟩
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨e, he, h⟩ := key x hx2
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx1 _ isOpen_ball (mem_ball_self he)
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds _ he) fun y' hy' =>
        h y hy1 y' hy' (interior_subset hy2))
  have hqB : Tendsto (fun m : ℕ => G^[m] q) atTop (𝓝 p) := interior_subset (hsub hq)
  have hqc : ∀ m : ℕ, G^[m] q = q := fun m => Function.iterate_fixed hGq m
  exact hpq (tendsto_nhds_unique hqB (by simp only [hqc]; exact tendsto_const_nhds))

end MLC.Near

namespace MLC.Near

/-! ## The model of the collar

`X₀ (χ + iλ) = x_λ(χ)`, the uncorrected arcs of Section 17.2: a conformal map of the upper
half-plane onto `{|E| > 1}` that
commutes with the translations by `2π` and `1`. The level is the imaginary part of the parameter. -/

/-- `x_λ(χ) = (i/2π) log (1 + e^{λ - iχ})` at `ω = χ + iλ`, with the branch of the paper (`log (1
+ e^{-iω}) = -iω + Log (1 + e^{iω})`). -/
noncomputable def X₀ (ω : ℂ) : ℂ := ω / (2 * π) + I / (2 * π) * log (1 + exp (I * ω))

/-- `1 / X₀'` -/
noncomputable def D₀ (ω : ℂ) : ℂ := 2 * π * (1 + exp (I * ω))

/-- the inverse of `X₀`; its imaginary part is `log |E|` -/
noncomputable def Ω₀ (x : ℂ) : ℂ := 2 * π * x + I * log (1 - exp (2 * π * I * x))

lemma two_pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)

lemma norm_q (ω : ℂ) : ‖exp (I * ω)‖ = Real.exp (-ω.im) := by rw [norm_exp]; simp

lemma norm_q_lt {ω : ℂ} (h : 0 < ω.im) : ‖exp (I * ω)‖ < 1 := by
  rw [norm_q, Real.exp_lt_one_iff]; linarith

lemma one_add_q_slit {ω : ℂ} (h : 0 < ω.im) : 1 + exp (I * ω) ∈ slitPlane :=
    mem_slitPlane_of_norm_lt_one (norm_q_lt h)

lemma one_add_q_ne {ω : ℂ} (h : 0 < ω.im) : 1 + exp (I * ω) ≠ 0 := slitPlane_ne_zero
    (one_add_q_slit h)

lemma D₀_ne {ω : ℂ} (h : 0 < ω.im) : D₀ ω ≠ 0 := mul_ne_zero two_pi_ne (one_add_q_ne h)

lemma hasDerivAt_X₀ {ω : ℂ} (h : 0 < ω.im) : HasDerivAt X₀ (1 / D₀ ω) ω := by
  have h1 : HasDerivAt (fun ω : ℂ => 1 + exp (I * ω)) (exp (I * ω) * I) ω := by
    have : HasDerivAt (fun ω : ℂ => I * ω) I ω := by simpa using (hasDerivAt_id' ω).const_mul I
    exact this.cexp.const_add 1
  have h2 := ((hasDerivAt_id' ω).div_const (2 * π : ℂ)).add ((h1.clog (one_add_q_slit
      h)).const_mul (I / (2 * π)))
  refine h2.congr_deriv ?_
  have h3 := one_add_q_ne h
  have h4 := two_pi_ne
  rw [D₀]; field_simp
  linear_combination exp (I * ω) * I_sq

lemma exp_I_add (ω : ℂ) (m : ℤ) : exp (I * (ω + 2 * π * m)) = exp (I * ω) := by
  rw [mul_add, exp_add, show I * (2 * π * m) = m * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I,
      mul_one]

lemma X₀_add (ω : ℂ) (m : ℤ) : X₀ (ω + 2 * π * m) = X₀ ω + m := by
  have := two_pi_ne
  rw [X₀, X₀, exp_I_add]; field_simp; ring

/-- `e^{2πi X₀} = e^{iω}/(1 + e^{iω})`; this is `E(x_λ(χ)) = -R e^{-iχ}` -/
lemma exp_X₀ {ω : ℂ} (h : 0 < ω.im) : exp (2 * π * I * X₀ ω) = exp (I * ω) / (1 + exp (I * ω)) := by
  have h1 : 2 * π * I * X₀ ω = I * ω - log (1 + exp (I * ω)) := by
    have := two_pi_ne
    rw [X₀]; field_simp; linear_combination log (1 + exp (I * ω)) * I_sq
  rw [h1, exp_sub, exp_log (one_add_q_ne h)]

lemma one_sub_exp_X₀ {ω : ℂ} (h : 0 < ω.im) : 1 - exp (2 * π * I * X₀ ω) = (1 + exp (I * ω))⁻¹ := by
  rw [exp_X₀ h]; have := one_add_q_ne h; field_simp; ring

/-- the field `V` along the arcs -/
lemma Vinf_X₀ {ω : ℂ} (h : 0 < ω.im) : Vinf (X₀ ω) * D₀ ω = I := by
  have h1 := one_sub_exp_X₀ h
  have h2 := one_add_q_ne h
  have h3 := two_pi_ne
  rw [Vinf, D₀, show exp (2 * π * I * X₀ ω) - 1 = -(1 + exp (I * ω))⁻¹ by rw [← h1]; ring]
  field_simp; linear_combination -I_sq

lemma Ω₀_X₀ {ω : ℂ} (h : 0 < ω.im) : Ω₀ (X₀ ω) = ω := by
  have h3 := two_pi_ne
  rw [Ω₀, one_sub_exp_X₀ h, log_inv _ (slitPlane_arg_ne_pi (one_add_q_slit h)), X₀]
  field_simp; ring

/-- the domain `{|E| > 1}` -/
def Dom : Set ℂ := {x | (exp (2 * π * I * x)).re < 1 / 2}

lemma re_q_lt {ω : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ ω.im) :
    (exp (2 * π * I * X₀ ω)).re ≤ 1 / 2 - (1 - Real.exp (-a)) / 8 := by
  have hω : 0 < ω.im := ha.trans_le h
  rw [exp_X₀ hω]
  set q := exp (I * ω)
  have hq : ‖q‖ ≤ Real.exp (-a) := by simp only [q]; rw [norm_q]; exact Real.exp_le_exp.2 (by
      linarith)
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hN : 0 < normSq (1 + q) := normSq_pos.2 (one_add_q_ne hω)
  have e : (q / (1 + q)).re = 1 / 2 - (1 - normSq q) / (2 * normSq (1 + q)) := by
    rw [div_re, ← add_div, eq_sub_iff_add_eq, div_add_div _ _ hN.ne' (by positivity),
        div_eq_iff (by positivity)]
    simp only [normSq_apply, add_re, add_im, one_re, one_im]; ring
  have h1 : normSq (1 + q) ≤ 4 := by
    rw [normSq_eq_norm_sq]
    have := norm_add_le (1 : ℂ) q
    rw [norm_one] at this
    nlinarith [norm_nonneg (1 + q)]
  have h2 : normSq q ≤ Real.exp (-a) := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg q]
  rw [e]
  have : (1 - Real.exp (-a)) / 8 ≤ (1 - normSq q) / (2 * normSq (1 + q)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

lemma hasDerivAt_Ω₀ {x : ℂ} (h : x ∈ Dom) :
    HasDerivAt Ω₀ (2 * π / (1 - exp (2 * π * I * x))) x ∧ ‖2 * π / (1 - exp (2 * π * I * x))‖ ≤ 4
        * π := by
  have hre : 1 / 2 < (1 - exp (2 * π * I * x)).re := by
    have : (exp (2 * π * I * x)).re < 1 / 2 := h
    rw [sub_re, one_re]; linarith
  have hsl : 1 - exp (2 * π * I * x) ∈ slitPlane := Or.inl (by linarith)
  constructor
  · have h1 : HasDerivAt (fun x : ℂ => 2 * π * I * x) (2 * π * I) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π * I : ℂ)
    have h0 : HasDerivAt (fun x : ℂ => 2 * π * x) (2 * π) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π : ℂ)
    have h2 := h0.add (((h1.cexp.const_sub 1).clog hsl).const_mul I)
    refine h2.congr_deriv ?_
    have := slitPlane_ne_zero hsl
    field_simp; linear_combination -exp (2 * π * I * x) * I_sq
  · have h3 : 1 / 2 ≤ ‖1 - exp (2 * π * I * x)‖ := hre.le.trans (re_le_norm _)
    rw [norm_div, div_le_iff₀ (by linarith)]
    have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [this]; nlinarith [Real.pi_pos]

lemma margin {a : ℝ} (ha : 0 < a) : ∃ d > 0, ∀ ω : ℂ, a ≤ ω.im → ball (X₀ ω) d ⊆ Dom := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := Real.exp_pos (-a)
  set κ := 1 - Real.exp (-a)
  have hκ : 0 < κ := by simp only [κ]; linarith
  have hc : Tendsto (fun u : ℂ => exp (2 * π * I * u) - 1) (𝓝 0) (𝓝 0) := by
    have : Continuous fun u : ℂ => exp (2 * π * I * u) - 1 := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨d, hd, hd'⟩ := Metric.tendsto_nhds_nhds.1 hc (κ ^ 2 / 8) (by positivity)
  refine ⟨d, hd, fun ω hω x hx => ?_⟩
  have hω0 : 0 < ω.im := ha.trans_le hω
  have h1 := re_q_lt ha hω
  have h2 := hd' (x := x - X₀ ω) (by rw [dist_zero_right]; exact mem_ball_iff_norm.1 hx)
  rw [dist_zero_right] at h2
  have h3 : ‖exp (2 * π * I * X₀ ω)‖ ≤ 1 / κ := by
    rw [exp_X₀ hω0, norm_div]
    have h4 : ‖exp (I * ω)‖ ≤ Real.exp (-a) := by rw [norm_q]; exact Real.exp_le_exp.2 (by linarith)
    have h5 : κ ≤ ‖1 + exp (I * ω)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-exp (I * ω))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; simp only [κ]; linarith
    gcongr; linarith
  have h6 : exp (2 * π * I * x) = exp (2 * π * I * X₀ ω) + exp (2 * π * I * X₀ ω)
      * (exp (2 * π * I * (x - X₀ ω)) - 1) := by
    rw [mul_sub_one, ← exp_add]; ring_nf
  have h7 : ‖exp (2 * π * I * X₀ ω) * (exp (2 * π * I * (x - X₀ ω)) - 1)‖ < κ / 8 := by
    rw [norm_mul]
    calc _ ≤ 1 / κ * ‖exp (2 * π * I * (x - X₀ ω)) - 1‖ := by gcongr
      _ < 1 / κ * (κ ^ 2 / 8) := by gcongr
      _ = κ / 8 := by field_simp
  rw [Dom, mem_ofPred_eq, h6, add_re]
  linarith [re_le_norm (exp (2 * π * I * X₀ ω) * (exp (2 * π * I * (x - X₀ ω)) - 1))]

/-- `X₀` is bi-Lipschitz on bounded parts of the collar: the lower bound -/
lemma X₀_lower {a B : ℝ} (ha : 0 < a) (hB : 0 < B) : ∃ c > 0, ∀ ω ω' : ℂ, a ≤ ω.im → a ≤ ω'.im →
    ‖ω - ω'‖ ≤ B →
    c * ‖ω - ω'‖ ≤ ‖X₀ ω - X₀ ω'‖ := by
  obtain ⟨d, hd, H⟩ := margin ha
  refine ⟨min (1 / (4 * π)) (d / B), by positivity, fun ω ω' h1 h2 h3 => ?_⟩
  rcases lt_or_ge ‖X₀ ω - X₀ ω'‖ d with h | h
  · have h4 := (convex_ball (X₀ ω') d).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ω₀)
      (f' := fun x => 2 * π / (1 - exp (2 * π * I * x))) (C := 4 * π)
      (fun x hx => (hasDerivAt_Ω₀ (H ω' h2 hx)).1.hasDerivWithinAt) (fun x hx => (hasDerivAt_Ω₀ (H
          ω' h2 hx)).2)
      (mem_ball_self hd) (mem_ball_iff_norm.2 h)
    rw [Ω₀_X₀ (ha.trans_le h1), Ω₀_X₀ (ha.trans_le h2)] at h4
    calc _ ≤ 1 / (4 * π) * ‖ω - ω'‖ := by gcongr; exact min_le_left _ _
      _ ≤ 1 / (4 * π) * (4 * π * ‖X₀ ω - X₀ ω'‖) := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ d / B * B := by gcongr; exact min_le_right _ _
      _ = d := by field_simp
      _ ≤ _ := h

lemma norm_inv_D₀ {a : ℝ} (ha : 0 < a) {ω : ℂ} (h : a ≤ ω.im) : ‖1 / D₀ ω‖ ≤ 1 / (1 - Real.exp
    (-a)) := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h4 : ‖exp (I * ω)‖ ≤ Real.exp (-a) := by rw [norm_q]; exact Real.exp_le_exp.2 (by linarith)
  have h5 := norm_sub_norm_le (1 : ℂ) (-exp (I * ω))
  rw [norm_one, norm_neg, sub_neg_eq_add] at h5
  rw [norm_div, norm_one, D₀, norm_mul]
  have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [this]
  have h6 : (1 - Real.exp (-a)) ≤ 2 * π * ‖1 + exp (I * ω)‖ := by nlinarith [Real.pi_gt_three]
  exact one_div_le_one_div_of_le (by linarith) h6

lemma X₀_lip {a : ℝ} (ha : 0 < a) {ω ω' : ℂ} (h : a ≤ ω.im) (h' : a ≤ ω'.im) :
    ‖X₀ ω - X₀ ω'‖ ≤ 1 / (1 - Real.exp (-a)) * ‖ω - ω'‖ :=
  (convex_halfSpace_im_ge a).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun ω => 1 / D₀ ω)
    (fun _ hx => (hasDerivAt_X₀ (ha.trans_le hx)).hasDerivWithinAt) (fun _ hx => norm_inv_D₀ ha
        hx) h' h

/-- the derivative of `X₀` is uniformly continuous -/
lemma X₀_approx {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ ρ > 0, ∀ ω ω₁ ω₂ : ℂ, a ≤ ω.im → ‖ω₁ - ω‖
    ≤ ρ → ‖ω₂ - ω‖ ≤ ρ →
    ‖X₀ ω₁ - X₀ ω₂ - 1 / D₀ ω * (ω₁ - ω₂)‖ ≤ ε * ‖ω₁ - ω₂‖ := by
  have ha2 : 0 < a / 2 := by positivity
  have hq1 : Real.exp (-(a / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set κ := 1 / (1 - Real.exp (-(a / 2)))
  have hκ : 0 < κ := by simp only [κ]; exact one_div_pos.2 (by linarith)
  have hc : Tendsto (fun u : ℂ => 2 * π * (exp (I * u) - 1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun u : ℂ => 2 * π * (exp (I * u) - 1) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ρ, hρ, H⟩ := Metric.tendsto_nhds_nhds.1 hc (ε / κ ^ 2) (by positivity)
  refine ⟨min (ρ / 2) (a / 2), by positivity, fun ω ω₁ ω₂ h h1 h2 => ?_⟩
  have him : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), a / 2 ≤ x.im := fun x hx => by
    rw [mem_closedBall_iff_norm] at hx
    have h3 := (abs_le.1 ((abs_im_le_norm (x - ω)).trans (hx.trans (min_le_right _ _)))).1
    rw [sub_im] at h3; linarith
  have hd : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), HasDerivWithinAt (fun x => X₀ x - 1 / D₀ ω *
      x) (1 / D₀ x - 1 / D₀ ω)
      (closedBall ω (min (ρ / 2) (a / 2))) x := fun x hx => by
    have := (hasDerivAt_X₀ (ha2.trans_le (him x hx))).sub ((hasDerivAt_id' x).const_mul (1 / D₀ ω))
    rw [mul_one] at this; exact this.hasDerivWithinAt
  have hb : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), ‖1 / D₀ x - 1 / D₀ ω‖ ≤ ε := fun x hx => by
    have h3 := him x hx
    have hω : a / 2 ≤ ω.im := by linarith
    have h4 : 1 / D₀ x - 1 / D₀ ω = 1 / D₀ x * (1 / D₀ ω) * (-(exp (I * ω) * (2 * π * (exp (I * (x
        - ω)) - 1)))) := by
      have e : exp (I * x) = exp (I * ω) * exp (I * (x - ω)) := by rw [← exp_add]; ring_nf
      have n1 := D₀_ne (ha2.trans_le h3)
      have n2 := D₀_ne (ha2.trans_le hω)
      rw [div_sub_div _ _ n1 n2, one_div_mul_one_div, one_div_mul_eq_div]
      congr 1; rw [D₀, D₀, e]; ring
    have h5 := H (x := x - ω) (by
      rw [dist_zero_right]; rw [mem_closedBall_iff_norm] at hx
      linarith [hx.trans (min_le_left _ _)])
    rw [dist_zero_right] at h5
    rw [h4, norm_mul, norm_mul, norm_neg, norm_mul]
    have h6 := norm_inv_D₀ ha2 h3
    have h7 := norm_inv_D₀ ha2 hω
    have h8 := (norm_q_lt (ha2.trans_le hω)).le
    calc _ ≤ κ * κ * (1 * (ε / κ ^ 2)) := by gcongr
      _ = ε := by field_simp
  have := (convex_closedBall ω _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (mem_closedBall_iff_norm.2 (le_min (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _))))
    (mem_closedBall_iff_norm.2 (le_min (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _))))
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma X₀_bound {a b B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) : ∃ K > 0, ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b →
    |ω.re| ≤ B → ‖X₀ ω‖ ≤ K := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hκ : 0 < 1 / (1 - Real.exp (-a)) := one_div_pos.2 (by linarith)
  refine ⟨‖X₀ (a * I)‖ + 1 / (1 - Real.exp (-a)) * (B + |b - a|) + 1, by positivity,
      fun ω h1 h2 h3 => ?_⟩
  have h4 := X₀_lip ha h1 (ω' := a * I) (by simp)
  have h5 := norm_sub_norm_le (X₀ ω) (X₀ (a * I))
  have h6 : ‖ω - a * I‖ ≤ B + |b - a| := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, add_zero]
    have : |ω.im - a| ≤ |b - a| := by rw [abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    simpa using add_le_add h3 this
  have h7 : 1 / (1 - Real.exp (-a)) * ‖ω - a * I‖ ≤ 1 / (1 - Real.exp (-a)) * (B + |b - a|) :=
      by gcongr
  linarith

/-- gluing Lipschitz bounds along vertical lines -/
lemma glue_lip {e : ℂ → ℂ} {a b ε u v w : ℝ}
    (h1 : ∀ ω ω' : ℂ, ω.re ∈ Icc u v → ω'.re ∈ Icc u v → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω -
        e ω'‖ ≤ ε * ‖ω - ω'‖)
    (h2 : ∀ ω ω' : ℂ, ω.re ∈ Icc v w → ω'.re ∈ Icc v w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω -
        e ω'‖ ≤ ε * ‖ω - ω'‖) :
    ∀ ω ω' : ℂ, ω.re ∈ Icc u w → ω'.re ∈ Icc u w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖
        ≤ ε * ‖ω - ω'‖ := by
  have key : ∀ ω ω' : ℂ, ω.re ∈ Icc u v → ω'.re ∈ Icc v w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
    intro ω ω' hω hω' hi hi'
    rcases eq_or_lt_of_le (hω.2.trans hω'.1) with h | h
    · exact h2 ω ω' ⟨by linarith [hω'.1], by linarith [hω'.2]⟩ hω' hi hi'
    set t := (v - ω.re) / (ω'.re - ω.re)
    have hd : 0 < ω'.re - ω.re := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hω.2]) hd.le
    have ht1 : t ≤ 1 := by rw [div_le_one hd]; linarith [hω'.1]
    set p : ℂ := ω + t * (ω' - ω)
    have hpr : p.re = v := by
      simp only [p, t, add_re, re_ofReal_mul, sub_re]; field_simp; ring
    have hpi : p.im ∈ Icc a b := by
      have : p.im = (1 - t) * ω.im + t * ω'.im :=
        by simp only [p, add_im, im_ofReal_mul, sub_im]; ring
      rw [this]
      constructor
      · nlinarith [hi.1, hi'.1]
      · nlinarith [hi.2, hi'.2]
    have e1 := h1 ω p hω ⟨by rw [hpr]; linarith [hω.1, hω.2], hpr.le⟩ hi hpi
    have e2 := h2 p ω' ⟨hpr.ge, by rw [hpr]; linarith [hω'.1, hω'.2]⟩ hω' hpi hi'
    have n1 : ‖ω - p‖ = t * ‖ω - ω'‖ := by
      rw [show ω - p = t * (ω - ω') by simp only [p]; ring, norm_mul, norm_real,
          Real.norm_of_nonneg ht0]
    have n2 : ‖p - ω'‖ = (1 - t) * ‖ω - ω'‖ := by
      rw [show p - ω' = ((1 - t : ℝ) : ℂ) * (ω - ω') by simp only [p]; push_cast; ring, norm_mul,
          norm_real,
        Real.norm_of_nonneg (by linarith)]
    have := norm_sub_le_norm_sub_add_norm_sub (e ω) (e p) (e ω')
    rw [n1] at e1; rw [n2] at e2; linarith
  intro ω ω' hω hω' hi hi'
  rcases le_total ω.re v with h | h <;> rcases le_total ω'.re v with h' | h'
  · exact h1 _ _ ⟨hω.1, h⟩ ⟨hω'.1, h'⟩ hi hi'
  · exact key _ _ ⟨hω.1, h⟩ ⟨h', hω'.2⟩ hi hi'
  · rw [norm_sub_rev, norm_sub_rev ω]; exact key _ _ ⟨hω'.1, h'⟩ ⟨h, hω.2⟩ hi' hi
  · exact h2 _ _ ⟨h, hω.2⟩ ⟨h', hω'.2⟩ hi hi'

lemma lip_strip {e : ℂ → ℂ} {a b ε : ℝ} (M : ℕ) (h : ∀ m : ℤ, -(M : ℤ) ≤ m → m < M → ∀ ω ω' : ℂ,
      ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω'.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) →
      ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖) (hM : 0 < M) :
    ∀ ω ω' : ℂ, |ω.re| ≤ 2 * π * M → |ω'.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
  have key : ∀ N : ℕ, N < 2 * M → ∀ ω ω' : ℂ, ω.re ∈ Icc (2 * π * (-(M : ℝ))) (2 * π * (-(M : ℝ)
      + (N + 1))) →
      ω'.re ∈ Icc (2 * π * (-(M : ℝ))) (2 * π * (-(M : ℝ) + (N + 1))) → ω.im ∈ Icc a b → ω'.im ∈
          Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
    intro N
    induction N with
    | zero =>
      intro _
      have := h (-(M : ℤ)) le_rfl (by omega)
      push_cast at this ⊢
      simpa only [zero_add] using this
    | succ N ih =>
      intro hN
      have h1 := h (-(M : ℤ) + (N + 1)) (by omega) (by omega)
      push_cast at h1 ⊢
      refine glue_lip (ih (by omega)) ?_
      rw [← add_assoc (-(M : ℝ)) ((N : ℝ) + 1) 1]; exact h1
  intro ω ω' h1 h2
  have h3 := key (2 * M - 1) (by omega)
  have e1 : -(M : ℝ) + (((2 * M - 1 : ℕ) : ℝ) + 1) = M := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at h3
  rw [abs_le] at h1 h2
  exact h3 ω ω' ⟨by linarith, h1.2⟩ ⟨by linarith, h2.2⟩

end MLC.Near

namespace MLC.Near
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-! ## The arcs and their union -/

/-- the arc `γ_{i,λ}(χ)` of Section 17.2 at `ω = χ + iλ`, in the chart of the edge `(w_i,
w_{i+h})` -/
noncomputable def arc (Z : Cyc C Λ) (i : ℤ) (s ω : ℂ) : ℂ :=
  X₀ ω + ((ω.re / (2 * π) : ℝ) : ℂ) * (Z.δ (i + Z.h) s / Z.δ i s - 1) * X₀ (ω.im * I)

/-- the arcs of the edges at one vertex, one after the other: for `2πm ≤ Re ω ≤ 2π(m+1)` this is
the point
`γ_{i+mh,λ}(χ - 2πm)` in the chart of the edge `(w_{i+mh}, w_{i+(m+1)h})`. -/
noncomputable def par (Z : Cyc C Λ) (i : ℤ) (s ω : ℂ) : ℂ :=
  Z.w (i + ⌊ω.re / (2 * π)⌋ * Z.h) s + Z.δ (i + ⌊ω.re / (2 * π)⌋ * Z.h) s *
    Z.arc (i + ⌊ω.re / (2 * π)⌋ * Z.h) s (ω - 2 * π * ⌊ω.re / (2 * π)⌋)

/-- the same point in the chart at `w_i` -/
noncomputable def chart (Z : Cyc C Λ) (i : ℤ) (s z : ℂ) : ℂ := (z - Z.w i s) / Z.δ i s

lemma of_chart (hs : s.re < Λ) (i : ℤ) (z : ℂ) : Z.w i s + Z.δ i s * Z.chart i s z = z := by
  rw [chart, mul_div_cancel₀ _ (δ_ne hs i)]; ring

lemma chart_of (hs : s.re < Λ) (i : ℤ) (x : ℂ) : Z.chart i s (Z.w i s + Z.δ i s * x) = x := by
  rw [chart, add_sub_cancel_left, mul_div_cancel_left₀ _ (δ_ne hs i)]

lemma arc_right (i : ℤ) (s : ℂ) {ω : ℂ} (hω : ω.re = 0) :
    Z.arc i s (ω + 2 * π) = 1 + Z.δ (i + Z.h) s / Z.δ i s * X₀ ω := by
  have h1 := X₀_add ω 1
  rw [Int.cast_one, mul_one] at h1
  have e : ω = ω.im * I := by apply Complex.ext <;> simp [hω]
  have h2 : (ω + 2 * π).re = 2 * π := by simp [hω]
  have h3 : (ω + 2 * π).im = ω.im := by simp
  rw [arc, h1, h2, h3, ← e, div_self (by positivity)]; push_cast; ring

lemma arc_left (i : ℤ) (s : ℂ) {ω : ℂ} (hω : ω.re = 0) : Z.arc i s ω = X₀ ω := by
  rw [arc, hω]; simp

lemma par_piece (hs : s.re < Λ) (i m : ℤ) {ω : ℂ} (h1 : 2 * π * m ≤ ω.re) (h2 : ω.re ≤ 2 * π * (m
    + 1)) :
    Z.par i s ω = Z.w (i + m * Z.h) s + Z.δ (i + m * Z.h) s * Z.arc (i + m * Z.h)
        s (ω - 2 * π * m) := by
  have hpi : 0 < 2 * π := by positivity
  rcases h2.lt_or_eq with h | h
  · have : ⌊ω.re / (2 * π)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]; constructor <;> linarith
    rw [par, this]
  · have : ⌊ω.re / (2 * π)⌋ = m + 1 := by rw [h,
          mul_div_cancel_left₀ _ hpi.ne']; exact_mod_cast Int.floor_intCast (m + 1)
    have hre : (ω - 2 * π * (m + 1 : ℤ)).re = 0 := by simp [h]
    rw [par, this, arc_left _ _ hre, show ω - 2 * π * m = (ω - 2 * π * (m + 1 : ℤ))
        + 2 * π by push_cast; ring,
      arc_right _ _ hre]
    have h0 := δ_ne (Z := Z) hs (i + m * Z.h)
    rw [show i + (m + 1) * (Z.h : ℤ) = i + m * Z.h + Z.h by ring]
    generalize X₀ (ω - 2 * π * (m + 1 : ℤ)) = X
    have e : Z.δ (i + m * Z.h) s = Z.w (i + m * Z.h + Z.h) s - Z.w (i + m * Z.h) s := rfl
    field_simp; linear_combination -e

lemma par_shift (i m : ℤ) (s ω : ℂ) : Z.par i s (ω + 2 * π * m) = Z.par (i + m * Z.h) s ω := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have : ⌊(ω + 2 * π * m).re / (2 * π)⌋ = ⌊ω.re / (2 * π)⌋ + m := by
    have : (ω + 2 * π * m).re = ω.re + 2 * π * m := by simp
    rw [this, add_div, mul_div_cancel_left₀ _ hpi, Int.floor_add_intCast]
  rw [par, par, this, show i + (⌊ω.re / (2 * π)⌋ + m) * (Z.h : ℤ) = i + m * Z.h + ⌊ω.re / (2 * π)⌋
      * Z.h by ring]
  congr 3; push_cast; ring

lemma arc_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.arc j = Z.arc i := by
  funext s ω; rw [arc, arc, δ_congr h, δ_congr (i := i + Z.h) (j := j + Z.h) (by simpa using h)]

lemma par_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.par j = Z.par i := by
  funext s ω
  have h' : (Z.n : ℤ) ∣ (j + ⌊ω.re / (2 * π)⌋ * Z.h) - (i + ⌊ω.re / (2 * π)⌋ * Z.h) :=
      by simpa using h
  rw [par, par, w_congr h', δ_congr h', arc_congr h']

/-- `δ_{i+mh}/δ_i → 1` for integers `m` -/
lemma ratio_int (hC : 0 < C) (hS : Schottky) (m : ℤ) : Tendsto (fun x : Cyc C Λ × ℂ × ℤ =>
    x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1) (lim C Λ) (𝓝 1) := by
  have := (pos_tendsto (C := C) (Λ := Λ) hC hS (m + 1)).sub (pos_tendsto (C := C) (Λ := Λ) hC hS m)
  push_cast at this
  rw [add_sub_cancel_left] at this
  refine this.congr fun x => ?_
  rw [pos, pos, ← sub_div]; congr 1; simp only [δ]
  rw [show x.2.2 + (m + 1) * (x.1.h : ℤ) = x.2.2 + m * x.1.h + x.1.h by ring]; ring

/-- the correction of one arc, in explicit form -/
lemma corr_bound {a b : ℝ} (ha : 0 < a) : ∃ K > 0, ∀ (p ρ r : ℂ) (η : ℝ), η ≤ 1 → ‖p‖ ≤ η → ‖ρ -
    1‖ ≤ η → ‖r - 1‖ ≤ η →
    ∀ e : ℂ → ℂ, (∀ ω, e ω = p + (ρ - 1) * X₀ ω + ρ * (((ω.re / (2 * π) : ℝ) : ℂ) * (r - 1)
        * X₀ (ω.im * I))) →
      (∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ‖e ω‖ ≤ K * η) ∧
      ∀ ω ω', ω.re ∈ Icc 0 (2 * π) → ω'.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
        ‖e ω - e ω'‖ ≤ K * η * ‖ω - ω'‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K₀, hK₀, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set L := 1 / (1 - Real.exp (-a))
  have hL : 0 < L := one_div_pos.2 (by linarith)
  refine ⟨1 + 3 * K₀ + 3 * L + 2 * K₀, by positivity, fun p ρ r η hη1 hp hρ hr e he => ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hρ2 : ‖ρ‖ ≤ 2 := by
    have := norm_add_le (ρ - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hX : ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ‖X₀ ω‖ ≤ K₀ := fun ω h1 h2 =>
    HK ω h2.1 h2.2 (by rw [abs_of_nonneg h1.1]; exact h1.2)
  have hY : ∀ ω : ℂ, ω.im ∈ Icc a b → ‖X₀ (ω.im * I)‖ ≤ K₀ := fun ω h2 =>
    HK _ (by simpa using h2.1) (by simpa using h2.2) (by simpa using hpi.le)
  have ht : ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ‖((ω.re / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := fun ω h => by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg h.1 hpi.le), div_le_one hpi]; exact h.2
  refine ⟨fun ω h1 h2 => ?_, fun ω ω' h1 h1' h2 h2' => ?_⟩
  · rw [he]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have e1 : ‖ρ - 1‖ * ‖X₀ ω‖ ≤ η * K₀ := by gcongr; exact hX _ h1 h2
    have e2 : ‖ρ‖ * (‖((ω.re / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I)‖) ≤ 2 * (1 * η * K₀)
        := by
      gcongr
      · exact ht _ h1
      · exact hY _ h2
    nlinarith
  · have e0 : e ω - e ω' = (ρ - 1) * (X₀ ω - X₀ ω') + ρ * ((((ω.re - ω'.re) / (2 * π) : ℝ) : ℂ)
      * (r - 1) * X₀ (ω.im * I))
        + ρ * (((ω'.re / (2 * π) : ℝ) : ℂ) * (r - 1) * (X₀ (ω.im * I) - X₀ (ω'.im * I))) := by
      rw [he, he]; push_cast; ring
    rw [e0]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul]
    have n1 : |ω.re - ω'.re| ≤ ‖ω - ω'‖ := by rw [← sub_re]; exact abs_re_le_norm _
    have n2 : |ω.im - ω'.im| ≤ ‖ω - ω'‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have e1 : ‖ρ - 1‖ * ‖X₀ ω - X₀ ω'‖ ≤ η * (L * ‖ω - ω'‖) := by gcongr; exact X₀_lip ha h2.1 h2'.1
    have e2 : ‖ρ‖ * (‖(((ω.re - ω'.re) / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I)‖)
        ≤ 2 * (‖ω - ω'‖ * η * K₀) := by
      gcongr
      · rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
        nlinarith [Real.pi_gt_three, norm_nonneg (ω - ω')]
      · exact hY _ h2
    have e3 : ‖ρ‖ * (‖((ω'.re / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I) - X₀ (ω'.im * I)‖)
        ≤ 2 * (1 * η * (L * ‖ω - ω'‖)) := by
      gcongr
      · exact ht _ h1'
      · refine (X₀_lip ha (by simpa using h2.1) (by simpa using h2'.1)).trans ?_
        rw [← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real]
        gcongr; exact n2
    have : 0 ≤ η * ‖ω - ω'‖ := by positivity
    nlinarith

/-- **Lemma 17.1(b)**, in the form used: the arcs of the edges at one vertex, in the chart of one
of them, are within `ε` of
the uncorrected arcs, together with difference quotients in `χ` and `λ`. -/
theorem par_close (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (M : ℕ)
    : ∀ᶠ x in lim C Λ,
    (∀ ω, |ω.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ‖x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω)
        - X₀ ω‖ ≤ ε) ∧
    ∀ ω ω', |ω.re| ≤ 2 * π * M → |ω'.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖(x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω) - X₀ ω) - (x.1.chart x.2.2 x.2.1 (x.1.par
          x.2.2 x.2.1 ω') - X₀ ω')‖
        ≤ ε * ‖ω - ω'‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := corr_bound (a := a) (b := b) ha
  set η := min 1 (ε / K)
  have hη : 0 < η := by positivity
  have hηε : K * η ≤ ε := by
    calc _ ≤ K * (ε / K) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  have hev : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(M + 1 : ℤ)) (M + 1), ‖x.1.pos x.2.2 m x.2.1 - (m
      : ℂ)‖ ≤ η ∧
      ‖x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1 - 1‖ ≤ η ∧
      ‖x.1.δ (x.2.2 + m * x.1.h + x.1.h) x.2.1 / x.1.δ (x.2.2 + m * x.1.h) x.2.1 - 1‖ ≤ η := by
    rw [Filter.eventually_all_finset]
    intro m _
    have h1 := Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) η hη
    have h2 := Metric.tendsto_nhds.1 (ratio_int (C := C) (Λ := Λ) hC hS m) η hη
    have h3 := Metric.tendsto_nhds.1 ((ratio_tendsto (C := C) (Λ := Λ) hC hS).comp (tendsto_shift
        fun Z => m * Z.h)) η hη
    filter_upwards [h1, h2, h3] with x h1 h2 h3
    rw [dist_eq_norm_sub] at h1 h2 h3
    exact ⟨h1.le, h2.le, h3.le⟩
  filter_upwards [hev, lim_s Λ] with x h1 hs
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 hs ⊢
  set e : ℂ → ℂ := fun ω => Z.chart i s (Z.par i s ω) - X₀ ω
  have hpiece : ∀ m : ℤ, -(M + 1 : ℤ) ≤ m → m ≤ M + 1 →
      (∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω.im ∈ Icc a b → ‖e ω‖ ≤ K * η) ∧
      ∀ ω ω' : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω'.re ∈ Icc (2 * π * m)
          (2 * π * (m + 1)) →
        ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ K * η * ‖ω - ω'‖ := by
    intro m hm1 hm2
    obtain ⟨p1, p2, p3⟩ := h1 m (Finset.mem_Icc.2 ⟨hm1, hm2⟩)
    obtain ⟨H1, H2⟩ := HK _ _ _ η (min_le_left _ _) p1 p2 p3 _ (fun ω => rfl)
    have hre : ∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → (ω - 2 * π * m).re ∈ Icc 0 (2 *
        π) := fun ω h => by
      have : (ω - 2 * π * m).re = ω.re - 2 * π * m := by simp
      rw [this]; constructor <;> linarith [h.1, h.2]
    have him : ∀ ω : ℂ, (ω - 2 * π * m).im = ω.im := fun ω => by simp
    have he : ∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → e ω = (Z.pos i m s - m)
        + (Z.δ (i + m * Z.h) s / Z.δ i s - 1) * X₀ (ω - 2 * π * m) + Z.δ (i + m * Z.h) s / Z.δ i s *
          ((((ω - 2 * π * m).re / (2 * π) : ℝ) : ℂ) * (Z.δ (i + m * Z.h + Z.h) s / Z.δ (i + m *
              Z.h) s - 1)
            * X₀ ((ω - 2 * π * m).im * I)) := fun ω h => by
      have h0 := X₀_add (ω - 2 * π * m) m
      rw [sub_add_cancel] at h0
      simp only [e]
      rw [h0, par_piece hs i m h.1 h.2, chart, pos, arc, add_sub_right_comm, add_div,
          mul_div_right_comm]; ring
    refine ⟨fun ω h h' => ?_, fun ω ω' h h' hi hi' => ?_⟩
    · rw [he ω h]; exact H1 _ (hre _ h) (by rw [him]; exact h')
    · have := H2 _ _ (hre _ h) (hre _ h') (by rw [him]; exact hi) (by rw [him]; exact hi')
      rw [he ω h, he ω' h']
      rwa [sub_sub_sub_cancel_right] at this
  constructor
  · intro ω h1 h2
    have hfl := Int.floor_le (ω.re / (2 * π))
    have hfl2 := Int.lt_floor_add_one (ω.re / (2 * π))
    rw [le_div_iff₀ hpi] at hfl
    rw [div_lt_iff₀ hpi] at hfl2
    rw [abs_le] at h1
    have g1 : -(M + 1 : ℤ) ≤ ⌊ω.re / (2 * π)⌋ := by
      rw [Int.le_floor, le_div_iff₀ hpi]; push_cast; linarith [h1.1]
    have g2 : ⌊ω.re / (2 * π)⌋ ≤ M + 1 := by
      have : (⌊ω.re / (2 * π)⌋ : ℝ) ≤ M := by
        by_contra hc; push Not at hc
        nlinarith [h1.2]
      have : ⌊ω.re / (2 * π)⌋ ≤ M := by exact_mod_cast this
      omega
    exact ((hpiece _ g1 g2).1 ω ⟨by linarith, by linarith⟩ h2).trans hηε
  · intro ω ω' h1 h1' h2 h2'
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h3 := (hpiece 0 (by simp) (by simp)).2 ω ω'
      simp only [Nat.cast_zero, mul_zero, abs_nonpos_iff] at h1 h1'
      exact (h3 (by simp [h1, hpi.le]) (by simp [h1', hpi.le]) h2 h2').trans (by gcongr)
    · refine (lip_strip (e := e) (ε := K * η) M (fun m hm1 hm2 => (hpiece m (by omega)
        (by omega)).2) hM ω ω' h1 h1' h2 h2').trans ?_
      gcongr

lemma re_red (ω : ℂ) : ∃ (m : ℤ) (ω₁ : ℂ), ω = ω₁ + 2 * π * m ∧ ω₁.re ∈ Icc 0 (2 * π) ∧ ω₁.im =
    ω.im := by
  have hpi : 0 < 2 * π := by positivity
  have hfl := Int.floor_le (ω.re / (2 * π))
  have hfl2 := Int.lt_floor_add_one (ω.re / (2 * π))
  rw [le_div_iff₀ hpi] at hfl
  rw [div_lt_iff₀ hpi] at hfl2
  refine ⟨⌊ω.re / (2 * π)⌋, ω - 2 * π * ⌊ω.re / (2 * π)⌋, by ring, ?_, by simp⟩
  have : (ω - 2 * π * ⌊ω.re / (2 * π)⌋).re = ω.re - 2 * π * ⌊ω.re / (2 * π)⌋ := by simp
  rw [this]; constructor <;> linarith

lemma norm_D₀_le {ω : ℂ} (h : 0 < ω.im) : ‖D₀ ω‖ ≤ 4 * π := by
  rw [D₀, norm_mul]
  have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have h2 := norm_add_le (1 : ℂ) (exp (I * ω))
  rw [norm_one] at h2
  rw [this]; nlinarith [norm_q_lt h, Real.pi_pos]

/-- **The collar is open, with estimates**: points near a point of the collar are points of the
collar, with the expected
parameters. This contains Lemma 17.2(a). -/
theorem par_inv (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ d > 0,
    ∀ᶠ x in lim C Λ,
    ∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∀ u : ℂ, ‖u‖ ≤ d →
      ∃ ω', x.1.par x.2.2 x.2.1 ω' = x.1.par x.2.2 x.2.1 ω + x.1.δ x.2.2 x.2.1 * u ∧ ‖ω' - ω - D₀
          ω * u‖ ≤ ε * ‖u‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set η := min (1 / (16 * π)) (ε / (64 * π ^ 2))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / (16 * π) := min_le_left _ _
  have hη2 : 64 * π ^ 2 * η ≤ ε := by
    calc _ ≤ 64 * π ^ 2 * (ε / (64 * π ^ 2)) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  obtain ⟨ρ, hρ, Hρ⟩ := X₀_approx (a := a) ha hη
  refine ⟨min ρ (min (a / 2) 1) / (8 * π), by positivity, ?_⟩
  filter_upwards [par_close hC hS (a := a / 2) (b := b + 1) (by positivity) hη 2, lim_s Λ]
      with x h1 hs ω hre him u hu
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 hs ⊢
  have hω0 : 0 < ω.im := ha.trans_le him.1
  set q : ℂ → ℂ := fun ω => Z.chart i s (Z.par i s ω)
  set r := 8 * π * ‖u‖
  have hr : r ≤ min ρ (min (a / 2) 1) := by
    simp only [r]; rw [le_div_iff₀ (by positivity)] at hu; linarith
  have hr0 : 0 ≤ r := by positivity
  let f' : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ (1 / D₀ ω)
  have hf' : ∀ v, f' v = 1 / D₀ ω * v := fun v => by
    simp only [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  let g : f'.NonlinearRightInverse :=
    { toFun := fun v => D₀ ω * v
      nnNorm := ⟨4 * π, by positivity⟩
      bound' := fun v => by rw [norm_mul]; exact
        mul_le_mul_of_nonneg_right (norm_D₀_le hω0) (norm_nonneg v)
      right_inv' := fun v => by rw [hf', ← mul_assoc, one_div_mul_cancel (D₀_ne hω0), one_mul] }
  have hin : ∀ y ∈ closedBall ω r, |y.re| ≤ 2 * π * (2 : ℕ) ∧ y.im ∈ Icc (a / 2) (b + 1)
      ∧ ‖y - ω‖ ≤ ρ := fun y hy => by
    rw [mem_closedBall_iff_norm] at hy
    have e1 := hy.trans hr
    have e2 := abs_le.1 ((abs_re_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    have e3 := abs_le.1 ((abs_im_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have e4 := abs_le.1 ((abs_im_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    rw [sub_re] at e2; rw [sub_im] at e3 e4
    refine ⟨?_, ⟨by linarith [him.1], by linarith [him.2]⟩, e1.trans (min_le_left _ _)⟩
    rw [abs_le]; push_cast; constructor <;> linarith [hre.1, hre.2]
  have hc : ∀ y ∈ closedBall ω r, ∀ z ∈ closedBall ω r, ‖q y - q z - 1 / D₀ ω * (y - z)‖ ≤ 2 * η *
      ‖y - z‖ := by
    intro y hy z hz
    obtain ⟨y1, y2, y3⟩ := hin y hy
    obtain ⟨z1, z2, z3⟩ := hin z hz
    have e1 := h1.2 y z y1 z1 y2 z2
    have e2 := Hρ ω y z him.1 y3 z3
    have e3 := norm_add_le ((q y - X₀ y) - (q z - X₀ z)) (X₀ y - X₀ z - 1 / D₀ ω * (y - z))
    rw [show (q y - X₀ y) - (q z - X₀ z) + (X₀ y - X₀ z - 1 / D₀ ω * (y - z)) = q y - q z - 1 / D₀
        ω * (y - z) by ring] at e3
    linarith
  have hA : ApproximatesLinearOn q f' (closedBall ω r) ⟨2 * η, by positivity⟩ := fun y hy z hz => by
    rw [hf']; exact hc y hy z hz
  have hsurj := hA.surjOn_closedBall_of_nonlinearRightInverse g hr0 Subset.rfl
  have hu' : q ω + u ∈ closedBall (q ω) ((((g.nnNorm : NNReal) : ℝ)⁻¹ - ((⟨2 * η, by positivity⟩
      : NNReal) : ℝ)) * r) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    change ‖u‖ ≤ ((4 * π)⁻¹ - 2 * η) * (8 * π * ‖u‖)
    have : 1 / (8 * π) ≤ (4 * π)⁻¹ - 2 * η := by
      have : 2 * η ≤ 1 / (8 * π) := by
        calc _ ≤ 2 * (1 / (16 * π)) := by gcongr
          _ = _ := by field_simp; norm_num
      have e : (4 * π)⁻¹ = 1 / (8 * π) + 1 / (8 * π) := by field_simp; norm_num
      linarith
    calc ‖u‖ = 1 / (8 * π) * (8 * π * ‖u‖) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨ω', hω', hq⟩ := hsurj hu'
  refine ⟨ω', ?_, ?_⟩
  · rw [← of_chart hs i (Z.par i s ω'), ← of_chart hs i (Z.par i s ω), add_assoc, ← mul_add]
    congr 2
  · have e1 := hc ω' hω' ω (mem_closedBall_self hr0)
    rw [hq, add_sub_cancel_left] at e1
    have e2 : ω' - ω - D₀ ω * u = -(D₀ ω * (u - 1 / D₀ ω * (ω' - ω))) := by
      have := D₀_ne hω0; field_simp; ring
    have e3 : ‖ω' - ω‖ ≤ 8 * π * ‖u‖ := mem_closedBall_iff_norm.1 hω'
    rw [e2, norm_neg, norm_mul]
    calc _ ≤ 4 * π * (2 * η * (8 * π * ‖u‖)) := by gcongr; exacts [norm_D₀_le hω0, e1.trans (by
      gcongr)]
      _ = 64 * π ^ 2 * η * ‖u‖ := by ring
      _ ≤ _ := by gcongr

/-- the points of the collars in a large disk about `w_i` -/
theorem par_loc (hC : 0 < C) (hS : Schottky) {a b A ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ M : ℕ,
    ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω' x₀ : ℂ), ω'.re ∈ Icc 0 (2 * π) → ω'.im ∈ Icc a b → ‖x₀‖ ≤ A →
      x.1.w x.2.2 x.2.1 + x.1.δ x.2.2 x.2.1 * x₀ = x.1.par j x.2.1 ω' → ∃ m : ℤ, |m| ≤ M ∧
        (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h) ∧ x.1.par j x.2.1 ω' = x.1.par x.2.2 x.2.1 (ω' + 2 *
            π * m) ∧
        ‖x₀ - X₀ (ω' + 2 * π * m)‖ ≤ ε := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  set A' := max A (K + 1) + 1
  have hA' : 0 < A' := by have := le_max_right A (K + 1); simp only [A']; linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * A' + 1)
  refine ⟨M, ?_⟩
  filter_upwards [all_index (par_close (C := C) (Λ := Λ) hC hS (b := b) ha one_pos 1),
    par_close (C := C) (Λ := Λ) hC hS (b := b) ha hε (M + 1), prop_15_6_c hC hS hA', lim_s Λ]
        with x h1 h2 h3 hs j ω' x₀ hre him hx he
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs hx he ⊢
  have hre' : |ω'.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have e1 := (h1 j).1 ω' (by simpa using hre') him
  have e2 : ‖Z.chart j s (Z.par j s ω')‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart j s (Z.par j s ω') - X₀ ω') (X₀ ω')
    rw [sub_add_cancel] at this
    linarith [HK ω' him.1 him.2 hre']
  have e3 : Z.w j s - Z.w i s = Z.δ i s * x₀ - Z.δ j s * Z.chart j s (Z.par j s ω') := by
    have := of_chart (Z := Z) hs j (Z.par j s ω'); linear_combination this - he
  have d1 : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hs i)
  have d2 : 0 < ‖Z.δ j s‖ := norm_pos_iff.2 (δ_ne hs j)
  obtain ⟨m, hm, hd⟩ := h3 j (by
    rw [e3]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul]
    have := le_max_left A (K + 1)
    have := le_max_right A (K + 1)
    refine add_lt_add ?_ ?_
    · rw [mul_comm]; gcongr; simp only [A']; linarith
    · rw [mul_comm]; gcongr; simp only [A']; linarith)
  have hmM : |m| ≤ M := by
    have : ((|m| : ℤ) : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hp : Z.par j s ω' = Z.par i s (ω' + 2 * π * m) := by rw [par_shift, par_congr hd]
  refine ⟨m, hmM, hd, hp, ?_⟩
  have e4 := h2.1 (ω' + 2 * π * m) (by
    have : (ω' + 2 * π * m).re = ω'.re + 2 * π * m := by simp
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hpi]
    have : |(m : ℝ)| ≤ M := by exact_mod_cast hmM
    push_cast; nlinarith) (by simpa using him)
  rwa [← hp, ← he, chart_of hs] at e4

/-- **Disjointness in Lemma 17.1(a)** and simplicity of the curves: a point of the collars
determines its level and its place. -/
theorem par_inj (hC : 0 < C) (hS : Schottky) {a b : ℝ} (ha : 0 < a) : ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω ω' : ℂ), ω.re ∈ Icc 0 (2 * π) → ω'.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ω'.im ∈
        Icc a b →
      x.1.par x.2.2 x.2.1 ω = x.1.par j x.2.1 ω' → ∃ m : ℤ, (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h)
          ∧ ω = ω' + 2 * π * m := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  obtain ⟨M, hM⟩ := par_loc (C := C) (Λ := Λ) hC hS (a := a) (b := b) (A := K + 1) ha one_pos
  obtain ⟨c, hc, Hc⟩ := X₀_lower (a := a) (B := 2 * π * (M + 2) + |b - a| + 1) ha (by positivity)
  filter_upwards [hM, par_close (C := C) (Λ := Λ) hC hS (b := b) ha one_pos 1,
    par_close (C := C) (Λ := Λ) hC hS (b := b) ha (ε := c / 2) (by positivity) (M + 1), lim_s Λ]
    with x h1 h2 h3 hs j ω ω' hre hre' him him' he
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs he ⊢
  have hω : |ω.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have e2 : ‖Z.chart i s (Z.par i s ω)‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart i s (Z.par i s ω) - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [HK ω him.1 him.2 hω, h2.1 ω (by simpa using hω) him]
  obtain ⟨m, hmM, hd, hp, -⟩ := h1 j ω' _ hre' him' e2 (by rw [of_chart hs, he])
  refine ⟨m, hd, ?_⟩
  have hm : |(m : ℝ)| ≤ M := by exact_mod_cast hmM
  have hre2 : (ω' + 2 * π * m).re = ω'.re + 2 * π * m := by simp
  have him2 : (ω' + 2 * π * m).im = ω'.im := by simp
  have hb : |(ω' + 2 * π * m).re| ≤ 2 * π * (M + 1 : ℕ) := by
    rw [hre2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hpi, abs_of_nonneg hre'.1]; push_cast; nlinarith [hre'.2]
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e3 := h3.2 ω (ω' + 2 * π * m) (hω.trans (by push_cast; nlinarith)) hb him (by rwa [him2])
  rw [he, hp] at e3
  have e4 := Hc ω (ω' + 2 * π * m) him.1 (by rw [him2]; exact him'.1) (by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im, him2]
    have g1 : |ω.re - (ω' + 2 * π * m).re| ≤ 2 * π + 2 * π * (M + 1) := by
      refine (abs_sub _ _).trans ?_
      push_cast at hb; linarith
    have g2 : |ω.im - ω'.im| ≤ |b - a| := by
      rw [abs_of_nonneg (by linarith [him.1, him.2] : (0 : ℝ) ≤ b - a), abs_le]; constructor <;>
          linarith [him.1, him.2, him'.1, him'.2]
    linarith)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at e3
  have : ‖ω - (ω' + 2 * π * m)‖ = 0 := by nlinarith [norm_nonneg (ω - (ω' + 2 * π * m))]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Lemma 17.2(b)**, for all multipliers near `1`: one turn moves the parameter `ω = χ + iλ` by
`i(μ-1)(1 + o(1))`. -/
theorem par_step (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    : ∀ᶠ x in lim C Λ,
    ∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ ω', x.1.par x.2.2 x.2.1 ω' =
        x.1.par x.2.2 x.2.1 ω
      + t * ((f (x.1.c x.2.1))^[x.1.n] (x.1.par x.2.2 x.2.1 ω) - x.1.par x.2.2 x.2.1 ω) ∧
        ‖ω' - ω - I * exp x.2.1 * t‖ ≤ ε * ‖exp x.2.1 * t‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  -- `V` on the disk of radius `K + 1`
  have hVc : ContinuousOn Vinf (closedBall 0 (K + 1)) := fun y _ => (hasDerivAt_Vinf
      y).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (K + 1)).exists_bound_of_continuousOn hVc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
  set η := min 1 (ε / (2 * (8 * π)))
  have hη : 0 < η := by positivity
  have hηε : 8 * π * η ≤ ε / 2 := by
    calc _ ≤ 8 * π * (ε / (2 * (8 * π))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨r, hr, Hr⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℂ) (K + 1)).uniformContinuousOn_of_continuous hVc) η hη
  obtain ⟨d, hd, H⟩ := par_inv (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε := ε / (2 * (B + 1)))
      ha (by positivity)
  filter_upwards [H, par_close (C := C) (Λ := Λ) hC hS (b := b) ha (ε := min 1 r) (by positivity) 1,
    prop_15_6_a (C := C) (Λ := Λ) hC hS (A := K + 1) (by linarith) hη, lim_s Λ, lim_s (Real.log (d
        / (B + 1)))]
    with x h1 h2 h3 hs hs2 ω hre him t ht
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs hs2 ⊢
  have hω0 : 0 < ω.im := ha.trans_le him.1
  have hω : |ω.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  set q := Z.chart i s (Z.par i s ω)
  have e1 := h2.1 ω (by simpa using hω) him
  have e0 := HK ω him.1 him.2 hω
  have e2 : ‖q‖ ≤ K + 1 := by
    have := norm_add_le (q - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [e1.trans (min_le_left _ _)]
  have e3 := (h3 q e2).1
  have e4 := Hr q (by simpa using e2) (X₀ ω) (by simp; linarith)
      (by rw [dist_eq_norm_sub]; exact e1.trans (min_le_right _ _))
  rw [dist_eq_norm_sub] at e4
  have e5 : ‖Z.V i s q‖ ≤ B + 1 := by
    have := norm_add_le (Z.V i s q - Vinf q) (Vinf q)
    rw [sub_add_cancel] at this
    linarith [hB q (by simpa using e2), e3.trans (min_le_left _ _)]
  have hexp : ‖exp s‖ ≤ d / (B + 1) := by
    rw [norm_exp, ← Real.exp_log (show 0 < d / (B + 1) by positivity)]; exact Real.exp_le_exp.2
        hs2.le
  have hF : (f (Z.c s))^[Z.n] (Z.par i s ω) - Z.par i s ω = Z.δ i s * (exp s * Z.V i s q) := by
    have h0 := δ_ne (Z := Z) hs i
    rw [V, ret_n, of_chart hs]
    simp only [q, chart]
    have := exp_ne_zero s
    field_simp; ring
  obtain ⟨ω', h4, h5⟩ := h1 ω hre him (t * exp s * Z.V i s q) (by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (d / (B + 1)) * (B + 1) := by gcongr
      _ = d := by field_simp)
  refine ⟨ω', by rw [h4, hF]; ring, ?_⟩
  have h6 : D₀ ω * (t * exp s * Z.V i s q) - I * exp s * t = exp s * t * (D₀ ω * (Z.V i s q - Vinf
      (X₀ ω))) := by
    have := Vinf_X₀ hω0; linear_combination (exp s * t) * this
  have h7 : ‖D₀ ω * (t * exp s * Z.V i s q) - I * exp s * t‖ ≤ ε / 2 * ‖exp s * t‖ := by
    rw [h6, norm_mul, norm_mul (D₀ ω), mul_comm]
    have h8 : ‖Z.V i s q - Vinf (X₀ ω)‖ ≤ 2 * η := by
      have := norm_add_le (Z.V i s q - Vinf q) (Vinf q - Vinf (X₀ ω))
      rw [sub_add_sub_cancel] at this; linarith
    have h9 : ‖D₀ ω‖ * ‖Z.V i s q - Vinf (X₀ ω)‖ ≤ 4 * π * (2 * η) :=
        by gcongr; exact norm_D₀_le hω0
    gcongr; linarith
  have h8 : ε / (2 * (B + 1)) * ‖t * exp s * Z.V i s q‖ ≤ ε / 2 * ‖exp s * t‖ := by
    rw [norm_mul, mul_comm t]
    calc _ ≤ ε / (2 * (B + 1)) * (‖exp s * t‖ * (B + 1)) := by gcongr
      _ = _ := by field_simp
  have := norm_add_le (ω' - ω - D₀ ω * (t * exp s * Z.V i s q)) (D₀ ω * (t * exp s * Z.V i s q)
      - I * exp s * t)
  rw [sub_add_sub_cancel] at this
  linarith

/-- the function `E(x) = 1 - e^{-2πix}` of Section 16.1 -/
noncomputable def E (x : ℂ) : ℂ := 1 - exp (-(2 * π * I * x))

lemma E_X₀ {ω : ℂ} (h : 0 < ω.im) : E (X₀ ω) = -exp (-(I * ω)) := by
  have h1 := one_add_q_ne h
  have h2 := exp_ne_zero (I * ω)
  rw [E, exp_neg, exp_X₀ h, exp_neg]; field_simp; ring

lemma norm_E_X₀ {ω : ℂ} (h : 0 < ω.im) : ‖E (X₀ ω)‖ = Real.exp ω.im := by
  rw [E_X₀ h, norm_neg, norm_exp]; simp

lemma continuous_E : Continuous E := by unfold E; fun_prop

/-- points of a disk about `w_i` with `|E|` below `e^λ` are on no curve of level `λ` -/
theorem par_below (hC : 0 < C) (hS : Schottky) {a b A η : ℝ} (ha : 0 < a) (hη : 0 < η)
    : ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω' x₀ : ℂ), ω'.im ∈ Icc a b → ‖x₀‖ ≤ A → ‖E x₀‖ ≤ Real.exp ω'.im - η →
      x.1.w x.2.2 x.2.1 + x.1.δ x.2.2 x.2.1 * x₀ ≠ x.1.par j x.2.1 ω' := by
  obtain ⟨r, hr, Hr⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℂ) (A + 1)).uniformContinuousOn_of_continuous
        continuous_E.continuousOn) (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := par_loc (C := C) (Λ := Λ) hC hS (a := a) (b := b) (A := A) ha (ε := min 1 r)
      (by positivity)
  filter_upwards [hM] with x h1 j ω' x₀ him hx hE he
  obtain ⟨m, ω₁, rfl, hre, him1⟩ := re_red ω'
  rw [par_shift] at he
  rw [← him1] at him hE
  obtain ⟨m', -, -, -, h2⟩ := h1 _ ω₁ x₀ hre him hx he
  have him2 : (ω₁ + 2 * π * m').im = ω₁.im := by simp
  have h3 : ‖X₀ (ω₁ + 2 * π * m')‖ ≤ A + 1 := by
    have := norm_sub_le x₀ (x₀ - X₀ (ω₁ + 2 * π * m'))
    rw [sub_sub_cancel] at this; linarith [h2.trans (min_le_left _ _)]
  have h4 := Hr x₀ (by simp; linarith) _ (by simpa using h3)
    (by rw [dist_eq_norm_sub]; exact h2.trans (min_le_right _ _))
  rw [dist_eq_norm_sub, norm_sub_rev] at h4
  have h5 := norm_sub_norm_le (E (X₀ (ω₁ + 2 * π * m'))) (E x₀)
  rw [norm_E_X₀ (by rw [him2]; exact ha.trans_le him.1), him2] at h5
  linarith

end Cyc
end MLC.Near

namespace MLC.Near
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-! ## The collars at one real multiplier -/

/-- `i` and `j` belong to the same vertex -/
def Same (Z : Cyc C Λ) (i j : ℤ) : Prop := ∃ m : ℤ, (Z.n : ℤ) ∣ j - (i + m * Z.h)

lemma Same.refl (i : ℤ) : Z.Same i i := ⟨0, by simp⟩

lemma Same.symm {i j : ℤ} (h : Z.Same i j) : Z.Same j i := by
  obtain ⟨m, hm⟩ := h
  exact ⟨-m, by rw [show i - (j + -m * Z.h) = -(j - (i + m * Z.h)) by ring, dvd_neg]; exact hm⟩

lemma Same.trans {i j l : ℤ} (h : Z.Same i j) (h' : Z.Same j l) : Z.Same i l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  exact ⟨m + m', by have := dvd_add hm hm'; rwa [show j - (i + m * Z.h) + (l - (j + m' * Z.h)) =
      l - (i + (m + m') * Z.h) by ring] at this⟩

lemma Same.shift (i m : ℤ) : Z.Same i (i + m * Z.h) := ⟨m, by simp⟩

/-- the closed curve `Γ_R`, `R = e^λ`, at the vertex of `w_i` (`curve_eq_arcs` gives the paper's
description) -/
def curve (Z : Cyc C Λ) (i : ℤ) (s : ℂ) (lam : ℝ) : Set ℂ := {z | ∃ ω : ℂ, ω.im = lam ∧ z =
    Z.par i s ω}

/-- the closed inside of `Γ_R` -/
def inside (Z : Cyc C Λ) (i : ℤ) (s : ℂ) (lam : ℝ) : Set ℂ := fill (Z.curve i s lam)

/-- `Γ_R` is the union of the `k` arcs of level `λ` at the vertex, each in the chart of its edge -/
lemma curve_eq_arcs (hs : s.re < Λ) (i : ℤ) (lam : ℝ) : Z.curve i s lam =
    ⋃ m ∈ Finset.range Z.k, (fun χ : ℝ => Z.w (i + (m : ℤ) * Z.h) s + Z.δ (i + (m : ℤ) * Z.h)
        s * Z.arc (i + (m : ℤ) * Z.h) s (χ + lam * I)) ''
      Icc 0 (2 * π) := by
  have hpi : 0 < 2 * π := by positivity
  have hk : (0 : ℤ) < Z.k := by have := Z.two_le; omega
  have key : ∀ (m : ℤ) (χ : ℝ), χ ∈ Icc 0 (2 * π) → Z.par (i + m * Z.h) s (χ + lam * I) =
      Z.w (i + m * Z.h) s + Z.δ (i + m * Z.h) s * Z.arc (i + m * Z.h) s (χ + lam * I) :=
          fun m χ h => by
    have := par_piece (Z := Z) hs (i + m * Z.h) 0 (ω := χ + lam * I) (by simpa using h.1)
        (by simpa using h.2)
    simpa using this
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_range]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
    have e1 := Int.emod_nonneg m hk.ne'
    have e2 := Int.emod_lt_of_pos m hk
    have e3 : (Z.n : ℤ) ∣ (i + m * Z.h) - (i + m % Z.k * Z.h) := by
      have h1 : (i + m * (Z.h : ℤ)) - (i + m % Z.k * Z.h) = m / Z.k * (Z.k * Z.h) := by
        have := Int.emod_add_mul_ediv m Z.k; linear_combination -(Z.h : ℤ) * this
      rw [h1]; exact Dvd.dvd.mul_left Z.kh _
    refine ⟨(m % Z.k).toNat, by omega, ω₁.re, hre, ?_⟩
    have e4 : ((ω₁.re : ℝ) : ℂ) + lam * I = ω₁ := by
      apply Complex.ext
      · simp
      · rw [him, hω]; simp
    rw [Int.toNat_of_nonneg e1]
    simp only
    rw [← key _ _ hre, e4, par_shift, par_congr e3]
  · rintro ⟨m, -, χ, hχ, rfl⟩
    refine ⟨χ + lam * I + 2 * π * (m : ℤ), by simp, ?_⟩
    simp only
    rw [par_shift, key _ _ hχ]

lemma curve_same {i j : ℤ} (h : Z.Same i j) (s : ℂ) (lam : ℝ) : Z.curve j s lam =
    Z.curve i s lam := by
  obtain ⟨m, hm⟩ := h
  ext z
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨ω + 2 * π * m, by simpa using hω, by rw [par_shift, par_congr hm]⟩
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨ω - 2 * π * m, by simpa using hω, ?_⟩
    rw [par_congr hm, ← par_shift, sub_add_cancel]

lemma inside_same {i j : ℤ} (h : Z.Same i j) (s : ℂ) (lam : ℝ) : Z.inside j s lam =
    Z.inside i s lam := by
  rw [inside, inside, curve_same h]

/-- What Sections 15 and 17.2 give at one real multiplier `μ = 1 - κ` for the levels in `[a, b]`;
`c` is a level between. -/
structure Good (Z : Cyc C Λ) (s : ℂ) (a c b : ℝ) : Prop where
  hs : s.re < Λ
  a_pos : 0 < a
  ac : a < c
  cb : c ≤ b
  real : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ 2 * κ ≤ c - a ∧ exp s = -κ
  inj : ∀ (i j : ℤ) (ω ω' : ℂ), ω.im ∈ Icc a b → ω'.im ∈ Icc a b → Z.par i s ω = Z.par j s ω' →
    ∃ m : ℤ, (Z.n : ℤ) ∣ j - (i + m * Z.h) ∧ ω = ω' + 2 * π * m
  inv : ∀ (i : ℤ) (ω : ℂ), ω.im ∈ Icc a b → ∀ ε > 0, ∃ d > 0, ∀ v : ℂ, ‖v‖ < d →
    ∃ ω', ‖ω' - ω‖ < ε ∧ Z.par i s ω' = Z.par i s ω + v
  cont : ∀ i, ContinuousOn (Z.par i s) {ω | ω.im ∈ Icc a b}
  mid : ∀ (i : ℤ) (lam : ℝ), lam ∈ Icc a b → ∀ ε > 0, ∃ τ > 0, ∀ t : ℝ, |t| ≤ τ → ∃ ω',
    Z.par i s ω' = Z.par i s (π + lam * I) + Z.δ i s * (t * I) ∧ |ω'.im - lam| < ε ∧ (0 < t → lam
        < ω'.im) ∧
      (t < 0 → ω'.im < lam)
  side : ∀ (i : ℤ) (lam : ℝ), lam ∈ Icc a b → ∀ᶠ τ : ℝ in 𝓝 0,
    0 ≤ ((Z.chart i s (Z.par i s (π + τ + lam * I)) - Z.chart i s (Z.par i s (π + lam * I))).re -
        τ / 100) * τ
  step : ∀ (i : ℤ) (ω : ℂ), ω.im ∈ Icc a b → ∀ t : ℝ, |t| ≤ 1 → ∃ ω', Z.par i s ω' = Z.par i s ω
    + t * ((f (Z.c s))^[Z.n] (Z.par i s ω) - Z.par i s ω) ∧ ‖ω' - ω - I * exp s * t‖ ≤ 1 / 2 *
        ‖exp s * t‖
  low : ∀ i : ℤ, ∃ S : Set ℂ, IsPreconnected S ∧ Z.w i s ∈ S ∧ (∃ ω', Z.par i s ω' ∈ S ∧ a ≤ ω'.im
      ∧ ω'.im < c) ∧
    ∀ (j : ℤ) (ω : ℂ), ω.im ∈ Icc c b → Z.par j s ω ∉ S

lemma D₀_mid (lam : ℝ) : D₀ (π + lam * I) = ((2 * π * (1 - Real.exp (-lam)) : ℝ) : ℂ) := by
  rw [D₀, show I * (π + lam * I) = π * I + (-lam : ℝ) by push_cast; linear_combination (lam : ℂ)
      * I_sq, exp_add, exp_pi_mul_I,
    ← ofReal_exp]
  push_cast; ring
private lemma middle_imaginary_displacement {β lam displacement slope ε t : ℝ}
    (hβ : 0 < β) (hlo : β ≤ slope) (hhi : slope ≤ 2 * π)
    (herror : |displacement - lam - slope * t| ≤ min 1 (β / 2) * |t|)
    (hε : 0 < ε) (ht : |t| ≤ ε / (4 * π + 2)) :
    |displacement - lam| < ε ∧ (0 < t → lam < displacement) ∧
      (t < 0 → displacement < lam) := by
  have hslope : 0 ≤ slope := hβ.le.trans hlo
  have he1 := herror.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg t))
  have he2 := herror.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg t))
  rw [one_mul] at he1
  refine ⟨?_, fun ht0 => ?_, fun ht0 => ?_⟩
  · calc
      |displacement - lam| ≤ |displacement - lam - slope * t| + |slope * t| := by
        have h := abs_add_le (displacement - lam - slope * t) (slope * t)
        rwa [sub_add_cancel] at h
      _ ≤ (2 * π + 1) * |t| := by
        rw [abs_mul, abs_of_nonneg hslope, add_mul, one_mul, add_comm (2 * π * |t|)]
        exact add_le_add he1 (mul_le_mul_of_nonneg_right hhi (abs_nonneg t))
      _ ≤ ε / 2 := by
        convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * π + 1) using 1
        field_simp
        ring
      _ < ε := by linarith
  · rw [abs_of_pos ht0] at he2
    have h := mul_le_mul_of_nonneg_right hlo ht0.le
    have hhalf := mul_pos (show 0 < β / 2 by positivity) ht0
    linarith only [(abs_le.mp he2).1, h, hhalf]
  · rw [abs_of_neg ht0] at he2
    have h := mul_le_mul_of_nonpos_right hlo ht0.le
    have hhalf := mul_neg_of_pos_of_neg (show 0 < β / 2 by positivity) ht0
    linarith only [(abs_le.mp he2).2, h, hhalf]

private lemma par_continuousOn_of_chart_estimates {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}
    (hs : s.re < Λ) {a b error : ℝ} (ha : 0 < a) (herror : error ≤ 1)
    (hc : ∀ i : ℤ, ∀ ω ω', |ω.re| ≤ 2 * π * (2 : ℕ) → |ω'.re| ≤ 2 * π * (2 : ℕ) →
      ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖(Z.chart i s (Z.par i s ω) - X₀ ω) - (Z.chart i s (Z.par i s ω') - X₀ ω')‖
        ≤ error * ‖ω - ω'‖) :
    ∀ i, ContinuousOn (Z.par i s) {ω | ω.im ∈ Icc a b} := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hq1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  intro i ω hω
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  have hω1 : ω₁.im ∈ Icc a b := by rw [him]; exact hω
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0 := norm_pos_iff.2 (δ_ne (Z := Z) hs (i + m * Z.h))
  set L := 1 / (1 - Real.exp (-a))
  have hL : 0 < L := one_div_pos.2 (sub_pos.mpr hq1)
  refine ⟨min 1 (ε / (‖Z.δ (i + m * Z.h) s‖ * (L + 1) + 1)), by positivity, fun ω' hω' hd' => ?_⟩
  rw [dist_eq_norm_sub] at hd' ⊢
  have e1 : ω' = (ω' - 2 * π * m) + 2 * π * m := by ring
  set ω₂ := ω' - 2 * π * m
  have hω2 : ω₂.im ∈ Icc a b := by simp only [ω₂]; simpa using hω'
  rw [e1, add_sub_add_right_eq_sub] at hd'
  rw [e1, par_shift, par_shift]
  have r1 : |ω₁.re| ≤ 2 * π * (2 : ℕ) := by rw [abs_of_nonneg hre.1]; push_cast; linarith [hre.2]
  have r2 : |ω₂.re| ≤ 2 * π * (2 : ℕ) := by
    have e2 := (abs_re_le_norm (ω₂ - ω₁)).trans (hd'.le.trans (min_le_left _ _))
    rw [sub_re, abs_le] at e2
    rw [abs_le]; push_cast; constructor <;> linarith [hre.1, hre.2]
  have e3 := hc (i + m * Z.h) ω₂ ω₁ r2 r1 hω2 hω1
  have e4 := X₀_lip ha hω2.1 hω1.1
  set q := fun ω => Z.chart (i + m * Z.h) s (Z.par (i + m * Z.h) s ω)
  have e5 : Z.par (i + m * Z.h) s ω₂ - Z.par (i + m * Z.h) s ω₁ = Z.δ (i + m * Z.h)
      s * (q ω₂ - q ω₁) := by
    have g1 := of_chart (Z := Z) hs (i + m * Z.h) (Z.par (i + m * Z.h) s ω₂)
    have g2 := of_chart (Z := Z) hs (i + m * Z.h) (Z.par (i + m * Z.h) s ω₁)
    simp only [q]; linear_combination g2 - g1
  have e6 : ‖q ω₂ - q ω₁‖ ≤ (L + 1) * ‖ω₂ - ω₁‖ := by
    have := norm_add_le ((q ω₂ - X₀ ω₂) - (q ω₁ - X₀ ω₁)) (X₀ ω₂ - X₀ ω₁)
    rw [show (q ω₂ - X₀ ω₂) - (q ω₁ - X₀ ω₁) + (X₀ ω₂ - X₀ ω₁) = q ω₂ - q ω₁ by ring] at this
    have e7 : error * ‖ω₂ - ω₁‖ ≤ 1 * ‖ω₂ - ω₁‖ :=
        by
      gcongr
    linarith only [this, e3, e4, e7]
  rw [e5, norm_mul]
  have e8 := hd'.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at e8
  calc _ ≤ ‖Z.δ (i + m * Z.h) s‖ * ((L + 1) * ‖ω₂ - ω₁‖) := by gcongr
    _ ≤ ‖ω₂ - ω₁‖ * (‖Z.δ (i + m * Z.h) s‖ * (L + 1) + 1) := by nlinarith [norm_nonneg (ω₂ - ω₁)]
    _ < ε := e8

private lemma X₀_mul_I (l₁ : ℝ) :
    X₀ (l₁ * I) = (Real.log (1 + Real.exp l₁) / (2 * π) : ℝ) * I := by
  have e : I * (l₁ * I) = ((-l₁ : ℝ) : ℂ) := by push_cast; linear_combination (l₁ : ℂ) * I_sq
  have e2 : Real.log (1 + Real.exp l₁) = l₁ + Real.log (1 + Real.exp (-l₁)) := by
    have : 1 + Real.exp l₁ = Real.exp l₁ * (1 + Real.exp (-l₁)) :=
        by rw [mul_add, ← Real.exp_add]; simp [add_comm]
    rw [this, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [X₀, e, ← ofReal_exp, ← ofReal_one, ← ofReal_add, ← ofReal_log (by positivity)]
  rw [e2]; push_cast; ring

/-- **The collars exist for large `k` and `J`**, with cutoffs that do not depend on the component.
-/
theorem good_eventually (hC : 0 < C) (hS : Schottky) {a c b : ℝ} (ha : 0 < a) (hac : a < c)
    (hcb : c ≤ b) :
    ∀ᶠ x in lim C Λ, (∃ κ : ℝ, 0 < κ ∧ exp x.2.1 = -κ) → Good x.1 x.2.1 a c b := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  let β := 2 * π * (1 - Real.exp (-a))
  have hβ : 0 < β :=
    mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
  have hca : 0 < c - a := sub_pos.mpr hac
  -- a level between `a` and `c`
  set l₁ := (a + c) / 2
  have hl₁ : a < l₁ ∧ l₁ < c := ⟨by simp only [l₁]; linarith, by simp only [l₁]; linarith⟩
  have hη : 0 < Real.exp c - Real.exp l₁ := by linarith [Real.exp_lt_exp.2 hl₁.2]
  set t₁ := Real.log (1 + Real.exp l₁) / (2 * π)
  have ht₁ : 0 ≤ t₁ := div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos l₁])) (by positivity)
  have hXl : X₀ (l₁ * I) = t₁ * I := X₀_mul_I l₁
  obtain ⟨d, hd, H1⟩ := par_inv (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε := min 1 (β / 2))
      ha (by positivity)
  obtain ⟨ρ, hρ, Hρ⟩ := X₀_approx (a := a) (ε := 1 / 100) ha (by norm_num)
  have ev := ((((((H1.and (par_inj (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha)).and
    (par_close (C := C) (Λ := Λ) hC hS (b := b) (ε := min (1 / 100) (min d ((c - a)
        / (8 * (4 * π + 1))))) ha (by positivity) 2)).and
    (par_step (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε := 1 / 2) ha (by norm_num))).and
    (par_below (C := C) (Λ := Λ) hC hS (a := a) (b := b) (A := t₁) ha hη)).and (lim_s Λ)).and
    (lim_s (Real.log (min (1 / 2) ((c - a) / 2)))))
  filter_upwards [all_index ev] with x hx hreal
  obtain ⟨Z, s, i₀⟩ := x
  simp only at hx hreal ⊢
  obtain ⟨κ, hκ, hκe⟩ := hreal
  have hs : s.re < Λ := (hx 0).1.2
  have hκs : κ < min (1 / 2) ((c - a) / 2) := by
    have h1 := (hx 0).2
    have h2 : 0 < min (1 / 2) ((c - a) / 2) := by positivity
    have h3 : ‖exp s‖ = κ := by rw [hκe, norm_neg, norm_real, Real.norm_of_nonneg hκ.le]
    rw [← h3, norm_exp, ← Real.exp_log h2]; exact Real.exp_lt_exp.2 h1
  have hinv : ∀ (i : ℤ) (ω : ℂ), ω.im ∈ Icc a b → ∀ ε > 0, ∃ d > 0, ∀ v : ℂ, ‖v‖ < d →
      ∃ ω', ‖ω' - ω‖ < ε ∧ Z.par i s ω' = Z.par i s ω + v := by
    intro i ω hω ε hε
    obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
    rw [← him] at hω
    have h0 := norm_pos_iff.2 (δ_ne (Z := Z) hs (i + m * Z.h))
    refine ⟨‖Z.δ (i + m * Z.h) s‖ * min d (ε / (4 * π + 2)), by positivity, fun v hv => ?_⟩
    have hu : ‖v / Z.δ (i + m * Z.h) s‖ < min d (ε / (4 * π + 2)) :=
        by rw [norm_div, div_lt_iff₀ h0, mul_comm]; exact hv
    obtain ⟨ω', h1, h2⟩ := (hx (i + m * Z.h)).1.1.1.1.1.1 ω₁ hre hω _ (hu.le.trans (min_le_left _
        _))
    rw [mul_div_cancel₀ _ (δ_ne hs _)] at h1
    refine ⟨ω' + 2 * π * m, ?_, by rw [par_shift, par_shift, h1]⟩
    have h3 := norm_add_le (ω' - ω₁ - D₀ ω₁ * (v / Z.δ (i + m * Z.h) s)) (D₀ ω₁ * (v / Z.δ (i + m
        * Z.h) s))
    rw [sub_add_cancel, norm_mul] at h3
    rw [add_sub_add_right_eq_sub]
    have h4 := norm_D₀_le (ha.trans_le hω.1)
    set u := v / Z.δ (i + m * Z.h) s
    have h5 : min 1 (β / 2) * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact min_le_left _ _
    have h6 : ‖D₀ ω₁‖ * ‖u‖ ≤ 4 * π * ‖u‖ := by gcongr
    have h7 : (4 * π + 1) * ‖u‖ ≤ (4 * π + 1) * (ε / (4 * π + 2)) := by gcongr; exact (hu.trans_le
        (min_le_right _ _)).le
    have h8 : (4 * π + 1) * (ε / (4 * π + 2)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith only [h3, h2, h5, h6, h7, h8]
  refine ⟨hs, ha, hac, hcb, ⟨κ, hκ, by linarith [hκs.trans_le (min_le_left _ _)],
    by linarith [hκs.trans_le (min_le_right _ _)], hκe⟩, ?_, hinv, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    intro i j ω ω' h h' he
    obtain ⟨m₁, ω₁, rfl, hre, him⟩ := re_red ω
    obtain ⟨m₂, ω₂, rfl, hre', him'⟩ := re_red ω'
    rw [par_shift, par_shift] at he
    rw [← him] at h; rw [← him'] at h'
    obtain ⟨m, hm, he'⟩ := (hx (i + m₁ * Z.h)).1.1.1.1.1.2 _ _ _ hre hre' h h' he
    refine ⟨m₁ + m - m₂, ?_, by rw [he']; push_cast; ring⟩
    rwa [show j - (i + (m₁ + m - m₂) * (Z.h : ℤ)) = j + m₂ * Z.h - (i + m₁ * Z.h + m * Z.h) by ring]
  · exact par_continuousOn_of_chart_estimates hs ha
      ((min_le_left _ _).trans (by norm_num : (1 / 100 : ℝ) ≤ 1))
      (fun i => (hx i).1.1.1.1.2.2)
  · -- the vertical line through the middle
    intro i lam hlam ε hε
    refine ⟨min d (ε / (4 * π + 2)), by positivity, fun t ht => ?_⟩
    have him : (π + lam * I : ℂ).im = lam := by simp
    have hre : (π + lam * I : ℂ).re = π := by simp
    obtain ⟨ω', h1, h2⟩ := (hx i).1.1.1.1.1.1 (π + lam * I) (by rw [hre]; constructor <;>
        linarith) (by rwa [him]) (t * I)
      (by rw [norm_mul, norm_I, mul_one, norm_real]; exact ht.trans (min_le_left _ _))
    have h3 := (abs_im_le_norm _).trans h2
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, D₀_mid, sub_im, sub_im, him,
        im_ofReal_mul,
      show ((t : ℂ) * I).im = t by simp] at h3
    have hb : β ≤ 2 * π * (1 - Real.exp (-lam)) := by
      simp only [β]; gcongr; linarith [hlam.1]
    have hb2 : 2 * π * (1 - Real.exp (-lam)) ≤ 2 * π := by nlinarith [Real.exp_pos (-lam)]
    obtain ⟨hn, hp, hm⟩ := middle_imaginary_displacement hβ hb hb2 h3 hε
      (ht.trans (min_le_right _ _))
    exact ⟨ω', h1, hn, hp, hm⟩
  · -- the direction of the arc at the middle
    intro i lam hlam
    have hc := (hx i).1.1.1.1.2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min ρ 1 by positivity)] with τ hτ
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ
    set ω : ℂ := π + lam * I
    have hω' : (π + τ + lam * I : ℂ) = ω + τ := by simp only [ω]; ring
    have him : ω.im = lam := by simp [ω]
    have hre : ω.re = π := by simp [ω]
    have hτ2 := abs_le.1 (hτ.le.trans (min_le_right _ _))
    have e1 := hc.2 (ω + τ) ω (by rw [add_re, hre, ofReal_re, abs_le]; push_cast; constructor <;>
        linarith [hτ2.1, hτ2.2])
      (by rw [hre, abs_of_pos hpi]; push_cast; linarith)
        (by rw [add_im, him, ofReal_im, add_zero]; exact hlam) (by rwa [him])
    have e2 := Hρ ω (ω + τ) ω (by rw [him]; exact hlam.1)
      (by rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs]; exact hτ.le.trans (min_le_left _
          _)) (by simpa using hρ.le)
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs] at e1 e2
    rw [hω']
    set q := fun ω => Z.chart i s (Z.par i s ω)
    have e3 := norm_add_le ((q (ω + τ) - X₀ (ω + τ)) - (q ω - X₀ ω)) (X₀ (ω + τ) - X₀ ω - 1 / D₀ ω
        * τ)
    rw [show (q (ω + τ) - X₀ (ω + τ)) - (q ω - X₀ ω) + (X₀ (ω + τ) - X₀ ω - 1 / D₀ ω * τ) =
        q (ω + τ) - q ω - 1 / D₀ ω * τ by ring] at e3
    have e4 := (abs_re_le_norm _).trans e3
    have hD : (1 / D₀ ω * τ : ℂ) = ((1 / (2 * π * (1 - Real.exp (-lam))) * τ : ℝ) : ℂ) := by
      simp only [ω]; rw [D₀_mid]; push_cast; ring
    rw [hD, sub_re, ofReal_re] at e4
    rw [hD] at e2
    have e5 : min (1 / 100) (min d ((c - a) / (8 * (4 * π + 1)))) * |τ| ≤ 1 / 100 * |τ| :=
        by gcongr; exact min_le_left _ _
    have hD2 : 1 / 10 ≤ 1 / (2 * π * (1 - Real.exp (-lam))) := by
      have g1 : β ≤ 2 * π * (1 - Real.exp (-lam)) := by simp only [β]; gcongr; linarith [hlam.1]
      have g2 : 2 * π * (1 - Real.exp (-lam)) ≤ 10 := by nlinarith [Real.exp_pos (-lam),
          Real.pi_lt_d2]
      exact one_div_le_one_div_of_le (hβ.trans_le g1) g2
    have e6 := abs_le.1 (e4.trans (show _ ≤ 1 / 50 * |τ| by simp only [q]; linarith))
    change 0 ≤ ((q (ω + τ) - q ω).re - τ / 100) * τ
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h] at e6
      refine mul_nonneg ?_ h
      have := mul_le_mul_of_nonneg_right hD2 h
      linarith [e6.1]
    · rw [abs_of_nonpos h] at e6
      refine mul_nonneg_of_nonpos_of_nonpos ?_ h
      have := mul_le_mul_of_nonpos_right hD2 h
      linarith [e6.2]
  · -- one turn
    intro i ω hω t ht
    obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
    rw [← him] at hω
    obtain ⟨ω', h1, h2⟩ := (hx (i + m * Z.h)).1.1.1.2 ω₁ hre hω t (by rwa [norm_real])
    exact ⟨ω' + 2 * π * m, by rw [par_shift, par_shift, h1], by rwa [add_sub_add_right_eq_sub]⟩
  · -- the points of the cycle
    intro i
    have hlI : (l₁ * I : ℂ).im = l₁ := by simp
    have hlR : (l₁ * I : ℂ).re = 0 := by simp
    have hre : |(l₁ * I : ℂ).re| ≤ 2 * π * (2 : ℕ) := by
      rw [hlR, abs_zero]
      positivity
    have him : (l₁ * I : ℂ).im ∈ Icc a b := by
      rw [hlI]
      exact ⟨hl₁.1.le, by linarith⟩
    have hc := (hx i).1.1.1.1.2.1 (l₁ * I) hre him
    rw [hXl, norm_sub_rev] at hc
    obtain ⟨ω', h1, h2⟩ := (hx i).1.1.1.1.1.1 (l₁ * I) (by rw [hlR]; exact ⟨le_rfl, by positivity⟩)
      (by rw [hlI]; exact ⟨hl₁.1.le, by linarith⟩) _ (hc.trans ((min_le_right _ _).trans
          (min_le_left _ _)))
    set q := Z.chart i s (Z.par i s (l₁ * I))
    set u := (t₁ * I : ℂ) - q
    have h3 : Z.par i s ω' = Z.w i s + Z.δ i s * (t₁ * I) := by
      have := of_chart (Z := Z) hs i (Z.par i s (l₁ * I))
      rw [h1]; simp only [u]; linear_combination -this
    have h4 : |ω'.im - l₁| < (c - a) / 2 := by
      have g1 := norm_add_le (ω' - l₁ * I - D₀ (l₁ * I) * u) (D₀ (l₁ * I) * u)
      rw [sub_add_cancel, norm_mul] at g1
      have g2 := abs_im_le_norm (ω' - l₁ * I)
      rw [sub_im, hlI] at g2
      have g3 : min 1 (β / 2) * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact min_le_left _ _
      have g4 : ‖D₀ (l₁ * I)‖ * ‖u‖ ≤ 4 * π * ‖u‖ :=
        by gcongr; exact norm_D₀_le (by rw [hlI]; linarith)
      have g5 := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at g5
      have : 0 < c - a := by linarith
      nlinarith
    have h4' := abs_lt.1 h4
    refine ⟨(fun t : ℝ => Z.w i s + Z.δ i s * (t * I)) '' Icc 0 t₁, isPreconnected_Icc.image _ (by
        fun_prop),
      ⟨0, ⟨le_rfl, ht₁⟩, by simp⟩, ⟨ω', ⟨t₁, ⟨ht₁, le_rfl⟩, h3.symm⟩,
          by simp only [l₁] at h4'; linarith [h4'.1],
        by simp only [l₁] at h4'; linarith [h4'.2]⟩, ?_⟩
    rintro j ω hω ⟨t, ht, he⟩
    refine (hx i).1.1.2 j ω (t * I) ⟨by linarith [hω.1], hω.2⟩ (by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.1]; exact ht.2) ?_ he
    have e1 : E (t * I) = ((1 - Real.exp (2 * π * t) : ℝ) : ℂ) := by
      rw [E, show -(2 * π * I * (t * I)) = ((2 * π * t : ℝ) : ℂ)
          by push_cast; linear_combination -(2 * π * t : ℂ) * I_sq]; push_cast; rfl
    have e2 : Real.exp (2 * π * t) ≤ 1 + Real.exp l₁ := by
      rw [← Real.exp_log (show 0 < 1 + Real.exp l₁ by positivity)]
      refine Real.exp_le_exp.2 ?_
      have := ht.2; simp only [t₁] at this; rw [le_div_iff₀ (by positivity)] at this; linarith
    have e3 : 1 ≤ Real.exp (2 * π * t) := Real.one_le_exp (mul_nonneg (by positivity) ht.1)
    rw [e1, norm_real, Real.norm_of_nonpos (by linarith)]
    linarith [Real.exp_le_exp.2 hω.1]

end Cyc
end MLC.Near

namespace MLC.Near
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a c b : ℝ}

lemma dvd_of_dvd_mul {m : ℤ} (h : (Z.n : ℤ) ∣ m * Z.h) : (Z.k : ℤ) ∣ m := by
  have hk : (0 : ℤ) < Z.k := by have := Z.two_le; omega
  have e1 := Int.emod_nonneg m hk.ne'
  have e2 := Int.emod_lt_of_pos m hk
  rcases e1.eq_or_lt with h0 | h0
  · exact Int.dvd_of_emod_eq_zero h0.symm
  · exfalso
    refine Z.ord (m % Z.k).toNat (by omega) (by omega) ?_
    rw [Int.toNat_of_nonneg e1]
    have h1 : m % Z.k * (Z.h : ℤ) = m * Z.h - m / Z.k * (Z.k * Z.h) := by
      have := Int.emod_add_mul_ediv m Z.k; linear_combination (Z.h : ℤ) * this
    rw [h1]; exact dvd_sub h (Dvd.dvd.mul_left Z.kh _)

lemma par_period' (i m : ℤ) (s ω : ℂ) : Z.par i s (ω + 2 * π * (m * Z.k)) = Z.par i s ω := by
  have := par_shift (Z := Z) i (m * Z.k) s ω
  push_cast at this
  rw [this, par_congr (i := i)]
  rw [add_sub_cancel_left, mul_assoc]; exact Dvd.dvd.mul_left Z.kh _

/-- reduction of the parameter by the period `2πk`, to an interval that starts at `x` -/
lemma re_red_k (Z : Cyc C Λ) (x : ℝ) (ω : ℂ) : ∃ (m : ℤ) (ω₁ : ℂ), ω = ω₁ + 2 * π * (m * Z.k)
    ∧ ω₁.re ∈ Ico x (x + 2 * π * Z.k) ∧
    ω₁.im = ω.im := by
  have hk : (0 : ℝ) < Z.k := by have := Z.two_le; exact_mod_cast (by omega : 0 < Z.k)
  have hpi : 0 < 2 * π * Z.k := by positivity
  have hfl := Int.floor_le ((ω.re - x) / (2 * π * Z.k))
  have hfl2 := Int.lt_floor_add_one ((ω.re - x) / (2 * π * Z.k))
  rw [le_div_iff₀ hpi] at hfl
  rw [div_lt_iff₀ hpi] at hfl2
  set m := ⌊(ω.re - x) / (2 * π * Z.k)⌋
  have e : (2 * π * (m * Z.k) : ℂ) = ((m * (2 * π * Z.k) : ℝ) : ℂ) := by push_cast; ring
  refine ⟨m, ω - 2 * π * (m * Z.k), by ring, ?_, by rw [e, sub_im, ofReal_im, sub_zero]⟩
  rw [e, sub_re, ofReal_re]; constructor <;> linarith

namespace Good
variable (G : Good Z s a c b)
include G

lemma cont_line (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc a b) : Continuous fun χ : ℝ => Z.par i s (χ +
    lam * I) := by
  rw [← continuousOn_univ]
  exact (G.cont i).comp (by fun_prop) fun χ _ => by simpa using hl

lemma isCompact_curve (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc a b) : IsCompact (Z.curve i s lam) := by
  have : Z.curve i s lam = (fun χ : ℝ => Z.par i s (χ + lam * I)) '' Icc 0 (2 * π * Z.k) := by
    ext z
    constructor
    · rintro ⟨ω, hω, rfl⟩
      obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red_k Z 0 ω
      rw [zero_add] at hre
      refine ⟨ω₁.re, ⟨hre.1, hre.2.le⟩, ?_⟩
      simp only
      rw [par_period']; congr 1
      apply Complex.ext
      · simp
      · rw [him, hω]; simp
    · rintro ⟨χ, -, rfl⟩; exact ⟨_, by simp, rfl⟩
  rw [this]; exact isCompact_Icc.image (G.cont_line i hl)

omit G in
lemma curve_nonempty (i : ℤ) (s : ℂ) (lam : ℝ) : (Z.curve i s lam).Nonempty := ⟨_, lam * I,
    by simp, rfl⟩

/-- the level is well defined -/
lemma level_unique {i j : ℤ} {ω : ℂ} {lam : ℝ} (hω : ω.im ∈ Icc a b) (hl : lam ∈ Icc a b)
    (h : Z.par i s ω ∈ Z.curve j s lam) : ω.im = lam ∧ Z.Same i j := by
  obtain ⟨ω', hω', he⟩ := h
  obtain ⟨m, hm, h1⟩ := G.inj i j ω ω' hω (by rwa [hω']) he
  exact ⟨by rw [h1, ← hω']; simp, m, hm⟩

omit G in
/-- the part of the collar above, below the level `lam` -/
lemma band_conn (G : Good Z s a c b) (i : ℤ) {S : Set ℝ} (hS : S.OrdConnected) (hS2 : S ⊆ Icc a b) :
    IsPreconnected (Z.par i s '' {ω | ω.im ∈ S}) := by
  refine IsPreconnected.image ?_ _ ((G.cont i).mono fun ω h => hS2 h)
  have : Convex ℝ {ω : ℂ | ω.im ∈ S} := hS.convex.linear_preimage imLm
  exact this.isPreconnected

lemma band_off (i : ℤ) {S : Set ℝ} (hS2 : S ⊆ Icc a b) {lam : ℝ} (hl : lam ∈ Icc a b)
    (hlS : lam ∉ S) (j : ℤ) :
    Z.par i s '' {ω | ω.im ∈ S} ⊆ (Z.curve j s lam)ᶜ := by
  rintro _ ⟨ω, hω, rfl⟩ h
  have hω' : ω.im ∈ S := hω
  have := (G.level_unique (hS2 hω') hl h).1
  exact hlS (this ▸ hω')

/-- every component of the complement of a curve contains points of the collar, just above or just
below -/
lemma near_band (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {z : ℂ} (hz : z ∉ Z.curve i
    s lam) :
    ∃ ω : ℂ, Z.par i s ω ∈ connectedComponentIn (Z.curve i s lam)ᶜ z ∧ (ω.im ∈ Ioc lam b ∨ ω.im ∈
        Ico a lam) := by
  have hac := G.ac
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1], hl.2⟩
  obtain ⟨p, ⟨ω, hω, rfl⟩, hp2⟩ := exists_frontier (G.isCompact_curve i hl').isClosed
      (curve_nonempty i s lam) hz
  obtain ⟨d, hd, H⟩ := G.inv i ω (by rwa [hω]) (min (c - a) (b - lam)) (lt_min (by linarith)
      (by linarith))
  obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.1 hp2 d hd
  rw [dist_comm, dist_eq_norm_sub] at hy2
  obtain ⟨ω', h1, h2⟩ := H _ hy2
  rw [add_sub_cancel] at h2
  have h3 := (abs_im_le_norm _).trans_lt h1
  rw [sub_im, hω] at h3
  have h4 := abs_lt.1 (h3.trans_le (min_le_left _ _))
  have h5 := abs_lt.1 (h3.trans_le (min_le_right _ _))
  refine ⟨ω', h2 ▸ hy1, ?_⟩
  rcases lt_trichotomy ω'.im lam with h | h | h
  · exact Or.inr ⟨by linarith [hl.1, h4.1], h⟩
  · exact absurd ⟨ω', h, h2.symm⟩ (connectedComponentIn_subset _ _ hy1)
  · exact Or.inl ⟨h, by linarith [h5.2]⟩

open MLC.Sides (crosscut two_points arc_full) in
/-- the two sides of a curve are in different components -/
lemma sides (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {ω₁ ω₂ : ℂ} (h1 : ω₁.im ∈ Ioc
    lam b) (h2 : ω₂.im ∈ Ico a lam) :
    Z.par i s ω₁ ∉ connectedComponentIn (Z.curve i s lam)ᶜ (Z.par i s ω₂) := by
  have hla : a < lam := G.ac.trans_le hl.1
  have hl' : lam ∈ Icc a b := ⟨hla.le, hl.2⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * π * Z.k := ⟨_, rfl⟩
  have hk : (2 : ℝ) ≤ Z.k := by exact_mod_cast Z.two_le
  have hN1 : 1 < N := by rw [hN]; nlinarith [Real.pi_gt_three]
  let g : ℝ → ℂ := fun χ => Z.par i s (χ + lam * I)
  have gc : Continuous g := G.cont_line i hl'
  have ginj : ∀ {χ χ'}, |χ - χ'| < N → g χ = g χ' → χ = χ' := fun {χ χ'} h e => by
    obtain ⟨m, hm, h3⟩ := G.inj i i _ _ (by simpa using hl') (by simpa using hl') e
    obtain ⟨m', rfl⟩ := dvd_of_dvd_mul (Z := Z) (m := m) (by rwa [show i - (i + m * (Z.h : ℤ)) =
        -(m * Z.h) by ring, dvd_neg] at hm)
    have h4 : χ - χ' = N * m' := by have := congrArg re h3; simp at this; rw [hN]; linarith
    have h5 : |(m' : ℝ)| < 1 := by rw [h4, abs_mul, abs_of_pos (by linarith)] at h; nlinarith
    rw [show m' = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast h5)] at h4; simpa [sub_eq_zero]
        using h4
  have g0 : g N = g 0 := by
    have := par_period' (Z := Z) i 1 s (0 + lam * I)
    simp only [g, hN]
    push_cast at this ⊢
    rw [← this]
    ring_nf
  have hΓ : Z.curve i s lam = g '' Icc 1 N ∪ g '' Icc 0 1 := by
    rw [union_comm, ← image_union, Icc_union_Icc_eq_Icc zero_le_one hN1.le]
    refine Subset.antisymm ?_ (by rintro _ ⟨χ, -, rfl⟩; exact ⟨_, by simp, rfl⟩)
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨m, ω', rfl, h3, h4⟩ := re_red_k Z 0 ω
    exact ⟨ω'.re, ⟨h3.1, by linarith [h3.2]⟩, by rw [par_period']; simp only [g]; congr 1; apply
        Complex.ext <;> simp [h4, hω]⟩
  have hup := G.band_off i (S := Ioc lam b) (fun x hx => ⟨by linarith [hx.1], hx.2⟩) hl' (by simp) i
  have hdn := G.band_off i (S := Ico a lam) (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hl' (by simp) i
  rw [hΓ] at hup hdn ⊢
  obtain ⟨U, V, X, XU, XV⟩ := crosscut RayL.janiszewski (isCompact_Icc.image gc)
      (isPreconnected_Icc.image _ gc.continuousOn)
    (arc_full hN1.le gc.continuousOn fun χ h χ' h' => ginj (abs_sub_lt_iff.2 ⟨by linarith [h.2,
        h'.1], by linarith [h.1, h'.2]⟩))
    (isCompact_Icc.image gc) (isPreconnected_Icc.image _ gc.continuousOn) (two_points (x := g 1)
        (y := g 0) (by
        rintro _ ⟨⟨χ, h, rfl⟩, χ', h', e⟩
        by_cases h3 : χ' - χ = -N
        · right; rw [show χ = N by linarith [h.2, h'.1]]; exact g0
        · left; rw [← ginj (abs_lt.2 ⟨lt_of_le_of_ne (by linarith [h.2, h'.1]) (Ne.symm h3),
            by linarith [h.1, h'.2]⟩) e, le_antisymm h'.2 (by rw [ginj (abs_lt.2 ⟨lt_of_le_of_ne
            (by linarith [h.2, h'.1]) (Ne.symm h3), by linarith [h.1, h'.2]⟩) e]; exact h.1)])
      ⟨⟨1, ⟨le_rfl, hN1.le⟩, rfl⟩, 1, by simp, rfl⟩ ⟨⟨N, ⟨hN1.le, le_rfl⟩, g0⟩, 0, by simp, rfl⟩
          fun e => one_ne_zero (ginj (by simpa using hN1) e))
    (G.band_conn i ordConnected_Ioc fun x hx => ⟨by linarith [hx.1], hx.2⟩) (G.band_conn i
        ordConnected_Ico fun x hx => ⟨hx.1, by linarith [hx.2]⟩) ⟨_, mem_image_of_mem _ h1⟩ ⟨_,
        mem_image_of_mem _ h2⟩ hup hdn (by
      rintro _ ⟨χ, -, rfl⟩ -
      obtain ⟨d, hd, H⟩ := G.inv i (χ + lam * I) (by simpa using hl') (min (b - lam) (lam - a))
          (lt_min (by linarith) (by linarith))
      filter_upwards [ball_mem_nhds _ hd] with z hz hoff
      obtain ⟨ω, h3, h4⟩ := H (z - g χ) (mem_ball_iff_norm.1 hz)
      have h5 : |ω.im - lam| < min (b - lam) (lam - a) :=
        by have := (abs_im_le_norm _).trans_lt h3; simpa using this
      have h6 := abs_lt.1 (h5.trans_le (min_le_left _ _)); have h7 := abs_lt.1 (h5.trans_le
          (min_le_right _ _))
      obtain rfl : Z.par i s ω = z := by rw [h4]; exact add_sub_cancel _ _
      rcases lt_trichotomy ω.im lam with h | h | h
      exacts [.inr ⟨ω, ⟨by linarith, h⟩, rfl⟩, absurd (hΓ ▸ ⟨ω, h, rfl⟩) hoff, .inl ⟨ω, ⟨h,
          by linarith⟩, rfl⟩])
  exact fun hcon => X.no_cross isPreconnected_connectedComponentIn (connectedComponentIn_subset _
      _) hcon (XU ⟨_, h1, rfl⟩) (mem_connectedComponentIn (hdn ⟨_, h2, rfl⟩)) (XV ⟨_, h2, rfl⟩)

lemma dn_off (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (j : ℤ) :
    Z.par i s '' {ω | ω.im ∈ Ico a lam} ⊆ (Z.curve j s lam)ᶜ :=
  G.band_off i (S := Ico a lam) (fun _ hx => ⟨hx.1, by linarith [hx.2, hl.2]⟩) ⟨by linarith [hl.1,
      G.ac], hl.2⟩ (by simp) j

lemma up_off (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (j : ℤ) :
    Z.par i s '' {ω | ω.im ∈ Ioc lam b} ⊆ (Z.curve j s lam)ᶜ :=
  G.band_off i (S := Ioc lam b) (fun _ hx => ⟨by linarith [hx.1, hl.1, G.ac], hx.2⟩)
      ⟨by linarith [hl.1, G.ac], hl.2⟩ (by simp) j

lemma dn_conn (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) : IsPreconnected (Z.par i s '' {ω | ω.im ∈
    Ico a lam}) :=
  G.band_conn i ordConnected_Ico fun _ hx => ⟨hx.1, by linarith [hx.2, hl.2]⟩

lemma up_conn (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) : IsPreconnected (Z.par i s '' {ω | ω.im ∈
    Ioc lam b}) :=
  G.band_conn i ordConnected_Ioc fun _ hx => ⟨by linarith [hx.1, hl.1, G.ac], hx.2⟩

/-- one turn lowers the level -/
lemma turn (i : ℤ) {ω : ℂ} (hω : ω.im ∈ Icc c b) :
    ∃ ω', (f (Z.c s))^[Z.n] (Z.par i s ω) = Z.par i s ω' ∧ ω'.im ∈ Ico a ω.im := by
  have hac := G.ac
  obtain ⟨κ, hκ, -, hκ2, hκe⟩ := G.real
  obtain ⟨ω', h1, h2⟩ := G.step i ω ⟨by linarith [hω.1], hω.2⟩ 1 (by simp)
  have h3 := (abs_im_le_norm _).trans h2
  have h4 : (ω' - ω - I * exp s * (1 : ℝ)).im = ω'.im - ω.im + κ := by rw [hκe]; simp
  have h5 : ‖exp s * (1 : ℝ)‖ = κ := by rw [hκe]; simp [abs_of_pos hκ]
  rw [h4, h5] at h3
  have h6 := abs_le.1 h3
  refine ⟨ω', by rw [h1]; push_cast; ring, by linarith [h6.1, hω.1], by linarith [h6.2]⟩

/-- the points of the cycle at the vertex are joined to the lower part of the collar -/
lemma w_joined (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) {ω : ℂ} (hω : ω.im ∈ Ico a lam) {j : ℤ}
    (hj : Z.Same i j) :
    Z.w j s ∈ connectedComponentIn (Z.curve i s lam)ᶜ (Z.par i s ω) := by
  obtain ⟨S, hS, hwS, ⟨ω', hω'S, h1, h2⟩, h3⟩ := G.low j
  obtain ⟨m, hm⟩ := hj
  have hS' : S ⊆ (Z.curve i s lam)ᶜ := fun z hz ⟨ω₁, h4, h5⟩ => h3 i ω₁ (by rwa [h4]) (h5 ▸ hz)
  have e : Z.par j s ω' = Z.par i s (ω' + 2 * π * m) := by rw [par_shift, par_congr hm]
  have h4 := (G.dn_conn i hl).subset_connectedComponentIn (mem_image_of_mem _ hω) (G.dn_off i hl i)
    (mem_image_of_mem _ (show (ω' + 2 * π * m).im ∈ Ico a lam by simpa using ⟨h1,
        h2.trans_le hl.1⟩))
  rw [← e] at h4
  rw [connectedComponentIn_eq h4]
  exact hS.subset_connectedComponentIn hω'S hS' hwS

/-- the lower side of a curve is the outside: else the return would map the bounded lower side
into itself, with two attracting
fixed points in it. -/
lemma dn_out (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) {ω : ℂ} (hω : ω.im ∈ Ico a lam) :
    Z.par i s ω ∉ Z.inside i s lam := by
  intro hin
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, G.ac], hl.2⟩
  have hs := G.hs
  have hΓ := G.isCompact_curve i hl'
  set Γ := Z.curve i s lam
  set U := connectedComponentIn Γᶜ (Z.par i s ω)
  have hU : IsOpen U := hΓ.isClosed.isOpen_compl.connectedComponentIn
  have hUin : U ⊆ fill Γ := fill_conn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (G.dn_off i hl i (mem_image_of_mem _ hω))) hin
  have hdn : Z.par i s '' {ω | ω.im ∈ Ico a lam} ⊆ fill Γ :=
    fill_conn (G.dn_conn i hl) (G.dn_off i hl i) (mem_image_of_mem _ hω) hin
  set F := (f (Z.c s))^[Z.n]
  have hF : Differentiable ℂ F := fun z => (hasDerivAt_iterate Z.n _ z).differentiableAt
  have hwi : F (Z.w i s) = Z.w i s := by simp only [F]; rw [iter_w hs, Z.per]
  have hwh : F (Z.w (i + Z.h) s) = Z.w (i + Z.h) s := by simp only [F]; rw [iter_w hs, Z.per]
  have hne : Z.w i s ≠ Z.w (i + Z.h) s := (Z.ne _ _ s hs (by simpa using Z.not_dvd_h)).symm
  have hΓF : F '' Γ ⊆ fill Γ := by
    rintro _ ⟨_, ⟨ω₁, h1, rfl⟩, rfl⟩
    obtain ⟨ω', h2, h3⟩ := G.turn i (ω := ω₁) (by rwa [h1])
    simp only [F]; rw [h2]
    exact hdn (mem_image_of_mem _ (by rwa [h1] at h3))
  have hfill : MapsTo F (fill Γ) (fill Γ) := fun z hz => by
    refine fill_mono hΓF (fill_map hF ?_ hΓ (mem_image_of_mem _ hz))
    rintro ⟨w, hw⟩
    exact hne (by rw [← hwi, ← hwh, hw, hw])
  obtain ⟨R, hR⟩ := (isCompact_fill hΓ).isBounded.exists_norm_le
  obtain ⟨κ, hκ, hκ1, -, hκe⟩ := G.real
  refine one_attracting hF hU isPreconnected_connectedComponentIn (R := R)
    (fun m z hz => hR _ (hfill.iterate m (hUin hz))) (G.w_joined i hl hω (Same.refl i))
        (G.w_joined i hl hω ⟨1, by simp⟩)
    hne hwi hwh (Z.mult i s hs) ?_
  rw [hκe, ← sub_eq_add_neg, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by
      linarith)]; linarith

/-- the upper side of a curve is the inside -/
lemma up_in (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {ω : ℂ} (hω : ω.im ∈ Ioc lam b) :
    Z.par i s ω ∈ Z.inside i s lam := by
  by_contra hcon
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, G.ac], hl.2⟩
  have hac := G.ac
  have h2 : (lam * I - (lam - a) * I : ℂ).im ∈ Ico a lam := by
    have : (lam * I - (lam - a) * I : ℂ).im = a := by simp
    rw [this]; exact ⟨le_rfl, by linarith [hl.1]⟩
  have hd := G.dn_out i hl h2
  obtain ⟨r, hr⟩ := (G.isCompact_curve i hl').isBounded.subset_closedBall 0
  have key : ∀ z, z ∉ Z.inside i s lam → ∃ y, y ∈ connectedComponentIn (Z.curve i s lam)ᶜ z ∧ y ∈
      (closedBall (0 : ℂ) r)ᶜ := by
    intro z hz
    by_contra hc
    push Not at hc
    exact hz (isBounded_closedBall.subset fun y hy => not_not.1 (hc y hy))
  obtain ⟨y₁, h3, h4⟩ := key _ hcon
  obtain ⟨y₂, h5, h6⟩ := key _ hd
  have h7 := (Sides.compl_closedBall 0 r).isPreconnected.subset_connectedComponentIn h4
      (compl_subset_compl.2 hr) h6
  rw [← connectedComponentIn_eq h3] at h7
  refine G.sides i hl hlb hω h2 ?_
  rw [connectedComponentIn_eq h5, ← connectedComponentIn_eq h7]
  exact mem_connectedComponentIn (G.up_off i hl i (mem_image_of_mem _ hω))

/-- a point inside is joined to the upper part of the collar -/
lemma in_joined (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {z : ℂ} (hz : z ∈ Z.inside
    i s lam)
    (hzΓ : z ∉ Z.curve i s lam) {ω : ℂ} (hω : ω.im ∈ Ioc lam b) :
    Z.par i s ω ∈ connectedComponentIn (Z.curve i s lam)ᶜ z := by
  obtain ⟨ω₁, h1, h2 | h2⟩ := G.near_band i hl hlb hzΓ
  · rw [connectedComponentIn_eq h1]
    exact (G.up_conn i hl).subset_connectedComponentIn (mem_image_of_mem _ h2) (G.up_off i hl i)
        (mem_image_of_mem _ hω)
  · exact absurd (fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hzΓ) hz h1) (G.dn_out i hl h2)

/-- a point outside is joined to the lower part of the collar -/
lemma out_joined (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) {z : ℂ} (hz : z ∉ Z.inside
    i s lam)
    {ω : ℂ} (hω : ω.im ∈ Ico a lam) : Z.par i s ω ∈ connectedComponentIn (Z.curve i s lam)ᶜ z := by
  have hzΓ : z ∉ Z.curve i s lam := fun h => hz (subset_fill _ h)
  obtain ⟨ω₁, h1, h2 | h2⟩ := G.near_band i hl hlb hzΓ
  · refine absurd (G.up_in i hl hlb h2) fun h => hz ?_
    exact fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        h1 h (mem_connectedComponentIn hzΓ)
  · rw [connectedComponentIn_eq h1]
    exact (G.dn_conn i hl).subset_connectedComponentIn (mem_image_of_mem _ h2) (G.dn_off i hl i)
        (mem_image_of_mem _ hω)

/-- **Lemma 17.1(a)**: the closed inside contains no point of `W` of its own vertex -/
lemma w_out (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) {j : ℤ} (hj : Z.Same i j) : Z.w j s ∉ Z.inside
    i s lam := by
  intro hin
  have h2 : (a * I : ℂ).im ∈ Ico a lam := by simpa using G.ac.trans_le hl.1
  have h3 := G.w_joined i hl h2 hj
  refine G.dn_out i hl h2 ?_
  rw [connectedComponentIn_eq h3] at h3
  refine fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h3 hin ?_
  rw [← connectedComponentIn_eq h3]
  rw [← connectedComponentIn_eq (G.w_joined i hl h2 hj)]
  exact mem_connectedComponentIn (G.dn_off i hl i (mem_image_of_mem _ h2))

/-- a fixed point of the return is on no curve -/
lemma fixed_off (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) {z : ℂ} (hz : (f (Z.c s))^[Z.n] z = z)
    : z ∉ Z.curve i s lam := by
  rintro ⟨ω, hω, rfl⟩
  obtain ⟨ω', h1, h2⟩ := G.turn i (ω := ω) (by rwa [hω])
  rw [hz] at h1
  have := (G.level_unique (i := i) (j := i) (ω := ω) (lam := ω'.im) ⟨by linarith [hω, hl.1, G.ac],
      by linarith [hl.2]⟩
    ⟨h2.1, by linarith [h2.2, hl.2]⟩ ⟨ω', rfl, h1⟩).1
  exact h2.2.ne' this

/-- the return has a fixed point inside every curve; this replaces the winding number of `Γ_R`
about `α` -/
lemma exists_fixed (i : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) :
    ∃ z ∈ Z.inside i s lam, (f (Z.c s))^[Z.n] z = z := by
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, G.ac], hl.2⟩
  let P : Polynomial ℂ := (Polynomial.X ^ 2 + Polynomial.C (Z.c s)).comp^[Z.n] Polynomial.X
  have hP : P.eval = (f (Z.c s))^[Z.n] := by
    funext x
    have h1 : (fun x => (Polynomial.X ^ 2 + Polynomial.C (Z.c s)).eval x) = f (Z.c s) :=
        by funext x; simp [f]
    have h2 := Polynomial.iterate_comp_eval (p := Polynomial.X ^ 2 + Polynomial.C (Z.c s))
        (q := Polynomial.X) Z.n x
    rw [h1] at h2; exact h2.trans (by rw [Polynomial.eval_X])
  have hg : ∀ z, (P - Polynomial.X).eval z = (f (Z.c s))^[Z.n] z - z := fun z => by
    rw [Polynomial.eval_sub, Polynomial.eval_X, ← hP]
  obtain ⟨κ, hκ, hκ1, -, hκe⟩ := G.real
  obtain ⟨z, hz, h0⟩ := exists_zero_fill (G.isCompact_curve i hl') (curve_nonempty i s lam)
      (P - Polynomial.X) (by
    rintro _ ⟨ω, hω, rfl⟩
    have hb0 : 0 < b - lam := by linarith
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 ((b - lam) / (2 * κ)) by positivity)]
        with t ht
    obtain ⟨ω', h1, h2⟩ := G.step i ω (by rwa [hω]) (-t) (by
      rw [abs_neg, abs_of_pos ht.1]; exact (ht.2.trans_le (min_le_left _ _)).le)
    have h3 := (abs_im_le_norm _).trans h2
    have h4 : (ω' - ω - I * exp s * (-t : ℝ)).im = ω'.im - lam - κ * t := by rw [hκe]; simp [hω]
    have h5 : ‖exp s * (-t : ℝ)‖ = κ * t := by rw [hκe]; simp [abs_of_pos hκ, abs_of_pos ht.1]
    rw [h4, h5] at h3
    have h6 := abs_le.1 h3
    have h7 := ht.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h7
    have h8 : 0 < κ * t := mul_pos hκ ht.1
    have e : Z.par i s ω - t * (P - Polynomial.X).eval (Z.par i s ω) = Z.par i s ω' :=
        by rw [h1, hg]; push_cast; ring
    rw [e]
    exact G.up_in i hl hlb ⟨by linarith [h6.1], by linarith [h6.2]⟩)
  exact ⟨z, hz, by rw [hg] at h0; exact sub_eq_zero.1 h0⟩

end Good
end Cyc
end MLC.Near

namespace MLC.Near
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a c b : ℝ}

/-- The vertices near the root, [Jas26b, Lemma 15.1 and Section 17.1], as functions of `s = log (μ
- 1)`. NEW: all fields are
statements of Lemma 15.1(a), (c) and its proof, for one component; no uniformity in the component
is assumed. -/
structure Vert (Z : Cyc C Λ) where
  /-- the vertex `α_i(μ)` to which `w_i` belongs -/
  α : ℤ → ℂ → ℂ
  /-- its limit `W_i(0)` at the root -/
  α₀ : ℤ → ℂ
  /-- `α_{i+h} = α_i`, and the index is modulo `n` -/
  same : ∀ i j, Z.Same i j → α j = α i
  cont : ∀ i, ∀ s : ℂ, s.re < Λ → ContinuousAt (α i) s
  dyn : ∀ i, ∀ s : ℂ, s.re < Λ → f (Z.c s) (α i s) = α (i + 1) s
  /-- the vertices are not in `W` (they form another cycle) -/
  ne_w : ∀ i j, ∀ s : ℂ, s.re < Λ → α i s ≠ Z.w j s
  /-- Lemma 15.1(c), NEW -/
  lim_w : ∀ i, Tendsto (Z.w i) (comap re atBot) (𝓝 (α₀ i))
  lim_α : ∀ i, Tendsto (α i) (comap re atBot) (𝓝 (α₀ i))
  /-- different vertices stay apart at the root -/
  ne₀ : ∀ i j, ¬ Z.Same i j → α₀ i ≠ α₀ j
  /-- proof of Lemma 15.1: for `μ` near `1` the fixed points of the return near a vertex are the
  vertex and points of `W`, NEW -/
  fix : ∀ i, ∃ ε > 0, ∀ᶠ s in comap re atBot, ∀ z ∈ ball (α₀ i) ε, (f (Z.c s))^[Z.n] z = z → z =
      α i s ∨ ∃ j, z = Z.w j s

namespace Vert
variable (A : Vert Z)

lemma iter_α (hs : s.re < Λ) (i : ℤ) (l : ℕ) : (f (Z.c s))^[l] (A.α i s) = A.α (i + l) s := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, A.dyn _ s hs]; push_cast; ring_nf

lemma fixed (hs : s.re < Λ) (i : ℤ) : (f (Z.c s))^[Z.n] (A.α i s) = A.α i s := by
  rw [A.iter_α hs, A.same i (i + Z.n) ⟨0, by simp⟩]

end Vert

lemma continuous_X₀_line {lam : ℝ} (hlam : 0 < lam) : Continuous fun χ : ℝ => X₀ (χ + lam * I) := by
  rw [continuous_iff_continuousAt]
  intro χ
  have h1 : 0 < ((χ : ℂ) + lam * I).im := by simpa using hlam
  have h2 : ContinuousAt X₀ ((χ : ℂ) + lam * I) := (hasDerivAt_X₀ h1).continuousAt
  have h3 : ContinuousAt (fun χ : ℝ => (χ : ℂ) + lam * I) χ :=
    (continuous_ofReal.add continuous_const).continuousAt
  exact ContinuousAt.comp_of_eq h2 h3 rfl

/-- the arcs move continuously -/
lemma curve_usc {s₀ : ℂ} (hs₀ : s₀.re < Λ) (i : ℤ) {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 s₀, Z.curve i s lam ⊆ thickening η (Z.curve i s₀ lam) := by
  have hre : ∀ᶠ s : ℂ in 𝓝 s₀, s.re < Λ := (isOpen_lt continuous_re continuous_const).mem_nhds hs₀
  have hw : ∀ j, ContinuousAt (Z.w j) s₀ := fun j => (Z.w_diff j s₀ hs₀).continuousAt
  have hδ : ∀ j, ContinuousAt (Z.δ j) s₀ := fun j => (δ_diff hs₀ j).continuousAt
  have key : ∀ m ∈ Finset.range Z.k, ∀ᶠ s in 𝓝 s₀, ∀ χ ∈ Icc (0 : ℝ) (2 * π),
      dist (Z.w (i + (m : ℤ) * Z.h) s + Z.δ (i + (m : ℤ) * Z.h) s * Z.arc (i + (m : ℤ) * Z.h)
          s (χ + lam * I))
        (Z.w (i + (m : ℤ) * Z.h) s₀ + Z.δ (i + (m : ℤ) * Z.h) s₀ * Z.arc (i + (m : ℤ) * Z.h)
            s₀ (χ + lam * I)) < η := by
    intro m _
    set j := i + (m : ℤ) * Z.h
    have harc : ∀ (s : ℂ) (χ : ℝ), Z.arc j s (χ + lam * I) = X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ)
        : ℂ) *
        (Z.δ (j + Z.h) s / Z.δ j s - 1) * X₀ (lam * I) := fun s χ => by simp [arc]
    have hX := continuous_X₀_line hlam
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun χ _ => ?_
    have hg : ContinuousAt (fun p : ℂ × ℝ => Z.w j p.1 + Z.δ j p.1 * Z.arc j p.1 (p.2 + lam * I))
        (s₀, χ) := by
      simp only [harc]
      have f1 : ContinuousAt (fun p : ℂ × ℝ => p.1) (s₀, χ) := continuousAt_fst
      have g1 : ContinuousAt (fun p : ℂ × ℝ => Z.w j p.1) (s₀, χ) := (hw j).comp_of_eq f1 rfl
      have g2 : ContinuousAt (fun p : ℂ × ℝ => Z.δ j p.1) (s₀, χ) := (hδ j).comp_of_eq f1 rfl
      have g3 : ContinuousAt (fun p : ℂ × ℝ => Z.δ (j + Z.h) p.1) (s₀, χ) := (hδ (j +
          Z.h)).comp_of_eq f1 rfl
      have g4 : ContinuousAt (fun p : ℂ × ℝ => X₀ (p.2 + lam * I)) (s₀, χ) := (hX.comp
          continuous_snd).continuousAt
      have g5 : ContinuousAt (fun p : ℂ × ℝ => ((p.2 / (2 * π) : ℝ) : ℂ)) (s₀, χ) := by fun_prop
      exact g1.add (g2.mul (g4.add ((g5.mul ((g3.div g2 (δ_ne hs₀ j)).sub continuousAt_const)).mul
          continuousAt_const)))
    have hg2 : ContinuousAt (fun p : ℂ × ℝ => Z.w j s₀ + Z.δ j s₀ * Z.arc j s₀ (p.2 + lam * I))
        (s₀, χ) := by
      have h1 : ContinuousAt (fun p : ℂ × ℝ => ((s₀, p.2) : ℂ × ℝ)) (s₀, χ) := by fun_prop
      exact ContinuousAt.comp_of_eq (f := fun p : ℂ × ℝ => ((s₀, p.2) : ℂ × ℝ)) hg h1 rfl
    have h2 := (hg.dist hg2).eventually_lt (continuousAt_const (y := η)) (by simpa using hη)
    simpa using h2
  filter_upwards [hre, (Filter.eventually_all_finset _).2 key] with s hs h z hz
  rw [curve_eq_arcs hs] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨m, hm, χ, hχ, rfl⟩ := hz
  refine mem_thickening_iff.2 ⟨_, ?_, h m hm χ hχ⟩
  rw [curve_eq_arcs hs₀]
  simp only [mem_iUnion, exists_prop]
  exact ⟨m, hm, χ, hχ, rfl⟩

lemma par_cont_s {s₀ : ℂ} (hs₀ : s₀.re < Λ) (i : ℤ) (ω : ℂ) : ContinuousAt (fun s => Z.par i s ω)
    s₀ := by
  have hw : ∀ j, ContinuousAt (Z.w j) s₀ := fun j => (Z.w_diff j s₀ hs₀).continuousAt
  have hδ : ∀ j, ContinuousAt (Z.δ j) s₀ := fun j => (δ_diff hs₀ j).continuousAt
  unfold par arc
  exact (hw _).add ((hδ _).mul (continuousAt_const.add ((continuousAt_const.mul (((hδ _).div (hδ
      _) (δ_ne hs₀ _)).sub
    continuousAt_const)).mul continuousAt_const)))

namespace Vert
variable (A : Vert Z)

lemma neBot_re : (comap re atBot : Filter ℂ).NeBot :=
  comap_neBot fun t ht => by
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
    exact ⟨(r : ℂ), hr _ (by simp)⟩

lemma α₀_same {i j : ℤ} (h : Z.Same i j) : A.α₀ j = A.α₀ i := by
  have := neBot_re
  exact tendsto_nhds_unique (A.lim_α j) (A.same i j h ▸ A.lim_α i)

include A in
lemma δ_lim (i : ℤ) : Tendsto (Z.δ i) (comap re atBot) (𝓝 0) := by
  have := (A.lim_w (i + Z.h)).sub (A.lim_w i)
  rwa [A.α₀_same (i := i) (j := i + Z.h) ⟨1, by simp⟩, sub_self] at this

/-- the curves shrink to the vertex at the root -/
lemma curve_lim (i : ℤ) {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in comap re atBot, Z.curve i s lam ⊆ closedBall (A.α₀ i) η := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := lam) (b := lam) (B := 2 * π) hlam hpi.le
  have key : ∀ m ∈ Finset.range Z.k, ∀ᶠ s in comap re atBot, ‖Z.w (i + (m : ℤ) * Z.h)
      s - A.α₀ i‖ ≤ η / 2 ∧
      ‖Z.δ (i + (m : ℤ) * Z.h) s‖ ≤ η / (6 * K) ∧ ‖Z.δ (i + (m : ℤ) * Z.h + Z.h) s‖ ≤ η / (6 * K)
          := by
    intro m _
    have h1 := A.lim_w (i + (m : ℤ) * Z.h)
    rw [A.α₀_same (Same.shift i m)] at h1
    have h2 := (Metric.tendsto_nhds.1 h1 (η / 2) (by positivity))
    have h3 := (Metric.tendsto_nhds.1 (A.δ_lim (i + (m : ℤ) * Z.h)) (η / (6 * K)) (by positivity))
    have h4 := (Metric.tendsto_nhds.1 (A.δ_lim (i + (m : ℤ) * Z.h + Z.h)) (η / (6 * K))
        (by positivity))
    filter_upwards [h2, h3, h4] with s h2 h3 h4
    rw [dist_eq_norm_sub] at h2
    rw [dist_zero_right] at h3 h4
    exact ⟨h2.le, h3.le, h4.le⟩
  have hre : ∀ᶠ s : ℂ in comap re atBot, s.re < Λ := tendsto_comap.eventually_lt_atBot Λ
  filter_upwards [hre, (Filter.eventually_all_finset _).2 key] with s hs h z hz
  rw [curve_eq_arcs hs] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨m, hm, χ, hχ, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := h m hm
  set j := i + (m : ℤ) * Z.h
  have e : Z.δ j s * Z.arc j s (χ + lam * I) = Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ)
      : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I)) - ((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)) := by
    have h0 := δ_ne (Z := Z) hs j
    have : Z.arc j s (χ + lam * I) = X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
        (Z.δ (j + Z.h) s / Z.δ j s - 1) * X₀ (lam * I) := by simp [arc]
    have h5 : Z.δ j s * (Z.δ (j + Z.h) s / Z.δ j s - 1) = Z.δ (j + Z.h) s - Z.δ j s := by field_simp
    rw [this]; linear_combination ((χ / (2 * π) : ℝ) : ℂ) * X₀ (lam * I) * h5
  have b1 : ‖X₀ (χ + lam * I)‖ ≤ K := HK _ (by simp) (by simp) (by simpa [abs_of_nonneg hχ.1]
      using hχ.2)
  have b2 : ‖X₀ (lam * I)‖ ≤ K := HK _ (by simp) (by simp) (by simpa using hpi.le)
  have b3 : ‖((χ / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg hχ.1 hpi.le), div_le_one hpi]; exact hχ.2
  have c1 : ‖Z.δ j s * X₀ (χ + lam * I)‖ ≤ η / 6 := by
    rw [norm_mul]
    calc _ ≤ η / (6 * K) * K := by gcongr
      _ = _ := by field_simp
  have c2 : ‖((χ / (2 * π) : ℝ) : ℂ) * (Z.δ (j + Z.h) s * X₀ (lam * I))‖ ≤ η / 6 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (η / (6 * K) * K) := by gcongr
      _ = _ := by field_simp
  have c3 : ‖((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I))‖ ≤ η / 6 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (η / (6 * K) * K) := by gcongr
      _ = _ := by field_simp
  rw [mem_closedBall_iff_norm]
  simp only
  rw [e, add_sub_right_comm]
  have d1 := norm_add_le (Z.w j s - A.α₀ i) (Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I)) - ((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)))
  have d2 := norm_sub_le (Z.δ j s * X₀ (χ + lam * I) + ((χ / (2 * π) : ℝ) : ℂ) *
      (Z.δ (j + Z.h) s * X₀ (lam * I))) (((χ / (2 * π) : ℝ) : ℂ) * (Z.δ j s * X₀ (lam * I)))
  have d3 := norm_add_le (Z.δ j s * X₀ (χ + lam * I)) (((χ / (2 * π) : ℝ) : ℂ) * (Z.δ (j + Z.h)
      s * X₀ (lam * I)))
  linarith

/-- being inside is constant along the real multipliers -/
lemma inside_const (hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b) (i j : ℤ) {lam : ℝ}
    (hl : lam ∈ Icc c b) (hlb : lam < b)
    {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (h : A.α j (s - τ₀) ∈ Z.inside i (s - τ₀) lam) :
    A.α j (s - τ₁) ∈ Z.inside i (s - τ₁) lam := by
  have h0 := hG 0 le_rfl
  have hlam : 0 < lam := h0.a_pos.trans (h0.ac.trans_le hl.1)
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, h0.ac], hl.2⟩
  let T := Ici (0 : ℝ)
  let σ : T → ℂ := fun t => s - (t : ℝ)
  have hσ : Continuous σ := by fun_prop
  have hσΛ : ∀ t : T, (σ t).re < Λ := fun t => (hG t t.property).hs
  let S : Set T := {t | A.α j (σ t) ∈ Z.inside i (σ t) lam}
  have hoff : ∀ t : T, A.α j (σ t) ∉ Z.curve i (σ t) lam :=
      fun t => (hG t t.property).fixed_off i hl
      (A.fixed (hσΛ t) j)
  have hα : ∀ t : T, ContinuousAt (fun t => A.α j (σ t)) t := fun t =>
    ContinuousAt.comp_of_eq (A.cont j _ (hσΛ t)) hσ.continuousAt rfl
  have hp : ∀ (ω : ℂ) (t : T), ContinuousAt (fun t => Z.par i (σ t) ω) t := fun ω t =>
    ContinuousAt.comp_of_eq (par_cont_s (hσΛ t) i ω) hσ.continuousAt rfl
  have hΓ : ∀ t : T, ∀ η > 0, ∀ᶠ t' in 𝓝 t, Z.curve i (σ t') lam ⊆ thickening η (Z.curve i (σ t)
      lam) := fun t η hη =>
    hσ.continuousAt.eventually (curve_usc (hσΛ t) i hlam hη)
  have hup : (b * I : ℂ).im ∈ Ioc lam b := by simpa using hlb
  have hdn : (a * I : ℂ).im ∈ Ico a lam := by simpa using h0.ac.trans_le hl.1
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht => by
    have h1 := (hG t t.property).in_joined i hl hlb ht (hoff t) hup
    filter_upwards [joined_stable ((hG t t.property).isCompact_curve i hl') (hα t) (hp (b *
        I) t) (hΓ t)
        (hoff t) h1] with t' h2
    exact fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h2.2
      ((hG t' t'.property).up_in i hl hlb hup) (mem_connectedComponentIn h2.1)
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have h1 := (hG t t.property).out_joined i hl hlb ht hdn
    filter_upwards [joined_stable ((hG t t.property).isCompact_curve i hl') (hα t) (hp (a *
        I) t) (hΓ t)
        (hoff t) h1] with t' h2 h3
    exact (hG t' t'.property).dn_out i hl hdn (fill_conn isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn h2.1) h3 h2.2)
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ici
  have huniv : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨τ₀, hτ₀⟩, h⟩
  have h2 : (⟨τ₁, hτ₁⟩ : T) ∈ S := by rw [huniv]; trivial
  exact h2

/-- **Lemma 17.1(a)**: the vertex of the curve is inside, and no other vertex is. -/
theorem α_inside_iff (hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b) (i j : ℤ) {lam : ℝ}
    (hl : lam ∈ Icc c b) (hlb : lam < b) :
    A.α j s ∈ Z.inside i s lam ↔ Z.Same i j := by
  have h0 := hG 0 le_rfl
  have hlam : 0 < lam := h0.a_pos.trans (h0.ac.trans_le hl.1)
  have hlim : Tendsto (fun τ : ℝ => s - τ) atTop (comap re atBot) := by
    rw [tendsto_comap_iff]
    have : re ∘ (fun τ : ℝ => s - τ) = fun τ : ℝ => s.re - τ := by funext τ; simp
    rw [this]
    exact tendsto_atBot_mono (fun τ => le_rfl) (tendsto_atBot_add_const_left _ _
        tendsto_neg_atTop_atBot)
  have hback : ∀ τ : ℝ, 0 ≤ τ → (A.α j (s - τ) ∈ Z.inside i (s - τ) lam ↔ A.α j s ∈ Z.inside i s
      lam) := fun τ hτ => by
    constructor
    · intro h; simpa using A.inside_const hG i j hl hlb hτ (le_refl 0) h
    · intro h; exact A.inside_const hG i j hl hlb (le_refl 0) hτ (by simpa using h)
  constructor
  · intro h
    by_contra hij
    -- far away the other vertex is outside
    have hd : 0 < ‖A.α₀ j - A.α₀ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (A.ne₀ i j hij).symm)
    have h1 := hlim.eventually ((A.curve_lim i hlam (half_pos hd)).and
      (Metric.tendsto_nhds.1 (A.lim_α j) _ (half_pos hd)))
    obtain ⟨T, hT⟩ := eventually_atTop.1 h1
    obtain ⟨h2, h3⟩ := hT (max T 0) (le_max_left _ _)
    have h4 := fill_ball h2 ((hback _ (le_max_right _ _)).2 h)
    rw [mem_closedBall_iff_norm] at h4
    rw [dist_eq_norm_sub] at h3
    have := norm_sub_le (A.α j (s - (max T 0 : ℝ)) - A.α₀ i) (A.α j (s - (max T 0 : ℝ)) - A.α₀ j)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  · intro hij
    classical
    obtain ⟨ε, hε, hfix⟩ := A.fix i
    -- the points of `W` at other vertices stay away
    have hw : ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → ∃ e > 0, ∀ᶠ s in comap re atBot,
        Z.w (j' : ℤ) s ∉ closedBall (A.α₀ i) e := by
      intro j' _ hj'
      have hd : 0 < ‖A.α₀ j' - A.α₀ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (A.ne₀ i j' hj').symm)
      refine ⟨_, half_pos hd, ?_⟩
      filter_upwards [Metric.tendsto_nhds.1 (A.lim_w j') _ (half_pos hd)] with s h3 h4
      rw [mem_closedBall_iff_norm] at h4
      rw [dist_eq_norm_sub] at h3
      have := norm_sub_le (Z.w j' s - A.α₀ i) (Z.w j' s - A.α₀ j')
      rw [sub_sub_sub_cancel_left] at this
      linarith
    choose! e he hev using hw
    obtain ⟨η, hη, hηε, hηe⟩ : ∃ η > 0, η < ε ∧ ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → η ≤ e j'
        := by
      have hne : (Finset.range Z.n).Nonempty := ⟨0, Finset.mem_range.2 Z.n_pos⟩
      obtain ⟨j₁, hj₁, hmin⟩ := Finset.exists_min_image (Finset.range Z.n) (fun j' => if Z.Same i
          j' then 1 else e j') hne
      refine ⟨min (ε / 2) (if Z.Same i j₁ then 1 else e j₁), lt_min (by positivity) ?_,
          (min_le_left _ _).trans_lt (by linarith),
        fun j' hj' hns => (min_le_right _ _).trans ?_⟩
      · split_ifs with h
        · exact one_pos
        · exact he j₁ hj₁ h
      · have := hmin j' hj'
        simp only [ite_eq_right hns] at this
        exact this
    have hall : ∀ᶠ s in comap re atBot, ∀ j' ∈ Finset.range Z.n, ¬ Z.Same i j' → Z.w (j' : ℤ)
        s ∉ closedBall (A.α₀ i) (e j') := by
      rw [Filter.eventually_all_finset]
      intro j' hj'
      by_cases h : Z.Same i j'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [hev j' hj' h] with s h1 _ using h1
    have h1 := hlim.eventually ((A.curve_lim i hlam hη).and (hfix.and hall))
    obtain ⟨T, hT⟩ := eventually_atTop.1 h1
    obtain ⟨h2, h3, h4⟩ := hT (max T 0) (le_max_left _ _)
    have hτ : (0 : ℝ) ≤ max T 0 := le_max_right _ _
    refine (hback _ hτ).1 ?_
    obtain ⟨p, hp1, hp2⟩ := (hG _ hτ).exists_fixed i hl hlb
    have hp3 := fill_ball h2 hp1
    rcases h3 p (closedBall_subset_ball hηε hp3) hp2 with h5 | ⟨j', h5⟩
    · rw [A.same i j hij, ← h5]; exact hp1
    · exfalso
      obtain ⟨m, hm, hd⟩ := Cyc.exists_phase Z j' 0
      rw [zero_add] at hd
      rw [w_congr hd] at h5
      by_cases h : Z.Same i m
      · exact (hG _ hτ).w_out i hl h (h5 ▸ hp1)
      · exact h4 m (Finset.mem_range.2 hm) h (closedBall_subset_closedBall (hηe m
          (Finset.mem_range.2 hm) h) (h5 ▸ hp3))

end Vert

/-- What Section 17.2 gives at one real multiplier. -/
structure Collars (A : Vert Z) (s : ℂ) (a c b : ℝ) : Prop where
  good : Good Z s a c b
  /-- the vertices are inside their own curves and no others -/
  α_iff : ∀ (i j : ℤ) (lam : ℝ), lam ∈ Icc c b → lam < b → (A.α j s ∈ Z.inside i s lam ↔ Z.Same i j)

/-- **Lemma 17.1, existence of the cutoffs**: they do not depend on the component. -/
theorem collars_eventually (hC : 0 < C) (hS : Schottky) {a c b : ℝ} (ha : 0 < a) (hac : a < c)
    (hcb : c ≤ b) :
    ∀ᶠ x in lim C Λ, (∃ κ : ℝ, 0 < κ ∧ exp x.2.1 = -κ) → ∀ A : Vert x.1, Collars A x.2.1 a c b := by
  obtain ⟨N, r, H⟩ := eventually_lim.1 (good_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  refine eventually_lim.2 ⟨N, r, fun Z s i hk hs hreal A => ?_⟩
  obtain ⟨κ, hκ, hκe⟩ := hreal
  simp only at hκe ⊢
  have hG : ∀ τ : ℝ, 0 ≤ τ → Good Z (s - τ) a c b := fun τ hτ => by
    refine H Z (s - τ) i hk (by simp; linarith) ⟨κ * Real.exp (-τ), by positivity, ?_⟩
    simp only
    rw [sub_eq_add_neg, exp_add, hκe]; push_cast; ring
  exact ⟨by simpa using hG 0 le_rfl, fun i j lam hl hlb => A.α_inside_iff hG i j hl hlb⟩

namespace Collars
variable {A : Vert Z} (K : Collars A s a c b)
include K

/-- the collar at one vertex is outside the curves at the others -/
lemma other_out {i j : ℤ} (hij : ¬ Z.Same i j) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b)
    {ω : ℂ} (hω : ω.im ∈ Icc a b) :
    Z.par j s ω ∉ Z.inside i s lam := by
  intro h
  have G := K.good
  have hl' : lam ∈ Icc a b := ⟨by linarith [hl.1, G.ac], hl.2⟩
  have hoff : Z.par j s '' {ω | ω.im ∈ Icc a b} ⊆ (Z.curve i s lam)ᶜ := by
    rintro _ ⟨ω', hω', rfl⟩ h'
    exact hij (G.level_unique hω' hl' h').2.symm
  have h1 := fill_conn (G.band_conn j ordConnected_Icc Subset.rfl) hoff (mem_image_of_mem _ hω) h
  have h2 : Z.curve j s lam ⊆ fill (Z.curve i s lam) := by
    rintro _ ⟨ω', hω', rfl⟩
    exact h1 (mem_image_of_mem _ (by change ω'.im ∈ Icc a b; rwa [hω']))
  exact hij ((K.α_iff i j lam hl hlb).1 (fill_mono h2 ((K.α_iff j j lam hl hlb).2 (Same.refl j))))

/-- **Lemma 17.1(a)**: the closed insides contain no point of `W` -/
theorem w_notMem (i j : ℤ) {lam : ℝ} (hl : lam ∈ Icc c b) (hlb : lam < b) : Z.w j s ∉ Z.inside i s
    lam := by
  have G := K.good
  by_cases hij : Z.Same i j
  · exact G.w_out i hl hij
  · intro hin
    obtain ⟨S, hS, hwS, ⟨ω', hω'S, h1, h2⟩, h3⟩ := G.low j
    have hS' : S ⊆ (Z.curve i s lam)ᶜ := fun z hz ⟨ω₁, h4, h5⟩ => h3 i ω₁ (by rwa [h4]) (h5 ▸ hz)
    exact K.other_out hij hl hlb ⟨h1, by linarith [G.cb]⟩ (fill_conn hS hS' hwS hin hω'S)

/-- **Lemma 17.1(a)**: the closed insides at different vertices are disjoint -/
theorem disjoint {i j : ℤ} (hij : ¬ Z.Same i j) {lam lam' : ℝ} (hl : lam ∈ Icc c b)
    (hlb : lam < b) (hl' : lam' ∈ Icc c b)
    (hlb' : lam' < b) : Disjoint (Z.inside i s lam) (Z.inside j s lam') := by
  have G := K.good
  have hac := G.ac
  have hji : ¬ Z.Same j i := fun h => hij h.symm
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 : z ∉ Z.curve j s lam' := by
    rintro ⟨ω, hω, rfl⟩
    exact K.other_out hij hl hlb ⟨by linarith [hω, hl'.1], by linarith [hl'.2]⟩ hz
  have h2 : connectedComponentIn (Z.curve j s lam')ᶜ z ⊆ fill (Z.curve j s lam') :=
    fill_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        (mem_connectedComponentIn h1) hz'
  have h3 : connectedComponentIn (Z.curve j s lam')ᶜ z ⊆ (Z.curve i s lam)ᶜ := by
    rintro y hy ⟨ω, hω, rfl⟩
    exact K.other_out hji hl' hlb' ⟨by linarith [hω, hl.1], by linarith [hl.2]⟩ (h2 hy)
  have h4 := fill_conn isPreconnected_connectedComponentIn h3 (mem_connectedComponentIn h1) hz
  obtain ⟨p, ⟨ω, hω, rfl⟩, hp2⟩ := exists_frontier (G.isCompact_curve j ⟨by linarith [hl'.1],
      hl'.2⟩).isClosed
    (Good.curve_nonempty j s lam') h1
  refine K.other_out hij hl hlb ⟨by linarith [hω, hl'.1], by linarith [hl'.2]⟩ ?_
  exact closure_minimal h4 (isClosed_fill (G.isCompact_curve i ⟨by linarith [hl.1],
      hl.2⟩).isClosed) hp2

omit K in
/-- **Lemma 17.1(a)**: the curves of higher levels lie inside -/
theorem _root_.MLC.Near.Cyc.Good.higher (G : Good Z s a c b) (i : ℤ) {lam lam' : ℝ}
    (hl : lam ∈ Icc c b) (h : lam < lam')
    (hb : lam' ≤ b) : Z.curve i s lam' ⊆ Z.inside i s lam ∧ Z.inside i s lam' ⊆ Z.inside i s lam
        := by
  have h1 : Z.curve i s lam' ⊆ Z.inside i s lam := by
    rintro _ ⟨ω, hω, rfl⟩
    exact G.up_in i hl (by linarith) ⟨by linarith, by linarith⟩
  exact ⟨h1, fill_mono h1⟩

omit K in
/-- **Lemma 17.1(a)**: the curves of lower levels lie outside -/
theorem _root_.MLC.Near.Cyc.Good.lower (G : Good Z s a c b) (i : ℤ) {lam lam' : ℝ}
    (hl : lam ∈ Icc c b) (h : lam' < lam)
    (ha : a ≤ lam') : Disjoint (Z.curve i s lam') (Z.inside i s lam) := by
  rw [Set.disjoint_left]
  rintro _ ⟨ω, hω, rfl⟩
  exact G.dn_out i hl ⟨by linarith, by linarith⟩

omit K in
/-- the region between two curves is the collar; this replaces the invariance of domain in the
proof of Proposition 17.9(a) -/
theorem _root_.MLC.Near.Cyc.Good.between (G : Good Z s a c b) (i : ℤ) {l₁ l₂ : ℝ}
    (h1 : l₁ ∈ Icc c b) (h12 : l₁ < l₂) (h2 : l₂ < b)
    {z : ℂ} (hz : z ∈ Z.inside i s l₁) (hz' : z ∉ Z.inside i s l₂) : ∃ lam ∈ Icc l₁ l₂,
        z ∈ Z.curve i s lam := by
  by_contra hcon
  push Not at hcon
  have hac := G.ac
  have h2' : l₂ ∈ Icc c b := ⟨by linarith [h1.1], h2.le⟩
  set B := Z.par i s '' {ω | ω.im ∈ Icc l₁ l₂}
  have hzB : z ∉ B := by rintro ⟨ω, hω, rfl⟩; exact hcon ω.im hω ⟨ω, rfl, rfl⟩
  have hsub : ∀ l ∈ Icc l₁ l₂, Z.curve i s l ⊆ B := fun l hl => by
    rintro _ ⟨ω, hω, rfl⟩; exact mem_image_of_mem _ (by change ω.im ∈ Icc l₁ l₂; rwa [hω])
  have hBc : IsCompact B := by
    have e : B = Z.par i s '' ({ω | ω.im ∈ Icc l₁ l₂} ∩ {ω | ω.re ∈ Icc 0 (2 * π * Z.k)}) := by
      refine Subset.antisymm ?_ (image_mono inter_subset_left)
      rintro _ ⟨ω, hω, rfl⟩
      obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red_k Z 0 ω
      rw [zero_add] at hre
      rw [par_period']
      exact mem_image_of_mem _ ⟨by change ω₁.im ∈ Icc l₁ l₂; rw [him]; exact hω, hre.1, hre.2.le⟩
    rw [e]
    refine IsCompact.image_of_continuousOn ?_ ((G.cont i).mono fun ω h => ⟨by linarith [h.1.1,
        h1.1], by linarith [h.1.2]⟩)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_Icc.preimage continuous_im).inter (isClosed_Icc.preimage continuous_re)
    · refine isBounded_iff_forall_norm_le.2 ⟨2 * π * Z.k + (|l₁| + |l₂|), fun ω hω => ?_⟩
      refine (norm_le_abs_re_add_abs_im ω).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg hω.2.1]; exact hω.2.2
      · rw [abs_le]; constructor
        · linarith [hω.1.1, neg_abs_le l₁, abs_nonneg l₂]
        · linarith [hω.1.2, le_abs_self l₂, abs_nonneg l₁]
  set O := connectedComponentIn Bᶜ z
  have hzO : z ∈ O := mem_connectedComponentIn hzB
  have hOB : O ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hO1 : O ⊆ (Z.curve i s l₁)ᶜ := hOB.trans (compl_subset_compl.2 (hsub l₁ ⟨le_rfl, h12.le⟩))
  have hO2 : O ⊆ (Z.curve i s l₂)ᶜ := hOB.trans (compl_subset_compl.2 (hsub l₂ ⟨h12.le, le_rfl⟩))
  obtain ⟨p, ⟨ω, hω, rfl⟩, hp2⟩ := exists_frontier hBc.isClosed ⟨_, mem_image_of_mem _ (show (l₁ *
      I : ℂ).im ∈ Icc l₁ l₂ by
    simpa using h12.le)⟩ hzB
  have hω' : ω.im ∈ Icc l₁ l₂ := hω
  obtain ⟨d, hd, H⟩ := G.inv i ω ⟨by linarith [hω'.1, h1.1], by linarith [hω'.2]⟩ (min (c - a)
      (min (b - l₂) (l₂ - l₁)))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.1 hp2 d hd
  rw [dist_comm, dist_eq_norm_sub] at hy2
  obtain ⟨ω', h3, h4⟩ := H _ hy2
  rw [add_sub_cancel] at h4
  have h5 := (abs_im_le_norm _).trans_lt h3
  rw [sub_im] at h5
  have h6 := abs_lt.1 (h5.trans_le (min_le_left _ _))
  have h7 := abs_lt.1 (h5.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyB : ω'.im ∉ Icc l₁ l₂ := fun h => hOB hy1 (h4 ▸ mem_image_of_mem _ h)
  rw [mem_Icc, not_and_or, not_le, not_le] at hyB
  rcases hyB with h | h
  · refine G.dn_out i h1 (ω := ω') ⟨by linarith [hω'.1, h1.1, h6.1], h⟩ ?_
    rw [h4]; exact fill_conn isPreconnected_connectedComponentIn hO1 hzO hz hy1
  · refine hz' (fill_conn isPreconnected_connectedComponentIn hO2 hy1 ?_ hzO)
    rw [← h4]; exact G.up_in i h2' h2 ⟨h, by linarith [hω'.2, h7.2]⟩

omit K in
/-- a connected set that contains a point of a closed inside and does not meet the curve lies
inside -/
lemma conn_inside {i : ℤ} {lam : ℝ} {S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S (Z.curve
    i s lam)) {z : ℂ}
    (hz : z ∈ S) (h : z ∈ Z.inside i s lam) : S ⊆ Z.inside i s lam :=
  fill_conn hS (Set.disjoint_left.1 hd) hz h

end Collars
end Cyc
end MLC.Near

namespace MLC.Near
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a c b : ℝ}

/-! ## Real multipliers -/

/-- `s = log (μ - 1)` at `μ = e^{-1/J}`, with the labels continued from the center along `(0, 1)`:
`arg (μ - 1) = π` -/
noncomputable def sJ (J : ℝ) : ℂ := Real.log (1 - Real.exp (-1 / J)) + π * I

lemma kap_pos {J : ℝ} (hJ : 0 < J) : 0 < 1 - Real.exp (-1 / J) := by
  have : Real.exp (-1 / J) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (one_div_pos.2 hJ)
  linarith

lemma exp_sJ {J : ℝ} (hJ : 0 < J) : exp (sJ J) = -((1 - Real.exp (-1 / J) : ℝ) : ℂ) := by
  rw [sJ, exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (kap_pos hJ)]; ring

lemma sJ_re (J : ℝ) : (sJ J).re = Real.log (1 - Real.exp (-1 / J)) := by simp [sJ]

/-- `J (1 - e^{-1/J}) → 1`, with bounds -/
lemma kap_bounds {J : ℝ} (hJ : 1 ≤ J) : 1 / J - 1 / J ^ 2 ≤ 1 - Real.exp (-1 / J)
    ∧ 1 - Real.exp (-1 / J) ≤ 1 / J := by
  have hJ0 : 0 < J := by linarith
  have h1 := Real.add_one_le_exp (-1 / J)
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -1 / J)
    (by rw [abs_div, abs_neg, abs_one, abs_of_pos hJ0, div_le_one hJ0]; exact hJ)
  have h3 := (abs_le.1 h2).2
  have e : (-1 / J) ^ 2 = 1 / J ^ 2 := by rw [div_pow]; norm_num
  have e2 : -1 / J = -(1 / J) := by ring
  rw [e] at h3; rw [e2] at h1 h3 ⊢
  constructor <;> linarith

/-- statements for large `k` and `J`, uniform in the component -/
lemma real_cutoff {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ i, p (Z, sJ J, i) := by
  obtain ⟨N, r, H⟩ := eventually_lim.1 h
  refine ⟨N, max 1 (Real.exp (-r) + 1), le_max_left _ _, fun Z hk J hJ i => H Z _ i hk ?_⟩
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : Real.exp (-r) < J := by linarith [(le_max_right 1 (Real.exp (-r) + 1)).trans hJ]
  have hJ0 : 0 < J := by linarith
  rw [sJ_re, Real.log_lt_iff_lt_exp (kap_pos hJ0)]
  refine (kap_bounds hJ1).2.trans_lt ?_
  rw [div_lt_iff₀ hJ0]
  calc 1 = Real.exp r * Real.exp (-r) := by rw [← Real.exp_add]; simp
    _ < _ := by gcongr

/-- the return `F = f^n` at the parameter with multiplier `e^{-1/J}` -/
noncomputable def ret1 (Z : Cyc C Λ) (J : ℝ) (z : ℂ) : ℂ := (f (Z.c (sJ J)))^[Z.n] z

/-- the collars for large `k` and `J` -/
theorem collars_real (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ A : Vert Z,
        Collars A (sJ J) a c b := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (collars_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  exact ⟨N, J₀, h1, fun Z hk J hJ A => H Z hk J hJ 0 ⟨_, kap_pos (by linarith), exp_sJ (by
      linarith)⟩ A⟩

theorem good_real (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → Good Z (sJ J) a c b := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (good_eventually (C := C) (Λ := Λ) hC hS ha hac hcb)
  exact ⟨N, J₀, h1, fun Z hk J hJ => H Z hk J hJ 0 ⟨_, kap_pos (by linarith), exp_sJ (by linarith)⟩⟩

/-- **Lemma 17.2(b)**, with the place in the collar: a turn takes the parameter `ω = χ + iλ` to `ω
- i/J` up to `ε/J`. -/
theorem lemma_17_2_b' (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ) (ω : ℂ),
        ω.im ∈ Icc a b →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ ω', Z.par i (sJ J) ω' = Z.par i (sJ J) ω + t * (Z.ret1 J (Z.par i (sJ
          J) ω) - Z.par i (sJ J) ω) ∧
        ‖ω' - (ω - (t / J : ℝ) * I)‖ ≤ ε * (t / J) := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (par_step (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε :=
      ε / 2) ha (by positivity))
  refine ⟨N, max J₀ (2 / ε), h1.trans (le_max_left _ _), fun Z hk J hJ i ω hω t ht => ?_⟩
  have hJ1 : 1 ≤ J := h1.trans ((le_max_left _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [← him] at hω
  obtain ⟨ω', h2, h3⟩ := H Z hk J ((le_max_left _ _).trans hJ) (i + m * Z.h) ω₁ hre hω t (by
    rw [norm_real, Real.norm_of_nonneg ht.1]; exact ht.2)
  simp only at h2 h3
  refine ⟨ω' + 2 * π * m, by rw [par_shift, par_shift, h2, ret1], ?_⟩
  set κ := 1 - Real.exp (-1 / J)
  have hκ : 0 < κ := kap_pos hJ0
  obtain ⟨b1, b2⟩ := kap_bounds hJ1
  rw [exp_sJ hJ0] at h3
  have e1 : ‖-(κ : ℂ) * t‖ = κ * t := by
    rw [norm_mul, norm_neg, norm_real, norm_real, Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg
        ht.1]
  rw [e1] at h3
  have e2 : ω' + 2 * π * m - (ω₁ + 2 * π * m - (t / J : ℝ) * I) = (ω' - ω₁ - I * -(κ : ℂ) * t)
      + ((t * (1 / J - κ) : ℝ) : ℂ) * I := by
    push_cast; ring
  have e3 : ‖((t * (1 / J - κ) : ℝ) : ℂ) * I‖ ≤ t * (1 / J ^ 2) := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.1
  have e4 : 1 / J ^ 2 ≤ ε / 2 * (1 / J) := by
    have := (le_max_right _ _).trans hJ
    rw [div_le_iff₀ hε] at this
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  have e5 : ε / 2 * (κ * t) ≤ ε / 2 * (1 / J * t) := by have := ht.1; gcongr
  have e6 : t * (1 / J ^ 2) ≤ t * (ε / 2 * (1 / J)) := by have := ht.1; gcongr
  have e7 : ε * (t / J) = ε / 2 * (1 / J * t) + t * (ε / 2 * (1 / J)) := by ring
  linarith

/-- **Lemma 17.2(b)**. For `z` of level `λ ∈ [a, b]` the point `z + t(F(z) - z)` has level `λ -
t(1 + o(1))/J`. -/
theorem lemma_17_2_b (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ),
        ∀ lam ∈ Icc a b,
      ∀ z ∈ Z.curve i (sJ J) lam, ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam', |lam' - (lam - t / J)| ≤ ε * (t /
          J) ∧
        z + t * (Z.ret1 J z - z) ∈ Z.curve i (sJ J) lam' := by
  obtain ⟨N, J₀, h1, H⟩ := lemma_17_2_b' (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hε
  refine ⟨N, J₀, h1, fun Z hk J hJ i lam hl z hz t ht => ?_⟩
  obtain ⟨ω, hω, rfl⟩ := hz
  obtain ⟨ω', h2, h3⟩ := H Z hk J hJ i ω (by rwa [hω]) t ht
  refine ⟨ω'.im, ?_, ω', rfl, h2.symm⟩
  have h4 := (abs_im_le_norm _).trans h3
  have : (ω' - (ω - (t / J : ℝ) * I)).im = ω'.im - (lam - t / J) := by
    rw [sub_im, sub_im, im_ofReal_mul, I_im, mul_one, hω]
  rwa [this] at h4

/-- **Lemma 17.2(c)**: `F(ΔBar_λ) ⊂ ΔBar_{λ'}` with `λ' = λ - (1 + ε)/J`. -/
theorem lemma_17_2_c (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ (i : ℤ),
        ∀ lam ∈ Icc a b,
      Z.ret1 J '' Z.inside i (sJ J) lam ⊆ Z.inside i (sJ J) (lam - (1 + ε) / J) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 1, le_rfl, fun Z _ J _ i lam hl => absurd (hl.1.trans hl.2) (not_le.2 hba)⟩
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_2_b (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hε
  obtain ⟨N₂, J₂, h2, H2⟩ := good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2)
      (b := b + a) (by linarith) (by linarith) (by linarith)
  refine ⟨max N₁ N₂, max J₁ (max J₂ (2 * (1 + ε) / a)), h1.trans (le_max_left _ _),
      fun Z hk J hJ i lam hl => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  rw [div_le_iff₀ ha] at g3
  have G := H2 Z ((le_max_right _ _).trans hk) J g2
  have g4 : (1 + ε) / J ≤ a / 2 := by rw [div_le_div_iff₀ hJ0 (by norm_num)]; linarith
  have g5 : 0 < (1 + ε) / J := by positivity
  set l := lam - (1 + ε) / J
  have hl1 : l ∈ Icc (a / 2) (b + a) := ⟨by simp only [l]; linarith [hl.1],
      by simp only [l]; linarith [hl.2]⟩
  have hcurve : Z.ret1 J '' Z.curve i (sJ J) lam ⊆ Z.inside i (sJ J) l := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨lam', h3, h4⟩ := H1 Z ((le_max_left _ _).trans hk) J g1 i lam hl z hz 1
        ⟨zero_le_one, le_rfl⟩
    rw [ofReal_one, one_mul, add_sub_cancel] at h4
    have h5 := abs_le.1 h3
    have h6 : 0 < 1 / J := by positivity
    have e : (1 + ε) / J = 1 / J + ε * (1 / J) := by ring
    rcases (show l ≤ lam' by simp only [l]; linarith [h5.1]).eq_or_lt with h | h
    · rw [h]; exact subset_fill _ h4
    · refine (G.higher i hl1 h ?_).1 h4
      have : ε * (1 / J) ≤ a / 2 := by linarith
      linarith [h5.2, hl.2]
  have hF : Differentiable ℂ (Z.ret1 J) := fun z => (hasDerivAt_iterate Z.n _ z).differentiableAt
  refine (fill_map hF ?_ (G.isCompact_curve i ⟨by linarith [hl.1], by linarith
      [hl.2]⟩)).trans (fill_mono hcurve)
  rintro ⟨w, hw⟩
  have hs := G.hs
  refine Z.ne 0 Z.h (sJ J) hs (by simpa using Z.not_dvd_h) ?_
  have e1 : Z.ret1 J (Z.w 0 (sJ J)) = Z.w 0 (sJ J) := by rw [ret1, iter_w hs, Z.per]
  have e2 : Z.ret1 J (Z.w Z.h (sJ J)) = Z.w Z.h (sJ J) := by rw [ret1, iter_w hs, Z.per]
  rw [← e1, ← e2, hw, hw]

/-! ## The depth test -/

/-- `g = G_c(z)`, the escape potential (Green function) of `f_c`; the depth of `z` is `-log₂ g`. -/
def HasGreen (c z : ℂ) (g : ℝ) : Prop := Tendsto (fun m : ℕ => Real.log (max 1 ‖(f c)^[m] z‖)
    / 2 ^ m) atTop (𝓝 g)

lemma HasGreen.unique {c z : ℂ} {g g' : ℝ} (h : HasGreen c z g) (h' : HasGreen c z g') : g = g' :=
    tendsto_nhds_unique h h'

lemma HasGreen.nonneg {c z : ℂ} {g : ℝ} (h : HasGreen c z g) : 0 ≤ g :=
  ge_of_tendsto' h fun m => div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

lemma HasGreen.iterate {c z : ℂ} {g : ℝ} (h : HasGreen c z g) (l : ℕ) : HasGreen c ((f c)^[l] z)
    (2 ^ l * g) := by
  have h1 := ((tendsto_add_atTop_iff_nat l).2 h).const_mul ((2 : ℝ) ^ l)
  refine h1.congr fun m => ?_
  rw [← Function.iterate_add_apply, pow_add]; field_simp

/-- points with a bounded orbit have potential `0` -/
lemma HasGreen.eq_zero {c z : ℂ} {g : ℝ} (h : HasGreen c z g) (hb : Bornology.IsBounded (range fun
    m : ℕ => (f c)^[m] z)) : g = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  refine tendsto_nhds_unique h (squeeze_zero (g := fun m : ℕ => Real.log (max 1 R) * (1 / 2) ^ m)
      (fun m =>
    div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)) (fun m => ?_) ?_)
  · rw [one_div, inv_pow, ← div_eq_mul_inv]
    gcongr
    exact hR _ ⟨m, rfl⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Real.log (max 1 R))

/-- an upper bound of the potential on disks, for `|c| ≤ 2` -/
lemma HasGreen.le {c z : ℂ} {g B : ℝ} (h : HasGreen c z g) (hc : ‖c‖ ≤ 2) (hB : 2 ≤ B)
    (hz : ‖z‖ ≤ B) : g ≤ Real.log (2 * B) := by
  have h1 : ∀ m : ℕ, ‖(f c)^[m] z‖ ≤ (2 * B) ^ 2 ^ m / 2 := fun m => by
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [Function.iterate_succ_apply', f]
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h3 : (2 * B) ≤ (2 * B) ^ 2 ^ m := le_self_pow₀ (by linarith) (by omega)
      set X := (2 * B) ^ 2 ^ m
      have h4 : (2 * B) ^ 2 ^ (m + 1) = X ^ 2 := by simp only [X]; rw [← pow_mul, pow_succ]
      rw [h4]
      have h5 := norm_add_le ((f c)^[m] z ^ 2) c
      rw [norm_pow] at h5
      have h6 : ‖(f c)^[m] z‖ ^ 2 ≤ (X / 2) ^ 2 := by gcongr
      nlinarith
  refine le_of_tendsto' h fun m => ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 : max 1 ‖(f c)^[m] z‖ ≤ (2 * B) ^ 2 ^ m := by
    refine max_le (one_le_pow₀ (by linarith)) ((h1 m).trans ?_)
    have : 0 ≤ (2 * B) ^ 2 ^ m := by positivity
    linarith
  calc _ ≤ Real.log ((2 * B) ^ 2 ^ m) := Real.log_le_log (by positivity) h2
    _ = _ := by rw [Real.log_pow]; push_cast; ring

/-- the points of the cycle are in `DBar(0, 2)` for `c ∈ M` -/
lemma norm_w_le (hs : s.re < Λ) (hc : ‖Z.c s‖ ≤ 2) (i : ℤ) : ‖Z.w i s‖ ≤ 2 := by
  by_contra h
  push Not at h
  have h1 := MLC.escape (c := Z.c s) (z := Z.w i s) (r := ‖Z.w i s‖ - 1) (by linarith)
      (by linarith) (by linarith) Z.n
  rw [iter_w hs, Z.per] at h1
  have h2 : 1 < (‖Z.w i s‖ - 1) ^ Z.n := one_lt_pow₀ (by linarith) Z.n_pos.ne'
  nlinarith

/-- **Lemma 17.1(a)**, last claim: `Γ_R ⊂ D(0, C_I)` -/
theorem curve_bounded (hC : 0 < C) (hS : Schottky) (ha : 0 < a) : ∃ R : ℝ, 2 ≤ R ∧ ∃ (N : ℕ)
    (J₀ : ℝ), 1 ≤ J₀ ∧
    ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ‖Z.c (sJ J)‖ ≤ 2 → ∀ (i : ℤ), ∀ lam ∈ Icc a b,
      Z.inside i (sJ J) lam ⊆ closedBall 0 R := by
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff ((par_close (C := C) (Λ := Λ) hC hS (b := b)
      ha one_pos 1).and (lim_s Λ))
  refine ⟨2 + 4 * (K + 1), by linarith, N, J₀, h1, fun Z hk J hJ hc i lam hl => fill_ball ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift, mem_closedBall_zero_iff]
  set j := i + m * (Z.h : ℤ)
  have hs := (H Z hk J hJ j).2
  simp only at hs
  have hω1 : ω₁.im ∈ Icc a b := by rw [him, hω]; exact hl
  have hr : |ω₁.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have h2 := (H Z hk J hJ j).1.1 ω₁ (by simpa using hr) hω1
  simp only at h2
  have h3 := HK ω₁ hω1.1 hω1.2 hr
  have h4 : ‖Z.chart j (sJ J) (Z.par j (sJ J) ω₁)‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart j (sJ J) (Z.par j (sJ J) ω₁) - X₀ ω₁) (X₀ ω₁)
    rw [sub_add_cancel] at this; linarith
  have h5 : ‖Z.δ j (sJ J)‖ ≤ 4 := by
    have := norm_sub_le (Z.w (j + Z.h) (sJ J)) (Z.w j (sJ J))
    have e1 := norm_w_le hs hc j
    have e2 := norm_w_le hs hc (j + Z.h)
    rw [δ]; linarith
  rw [← of_chart hs j (Z.par j (sJ J) ω₁)]
  refine (norm_add_le _ _).trans (add_le_add (norm_w_le hs hc j) ?_)
  rw [norm_mul]; gcongr

/-- **Lemma 17.2(d), the depth test**: every point of `ΔBar_λ` has depth at least `n(λ - ε)J`,
that is, `G_c ≤ 2^{-n(λ-ε)J}`. The
cutoffs do not depend on the component, on its period `n`, or on the point. -/
theorem lemma_17_2_d (hC : 0 < C) (hS : Schottky) {lam ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ‖Z.c (sJ J)‖ ≤ 2 → ∀ (i
        : ℤ),
      ∀ z ∈ Z.inside i (sJ J) lam, ∀ g, HasGreen (Z.c (sJ J)) z g → g ≤ 2 ^ (-(Z.n * ((lam - ε)
          * J))) := by
  -- it is enough to treat small `ε`
  wlog hεl : ε < lam generalizing ε
  · obtain ⟨N, J₀, h1, H⟩ := this (ε := lam / 2) (by positivity) (by linarith)
    refine ⟨N, J₀, h1, fun Z hk J hJ hc i z hz g hg => (H Z hk J hJ hc i z hz g hg).trans ?_⟩
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hJ0 : 0 ≤ J := by linarith
    have : (Z.n : ℝ) * ((lam - ε) * J) ≤ Z.n * ((lam - lam / 2) * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hJ0) (by positivity)
    linarith
  set e := ε / (4 * (1 + lam))
  have he : 0 < e := by positivity
  have hee : e * (1 + lam) = ε / 4 := by simp only [e]; field_simp
  have hee' : e ≤ ε / 4 := by nlinarith
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_2_c (C := C) (Λ := Λ) hC hS (a := ε / 4) (b := lam) (ε := e)
      (by positivity) he
  obtain ⟨R, hR2, N₂, J₂, h2, H2⟩ := curve_bounded (C := C) (Λ := Λ) hC hS (a := ε / 4) (b := lam)
      (by positivity)
  set Q := Real.log (2 * R)
  have hQ : 0 < Q := Real.log_pos (by linarith)
  set q := Real.logb 2 Q
  refine ⟨max N₁ N₂, max J₁ (max J₂ (4 * (|q| + 1) / ε)), h1.trans (le_max_left _ _),
      fun Z hk J hJ hc i z hz g hg => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  rw [div_le_iff₀ hε] at g3
  have hn : (1 : ℝ) ≤ Z.n := by exact_mod_cast Z.n_pos
  -- the number of turns
  set m₀ := ⌊(lam - ε / 4) * J / (1 + e)⌋₊
  have hpos : 0 ≤ (lam - ε / 4) * J / (1 + e) := div_nonneg (mul_nonneg (by linarith) hJ0.le)
      (by linarith)
  have hm1 : (m₀ : ℝ) * (1 + e) ≤ (lam - ε / 4) * J := by
    have := Nat.floor_le hpos; rwa [le_div_iff₀ (by linarith)] at this
  have hm2 : (lam - ε / 4) * J < (m₀ + 1) * (1 + e) := by
    have := Nat.lt_floor_add_one ((lam - ε / 4) * J / (1 + e)); rwa [div_lt_iff₀ (by linarith)]
        at this
  have key : ∀ m : ℕ, m ≤ m₀ → (Z.ret1 J)^[m] z ∈ Z.inside i (sJ J) (lam - m * ((1 + e) / J)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hz
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply']
      have h3 : lam - m * ((1 + e) / J) ∈ Icc (ε / 4) lam := by
        have h4 : (m : ℝ) * ((1 + e) / J) ≤ lam - ε / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hJ0]
          refine le_trans ?_ hm1
          have : (m : ℝ) ≤ m₀ := by exact_mod_cast (by omega : m ≤ m₀)
          gcongr
        have : 0 ≤ (m : ℝ) * ((1 + e) / J) := by positivity
        constructor <;> linarith
      have h5 := H1 Z ((le_max_left _ _).trans hk) J g1 i _ h3 (mem_image_of_mem _ (ih (by omega)))
      have e1 : lam - ((m + 1 : ℕ) : ℝ) * ((1 + e) / J) = lam - m * ((1 + e) / J) - (1 + e) / J :=
          by push_cast; ring
      rwa [e1]
  have h4 : ‖(Z.ret1 J)^[m₀] z‖ ≤ R := by
    have h5 : lam - m₀ * ((1 + e) / J) ∈ Icc (ε / 4) lam := by
      have h4 : (m₀ : ℝ) * ((1 + e) / J) ≤ lam - ε / 4 :=
        by rw [mul_div_assoc', div_le_iff₀ hJ0]; exact hm1
      have : 0 ≤ (m₀ : ℝ) * ((1 + e) / J) := by positivity
      constructor <;> linarith
    exact mem_closedBall_zero_iff.1 (H2 Z ((le_max_right _ _).trans hk) J g2 hc i _ h5 (key m₀
        le_rfl))
  have e2 : (Z.ret1 J)^[m₀] z = (f (Z.c (sJ J)))^[Z.n * m₀] z := by rw [Function.iterate_mul]; rfl
  rw [e2] at h4
  have h5 := (hg.iterate (Z.n * m₀)).le hc hR2 h4
  -- `g ≤ Q 2^{-n m₀}`
  have h6 : (2 : ℝ) ^ (Z.n * m₀) * g ≤ 2 ^ q := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) hQ]; exact h5
  have h7 : g ≤ 2 ^ (q - Z.n * m₀) := by
    rw [Real.rpow_sub (by norm_num), le_div_iff₀ (by positivity), show ((Z.n : ℝ) * m₀) =
        ((Z.n * m₀ : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, mul_comm]; exact h6
  refine h7.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  -- the count
  have h8 : (lam - ε) * J + |q| ≤ m₀ := by
    have h9 : (lam - ε) * J + |q| ≤ (lam - ε / 4) * J - e * lam * J - 1 := by
      have : e * lam * J ≤ ε / 4 * J := by gcongr; nlinarith
      linarith [abs_nonneg q]
    have h10 : (m₀ : ℝ) * e ≤ e * lam * J := by
      have : (m₀ : ℝ) ≤ lam * J := by nlinarith
      nlinarith
    nlinarith [hee', hm2, h10]
  have h9 : |q| ≤ Z.n * |q| := le_mul_of_one_le_left (abs_nonneg _) hn
  have h10 : (Z.n : ℝ) * ((lam - ε) * J + |q|) ≤ Z.n * m₀ := by gcongr
  linarith [le_abs_self q]

end Cyc
end MLC.Near

namespace MLC.Near

open Cyc (E)

/-! ## The flow of `a V` and the return near it -/

lemma E_eq (x : ℂ) : (1 - E x) * exp (2 * π * I * x) = 1 := by
  rw [E, sub_sub_cancel, ← exp_add]; simp

/-- If `E(x₀) e^{at} ≠ 1` for `t ≥ 0`, the solution of `y' = a V(y)`, `y(0) = x₀`, exists for all
`t ≥ 0` and tends to an integer. -/
lemma flow_exists {a x₀ : ℂ} (ha : a.re < 0) (h : ∀ t : ℝ, 0 ≤ t → E x₀ * exp (a * t) ≠ 1) {ρ : ℝ}
  (hρ : 0 < ρ) :
    ∃ (y : ℝ → ℂ) (T : ℝ), 0 < T ∧ y 0 = x₀ ∧ (∀ t, 0 ≤ t → HasDerivAt y (a * Vinf (y t)) t)
      ∧ ∃ m : ℤ, ‖y T - m‖ < ρ := by
  have hpi := two_pi_I_ne'
  set e : ℝ → ℂ := fun t => E x₀ * exp (a * t)
  have hec : Continuous e := by fun_prop
  have hed : ∀ t, HasDerivAt e (a * e t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a t :=
      by simpa using (hasDerivAt_id' t).ofReal_comp.const_mul a
    exact (h1.cexp.const_mul (E x₀)).congr_deriv (by simp only [e]; ring)
  have hne : ∀ t : ℝ, 1 - e |t| ≠ 0 := fun t h0 => h _ (abs_nonneg t) (sub_eq_zero.1 h0).symm
  set g : ℝ → ℂ := fun t => a / (2 * π * I) * (e |t| / (1 - e |t|))
  have hgc : Continuous g :=
    continuous_const.mul ((hec.comp continuous_abs).div (continuous_const.sub (hec.comp
      continuous_abs)) hne)
  set y : ℝ → ℂ := fun t => x₀ + ∫ u in (0 : ℝ)..t, g u
  have hy0 : y 0 = x₀ := by simp [y]
  have hyd : ∀ t, HasDerivAt y (g t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _)
      hgc.continuousAt).const_add x₀
  have hne' : ∀ t : ℝ, 0 ≤ t → 1 - e t ≠ 0 := fun t ht => by have := hne t; rwa [abs_of_nonneg ht]
    at this
  have key : ∀ t : ℝ, 0 ≤ t → exp (-(2 * π * I * y t)) = 1 - e t := by
    intro T hT
    have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => exp (-(2 * π * I * y t)) / (1 - e t)) 0 t :=
      fun t ht => by
      have h1 := (((hyd t).const_mul (2 * π * I)).neg.cexp).div ((hed t).const_sub 1) (hne' t ht)
      refine h1.congr_deriv ?_
      have h2 := hne' t ht
      simp only [g]; rw [abs_of_nonneg ht]
      field_simp; ring
    have h1 := constant_of_has_deriv_right_zero (a := 0) (b := T) (f := fun t => exp (-(2 * π * I *
      y t)) / (1 - e t))
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hd t
        ht.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
    have h2 : exp (-(2 * π * I * y 0)) / (1 - e 0) = 1 := by
      have : 1 - e 0 = exp (-(2 * π * I * y 0)) := by simp [e, hy0, E]
      rw [this, div_self (exp_ne_zero _)]
    rwa [h2, div_eq_one_iff_eq (hne' T hT)] at h1
  have hlim : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun t => ‖e t‖) = fun t : ℝ => ‖E x₀‖ * Real.exp (a.re * t) := by
      funext t; simp only [e]; rw [norm_mul, norm_exp]; simp
    rw [h1]
    have h2 : Tendsto (fun t : ℝ => a.re * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg ha
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul ‖E x₀‖
  have hlog : Tendsto (fun t => log (1 - e t) / (2 * π * I)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 - e t) atTop (𝓝 1) := by simpa using hlim.const_sub 1
    have h2 := ((continuousAt_clog one_mem_slitPlane).tendsto.comp h1).div_const (2 * π * I)
    simpa using h2
  obtain ⟨T, hT1, hT2⟩ := ((Metric.tendsto_nhds.1 hlog ρ hρ).and (eventually_gt_atTop (0 :
    ℝ))).exists
  refine ⟨y, T, hT2, hy0, fun t ht => (hyd t).congr_deriv ?_, ?_⟩
  · have h1 := key t ht
    have h2 := hne' t ht
    have h3 : exp (2 * π * I * y t) = 1 / (1 - e t) := by
      rw [← h1, exp_neg, one_div, inv_inv]
    simp only [g]; rw [abs_of_nonneg ht, Vinf, h3]; field_simp; ring
  · have h1 := key T hT2.le
    rw [← exp_log (hne' T hT2.le), exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨-m, ?_⟩
    have h2 : y T - ((-m : ℤ) : ℂ) = -(log (1 - e T) / (2 * π * I)) := by
      push_cast; field_simp; linear_combination -hm
    rw [h2, norm_neg]; simpa using hT1

namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-- `s = log (μ - 1)` at `μ = e^{a/J}` -/
noncomputable def sA (J : ℝ) (a : ℂ) : ℂ := log (1 - exp (a / J)) + π * I

lemma one_sub_slit {J : ℝ} (hJ : 0 < J) {a : ℂ} (ha : a.re < 0) : 1 - exp (a / J) ∈ slitPlane := by
  refine Or.inl ?_
  have h1 := re_le_norm (exp (a / J))
  have h2 : ‖exp (a / J)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff, div_ofReal_re]; exact div_neg_of_neg_of_pos ha hJ
  rw [sub_re, one_re]; linarith

lemma exp_sA {J : ℝ} (hJ : 0 < J) {a : ℂ} (ha : a.re < 0) : exp (sA J a) = exp (a / J) - 1 := by
  rw [sA, exp_add, exp_pi_mul_I, exp_log (slitPlane_ne_zero (one_sub_slit hJ ha))]; ring

lemma sA_neg_one {J : ℝ} (hJ : 0 < J) : sA J (-1) = sJ J := by
  rw [sA, sJ]
  have : (1 - exp ((-1 : ℂ) / J)) = ((1 - Real.exp (-1 / J) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ofReal_log (kap_pos hJ).le]

lemma sA_scale {J : ℝ} (hJ : 0 < J) {r : ℝ} (hr : 0 < r) : sA J (-r) = sJ (J / r) := by
  rw [← sA_neg_one (by positivity), sA, sA]
  have : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (-(r : ℂ)) / J = -1 / ((J / r : ℝ) : ℂ) := by push_cast; field_simp
  rw [e]

lemma kapA_bound {J : ℝ} (hJ : 0 < J) {a : ℂ} (h : ‖a‖ ≤ J) : ‖exp (a / J) - 1 - a / J‖ ≤ ‖a‖ ^ 2
    / J ^ 2 ∧
    ‖exp (a / J) - 1‖ ≤ 2 * ‖a‖ / J := by
  have e : ‖a / J‖ = ‖a‖ / J := by rw [norm_div, norm_real, Real.norm_of_nonneg hJ.le]
  have h1 : ‖a / J‖ ≤ 1 := by rw [e, div_le_one hJ]; exact h
  refine ⟨?_, ?_⟩
  · have := norm_exp_sub_one_sub_id_le h1; rwa [e, div_pow] at this
  · have := norm_exp_sub_one_le h1; rw [e] at this; rwa [mul_div_assoc]

lemma sA_re_lt {J R r : ℝ} (hJ : 0 < J) (hJR : R ≤ J) (hJr : 2 * R * Real.exp (-r) < J) {a : ℂ}
    (ha : a.re < 0) (h : ‖a‖ ≤ R) :
    (sA J a).re < r := by
  have h1 : Real.exp (sA J a).re = ‖exp (a / J) - 1‖ := by rw [← norm_exp, exp_sA hJ ha]
  rw [← Real.exp_lt_exp, h1]
  refine ((kapA_bound hJ (h.trans hJR)).2).trans_lt ?_
  rw [div_lt_iff₀ hJ]
  have h2 : 2 * R * Real.exp (-r) * Real.exp r = 2 * R := by rw [mul_assoc, ← Real.exp_add]; simp
  have := mul_lt_mul_of_pos_right hJr (Real.exp_pos r)
  nlinarith

/-- cutoffs for `μ = e^{a/J}`, `|a| ≤ R` -/
lemma sA_cutoff {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) (R : ℝ) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ R ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ a : ℂ,
        a.re < 0 → ‖a‖ ≤ R →
      ∀ i, p (Z, sA J a, i) := by
  obtain ⟨N, r, H⟩ := eventually_lim.1 h
  refine ⟨N, max (max 1 R) (2 * R * Real.exp (-r) + 1), (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), fun Z hk J hJ a ha haR i => H Z _ i hk ?_⟩
  have h1 := (le_max_left _ _).trans hJ
  have h2 := (le_max_right _ _).trans hJ
  have h3 := (le_max_left _ _).trans h1
  exact sA_re_lt (by linarith) ((le_max_right _ _).trans h1) (by linarith) ha haR

/-- the return -/
noncomputable def F (Z : Cyc C Λ) (s z : ℂ) : ℂ := (f (Z.c s))^[Z.n] z

lemma chart_F (hs : s.re < Λ) (i : ℤ) (z : ℂ) :
    Z.chart i s (Z.F s z) = Z.chart i s z + exp s * Z.V i s (Z.chart i s z) := by
  rw [V, mul_div_cancel₀ _ (exp_ne_zero s), ret_n, of_chart hs, F, chart]; ring

/-- comparison of the return with the flow; the explicit scale of [Jas26b, Lemma 16.1(a)] -/
lemma follow (hC : 0 < C) (hS : Schottky) {a : ℂ} (ha : a.re < 0) {y : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (a * Vinf (y t)) t) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (J₀ ε : ℝ), 1 ≤ J₀ ∧ 0 < ε ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ i z,
      ‖Z.chart i (sA J a) z - y 0‖ ≤ ε → ‖Z.chart i (sA J a) ((Z.F (sA J a))^[⌊T * J⌋₊] z)
          - y T‖ ≤ η := by
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht.1).continuousAt.continuousWithinAt
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc.image_of_continuousOn hyc).isBounded.exists_norm_le
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ Icc 0 T, ‖y t‖ ≤ A :=
    ⟨max 1 A₀, le_max_left _ _, fun t ht => (hA₀ _ (mem_image_of_mem _ ht)).trans
        (le_max_right _ _)⟩
  -- bounds of `V`
  have hVc : Continuous Vinf := continuous_iff_continuousAt.2 fun y => (hasDerivAt_Vinf
      y).continuousAt
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0 : ℂ) (A + 1)).image hVc).isBounded.exists_norm_le
  obtain ⟨L₀, hL₀⟩ := ((isCompact_closedBall (0 : ℂ) (A + 1)).image (f := fun x : ℂ => exp (2
      * π * I * x))
    (by fun_prop)).isBounded.exists_norm_le
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ closedBall (0 : ℂ) (A + 1), ‖Vinf x‖ ≤ B :=
    ⟨max 1 B₀, le_max_left _ _, fun x hx => (hB₀ _ (mem_image_of_mem _ hx)).trans
        (le_max_right _ _)⟩
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ closedBall (0 : ℂ) (A + 1), ∀ x' ∈ closedBall
      (0 : ℂ) (A + 1),
      ‖Vinf x - Vinf x'‖ ≤ L * ‖x - x'‖ :=
    ⟨max 1 L₀, le_max_left _ _, fun x hx x' hx' => (convex_closedBall (0 : ℂ)
        (A + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hasDerivAt_Vinf x).hasDerivWithinAt)
      (fun x hx => (hL₀ _ (mem_image_of_mem _ hx)).trans (le_max_right _ _)) hx' hx⟩
  set q := ‖a‖
  have hq : 0 ≤ q := norm_nonneg a
  have hyA : ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : ℂ) (A + 1) := fun t ht =>
    mem_closedBall_zero_iff.2 ((hA t ht).trans (by linarith))
  have hylip : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ‖y t - y t'‖ ≤ q * B * |t - t'| :=
      fun t ht t' ht' => by
    have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := y) (f' :=
        fun t => a * Vinf (y t)) (C := q * B)
      (fun u (hu : u ∈ Icc 0 T) => (hy u hu.1).hasDerivWithinAt) (fun u (hu : u ∈ Icc 0 T)
          => by rw [norm_mul]; gcongr; exact hB _ (hyA u hu)) ht' ht
    simpa using this
  -- one step of the flow
  have hstep : ∀ t t', 0 ≤ t → t ≤ t' → t' ≤ T → ‖y t' - y t - (t' - t : ℝ) * (a * Vinf (y
      t))‖ ≤ q ^ 2 * L * B * (t' - t) ^ 2 := by
    intro t t' h0 h1 h2
    have := (convex_Icc t t').norm_image_sub_le_of_norm_hasDerivWithin_le (f :=
        fun u : ℝ => y u - (u : ℂ) * (a * Vinf (y t)))
      (f' := fun u => a * Vinf (y u) - 1 * (a * Vinf (y t))) (C := q * (L * (q * B * (t' - t))))
      (fun u (hu : u ∈ Icc t t') => ((hy u (h0.trans hu.1)).sub ((hasDerivAt_id'
          u).ofReal_comp.mul_const _)).hasDerivWithinAt) (fun u (hu : u ∈ Icc t t') => by
        rw [one_mul, ← mul_sub, norm_mul]
        have hu' : u ∈ Icc 0 T := ⟨h0.trans hu.1, hu.2.trans h2⟩
        have ht' : t ∈ Icc 0 T := ⟨h0, h1.trans h2⟩
        have h3 := (hL _ (hyA u hu') _ (hyA t ht')).trans (mul_le_mul_of_nonneg_left (hylip u
            hu' t ht') (by linarith))
        rw [abs_of_nonneg (by linarith [hu.1])] at h3
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hq
        have : u - t ≤ t' - t := by linarith [hu.2]
        have h5 : 0 ≤ q * B := by positivity
        gcongr) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩
    rw [Real.norm_of_nonneg (by linarith)] at this
    calc _ = _ := by congr 1; push_cast; ring
      _ ≤ _ := this
      _ = _ := by ring
  -- constants
  set M := q * L
  set K := Real.exp (M * T)
  have hK : 0 < K := Real.exp_pos _
  set m := min (η / 2) 1
  have hm : 0 < m := by positivity
  set ε := m / (4 * K)
  have hε : 0 < ε := by positivity
  set θ := m / (4 * K * T)
  have hθ : 0 < θ := by positivity
  set ε' := min 1 (θ / (2 * (q + 1)))
  have hε' : 0 < ε' := by positivity
  set W := q ^ 2 * (B + 1) + q ^ 2 * L * B
  have hW : 0 ≤ W := by positivity
  obtain ⟨N, J₁, h1, h2, H⟩ := sA_cutoff ((prop_15_6_a (C := C) (Λ := Λ) hC hS (A := A + 1)
      (ε := ε') (by linarith) hε').and (lim_s Λ)) q
  refine ⟨N, max J₁ (max (2 * W / θ) (2 * q * B / η)), ε, h1.trans (le_max_left _ _), hε,
      fun Z hk J hJ i z hz => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  rw [div_le_iff₀ hθ] at g2
  rw [div_le_iff₀ hη] at g3
  have hZ := H Z hk J g1 a ha le_rfl i
  simp only at hZ
  obtain ⟨hV, hs⟩ := hZ
  set s := sA J a
  have hκ := kapA_bound hJ0 (a := a) (by linarith : q ≤ J)
  have hexp : exp s = exp (a / J) - 1 := exp_sA hJ0 ha
  set τ := 1 / J
  have hτ : 0 < τ := by positivity
  have hWτ : W * τ ≤ θ / 2 := by simp only [τ]; rw [mul_one_div, div_le_iff₀ hJ0]; linarith
  have hqε : q * ε' ≤ θ / 2 := by
    have h3 : ε' ≤ θ / (2 * (q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  set x : ℕ → ℂ := fun j => Z.chart i s ((Z.F s)^[j] z)
  have hxs : ∀ j, x (j + 1) = x j + exp s * Z.V i s (x j) := fun j => by
    simp only [x]; rw [Function.iterate_succ_apply', chart_F hs]
  have main : ∀ j : ℕ, j * τ ≤ T → ‖x j - y (j * τ)‖ ≤ (ε + j * τ * θ) * Real.exp (M * (j *
      τ)) := by
    intro j
    induction j with
    | zero => intro _; simpa [x] using hz
    | succ j ih =>
      intro hj
      have ej : ((j + 1 : ℕ) : ℝ) * τ = j * τ + τ := by push_cast; ring
      rw [ej] at hj ⊢
      have hj0 : 0 ≤ (j : ℝ) * τ := by positivity
      have hjT : (j : ℝ) * τ ≤ T := by linarith
      have h3 := ih hjT
      -- the point stays in the disk
      have h4 : (ε + j * τ * θ) * Real.exp (M * (j * τ)) ≤ 1 := by
        have h5 : Real.exp (M * (j * τ)) ≤ K := Real.exp_le_exp.2 (by gcongr)
        calc _ ≤ (ε + T * θ) * K := by gcongr
          _ = m / 2 := by simp only [ε, θ]; field_simp; ring
          _ ≤ 1 := by linarith [min_le_right (η / 2) 1]
      have hyj := hyA _ ⟨hj0, hjT⟩
      have hyj' := hA _ ⟨hj0, hjT⟩
      have hxA : x j ∈ closedBall (0 : ℂ) (A + 1) := by
        rw [mem_closedBall_zero_iff]
        have := norm_add_le (x j - y (j * τ)) (y (j * τ))
        rw [sub_add_cancel] at this; linarith
      have hVx := (hV _ (mem_closedBall_zero_iff.1 hxA)).1
      have hε1 : ε' ≤ 1 := min_le_left _ _
      have hVB : ‖Z.V i s (x j)‖ ≤ B + 1 := by
        have := norm_add_le (Z.V i s (x j) - Vinf (x j)) (Vinf (x j))
        rw [sub_add_cancel] at this; linarith [hB _ hxA]
      have hfl := hstep (j * τ) (j * τ + τ) hj0 (by linarith) hj
      rw [add_sub_cancel_left] at hfl
      have eτ : (τ : ℂ) * a = a / J := by simp only [τ]; push_cast; ring
      have dec : x (j + 1) - y (j * τ + τ) = (x j - y (j * τ)) + (exp s - a / J) * Z.V i s (x j)
          + τ * (a * (Z.V i s (x j) - Vinf (x j))) + τ * (a * (Vinf (x j) - Vinf (y (j * τ))))
          - (y (j * τ + τ) - y (j * τ) - (τ : ℂ) * (a * Vinf (y (j * τ)))) := by
        rw [hxs, ← eτ]; ring
      have n1 : ‖(exp s - a / J) * Z.V i s (x j)‖ ≤ q ^ 2 * (B + 1) * τ * τ := by
        rw [norm_mul, hexp]
        calc _ ≤ q ^ 2 / J ^ 2 * (B + 1) := by gcongr; exact hκ.1
          _ = _ := by simp only [τ]; field_simp
      have n2 : ‖(τ : ℂ) * (a * (Z.V i s (x j) - Vinf (x j)))‖ ≤ τ * (q * ε') := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hτ.le]; gcongr
      have n3 : ‖(τ : ℂ) * (a * (Vinf (x j) - Vinf (y (j * τ))))‖ ≤ τ * (q * (L * ‖x j - y (j
          * τ)‖)) := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hτ.le]; gcongr; exact hL _ hxA _ hyj
      set v := ‖x j - y (j * τ)‖
      have h5 : ‖x (j + 1) - y (j * τ + τ)‖ ≤ (1 + M * τ) * v + τ * θ := by
        rw [dec]
        have t1 := norm_sub_le ((x j - y (j * τ)) + (exp s - a / J) * Z.V i s (x j)
          + τ * (a * (Z.V i s (x j) - Vinf (x j))) + τ * (a * (Vinf (x j) - Vinf (y (j * τ)))))
          (y (j * τ + τ) - y (j * τ) - (τ : ℂ) * (a * Vinf (y (j * τ))))
        have t2 := norm_add_le ((x j - y (j * τ)) + (exp s - a / J) * Z.V i s (x j)
          + τ * (a * (Z.V i s (x j) - Vinf (x j)))) (τ * (a * (Vinf (x j) - Vinf (y (j * τ)))))
        have t3 := norm_add_le ((x j - y (j * τ)) + (exp s - a / J) * Z.V i s (x j))
            (τ * (a * (Z.V i s (x j) - Vinf (x j))))
        have t4 := norm_add_le (x j - y (j * τ)) ((exp s - a / J) * Z.V i s (x j))
        have t5 : q ^ 2 * (B + 1) * τ * τ + q ^ 2 * L * B * τ ^ 2 = W * τ * τ :=
            by simp only [W]; ring
        have t6 : W * τ * τ ≤ θ / 2 * τ := by gcongr
        have t7 : τ * (q * ε') ≤ τ * (θ / 2) := by gcongr
        have t8 : (1 + M * τ) * v = v + τ * (q * (L * v)) := by simp only [M]; ring
        rw [t8]; linarith
      have h6 : 1 + M * τ ≤ Real.exp (M * τ) := by linarith [Real.add_one_le_exp (M * τ)]
      have h7 : 1 ≤ Real.exp (M * (j * τ + τ)) := Real.one_le_exp (by positivity)
      have h8 : Real.exp (M * (j * τ + τ)) = Real.exp (M * τ) * Real.exp (M * (j * τ)) :=
          by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ _ := h5
        _ ≤ Real.exp (M * τ) * ((ε + j * τ * θ) * Real.exp (M * (j * τ))) + τ * θ * Real.exp
            (M * (j * τ + τ)) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) h7)
          gcongr
        _ = _ := by rw [h8]; ring
  have hfl : (⌊T * J⌋₊ : ℝ) ≤ T * J := Nat.floor_le (by positivity)
  have hfl2 : T * J < ⌊T * J⌋₊ + 1 := Nat.lt_floor_add_one _
  set j := ⌊T * J⌋₊
  have hjT : (j : ℝ) * τ ≤ T := by simp only [τ]; rw [mul_one_div, div_le_iff₀ hJ0]; exact hfl
  have hj0 : 0 ≤ (j : ℝ) * τ := by positivity
  have h3 := main j hjT
  have h4 : (ε + j * τ * θ) * Real.exp (M * (j * τ)) ≤ η / 2 := by
    have h5 : Real.exp (M * (j * τ)) ≤ K := Real.exp_le_exp.2 (by gcongr)
    calc _ ≤ (ε + T * θ) * K := by gcongr
      _ = m / 2 := by simp only [ε, θ]; field_simp; ring
      _ ≤ η / 2 := by linarith [min_le_left (η / 2) 1]
  have h5 := hylip _ ⟨hj0, hjT⟩ T ⟨hT.le, le_rfl⟩
  have h6 : |(j : ℝ) * τ - T| ≤ τ := by
    rw [abs_le]; constructor
    · have : T ≤ (j + 1) * τ := by simp only [τ]; rw [mul_one_div, le_div_iff₀ hJ0]; exact hfl2.le
      linarith
    · linarith
  have h7 : q * B * |(j : ℝ) * τ - T| ≤ η / 2 := by
    calc _ ≤ q * B * τ := by gcongr
      _ ≤ _ := by simp only [τ]; rw [mul_one_div, div_le_iff₀ hJ0]; linarith
  have h8 := norm_add_le (x j - y (j * τ)) (y (j * τ) - y T)
  rw [sub_add_sub_cancel] at h8
  linarith

/-- near a point of the cycle the return contracts, on a disk whose size in the chart does not
depend on `k`, `J` -/
lemma trap (hC : 0 < C) (hS : Schottky) {a : ℂ} (ha : a.re < 0) : ∃ r > 0, ∃ (N : ℕ) (J₀ : ℝ),
    1 ≤ J₀ ∧
    ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ i z, ‖Z.chart i (sA J a) z‖ ≤ r →
      ∀ m : ℕ, ‖Z.chart i (sA J a) ((Z.F (sA J a))^[m] z)‖ ≤ r := by
  have hq : 0 < ‖a‖ := norm_pos_iff.2 fun h => by rw [h] at ha; simp at ha
  set q := ‖a‖
  set p := -a.re
  have hp : 0 < p := by simp only [p]; linarith
  have hpq : p ≤ q := by have := abs_re_le_norm a; rw [abs_of_neg ha] at this; exact this
  set η := p / (4 * q)
  have hη : 0 < η := by positivity
  obtain ⟨r₀, hr₀, hr₁⟩ : ∃ r > 0, ∀ x : ℂ, ‖x‖ < r → ‖exp (2 * π * I * x) - 1‖ < η / 2 := by
    have h1 : ContinuousAt (fun x : ℂ => exp (2 * π * I * x)) 0 := by fun_prop
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 h1 (η / 2) (by positivity)
    exact ⟨r, hr, fun x hx => by simpa [dist_eq_norm_sub] using h (by simpa using hx)⟩
  set r := min (r₀ / 2) 1
  have hr : 0 < r := by positivity
  obtain ⟨N, J₁, h1, h2, H⟩ := sA_cutoff ((prop_15_6_a (C := C) (Λ := Λ) hC hS (A := 1) (ε :=
      η / 2) le_rfl (by positivity)).and
    (lim_s Λ)) q
  refine ⟨r, hr, N, max J₁ (2 * q), h1.trans (le_max_left _ _), fun Z hk J hJ i z hz m => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_right _ _).trans hJ
  have hJ0 : 0 < J := by linarith
  have hZ := H Z hk J g1 a ha le_rfl i
  simp only at hZ
  obtain ⟨hV, hs⟩ := hZ
  set s := sA J a
  have hexp : exp s = exp (a / J) - 1 := exp_sA hJ0 ha
  have hκ := (kapA_bound hJ0 (a := a) (by linarith : q ≤ J)).2
  rw [← hexp] at hκ
  have hμ : ‖1 + exp s‖ ≤ 1 - p / (2 * J) := by
    rw [hexp, add_sub_cancel, norm_exp, div_ofReal_re]
    have h3 : |a.re / J| ≤ 1 := by
      rw [abs_div, abs_of_pos hJ0, div_le_one hJ0]; exact (abs_re_le_norm a).trans (by linarith)
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
    have h5 : a.re / J = -(p / J) := by simp only [p]; ring
    rw [h5] at h4 ⊢
    have h6 : p / J ≤ 1 / 2 := by rw [div_le_div_iff₀ hJ0 (by norm_num)]; linarith
    have h7 : 0 < p / J := by positivity
    have h8 : p / (2 * J) = p / J / 2 := by field_simp
    rw [h8]; nlinarith
  have hV0 : Z.V i s 0 = 0 := by
    have h3 := chart_F (Z := Z) hs i (Z.w i s)
    have h4 : Z.F s (Z.w i s) = Z.w i s := by rw [F, iter_w hs, Z.per]
    have h5 : Z.chart i s (Z.w i s) = 0 := by simp [chart]
    rw [h4, h5, zero_add] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (exp_ne_zero s)
  have hVx : ∀ x : ℂ, ‖x‖ ≤ r → ‖Z.V i s x - x‖ ≤ η * ‖x‖ := fun x hx => by
    have := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f :=
        fun x => Z.V i s x - x)
      (f' := fun x => deriv (Z.V i s) x - 1) (C := η) (x := 0) (y := x)
      (fun u _ => (((V_diff i s) u).hasDerivAt.sub (hasDerivAt_id' u)).hasDerivWithinAt)
          (fun u hu => by
        rw [mem_closedBall_zero_iff] at hu
        have h3 := (hV u (hu.trans (min_le_right _ _))).2
        have h4 := hr₁ u (hu.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
        have h5 := norm_add_le (deriv (Z.V i s) u - exp (2 * π * I * u)) (exp (2 * π * I * u) - 1)
        rw [sub_add_sub_cancel] at h5; linarith) (by simpa using hr.le) (by simpa using hx)
    simpa [hV0] using this
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [Function.iterate_succ_apply', chart_F hs]
    set x := Z.chart i s ((Z.F s)^[m] z)
    have e : x + exp s * Z.V i s x = (1 + exp s) * x + exp s * (Z.V i s x - x) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 : 2 * q / J * η = p / (2 * J) := by simp only [η]; field_simp; norm_num
    calc _ ≤ (1 - p / (2 * J)) * ‖x‖ + 2 * q / J * (η * ‖x‖) := by gcongr; exact hVx x ih
      _ = ‖x‖ := by rw [← mul_assoc, h3]; ring
      _ ≤ r := ih

lemma orbit_bounded {c z : ℂ} {n : ℕ} (hn : 0 < n) {R : ℝ} (m₀ : ℕ) (h : ∀ m : ℕ,
    ‖((f c)^[n])^[m + m₀] z‖ ≤ R) :
    Bornology.IsBounded (range fun m : ℕ => (f c)^[m] z) := by
  have hc : ∀ r : ℕ, Continuous ((f c)^[r]) := fun r => Continuous.iterate (by unfold f; fun_prop) r
  have h1 : Bornology.IsBounded ((⋃ r ∈ Finset.range n, (f c)^[r] '' closedBall 0 R) ∪
      (fun m : ℕ => (f c)^[m] z) '' (Finset.range (n * m₀) : Set ℕ)) := by
    refine Bornology.IsBounded.union ?_ (Set.Finite.isBounded ((Finset.finite_toSet _).image _))
    exact (Bornology.isBounded_biUnion_finset _).2 fun r _ => ((isCompact_closedBall 0 R).image
        (hc r)).isBounded
  refine h1.subset ?_
  rintro _ ⟨m, rfl⟩
  by_cases hm : m < n * m₀
  · exact Or.inr ⟨m, by simpa using hm, rfl⟩
  · left
    push Not at hm
    have h2 := Nat.div_add_mod m n
    have h3 : m₀ ≤ m / n := (Nat.le_div_iff_mul_le hn).2 (by rwa [mul_comm])
    simp only [mem_iUnion, exists_prop]
    refine ⟨m % n, Finset.mem_range.2 (Nat.mod_lt _ hn), ((f c)^[n])^[m / n] z, ?_, ?_⟩
    · have := h (m / n - m₀); rw [Nat.sub_add_cancel h3] at this; simpa using this
    · rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm, h2]

/-- If the orbit of `x₀` under the flow of `a V` tends to an integer, the points near `x₀` in the
charts are attracted to the cycle. -/
theorem attract (hC : 0 < C) (hS : Schottky) {a x₀ : ℂ} (ha : a.re < 0) (h : ∀ t : ℝ,
    0 ≤ t → E x₀ * exp (a * t) ≠ 1) :
    ∃ (N : ℕ) (J₀ ε : ℝ), 1 ≤ J₀ ∧ 0 < ε ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ i z,
      ‖Z.chart i (sA J a) z - x₀‖ ≤ ε → Bornology.IsBounded (range fun m : ℕ => (f (Z.c (sA J
          a)))^[m] z) := by
  obtain ⟨r, hr, N₁, J₁, h1, H1⟩ := trap (C := C) (Λ := Λ) hC hS ha
  obtain ⟨y, T, hT, hy0, hy, m, hm⟩ := flow_exists ha h (ρ := r / 4) (by positivity)
  obtain ⟨N₂, J₂, ε, h2, hε, H2⟩ := follow (C := C) (Λ := Λ) hC hS ha hT hy (η := r / 4)
      (by positivity)
  have hη : 0 < min (r / 8) (1 / 4) := by positivity
  obtain ⟨N₃, J₃, h3, -, H3⟩ := sA_cutoff (((Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ)
      hC hS m) _ hη).and
    (Metric.tendsto_nhds.1 (ratio_int (C := C) (Λ := Λ) hC hS m) _ hη)).and (lim_s Λ)) ‖a‖
  refine ⟨max N₁ (max N₂ N₃), max J₁ (max J₂ J₃), ε, h1.trans (le_max_left _ _), hε,
      fun Z hk J hJ i z hz => ?_⟩
  simp only [max_le_iff] at hk hJ
  have g3 := H3 Z hk.2.2 J hJ.2.2 a ha le_rfl i
  simp only at g3
  obtain ⟨⟨g4, g5⟩, hs⟩ := g3
  rw [← hy0] at hz
  have g6 := H2 Z hk.2.1 J hJ.2.1 i z hz
  set s := sA J a
  set z' := (Z.F s)^[⌊T * J⌋₊] z
  rw [dist_eq_norm_sub] at g4 g5
  have hd := δ_ne (Z := Z) hs i
  have hd' := δ_ne (Z := Z) hs (i + m * Z.h)
  have e1 : Z.chart (i + m * Z.h) s z' * (Z.δ (i + m * Z.h) s / Z.δ i s) = Z.chart i s z' - Z.pos
      i m s := by
    rw [chart, chart, pos]; field_simp; ring
  have g7 : ‖Z.chart i s z' - Z.pos i m s‖ ≤ 5 * r / 8 := by
    have t1 := norm_add₃_le (a := Z.chart i s z' - y T) (b := y T - m) (c := m - Z.pos i m s)
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (m : ℂ)] at t1
    linarith [g4.le.trans (min_le_left _ _)]
  have g8 : 3 / 4 ≤ ‖Z.δ (i + m * Z.h) s / Z.δ i s‖ := by
    have t1 := norm_sub_norm_le (1 : ℂ) (1 - Z.δ (i + m * Z.h) s / Z.δ i s)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at t1
    linarith [g5.le.trans (min_le_right _ _)]
  have g9 : ‖Z.chart (i + m * Z.h) s z'‖ ≤ r := by
    rw [← e1, norm_mul] at g7
    nlinarith [norm_nonneg (Z.chart (i + m * Z.h) s z')]
  have g10 := H1 Z hk.1 J hJ.1 (i + m * Z.h) z' g9
  refine orbit_bounded Z.n_pos (R := ‖Z.w (i + m * Z.h) s‖ + ‖Z.δ (i + m * Z.h) s‖ * r)
      ⌊T * J⌋₊ fun q => ?_
  have g11 := g10 q
  have e2 : (Z.F s)^[q] z' = ((f (Z.c s))^[Z.n])^[q + ⌊T * J⌋₊] z := by
    simp only [z']; rw [← Function.iterate_add_apply]; rfl
  rw [e2] at g11
  calc
    _ ≤ ‖Z.w (i + m * Z.h) s‖ + ‖Z.δ (i + m * Z.h) s‖ *
        ‖Z.chart (i + m * Z.h) s (((f (Z.c s))^[Z.n])^[q + ⌊T * J⌋₊] z)‖ := by
      nth_rw 1 [← of_chart hs (i + m * Z.h) (((f (Z.c s))^[Z.n])^[q + ⌊T * J⌋₊] z)]
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ _ := by gcongr

end Cyc
end MLC.Near

namespace MLC.Near
open Cyc (E)

/-! ## Limits of bounded holomorphic functions along an ultrafilter -/

lemma taylor_two {G : ℂ → ℂ} {a : ℂ} {ρ S : ℝ} (hG : DifferentiableOn ℂ G (ball a ρ))
    (hS : ∀ z ∈ ball a ρ, ‖G z‖ ≤ S) (hρ : 0 < ρ) :
    ‖deriv G a‖ ≤ 2 * S / ρ ∧ ∀ z ∈ ball a ρ, ‖G z - G a - (z - a) * deriv G a‖ ≤ 2 * (2 * S / ρ)
        / ρ * ‖z - a‖ ^ 2 := by
  have hU : ball a ρ ∈ 𝓝 a := ball_mem_nhds a hρ
  have hD : DifferentiableOn ℂ (dslope G a) (ball a ρ) := (differentiableOn_dslope hU).2 hG
  have h1 : ∀ z ∈ ball a ρ, z ≠ a → ‖dslope G a z‖ ≤ 2 * S / ρ := fun z hz hza => by
    rw [dslope_of_ne _ hza, slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2
        hza))]
    exact osc hG hS hz
  have h2 : ‖dslope G a a‖ ≤ 2 * S / ρ := by
    have hc : ContinuousAt (dslope G a) a := (hD.differentiableAt hU).continuousAt
    refine le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] a) _).norm ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with z hz hz' using h1 z hz' hz
  have h3 : ∀ z ∈ ball a ρ, ‖dslope G a z‖ ≤ 2 * S / ρ := fun z hz => by
    by_cases h : z = a
    · rw [h]; exact h2
    · exact h1 z hz h
  refine ⟨by rwa [dslope_same] at h2, fun z hz => ?_⟩
  have h4 := osc hD h3 hz
  have h5 : G z - G a - (z - a) * deriv G a = (z - a) * (dslope G a z - dslope G a a) := by
    rw [mul_sub, dslope_same, ← smul_eq_mul (z - a) (dslope G a z), sub_smul_dslope]
  rw [h5, norm_mul]
  calc _ ≤ ‖z - a‖ * (2 * (2 * S / ρ) / ρ * ‖z - a‖) := by gcongr
    _ = _ := by ring

lemma ultra_lim {ι : Type*} (𝓤 : Ultrafilter ι) {u : ι → ℂ} {S : ℝ} (h : ∀ᶠ n in 𝓤, ‖u n‖ ≤ S) :
    ∃ v, Tendsto u 𝓤 (𝓝 v) := by
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) S).ultrafilter_le_nhds' (𝓤.map u)
    (show ∀ᶠ n in 𝓤, u n ∈ closedBall (0 : ℂ) S by filter_upwards [h] with n hn; simpa using hn)
  exact ⟨v, hv⟩

lemma ultra_diff {ι : Type*} (𝓤 : Ultrafilter ι) {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {a : ℂ} {ρ S : ℝ}
    (hρ : 0 < ρ)
    (hg : ∀ᶠ n in 𝓤, DifferentiableOn ℂ (g n) (ball a ρ) ∧ ∀ z ∈ ball a ρ, ‖g n z‖ ≤ S)
    (hG : ∀ z ∈ ball a ρ, Tendsto (fun n => g n z) 𝓤 (𝓝 (G z))) : DifferentiableAt ℂ G a := by
  obtain ⟨D, hD⟩ := ultra_lim 𝓤 (u := fun n => deriv (g n) a) (S := 2 * S / ρ)
    (by filter_upwards [hg] with n hn using (taylor_two hn.1 hn.2 hρ).1)
  have h1 : ∀ z ∈ ball a ρ, ‖G z - G a - (z - a) * D‖ ≤ 2 * (2 * S / ρ) / ρ * ‖z - a‖ ^ 2 :=
      fun z hz => by
    refine le_of_tendsto (((hG z hz).sub (hG a (mem_ball_self hρ))).sub (hD.const_mul (z -
        a))).norm ?_
    filter_upwards [hg] with n hn using (taylor_two hn.1 hn.2 hρ).2 z hz
  refine (HasDerivAt.differentiableAt (f' := D) ?_)
  rw [hasDerivAt_iff_isLittleO]
  have h2 : (fun z => G z - G a - (z - a) • D) =O[𝓝 a] fun z => ‖z - a‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound _ (by
      filter_upwards [ball_mem_nhds a hρ] with z hz
      rw [norm_pow, norm_norm, smul_eq_mul]; exact h1 z hz)
  refine h2.trans_isLittleO ?_
  have h3 : (fun z : ℂ => ‖z - a‖ ^ 2) =o[𝓝 a] fun z => ‖z - a‖ ^ 1 := by
    have h4 : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝 a) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => ‖z - a‖) a := by fun_prop
      simpa [ContinuousAt] using this
    exact (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) one_lt_two).comp_tendsto h4
  simpa using h3.norm_right

/-! ## A real holomorphic function is constant -/

/-- If `G(a) = e^{-a t(a)}` with `t(a)` real on the left half plane, then `t` is constant. -/
lemma real_const {G : ℂ → ℂ} (hG : ∀ a : ℂ, a.re < 0 → DifferentiableAt ℂ G a)
    (h : ∀ a : ℂ, a.re < 0 → ∃ t : ℝ, G a * exp (a * t) = 1) : ∃ t : ℝ, ∀ a : ℂ, a.re < 0 → G a =
        exp (-(a * t)) := by
  set t : ℂ → ℝ := fun a => -(Real.log (‖G a‖ ^ 2) / 2) / a.re
  have hne : ∀ a : ℂ, a.re < 0 → G a ≠ 0 := fun a ha h0 => by
    obtain ⟨u, hu⟩ := h a ha; rw [h0, zero_mul] at hu; exact zero_ne_one hu
  have key : ∀ a : ℂ, a.re < 0 → G a = exp (-(a * t a)) := fun a ha => by
    obtain ⟨u, hu⟩ := h a ha
    have h1 : G a = exp (-(a * u)) := by rw [exp_neg]; exact eq_inv_of_mul_eq_one_left hu
    have h2 : t a = u := by
      have h3 : ‖G a‖ = Real.exp (-(a.re * u)) := by rw [h1, norm_exp]; simp
      have h4 := ha.ne; simp only [t]; rw [Real.log_pow, h3, Real.log_exp]; push_cast; field_simp
    rw [h2]; exact h1
  -- the derivative in the direction `h`
  have hd : ∀ a : ℂ, a.re < 0 → ∃ q : ℂ, ∀ v : ℂ, ∃ d : ℝ, HasDerivAt (fun r : ℝ => t (a + r * v))
      d 0 ∧ (d : ℂ) = v * q := by
    intro a ha
    have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
    refine ⟨-(deriv G a / G a + t a) / a, fun v => ?_⟩
    have hline : HasDerivAt (fun r : ℝ => a + r * v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const v).const_add a
    have hGl : HasDerivAt (fun r : ℝ => G (a + r * v)) (deriv G a * v) 0 := by
      have h1 : HasDerivAt G (deriv G a) (a + (0 : ℝ) * v) := by simpa using (hG a ha).hasDerivAt
      exact h1.comp (0 : ℝ) hline
    have hre : HasDerivAt (fun r : ℝ => (a + r * v).re) v.re 0 := by
      have : (fun r : ℝ => (a + r * v).re) = fun r : ℝ => a.re + r * v.re := by funext r; simp
      rw [this]; simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.re).const_add a.re
    have e0 : a + ((0 : ℝ) : ℂ) * v = a := by simp
    obtain ⟨d, hdd⟩ : ∃ d, HasDerivAt (fun r : ℝ => t (a + r * v)) d 0 :=
      ⟨_, (((hGl.norm_sq).log (by simpa using hne a ha)).div_const 2).neg.div hre (by simpa using
          ha.ne)⟩
    refine ⟨d, hdd, ?_⟩
    have h1 : HasDerivAt (fun r : ℝ => exp (-((a + r * v) * t (a + r * v)))) (exp (-(a * t a))
        * -(v * t a + a * d)) 0 := by
      have := (hline.mul hdd.ofReal_comp).neg.cexp
      simpa using this
    have h2 : (fun r : ℝ => G (a + r * v)) =ᶠ[𝓝 0] fun r : ℝ => exp (-((a + r * v)
        * t (a + r * v))) := by
      have h3 : ∀ᶠ r : ℝ in 𝓝 0, (a + r * v).re < 0 :=
        hre.continuousAt.eventually_lt continuousAt_const (by simpa using ha)
      filter_upwards [h3] with r hr using key _ hr
    have h4 := (h1.congr_of_eventuallyEq h2).unique hGl
    rw [← key a ha] at h4
    have h5 := hne a ha
    field_simp
    linear_combination -h4
  have hd0 : ∀ a : ℂ, a.re < 0 → ∀ v : ℂ, HasDerivAt (fun r : ℝ => t (a + r * v)) 0 0 := by
    intro a ha v
    obtain ⟨q, hq⟩ := hd a ha
    obtain ⟨d₁, h1, h2⟩ := hq v
    obtain ⟨d₂, -, h4⟩ := hq (I * v)
    have h5 : (d₂ : ℂ) = I * d₁ := by rw [h4, h2]; ring
    have h6 : (0 : ℝ) = d₁ := by simpa [mul_im] using congrArg im h5
    rwa [← h6] at h1
  refine ⟨t (-1), fun a ha => ?_⟩
  rw [key a ha]
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, ((-1 : ℂ) + r * (a + 1)).re < 0 := fun r hr => by
    have : ((-1 : ℂ) + r * (a + 1)).re = -(1 - r) + r * a.re := by simp; ring
    rw [this]; rcases hr.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [hr.2]
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => t (-1 + r * (a + 1))) 0 r :=
      fun r hr => by
    have h2 := hd0 _ (hseg r hr) (a + 1)
    have h3 : HasDerivAt (fun u : ℝ => u - r) 1 r := (hasDerivAt_id' r).sub_const r
    have h2' : HasDerivAt (fun u : ℝ => t (-1 + r * (a + 1) + u * (a + 1))) 0 (r - r) :=
        by rwa [sub_self]
    have h4 := HasDerivAt.comp (h₂ := fun u : ℝ => t (-1 + r * (a + 1) + u * (a + 1))) (h :=
        fun u : ℝ => u - r) r h2' h3
    rw [zero_mul] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply]; congr 1; push_cast; ring
  have h2 := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := 1) (f := fun r : ℝ => t (-1 + r
      * (a + 1)))
    (fun r hr => (h1 r hr).continuousAt.continuousWithinAt)
    (fun r hr => (h1 r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, neg_add_cancel_comm_assoc] at h2
  rw [h2]

namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-- A point of fixed angle and fixed depth, as a function of the multiplier `μ ∈ D`: it moves
holomorphically and it escapes. (That
the points of the external rays at depth `> 0` have these properties is [Jas26b, Section 17.2,
before Lemma 17.3].) -/
structure Mov (Z : Cyc C Λ) (y : ℂ → ℂ) : Prop where
  diff : ∀ μ : ℂ, ‖μ‖ < 1 → DifferentiableAt ℂ y μ
  esc : ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → ¬ Bornology.IsBounded (range fun m : ℕ => (f (Z.c
      s))^[m] (y (1 + exp s)))

/-- the images of a moving point move holomorphically and escape -/
lemma one_add_exp_sA {J : ℝ} (hJ : 0 < J) {a : ℂ} (ha : a.re < 0) : 1 + exp (sA J a) = exp (a / J)
    ∧ ‖1 + exp (sA J a)‖ < 1 := by
  have h1 : 1 + exp (sA J a) = exp (a / J) := by rw [exp_sA hJ ha]; ring
  refine ⟨h1, ?_⟩
  rw [h1, norm_exp, Real.exp_lt_one_iff, div_ofReal_re]; exact div_neg_of_neg_of_pos ha hJ

/-- the point in the chart at `w_i`, as a function of `a`, `μ = e^{a/J}` -/
noncomputable def gA (Z : Cyc C Λ) (J : ℝ) (y : ℂ → ℂ) (i : ℤ) (a : ℂ) : ℂ := Z.chart i (sA J a)
    (y (exp (a / J)))

lemma w_bdd (hs : s.re < Λ) (i : ℤ) : Bornology.IsBounded (range fun m : ℕ => (f (Z.c s))^[m]
    (Z.w i s)) := by
  refine orbit_bounded Z.n_pos (R := ‖Z.w i s‖) 0 fun m => ?_
  have h1 : (f (Z.c s))^[Z.n] (Z.w i s) = Z.w i s := by rw [iter_w hs, Z.per]
  rw [Function.iterate_fixed h1]

lemma gA_ne {J : ℝ} (hJ : 0 < J) {y : ℂ → ℂ} (hy : Mov Z y) (i : ℤ) {a : ℂ} (ha : a.re < 0)
    (hs : (sA J a).re < Λ) :
    Z.gA J y i a ≠ 0 ∧ Z.gA J y i a ≠ 1 := by
  have h1 := hy.esc _ hs (one_add_exp_sA hJ ha).2
  rw [(one_add_exp_sA hJ ha).1] at h1
  have h2 := of_chart (Z := Z) hs i (y (exp (a / J)))
  constructor <;> intro h <;> rw [gA] at h <;> rw [h] at h2 <;> refine h1 ?_
  · rw [mul_zero, add_zero] at h2; rw [← h2]; exact w_bdd hs i
  · rw [mul_one, δ, add_sub_cancel] at h2; rw [← h2]; exact w_bdd hs _

lemma gA_diff {J : ℝ} (hJ : 0 < J) {y : ℂ → ℂ} (hy : Mov Z y) (i : ℤ) {a : ℂ} (ha : a.re < 0)
    (hs : (sA J a).re < Λ) :
    DifferentiableAt ℂ (Z.gA J y i) a := by
  have h1 : DifferentiableAt ℂ (sA J) a := by
    have h2 : DifferentiableAt ℂ (fun a : ℂ => 1 - exp (a / J)) a := by fun_prop
    exact (h2.clog (one_sub_slit hJ ha)).add_const _
  have h3 : DifferentiableAt ℂ (fun a => y (exp (a / J))) a := by
    have h4 : ‖exp (a / J)‖ < 1 := by have := one_add_exp_sA hJ ha; rw [this.1] at this; exact
        this.2
    exact DifferentiableAt.comp a (hy.diff _ h4) (by fun_prop)
  have h5 : DifferentiableAt ℂ (fun a => Z.w i (sA J a)) a := DifferentiableAt.comp a (Z.w_diff i
      _ hs) h1
  have h6 : DifferentiableAt ℂ (fun a => Z.δ i (sA J a)) a := DifferentiableAt.comp a (δ_diff hs
      i) h1
  exact (h3.sub h5).div h6 (δ_ne hs i)

/-- Schottky's theorem along a chain of `N` disks of radius `ρ`. -/
lemma chain' (hS : Schottky) (K : ℝ) (N : ℕ) : ∃ S : ℝ, ∀ (g : ℂ → ℂ) (x : ℕ → ℂ) (ρ : ℝ), 0 < ρ →
    (∀ j ≤ N, DifferentiableOn ℂ g (ball (x j) ρ) ∧ ∀ z ∈ ball (x j) ρ, g z ≠ 0 ∧ g z ≠ 1) →
    (∀ j < N, ‖x (j + 1) - x j‖ < ρ / 2) → ‖g (x 0)‖ ≤ K → ∀ j ≤ N, ‖g (x j)‖ ≤ S := by
  induction N with
  | zero => exact ⟨K, fun g x ρ _ _ _ h0 j hj => by rw [Nat.le_zero.1 hj]; exact h0⟩
  | succ N ih =>
    obtain ⟨S, hS1⟩ := ih
    obtain ⟨S', hS2⟩ := hS.disk S
    refine ⟨max S S', fun g x ρ hρ hg hx h0 j hj => ?_⟩
    have h1 := hS1 g x ρ hρ (fun j hj => hg j (by omega)) (fun j hj => hx j (by omega)) h0
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · exact (h1 j (by omega)).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := by omega
      refine le_max_of_le_right (hS2 g (x N) ρ hρ (hg N (by omega)).1 (hg N (by omega)).2 (h1 N
          le_rfl) _ ?_)
      rw [mem_ball_iff_norm]; exact hx N (by omega)

/-- Schottky's theorem along a segment whose `ρ`-neighborhood lies in the domain. -/
lemma along' (hS : Schottky) (K ρ ℓ : ℝ) (hρ : 0 < ρ) : ∃ S : ℝ, ∀ (g : ℂ → ℂ) (a b : ℂ),
    ‖b - a‖ ≤ ℓ →
    (∀ x ∈ segment ℝ a b, DifferentiableOn ℂ g (ball x ρ) ∧ ∀ z ∈ ball x ρ, g z ≠ 0 ∧ g z ≠ 1) →
    ‖g a‖ ≤ K → ‖g b‖ ≤ S := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ℓ / ρ)
  obtain ⟨S, h⟩ := chain' hS K (N + 1)
  refine ⟨S, fun g a b hab hg ha => ?_⟩
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let x : ℕ → ℂ := fun j => a + ((j : ℝ) / (N + 1) : ℝ) • (b - a)
  have hx : ∀ j ≤ N + 1, x j ∈ segment ℝ a b := fun j hj => by
    rw [segment_eq_image']
    refine ⟨(j : ℝ) / (N + 1), ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one hN0]; exact_mod_cast hj
  have h1 := h g x ρ hρ (fun j hj => hg _ (hx j hj)) (fun j _ => ?_) (by simpa [x] using ha)
      (N + 1) le_rfl
  · have : x (N + 1) = b := by
      simp only [x]; push_cast; rw [div_self hN0.ne', one_smul]; ring
    rwa [this] at h1
  · have e : x (j + 1) - x j = ((1 : ℝ) / (N + 1) : ℝ) • (b - a) := by
      simp only [x]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
        div_lt_div_iff₀ hN0 (by norm_num)]
    have h2 : 2 * ℓ < N * ρ := by rwa [div_lt_iff₀ hρ] at hN
    nlinarith

/-- local bounds of the moving points, by Schottky's theorem, uniform in the component -/
lemma gA_bound (hS : Schottky) (K : ℝ) {a₀ : ℂ} (ha₀ : a₀.re < 0) : ∃ ρ > 0, ∃ (S J₀ : ℝ),
    1 ≤ J₀ ∧ (∀ a ∈ ball a₀ ρ, a.re < 0) ∧
    ∀ (Z : Cyc C Λ), ∀ J, J₀ ≤ J → ∀ y, Mov Z y → ∀ i, ‖Z.gA J y i (-1)‖ ≤ K →
      DifferentiableOn ℂ (Z.gA J y i) (ball a₀ ρ) ∧ ∀ a ∈ ball a₀ ρ, ‖Z.gA J y i a‖ ≤ S := by
  set ρ := min 1 (-a₀.re) / 4
  have hm : 0 < min 1 (-a₀.re) := lt_min one_pos (by linarith)
  have hρ : 0 < ρ := by positivity
  have hρ1 : 4 * ρ ≤ 1 := by simp only [ρ]; linarith [min_le_left 1 (-a₀.re)]
  have hρ2 : 4 * ρ ≤ -a₀.re := by simp only [ρ]; linarith [min_le_right 1 (-a₀.re)]
  set R := ‖a₀‖ + 3
  obtain ⟨S, hS1⟩ := along' hS K ρ (R + 1) hρ
  obtain ⟨J₀, hJ1, hJ2, hJ3⟩ : ∃ J₀ : ℝ, 1 ≤ J₀ ∧ R ≤ J₀ ∧ 2 * R * Real.exp (-Λ) < J₀ :=
    ⟨max (max 1 R) (2 * R * Real.exp (-Λ) + 1), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
        by linarith [le_max_right (max 1 R) (2 * R * Real.exp (-Λ) + 1)]⟩
  have hball : ∀ a ∈ ball a₀ ρ, a.re < -(2 * ρ) ∧ ‖a‖ ≤ ‖a₀‖ + 1 := fun a ha => by
    rw [mem_ball_iff_norm] at ha
    have h1 := (le_abs_self _).trans (abs_re_le_norm (a - a₀))
    have h2 := norm_add_le (a - a₀) a₀
    rw [sub_add_cancel] at h2; rw [sub_re] at h1
    constructor <;> linarith
  refine ⟨ρ, hρ, S, J₀, hJ1, fun a ha => by linarith [(hball a ha).1], fun Z J hJ y hy i hK => ?_⟩
  have hJ0 : 0 < J := by linarith
  have hreg : ∀ a : ℂ, a.re < 0 → ‖a‖ ≤ R → (sA J a).re < Λ := fun a ha haR =>
    sA_re_lt hJ0 (hJ2.trans hJ) (hJ3.trans_le hJ) ha haR
  have hdiff : ∀ a : ℂ, a.re < 0 → ‖a‖ ≤ R → DifferentiableAt ℂ (Z.gA J y i) a :=
      fun a ha haR => gA_diff hJ0 hy i ha (hreg a ha haR)
  refine ⟨fun a ha => (hdiff a (by linarith [(hball a ha).1]) (by linarith [(hball a
      ha).2])).differentiableWithinAt, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hball a ha
  refine hS1 _ (-1) a ?_ (fun x hx => ?_) hK
  · have := norm_sub_le a (-1); rw [norm_neg, norm_one] at this; linarith
  · have hx1 : x.re ≤ -(2 * ρ) := by
      have hc : Convex ℝ {z : ℂ | z.re ≤ -(2 * ρ)} := convex_halfSpace_re_le _
      exact hc.segment_subset (show (-1 : ℂ).re ≤ _ by simp; linarith) h1.le hx
    have hx2 : ‖x‖ ≤ ‖a₀‖ + 1 := by
      have := (convex_closedBall (0 : ℂ) (‖a₀‖ + 1)).segment_subset (x := -1) (y := a) (by simp)
          (by simpa using h2) hx
      simpa using this
    have hx3 : ∀ z ∈ ball x ρ, z.re < 0 ∧ ‖z‖ ≤ R := fun z hz => by
      rw [mem_ball_iff_norm] at hz
      have h3 := (le_abs_self _).trans (abs_re_le_norm (z - x))
      have h4 := norm_add_le (z - x) x
      rw [sub_add_cancel] at h4; rw [sub_re] at h3
      constructor <;> linarith
    exact ⟨fun z hz => (hdiff z (hx3 z hz).1 (hx3 z hz).2).differentiableWithinAt,
      fun z hz => gA_ne hJ0 hy i (hx3 z hz).1 (hreg z (hx3 z hz).1 (hx3 z hz).2)⟩

lemma scale_ident {G : ℂ → ℂ} (hGd : ∀ a : ℂ, a.re < 0 → DifferentiableAt ℂ G a) {l' : ℝ}
    (hl0 : 0 < l')
    (ht : ∀ a : ℂ, a.re < 0 → E (G a) = exp (-(a * l'))) (h1' : G (-1) = X₀ (π + l' * I)) :
    ∀ a₀ : ℂ, a₀.re < 0 → G a₀ = X₀ (π - I * l' * a₀) := by
  have him' : ∀ a₀ : ℂ, a₀.re < 0 → 0 < ((π : ℂ) - I * l' * a₀).im := fun a₀ ha₀ => by
    have : ((π : ℂ) - I * l' * a₀).im = -(l' * a₀.re) := by simp
    rw [this]; nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℂ → ℂ, ∀ a, m a = G a - X₀ (π - I * l' * a) := ⟨_, fun _ => rfl⟩
  have hmf : m = fun a => G a - X₀ (π - I * l' * a) := funext hm
  have hmd : ∀ a₀ : ℂ, a₀.re < 0 → HasDerivAt m 0 a₀ := by
    intro a₀ ha₀
    have h1 : DifferentiableAt ℂ m a₀ := by
      have h2 : DifferentiableAt ℂ X₀ (π - I * l' * a₀) := (hasDerivAt_X₀ (him' a₀
          ha₀)).differentiableAt
      have h3 : DifferentiableAt ℂ (fun a : ℂ => (π : ℂ) - I * l' * a) a₀ := by fun_prop
      have h4 : DifferentiableAt ℂ (fun a : ℂ => X₀ (π - I * l' * a)) a₀ :=
        DifferentiableAt.comp (g := X₀) (f := fun a : ℂ => (π : ℂ) - I * l' * a) a₀ h2 h3
      rw [hmf]; exact (hGd a₀ ha₀).sub h4
    have hexp : ∀ a : ℂ, a.re < 0 → exp (2 * π * I * m a) = 1 := fun a ha => by
      have h3 := ht a ha
      have h4 := E_X₀ (him' a ha)
      have h5 : -exp (-(I * ((π : ℂ) - I * l' * a))) = exp (-(a * l')) := by
        have e : -(I * ((π : ℂ) - I * l' * a)) = -(a * l') - π * I := by
          linear_combination (l' * a : ℂ) * I_sq
        rw [e, exp_sub, exp_pi_mul_I]; ring
      rw [h5, ← h3] at h4
      have h6 := E_eq (G a)
      have h7 := E_eq (X₀ (π - I * l' * a))
      rw [h4] at h7
      have h8 : 1 - E (G a) ≠ 0 := left_ne_zero_of_mul_eq_one h6
      have h9 := mul_left_cancel₀ h8 (h6.trans h7.symm)
      have e : 2 * π * I * m a = 2 * π * I * G a - 2 * π * I * X₀ (π - I * l' * a) :=
          by rw [hm]; ring
      rw [e, exp_sub, h9, div_self (exp_ne_zero _)]
    have h2 := (h1.hasDerivAt.const_mul (2 * π * I)).cexp
    have h3 : (fun a => exp (2 * π * I * m a)) =ᶠ[𝓝 a₀] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds ha₀] with a ha using
          hexp a ha
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const a₀ (1 : ℂ))
    rw [hexp a₀ ha₀, one_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left two_pi_I_ne'
    rw [← h5]; exact h1.hasDerivAt
  intro a₀ ha₀
  have hconv : Convex ℝ {a : ℂ | a.re < 0} := convex_halfSpace_re_lt 0
  have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := m) (f' := fun _ => 0) (C := 0)
    (fun a ha => (hmd a ha).hasDerivWithinAt) (fun _ _ => by simp) (show (-1 : ℂ)
        ∈ {a : ℂ | a.re < 0} by simp) ha₀
  rw [zero_mul, norm_le_zero_iff] at h1
  have h2 : m (-1) = 0 := by
    rw [hm, h1', sub_eq_zero]; congr 1; ring
  rw [h2, sub_zero] at h1
  rw [hm] at h1; exact sub_eq_zero.1 h1

/-- **Lemma 17.3 (change of scale)**, for all `a` in the left half plane, `μ = e^{a/J}`: a moving
point that is at
`μ = e^{-1/J}` on the panel of the edge `(w_i, w_{i+h})` at the parameter `χ + iλ` has `χ = π +
o(1)`, and at `μ = e^{a/J}` it is within
`o(1)` of `x_{-aλ}(π)` in the chart of the same edge. -/
theorem change_of_scale (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {α : ℂ} (hα : α.re < 0) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ y, Mov Z y → ∀ i,
        ∀ χ ∈ Icc (0 : ℝ) (2 * π),
      ∀ lam ∈ Icc a b, y (Real.exp (-1 / J)) = Z.par i (sJ J) (χ + lam * I) →
        |χ - π| ≤ ε ∧ ‖Z.gA J y i α - X₀ (π - I * lam * α)‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ n : ℕ, ∃ (Z : Cyc C Λ) (J : ℝ) (y : ℂ → ℂ) (i : ℤ) (χ lam : ℝ),
      n ≤ Z.k ∧ (n + 1 : ℝ) ≤ J ∧ Mov Z y ∧
      χ ∈ Icc (0 : ℝ) (2 * π) ∧ lam ∈ Icc a b ∧ y (Real.exp (-1 / J)) = Z.par i (sJ J)
          (χ + lam * I) ∧
      (|χ - π| ≤ ε → ε < ‖Z.gA J y i α - X₀ (π - I * lam * α)‖) := fun n => by
    obtain ⟨Z, h1, J, h2, y, h3, i, χ, h4, lam, h5, h6, h7⟩ := hcon n (n + 1)
        (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨Z, J, y, i, χ, lam, h1, h2, h3, h4, h5, h6, h7⟩
  choose Z J y i χ lam hk hJ hy hχ hlam heq hne using hbad
  set 𝓤 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝓤 : (𝓤 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hcut : ∀ (N : ℕ) (J₀ : ℝ), ∀ᶠ n in 𝓤, N ≤ (Z n).k ∧ J₀ ≤ J n := fun N J₀ => by
    refine Filter.Eventually.filter_mono h𝓤 ?_
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop ⌈J₀⌉₊] with n h1 h2
    exact ⟨h1.trans (hk n), by linarith [hJ n, Nat.ceil_le.1 h2]⟩
  have hJ0 : ∀ n, 0 < J n := fun n => by linarith [hJ n, n.cast_nonneg (α := ℝ)]
  set g : ℕ → ℂ → ℂ := fun n => (Z n).gA (J n) (y n) (i n)
  -- the value at `a = -1`
  have hval : ∀ ε > 0, ∀ᶠ n in 𝓤, ‖g n (-1) - X₀ (χ n + lam n * I)‖ ≤ ε := fun ε hε => by
    obtain ⟨N, J₀, -, H⟩ := real_cutoff (par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b)
        ha hε 1)
    filter_upwards [hcut N J₀] with n hn
    have h1 := (H (Z n) hn.1 (J n) hn.2 (i n)).1 (χ n + lam n * I) (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, Nat.cast_one, abs_of_nonneg (hχ n).1]
      exact (hχ n).2) (by simpa using hlam n)
    simp only at h1
    rw [← heq n] at h1
    have e : exp (-1 / (J n : ℂ)) = (Real.exp (-1 / J n) : ℂ) := by push_cast; rfl
    simp only [g, gA]; rw [sA_neg_one (hJ0 n), e]; exact h1
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  have hbd : ∀ᶠ n in 𝓤, ‖g n (-1)‖ ≤ K + 1 := by
    filter_upwards [hval 1 one_pos] with n hn
    have h1 := HK (χ n + lam n * I) (by simpa using (hlam n).1) (by simpa using (hlam n).2)
      (by simpa [abs_of_nonneg (hχ n).1] using (hχ n).2)
    have := norm_add_le (g n (-1) - X₀ (χ n + lam n * I)) (X₀ (χ n + lam n * I))
    rw [sub_add_cancel] at this; linarith
  -- local bounds and the limit
  have hloc : ∀ a₀ : ℂ, a₀.re < 0 → ∃ ρ > 0, ∃ S : ℝ, (∀ a ∈ ball a₀ ρ, a.re < 0) ∧
      ∀ᶠ n in 𝓤, DifferentiableOn ℂ (g n) (ball a₀ ρ) ∧ ∀ z ∈ ball a₀ ρ, ‖g n z‖ ≤ S :=
          fun a₀ ha₀ => by
    obtain ⟨ρ, hρ, S, J₀, -, h1, H⟩ := gA_bound (C := C) (Λ := Λ) hS (K + 1) ha₀
    refine ⟨ρ, hρ, S, h1, ?_⟩
    filter_upwards [hcut 0 J₀, hbd] with n h2 h3 using H (Z n) (J n) h2.2 (y n) (hy n) (i n) h3
  have hlim : ∀ a₀ : ℂ, ∃ v, a₀.re < 0 → Tendsto (fun n => g n a₀) 𝓤 (𝓝 v) := fun a₀ => by
    by_cases ha₀ : a₀.re < 0
    · obtain ⟨ρ, hρ, S, -, h⟩ := hloc a₀ ha₀
      obtain ⟨v, hv⟩ := ultra_lim 𝓤 (u := fun n => g n a₀) (S := S) (by
        filter_upwards [h] with n hn using hn.2 _ (mem_ball_self hρ))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h ha₀⟩
  choose G hG using hlim
  have hGd : ∀ a₀ : ℂ, a₀.re < 0 → DifferentiableAt ℂ G a₀ := fun a₀ ha₀ => by
    obtain ⟨ρ, hρ, S, h1, h2⟩ := hloc a₀ ha₀
    exact ultra_diff 𝓤 hρ h2 fun z hz => hG z (h1 z hz)
  -- the values of `E`
  have hE : ∀ a₀ : ℂ, a₀.re < 0 → ∃ t : ℝ, E (G a₀) * exp (a₀ * t) = 1 := fun a₀ ha₀ => by
    by_contra h
    push Not at h
    obtain ⟨N, J₀, ε', -, hε', H⟩ := attract (C := C) (Λ := Λ) hC hS ha₀ (x₀ := G a₀)
        (fun t _ => h t)
    have h1 : ∀ᶠ n in 𝓤, ‖g n a₀ - G a₀‖ < ε' := by
      have := Metric.tendsto_nhds.1 (hG a₀ ha₀) ε' hε'
      simpa only [dist_eq_norm_sub] using this
    obtain ⟨N', J₁, -, -, H'⟩ := sA_cutoff (lim_s (C := C) Λ) ‖a₀‖
    obtain ⟨n, h2, h3, h4⟩ := (h1.and ((hcut N J₀).and (hcut N' J₁))).exists
    have h5 := H (Z n) h3.1 (J n) h3.2 (i n) _ h2.le
    have h6 := one_add_exp_sA (hJ0 n) ha₀
    refine (hy n).esc (sA (J n) a₀) (H' (Z n) h4.1 (J n) h4.2 a₀ ha₀ le_rfl 0) h6.2 ?_
    rw [h6.1]; exact h5
  have hEd : ∀ a₀ : ℂ, a₀.re < 0 → DifferentiableAt ℂ (fun a => E (G a)) a₀ := fun a₀ ha₀ => by
    have := hGd a₀ ha₀; unfold E; fun_prop
  obtain ⟨t, ht⟩ := real_const hEd hE
  -- the limits of `χ` and `λ`
  obtain ⟨χ', hχ', hχl⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓤.map χ) (show ∀ᶠ n in 𝓤,
      χ n ∈ Icc (0 : ℝ) (2 * π) from
    Eventually.of_forall hχ)
  obtain ⟨l', hl', hll⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓤.map lam) (show ∀ᶠ n in 𝓤,
      lam n ∈ Icc a b from
    Eventually.of_forall hlam)
  replace hχl : Tendsto χ 𝓤 (𝓝 χ') := hχl
  replace hll : Tendsto lam 𝓤 (𝓝 l') := hll
  have hl0 : 0 < l' := ha.trans_le hl'.1
  have him : 0 < ((χ' : ℂ) + l' * I).im := by simpa using hl0
  have hG1 : G (-1) = X₀ (χ' + l' * I) := by
    have h1 : Tendsto (fun n => X₀ (χ n + lam n * I)) 𝓤 (𝓝 (X₀ (χ' + l' * I))) :=
      (hasDerivAt_X₀ him).continuousAt.tendsto.comp
        (((continuous_ofReal.tendsto _).comp hχl).add (((continuous_ofReal.tendsto _).comp
            hll).mul_const I))
    have h2 : Tendsto (fun n => g n (-1) - X₀ (χ n + lam n * I)) 𝓤 (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro e he
      filter_upwards [hval (e / 2) (by positivity)] with n hn
      rw [dist_zero_right]; linarith
    have h3 := h2.add h1
    simp only [sub_add_cancel, zero_add] at h3
    exact tendsto_nhds_unique (hG (-1) (by simp)) h3
  have hE1 := ht (-1) (by simp)
  have htl : t = l' := by
    have h1 := norm_E_X₀ him
    rw [← hG1, hE1, norm_exp] at h1
    simpa using h1
  have hχπ : χ' = π := by
    rw [hG1, E_X₀ him, htl] at hE1
    have h1 : exp (-(I * ((χ' : ℂ) + l' * I))) = exp (l' + π * I) := by
      rw [exp_add, exp_pi_mul_I]
      have : exp (l' : ℂ) = exp (-(-1 * l')) := by congr 1; ring
      rw [this, ← hE1]; ring
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : -(χ' : ℝ) = π + (m : ℝ) * (2 * π) := by
      simpa [mul_im, mul_re, add_im] using congrArg im hm
    have hpi := Real.pi_pos
    have h3 : (m : ℝ) < 0 := by
      by_contra h; push Not at h
      nlinarith [hχ'.1]
    have h4 : (-2 : ℝ) < m := by
      by_contra h; push Not at h
      nlinarith [hχ'.2]
    have h5 : m = -1 := by
      have h3' : m < 0 := by exact_mod_cast h3
      have h4' : (-2 : ℤ) < m := by exact_mod_cast h4
      omega
    rw [h5] at h2; push_cast at h2; linarith
  -- the limit function
  have him' : ∀ a₀ : ℂ, a₀.re < 0 → 0 < ((π : ℂ) - I * l' * a₀).im := fun a₀ ha₀ => by
    have : ((π : ℂ) - I * l' * a₀).im = -(l' * a₀.re) := by simp
    rw [this]; nlinarith
  have hGX : ∀ a₀ : ℂ, a₀.re < 0 → G a₀ = X₀ (π - I * l' * a₀) := by
    rw [htl] at ht
    exact scale_ident hGd hl0 ht (by rw [hG1, hχπ])
  -- contradiction
  have h1 : ∀ᶠ n in 𝓤, |χ n - π| < ε := by
    have := Metric.tendsto_nhds.1 hχl ε hε
    simpa only [Real.dist_eq, hχπ] using this
  have h2 : Tendsto (fun n => g n α - X₀ (π - I * lam n * α)) 𝓤 (𝓝 0) := by
    have h3 : Tendsto (fun n => X₀ (π - I * lam n * α)) 𝓤 (𝓝 (X₀ (π - I * l' * α))) :=
      (hasDerivAt_X₀ (him' α hα)).continuousAt.tendsto.comp
        (((((continuous_ofReal.tendsto _).comp hll).const_mul I).mul_const α).const_sub _)
    have := (hG α hα).sub h3
    rwa [hGX α hα, sub_self] at this
  have h3 : ∀ᶠ n in 𝓤, ‖g n α - X₀ (π - I * lam n * α)‖ < ε := by
    have := Metric.tendsto_nhds.1 h2 ε hε
    simpa only [dist_zero_right] using this
  obtain ⟨n, h4, h5⟩ := (h1.and h3).exists
  exact absurd (hne n h4.le) (not_lt.2 h5.le)

end Cyc
end MLC.Near

namespace MLC.Near
open Cyc (E)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-- points close to a point of the collar, in the chart, have parameters close to its parameter -/
lemma par_near (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ d > 0,
    ∀ᶠ x in lim C Λ,
    ∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∀ z, ‖x.1.chart x.2.2 x.2.1 z - x.1.chart x.2.2
        x.2.1 (x.1.par x.2.2 x.2.1 ω)‖ ≤ d →
      ∃ ω', x.1.par x.2.2 x.2.1 ω' = z ∧ ‖ω' - ω‖ ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨d, hd, H⟩ := par_inv (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha one_pos
  refine ⟨min d (ε / (4 * π + 1)), by positivity, ?_⟩
  filter_upwards [H, lim_s Λ] with x h1 hs ω hre him z hz
  obtain ⟨ω', h2, h3⟩ := h1 ω hre him _ (hz.trans (min_le_left _ _))
  refine ⟨ω', ?_, ?_⟩
  · rw [h2, mul_sub]
    have e1 := of_chart (Z := x.1) hs x.2.2 z
    have e2 := of_chart (Z := x.1) hs x.2.2 (x.1.par x.2.2 x.2.1 ω)
    linear_combination e1 - e2
  · have h4 := hz.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    set u := x.1.chart x.2.2 x.2.1 z - x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω)
    have h5 := norm_add_le (ω' - ω - D₀ ω * u) (D₀ ω * u)
    rw [sub_add_cancel, norm_mul] at h5
    have h6 := norm_D₀_le (ω := ω) (by linarith [him.1])
    nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right h6 (norm_nonneg u)]

/-- `μ = e^{-r/J}` -/
lemma exp_scale {J : ℝ} (r : ℝ) : exp (-(r : ℂ) / J) = (Real.exp (-1 / (J / r)) : ℂ) := by
  push_cast; congr 1
  rw [div_div_eq_mul_div]; ring

/-- **Lemma 17.3 (change of scale)**. Let `y` be a moving point that lies at `μ = e^{-1/J}` on the
panel of the edge `(w_i, w_{i+h})` at
level `λ`. (a) it lies within `ε` of the middle at level `λ`; (b) at `μ = e^{-2/J}` it lies within
`ε` of the middle at level `2λ` of
the same edge, in its chart, and it has a level within `ε` of `2λ`. (`J / 2` is the scale of
`e^{-2/J}`.) -/
theorem lemma_17_3 (hC : 0 < C) (hS : Schottky) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ∀ y, Mov Z y → ∀ i,
        ∀ χ ∈ Icc (0 : ℝ) (2 * π),
      ∀ lam ∈ Icc a b, y (Real.exp (-1 / J)) = Z.par i (sJ J) (χ + lam * I) →
        (|χ - π| ≤ ε ∧ ‖Z.chart i (sJ J) (y (Real.exp (-1 / J))) - Z.chart i (sJ J)
            (Z.par i (sJ J) (π + lam * I))‖ ≤ ε) ∧
        ‖Z.chart i (sJ (J / 2)) (y (Real.exp (-1 / (J / 2)))) - Z.chart i (sJ (J / 2))
            (Z.par i (sJ (J / 2)) (π + (2 * lam : ℝ) * I))‖ ≤ ε ∧
        ∃ ω, y (Real.exp (-1 / (J / 2))) = Z.par i (sJ (J / 2)) ω ∧ ‖ω - (π + (2 * lam : ℝ)
            * I)‖ ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨d, hd, Hd⟩ := par_near (C := C) (Λ := Λ) hC hS (a := 2 * a) (b := 2 * b) (ε := ε)
      (by positivity) hε
  obtain ⟨N₀, J₀, h0, H0⟩ := real_cutoff Hd
  set e := min d ε
  have he : 0 < e := by positivity
  obtain ⟨N₁, J₁, h1, H1⟩ := change_of_scale (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε :=
      e / 2) ha (by positivity) (α := -1) (by simp)
  obtain ⟨N₂, J₂, h2, H2⟩ := change_of_scale (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε :=
      e / 2) ha (by positivity) (α := -(2 : ℝ))
    (by simp)
  obtain ⟨N₃, J₃, h3, H3⟩ := real_cutoff (par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b)
      ha (half_pos he) 1)
  obtain ⟨N₄, J₄, h4, H4⟩ := real_cutoff (par_close (C := C) (Λ := Λ) hC hS (a := 2 * a) (b :=
      2 * b) (by positivity) (half_pos he) 1)
  refine ⟨max N₀ (max N₁ (max N₂ (max N₃ N₄))), max (2 * J₀) (max J₁ (max J₂ (max J₃ (2 * J₄)))),
    by linarith [le_max_left (2 * J₀) (max J₁ (max J₂ (max J₃ (2 * J₄))))], fun Z hk J hJ y hy i χ
        hχ lam hl heq => ?_⟩
  simp only [max_le_iff] at hk hJ
  obtain ⟨k0, k1, k2, k3, k4⟩ := hk
  obtain ⟨g0, g1, g2, g3, g4⟩ := hJ
  have hJ0 : 0 < J := by linarith
  have hee : e ≤ ε := min_le_right _ _
  have p1 := H1 Z k1 J g1 y hy i χ hχ lam hl heq
  have p2 := (H2 Z k2 J g2 y hy i χ hχ lam hl heq).2
  have e1 : exp (-1 / (J : ℂ)) = (Real.exp (-1 / J) : ℂ) := by push_cast; rfl
  rw [gA, sA_neg_one hJ0, e1, show (π : ℂ) - I * lam * -1 = π + lam * I by ring] at p1
  rw [gA, sA_scale hJ0 two_pos, exp_scale, show (π : ℂ) - I * lam * -(2 : ℝ) = π + (2 * lam : ℝ)
      * I by push_cast; ring] at p2
  have hmid : |((π : ℂ) + lam * I).re| ≤ 2 * π * (1 : ℕ) := by simp [abs_of_pos hpi]; linarith
  have hmid2 : |((π : ℂ) + (2 * lam : ℝ) * I).re| ≤ 2 * π * (1 : ℕ) :=
      by simp [abs_of_pos hpi]; linarith
  have hl2 : ((π : ℂ) + (2 * lam : ℝ) * I).im ∈ Icc (2 * a) (2 * b) := by
    have : ((π : ℂ) + (2 * lam : ℝ) * I).im = 2 * lam := by simp
    rw [this]; constructor <;> linarith [hl.1, hl.2]
  have p3 := (H3 Z k3 J g3 i).1 _ hmid (by simpa using hl)
  have p4 := (H4 Z k4 (J / 2) (by linarith) i).1 _ hmid2 hl2
  simp only at p3 p4
  have p5 := norm_sub_le_norm_sub_add_norm_sub (Z.chart i (sJ (J / 2)) (y (Real.exp (-1 / (J /
      2))))) (X₀ (π + (2 * lam : ℝ) * I))
    (Z.chart i (sJ (J / 2)) (Z.par i (sJ (J / 2)) (π + (2 * lam : ℝ) * I)))
  rw [norm_sub_rev (X₀ _)] at p5
  have p6 := norm_sub_le_norm_sub_add_norm_sub (Z.chart i (sJ J) (y (Real.exp (-1 / J))))
      (X₀ (π + lam * I))
    (Z.chart i (sJ J) (Z.par i (sJ J) (π + lam * I)))
  rw [norm_sub_rev (X₀ _)] at p6
  refine ⟨⟨by linarith [p1.1], by linarith [p1.2]⟩, by linarith, ?_⟩
  obtain ⟨ω, q1, q2⟩ := H0 Z k0 (J / 2) (by linarith) i _ (show ((π : ℂ) + (2 * lam : ℝ)
      * I).re ∈ Icc 0 (2 * π) by
    have : ((π : ℂ) + (2 * lam : ℝ) * I).re = π := by simp
    rw [this]; constructor <;> linarith) hl2 (y (Real.exp (-1 / (J / 2)))) (by
      have := min_le_left d ε; simp only; linarith)
  exact ⟨ω, q1.symm, q2⟩

/-! ## The descent, Lemma 17.8 -/

/-- the images `F^m(y)` of a moving point, as moving points -/
structure MovSeq (Z : Cyc C Λ) (Y : ℕ → ℂ → ℂ) : Prop where
  mov : ∀ m, Mov Z (Y m)
  step : ∀ m, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → Y (m + 1) (1 + exp s) = Z.F s (Y m (1 + exp s))

lemma MovSeq.shift {Y : ℕ → ℂ → ℂ} (h : MovSeq Z Y) (m : ℕ) : MovSeq Z fun q => Y (m + q) :=
  ⟨fun q => h.mov (m + q), fun q s hs hs' => h.step (m + q) s hs hs'⟩

lemma one_add_exp_sJ {J : ℝ} (hJ : 0 < J) : 1 + exp (sJ J) = (Real.exp (-1 / J) : ℂ)
    ∧ ‖1 + exp (sJ J)‖ < 1 := by
  have h1 := one_add_exp_sA hJ (a := -1) (by simp)
  rw [sA_neg_one hJ] at h1
  exact ⟨by rw [h1.1]; push_cast; rfl, h1.2⟩

lemma MovSeq.stepJ {Y : ℕ → ℂ → ℂ} (h : MovSeq Z Y) {J : ℝ} (hJ : 0 < J) (hs : (sJ J).re < Λ)
    (m : ℕ) :
    Y (m + 1) (Real.exp (-1 / J)) = Z.ret1 J (Y m (Real.exp (-1 / J))) := by
  have := h.step m (sJ J) hs (one_add_exp_sJ hJ).2
  rwa [(one_add_exp_sJ hJ).1] at this

/-- **Lemma 17.8, one halving of the scale**: from the scale `L` to `L/2`, with at most `(λ +
5δ)L/2` turns. -/
theorem halving (hC : 0 < C) (hS : Schottky) {lam δ : ℝ} (hδ : 0 < δ) (hδl : 10 * δ < lam) :
    ∃ (N : ℕ) (J₁ : ℝ), 1 ≤ J₁ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ L, 2 * J₁ ≤ L → ∀ Y,
        MovSeq Z Y → ∀ i ω,
      ω.im ∈ Icc (lam - δ) (lam + δ) → Y 0 (Real.exp (-1 / L)) = Z.par i (sJ L) ω →
        ∃ m : ℕ, m ≤ (lam + 5 * δ) * (L / 2) ∧ ∃ ω', Y m (Real.exp (-1 / (L / 2))) =
            Z.par i (sJ (L / 2)) ω' ∧
          ω'.im ∈ Icc (lam - δ) lam := by
  have hpi := Real.pi_pos
  set e := min (1 / 2) (δ / (lam + 4 * δ))
  have hl4 : 0 < lam + 4 * δ := by linarith
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e * (lam + 4 * δ) ≤ δ := by
    have := min_le_right (1 / 2) (δ / (lam + 4 * δ)); rwa [le_div_iff₀ hl4] at this
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_3 (C := C) (Λ := Λ) hC hS (a := lam - δ) (b := lam + δ)
      (ε := δ) (by linarith) hδ
  obtain ⟨N₂, J₂, h2, H2⟩ := lemma_17_2_b' (C := C) (Λ := Λ) hC hS (a := lam / 2) (b := 3 * lam)
      (ε := e) (by linarith) he
  obtain ⟨N₃, J₃, h3, H3⟩ := real_cutoff (lim_s (C := C) Λ)
  refine ⟨max N₁ (max N₂ N₃), max J₁ (max J₂ (max J₃ (2 / δ))), h1.trans (le_max_left _ _),
      fun Z hk L hL Y hY i ω hω heq => ?_⟩
  simp only [max_le_iff] at hk
  have hL' : max J₁ (max J₂ (max J₃ (2 / δ))) ≤ L / 2 := by linarith
  simp only [max_le_iff] at hL'
  obtain ⟨g1, g2, g3, g4⟩ := hL'
  have hL0 : 0 < L / 2 := by linarith
  have hsL := H3 Z hk.2.2 (L / 2) g3 0
  simp only at hsL
  rw [div_le_iff₀ hδ] at g4
  -- the change of scale
  obtain ⟨p, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift] at heq
  have e1 : ω₁ = ω₁.re + ω₁.im * I := (re_add_im ω₁).symm
  rw [e1] at heq
  obtain ⟨-, -, ω₂, q1, q2⟩ := H1 Z hk.1 L (by linarith) (Y 0) (hY.mov 0) _ ω₁.re hre ω₁.im
      (by rw [him]; exact hω) heq
  have q3 := (abs_im_le_norm _).trans q2
  have q4 : (ω₂ - (π + (2 * ω₁.im : ℝ) * I)).im = ω₂.im - 2 * ω₁.im := by simp
  rw [q4] at q3
  have q5 := abs_le.1 q3
  rw [him] at q5
  -- the turns at the scale `L / 2`
  have turns : ∀ q : ℕ, ∀ (Y : ℕ → ℂ → ℂ), MovSeq Z Y → ∀ ω, Y 0 (Real.exp (-1 / (L / 2))) =
      Z.par (i + p * Z.h) (sJ (L / 2)) ω →
      lam - δ ≤ ω.im → ω.im ≤ 3 * lam → ω.im ≤ lam + q * ((1 - e) / (L / 2)) →
        ∃ m ≤ q, ∃ ω', Y m (Real.exp (-1 / (L / 2))) = Z.par (i + p * Z.h) (sJ (L / 2))
            ω' ∧ ω'.im ∈ Icc (lam - δ) lam := by
    intro q
    induction q with
    | zero => intro Y hY ω h1 h2 h3 h4; exact ⟨0, le_rfl, ω, h1, h2, by simpa using h4⟩
    | succ q ih =>
      intro Y hY ω h1 h2 h3 h4
      by_cases h5 : ω.im ≤ lam
      · exact ⟨0, by omega, ω, h1, h2, h5⟩
      · push Not at h5
        obtain ⟨ω', h6, h7⟩ := H2 Z hk.2.1 (L / 2) g2 (i + p * Z.h) ω ⟨by linarith, h3⟩
            1 ⟨zero_le_one, le_rfl⟩
        rw [← h1, ofReal_one, one_mul, add_sub_cancel, ← hY.stepJ hL0 hsL] at h6
        have h8 := (abs_im_le_norm _).trans h7
        have h9 : (ω' - (ω - (1 / (L / 2) : ℝ) * I)).im = ω'.im - ω.im + 1 / (L / 2) := by
          rw [sub_im, sub_im, im_ofReal_mul, I_im, mul_one]; ring
        rw [h9] at h8
        have h10 := abs_le.1 h8
        have h11 : (1 - e) / (L / 2) = 1 / (L / 2) - e * (1 / (L / 2)) := by ring
        have h12 : 0 < 1 / (L / 2) := by positivity
        have h13 : 1 / (L / 2) + e * (1 / (L / 2)) ≤ δ := by
          have : 1 / (L / 2) ≤ δ / 2 := by rw [div_le_iff₀ hL0]; linarith
          nlinarith
        have h14 : e * (1 / (L / 2)) ≤ 1 / 2 * (1 / (L / 2)) := by gcongr
        obtain ⟨m, hm, ω'', r1, r2⟩ := ih (fun q => Y (1 + q)) (hY.shift 1) ω' (by simpa using
            h6.symm) (by linarith) (by linarith)
          (by push_cast at h4; linarith)
        exact ⟨1 + m, by omega, ω'', r1, r2⟩
  set q := ⌈(lam + 3 * δ) * (L / 2) / (1 - e)⌉₊
  have hq1 : (lam + 3 * δ) * (L / 2) / (1 - e) ≤ q := Nat.le_ceil _
  have hpos : 0 ≤ (lam + 3 * δ) * (L / 2) / (1 - e) := div_nonneg (mul_nonneg (by linarith)
      hL0.le) (by linarith)
  have hq2 : (q : ℝ) < (lam + 3 * δ) * (L / 2) / (1 - e) + 1 := Nat.ceil_lt_add_one hpos
  have hq3 : (q : ℝ) ≤ (lam + 5 * δ) * (L / 2) := by
    have r1 : (lam + 3 * δ) * (L / 2) / (1 - e) ≤ (lam + 4 * δ) * (L / 2) := by
      rw [div_le_iff₀ (by linarith)]
      have : lam + 3 * δ ≤ (lam + 4 * δ) * (1 - e) := by linarith
      nlinarith
    linarith
  obtain ⟨m, hm, ω', r1, r2⟩ := turns q Y hY ω₂ q1 (by linarith [hω.1]) (by linarith [hω.2]) (by
    rw [div_le_iff₀ (by linarith)] at hq1
    have : (lam + 3 * δ) ≤ q * ((1 - e) / (L / 2)) :=
      by rw [← mul_div_assoc, le_div_iff₀ hL0]; exact hq1
    linarith [hω.2])
  refine ⟨m, le_trans (by exact_mod_cast hm) hq3, ω' + 2 * π * p, by rw [par_shift]; exact r1,
      by simpa using r2⟩

/-- **Lemma 17.8 (descent)**. The levels are reset at every halving, so the errors do not add up,
and the total number of turns is at most
`(λ + 5δ)L`. The cutoffs `N`, `J₁` depend on `λ` and `δ` only, not on the component or on the
number of halvings. -/
theorem lemma_17_8 (hC : 0 < C) (hS : Schottky) {lam δ : ℝ} (hδ : 0 < δ) (hδl : 10 * δ < lam) :
    ∃ (N : ℕ) (J₁ : ℝ), 1 ≤ J₁ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J₀, J₁ ≤ J₀ → ∀ L, J₀ ≤ L → ∀ Y,
        MovSeq Z Y → ∀ i ω,
      ω.im ∈ Icc (lam - δ) (lam + δ) → Y 0 (Real.exp (-1 / L)) = Z.par i (sJ L) ω →
        ∃ L' ∈ Ico J₀ (2 * J₀), ∃ m : ℕ, m ≤ (lam + 5 * δ) * L ∧ ∃ ω', Y m (Real.exp (-1 / L')) =
            Z.par i (sJ L') ω' ∧
          ω'.im ∈ Icc (lam - δ) (lam + δ) := by
  obtain ⟨N, J₁, h1, H⟩ := halving (C := C) (Λ := Λ) hC hS hδ hδl
  refine ⟨N, J₁, h1, fun Z hk J₀ hJ₀ => ?_⟩
  have hJ0 : 0 < J₀ := by linarith
  have main : ∀ p : ℕ, ∀ L, J₀ ≤ L → L < 2 ^ p * (2 * J₀) → ∀ Y, MovSeq Z Y → ∀ i ω,
      ω.im ∈ Icc (lam - δ) (lam + δ) → Y 0 (Real.exp (-1 / L)) = Z.par i (sJ L) ω →
        ∃ L' ∈ Ico J₀ (2 * J₀), ∃ m : ℕ, m ≤ (lam + 5 * δ) * L ∧ ∃ ω', Y m (Real.exp (-1 / L')) =
            Z.par i (sJ L') ω' ∧
          ω'.im ∈ Icc (lam - δ) (lam + δ) := by
    intro p
    induction p with
    | zero =>
      intro L hL hL2 Y hY i ω hω heq
      refine ⟨L, ⟨hL, by simpa using hL2⟩, 0, ?_, ω, heq, hω⟩
      push_cast
      exact mul_nonneg (by linarith) (by linarith)
    | succ p ih =>
      intro L hL hL2 Y hY i ω hω heq
      by_cases hs : L < 2 * J₀
      · exact ⟨L, ⟨hL, hs⟩, 0, by push_cast; exact mul_nonneg (by linarith) (by linarith), ω, heq,
          hω⟩
      · push Not at hs
        obtain ⟨m, hm, ω', h2, h3⟩ := H Z hk L (by linarith) Y hY i ω hω heq
        obtain ⟨L', hL', m', hm', ω'', h4, h5⟩ := ih (L / 2) (by linarith)
            (by rw [pow_succ] at hL2; linarith) _ (hY.shift m) i ω'
          ⟨h3.1, by linarith [h3.2]⟩ (by simpa using h2)
        exact ⟨L', hL', m + m', by push_cast; linarith, ω'', h4, h5⟩
  intro L hL
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (L / (2 * J₀)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by positivity)] at hp
  exact main p L hL hp

end Cyc
end MLC.Near

namespace MLC.Near
open Cyc (E)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-! ## The portrait rays -/

/-- **The portrait rays** of the component, [Jas26b, Section 17.1 and 17.2]. They form one cycle
of `n` rays under `f`; they are
numbered by `ℤ/n` so that `f` takes the ray `j` to the ray `j + 1` and the ray `0` lands at `α_0`
(so the ray `j` lands at `α_j`).
`pt j d μ` is the point of depth `d` (potential `2^{-d}`) of the ray `j` at the parameter
`ψ_H(μ)`, `μ ∈ D`. ACCEPTED: the
Böttcher coordinate at parameters of `M`, its holomorphic dependence on the parameter, the landing
of the rays at the repelling
cycle and its stability on `H` (Douady-Hubbard, Milnor); `|c| ≤ 2` on `M`. -/
structure Rays (Z : Cyc C Λ) (A : Vert Z) where
  /-- A point on a portrait ray indexed by ray number, depth and multiplier. -/
  pt : ℤ → ℝ → ℂ → ℂ
  per : ∀ j, pt (j + Z.n) = pt j
  dyn : ∀ j d, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → f (Z.c s) (pt j d (1 + exp s)) = pt (j + 1)
      (d - 1) (1 + exp s)
  cont : ∀ j, ContinuousOn (fun p : ℝ × ℂ => pt j p.1 p.2) {p | ‖p.2‖ < 1}
  diff : ∀ j d, ∀ μ : ℂ, ‖μ‖ < 1 → DifferentiableAt ℂ (pt j d) μ
  green : ∀ j d, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → HasGreen (Z.c s) (pt j d (1 + exp s))
      (2 ^ (-d))
  land : ∀ j, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → Tendsto (fun d => pt j d (1 + exp s))
      atTop (𝓝 (A.α j s))
  c_le : ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → ‖Z.c s‖ ≤ 2

/-- a satellite component near its root, with its vertices, portrait rays and the number `U` of
Section 11 -/
structure Sat (C Λ : ℝ) where
  /-- The moving satellite cycle in the root chart. -/
  Z : Cyc C Λ
  /-- The moving vertices at which the portrait rays land. -/
  A : Vert Z
  /-- The parametrized portrait rays on the component. -/
  R : Rays Z A
  /-- The auxiliary size parameter from Section 11. -/
  U : ℝ
  one_le : 1 ≤ U

/-- the point `w_ρ(tJ)`, of depth `n t J`, of the ray `j`, at `μ = e^{-1/J}` -/
noncomputable def Sat.p (X : Sat C Λ) (J t : ℝ) (j : ℤ) : ℂ := X.R.pt j (X.Z.n * t * J)
    (Real.exp (-1 / J))

/-- The conclusion of **Proposition 17.7 (entry)** for a class `𝓒` of components; proved in
`prop_17_7` from the NEW inputs Lemma 6.5 and
Proposition 11.3(b): `C_{λ,J₀}` and `k_{λ,J₀}` are the same for all
components of the class. -/
def Entry (𝓒 : Set (Sat C Λ)) : Prop := ∀ lam : ℝ, 0 < lam → ∃ J₁ : ℝ, ∀ J₀, J₁ ≤ J₀ → ∃ (K : ℝ)
    (N : ℕ), ∀ X ∈ 𝓒, N ≤ X.Z.k →
  ∀ J ∈ Icc J₀ (2 * J₀), ∀ j, ∀ d : ℝ, X.Z.n * K * X.U ≤ d → X.R.pt j d (Real.exp (-1 / J))
      ∈ X.Z.inside j (sJ J) lam

/-- "for `k` large and `J/U` large", uniformly in the components of the class -/
noncomputable def satLim (𝓒 : Set (Sat C Λ)) : Filter (Sat C Λ × ℝ) :=
  comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U) atTop ⊓ 𝓟 {x | x.1 ∈ 𝓒}

lemma eventually_sat {𝓒 : Set (Sat C Λ)} {p : Sat C Λ × ℝ → Prop} : (∀ᶠ x in satLim 𝓒, p x) ↔
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → p (X, J) := by
  have hU : ∀ X : Sat C Λ, 0 < X.U := fun X => by linarith [X.one_le]
  constructor
  · intro h
    rw [satLim, eventually_inf_principal, Filter.Eventually, mem_inf_iff_superset] at h
    obtain ⟨A, ⟨A', hA', hA⟩, B, ⟨B', hB', hB⟩, hAB⟩ := h
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hA'
    obtain ⟨K, hK⟩ := mem_atTop_sets.1 hB'
    exact ⟨N, K, fun X hX hk J hJ => hAB ⟨hA (hN _ hk), hB (hK _ ((le_div_iff₀ (hU X)).2 hJ))⟩ hX⟩
  · rintro ⟨N, K, h⟩
    rw [satLim, eventually_inf_principal]
    have h1 : ∀ᶠ x : Sat C Λ × ℝ in comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U)
        atTop, N ≤ x.1.Z.k :=
      (tendsto_comap.mono_left inf_le_left).eventually_ge_atTop N
    have h2 : ∀ᶠ x : Sat C Λ × ℝ in comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U)
        atTop, K ≤ x.2 / x.1.U :=
      (tendsto_comap.mono_left inf_le_right).eventually_ge_atTop K
    filter_upwards [h1, h2] with x h3 h4 h5
    exact h x.1 h5 h3 x.2 (by rwa [le_div_iff₀ (hU _)] at h4)

/-- cutoffs for `k` and `J` are cutoffs for `k` and `J/U`, as `U ≥ 1` -/
lemma sat_of_real {𝓒 : Set (Sat C Λ)} {p : Cyc C Λ → ℝ → Prop} (h : ∃ (N : ℕ) (J₀ : ℝ),
    1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k →
    ∀ J, J₀ ≤ J → p Z J) : ∀ᶠ x in satLim 𝓒, p x.1.Z x.2 := by
  obtain ⟨N, J₀, h1, H⟩ := h
  refine eventually_sat.2 ⟨N, J₀, fun X _ hk J hJ => H X.Z hk J (le_trans ?_ hJ)⟩
  nlinarith [X.one_le]

lemma sat_J {𝓒 : Set (Sat C Λ)} (r : ℝ) : ∀ᶠ x in satLim 𝓒, r ≤ x.2 :=
  sat_of_real (p := fun _ J => r ≤ J) ⟨0, max 1 r, le_max_left _ _, fun _ _ _ hJ => (le_max_right
      _ _).trans hJ⟩

lemma sat_s {𝓒 : Set (Sat C Λ)} : ∀ᶠ x in satLim 𝓒, (sJ x.2).re < Λ := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (lim_s (C := C) Λ)
  exact sat_of_real (p := fun _ J => (sJ J).re < Λ) ⟨N, J₀, h1, fun Z hk J hJ => H Z hk J hJ 0⟩

namespace Rays
variable {A : Vert Z} (R : Rays Z A)

lemma iter (j : ℤ) (d : ℝ) (hs : s.re < Λ) (hs' : ‖1 + exp s‖ < 1) (l : ℕ) :
    (f (Z.c s))^[l] (R.pt j d (1 + exp s)) = R.pt (j + l) (d - l) (1 + exp s) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, R.dyn _ _ s hs hs']; push_cast; congr 1 <;>
      ring

lemma movseq (j : ℤ) (d : ℝ) : MovSeq Z fun m => R.pt j (d - Z.n * m) := by
  refine ⟨fun m => ⟨R.diff j _, fun s hs hs' hb => ?_⟩, fun m s hs hs' => ?_⟩
  · have := (R.green j (d - Z.n * m) s hs hs').eq_zero hb
    exact (Real.rpow_pos_of_pos two_pos _).ne' this
  · rw [F, R.iter _ _ hs hs', R.per]; congr 1; push_cast; ring

end Rays

lemma pt_congr {A : Vert Z} (R : Rays Z A) {j j' : ℤ} (h : (Z.n : ℤ) ∣ j' - j) : R.pt j' =
    R.pt j := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ (m : ℕ) (j : ℤ), R.pt (j + Z.n * m) = R.pt j := fun m => by
    induction m with
    | zero => intro j; simp
    | succ m ih => intro j; rw [← ih j, ← R.per (j + Z.n * m)]; congr 1; push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [show j' = j + Z.n * m by linarith]; exact key m j
  · rw [show j = j' + Z.n * m by linarith]; exact (key m j').symm

/-! ## Proposition 17.9(a): the levels -/

/-- **Proposition 17.9(a), upper bound** (the depth test) -/
lemma level_upper (hC : 0 < C) (hS : Schottky) (𝓒 : Set (Sat C Λ)) {lam η : ℝ} (hl : 0 < lam)
    (hη : 0 < η) :
    ∀ᶠ x in satLim 𝓒, ∀ j, ∀ t ≤ lam - η, x.1.p x.2 t j ∉ x.1.Z.inside j (sJ x.2) lam := by
  have h1 := sat_of_real (𝓒 := 𝓒) (lemma_17_2_d (C := C) (Λ := Λ) hC hS hl (half_pos hη))
  filter_upwards [h1, sat_s, sat_J 1] with x h2 hs hJ j t ht hin
  obtain ⟨X, J⟩ := x
  simp only at h2 hs hJ hin
  have hJ0 : 0 < J := by linarith
  have h3 := one_add_exp_sJ hJ0
  have h4 := X.R.green j (X.Z.n * t * J) _ hs h3.2
  rw [h3.1] at h4
  have h5 := h2 (X.R.c_le _ hs h3.2) j _ hin _ h4
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at h5
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  have h6 : X.Z.n * ((lam - η / 2) * J) - X.Z.n * t * J = X.Z.n * J * (lam - η / 2 - t) := by ring
  have h7 : 0 < X.Z.n * J * (lam - η / 2 - t) := mul_pos (mul_pos hn hJ0) (by linarith)
  linarith

/-- **Proposition 17.9(a), lower bound** -/
lemma level_lower (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {lam η : ℝ}
    (hl : 0 < lam) (hη : 0 < η) :
    ∀ᶠ x in satLim 𝓒, ∀ j, ∀ t ≥ lam + η, x.1.p x.2 t j ∈ x.1.Z.inside j (sJ x.2) lam := by
  set δ := min lam η / 20
  have hm : 0 < min lam η := lt_min hl hη
  have hδ : 0 < δ := by positivity
  have hδl : 20 * δ ≤ lam := by simp only [δ]; linarith [min_le_left lam η]
  have hδη : 20 * δ ≤ η := by simp only [δ]; linarith [min_le_right lam η]
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_8 (C := C) (Λ := Λ) hC hS (lam := lam) (δ := δ)
      hδ (by linarith)
  obtain ⟨J₂, H2⟩ := hE (lam + 2 * δ) (by linarith)
  obtain ⟨N₃, J₃, h3, H3⟩ := good_real (C := C) (Λ := Λ) hC hS (a := lam / 4) (c := lam / 2) (b :=
      2 * lam) (by linarith) (by linarith)
    (by linarith)
  set J₀ := max J₁ (max J₂ J₃)
  have hJ₀1 : J₁ ≤ J₀ := le_max_left _ _
  have hJ₀2 : J₂ ≤ J₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₀3 : J₃ ≤ J₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, N₂, H2⟩ := H2 J₀ hJ₀2
  have hcol := sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ A : Vert Z, Collars A (sJ J) (lam / 4)
      (lam / 2) (2 * lam))
    (collars_real (C := C) (Λ := Λ) hC hS (by linarith) (by linarith) (by linarith))
  obtain ⟨N₄, K₄, H4⟩ := eventually_sat.1 (hcol.and sat_s)
  refine eventually_sat.2 ⟨max N₁ (max N₂ (max N₃ N₄)), max J₀ (max (2 * K / η) K₄),
      fun X hX hk J hJ j t ht => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have q1 : J₀ ≤ J := by nlinarith [mul_le_mul_of_nonneg_right (le_max_left J₀
      (max (2 * K / η) K₄)) (by linarith : 0 ≤ X.U)]
  have q2 : 2 * K / η * X.U ≤ J :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right J₀ _)) (by linarith)).trans
        hJ
  have q3 : K₄ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right J₀
      _)) (by linarith)).trans hJ
  obtain ⟨hcol, hs⟩ := H4 X hX hk.2.2.2 J q3
  have col := hcol X.A
  simp only at hs
  have hJ0 : 0 < J := by linarith
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  have hlI : lam ∈ Icc (lam / 2) (2 * lam) := ⟨by linarith, by linarith⟩
  have hsJ := one_add_exp_sJ hJ0
  -- the part of the ray from the point to the vertex
  set S := (fun t' : ℝ => X.p J t' j) '' Ici t
  have hpc : Continuous fun t' : ℝ => X.p J t' j := by
    refine ContinuousOn.comp_continuous (X.R.cont j) (f := fun t' : ℝ => ((X.Z.n * t' * J,
        (Real.exp (-1 / J) : ℂ)) : ℝ × ℂ))
      (by fun_prop) (fun t' => ?_)
    have := hsJ.2; rwa [hsJ.1] at this
  have hSc : IsPreconnected S := isPreconnected_Ici.image _ hpc.continuousOn
  have hαS : X.A.α j (sJ J) ∈ closure S := by
    have h5 := X.R.land j _ hs hsJ.2
    rw [hsJ.1] at h5
    have h6 : Tendsto (fun t' : ℝ => X.Z.n * t' * J) atTop atTop :=
      (tendsto_id.const_mul_atTop hn).atTop_mul_const hJ0
    refine mem_closure_of_tendsto (h5.comp h6) ?_
    filter_upwards [eventually_ge_atTop t] with t' ht' using ⟨t', ht', rfl⟩
  have hSc' : IsPreconnected (insert (X.A.α j (sJ J)) S) :=
    hSc.subset_closure (subset_insert _ _) (insert_subset hαS subset_closure)
  refine Collars.conn_inside (i := j) (lam := lam) hSc' ?_ (mem_insert _ _) ((col.α_iff j j lam
      hlI (by linarith)).2 (Same.refl j))
    (mem_insert_of_mem _ ⟨t, mem_Ici.2 le_rfl, rfl⟩)
  rw [Set.disjoint_left]
  rintro z (rfl | ⟨t', ht', rfl⟩) hz
  · exact col.good.fixed_off j hlI (X.A.fixed hs j) hz
  · -- the descent
    obtain ⟨ω, hω, he⟩ := hz
    have ht'' : lam + η ≤ t' := le_trans ht ht'
    obtain ⟨L', hL', m, hm, ω', h5, h6⟩ := H1 X.Z hk.1 J₀ hJ₀1 J q1 _ (X.R.movseq j (X.Z.n * t' *
        J)) j ω
      (by rw [hω]; constructor <;> linarith) (by simpa [Sat.p] using he)
    have h7 : X.Z.n * K * X.U ≤ X.Z.n * t' * J - X.Z.n * m := by
      have h8 : K * X.U ≤ η / 2 * J := by
        have e : 2 * K / η * X.U = 2 * (K * X.U) / η := by ring
        rw [e, div_le_iff₀ hη] at q2; linarith
      have h9 : η / 2 * J ≤ t' * J - m := by
        have : (lam + η) * J ≤ t' * J := by gcongr
        have : 5 * δ * J ≤ η / 2 * J := by gcongr; linarith
        nlinarith
      have := mul_le_mul_of_nonneg_left (h8.trans h9) hn.le
      calc _ = X.Z.n * (K * X.U) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h8 := H2 X hX hk.2.1 L' ⟨hL'.1, hL'.2.le⟩ j _ h7
    rw [h5] at h8
    have G := H3 X.Z hk.2.2.1 L' (hJ₀3.trans hL'.1)
    exact Set.disjoint_left.1 (G.lower j (lam := lam + 2 * δ) (lam' := ω'.im) ⟨by linarith,
        by linarith⟩ (by linarith [h6.2])
      (by linarith [h6.1])) ⟨ω', rfl, rfl⟩ h8

/-- **Proposition 17.9(a), the level**: `w_ρ(tJ)` has level `t + o(1)`, uniformly for `t` in a
compact interval. -/
lemma level_close (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ j, ∃ ω : ℂ, |ω.im - t| ≤ ε ∧ x.1.p x.2 t j =
        x.1.Z.par j (sJ x.2) ω := by
  rcases lt_or_ge b a with hba | hab
  · exact Eventually.of_forall fun x t ht => absurd (ht.1.trans ht.2) (not_le.2 hba)
  set η := min ε (a / 4) / 2
  have hη : 0 < η := by positivity
  have hη1 : 2 * η ≤ ε := by simp only [η]; linarith [min_le_left ε (a / 4)]
  have hη2 : 2 * η ≤ a / 4 := by simp only [η]; linarith [min_le_right ε (a / 4)]
  obtain ⟨M, hM⟩ := exists_nat_gt ((b + 2 * η) / η + 1)
  have hgrid : ∀ᶠ x in satLim 𝓒, ∀ r ∈ Finset.range M, 0 < r →
      (∀ j, ∀ t ≤ r * η - η, x.1.p x.2 t j ∉ x.1.Z.inside j (sJ x.2) (r * η)) ∧
      ∀ j, ∀ t ≥ r * η + η, x.1.p x.2 t j ∈ x.1.Z.inside j (sJ x.2) (r * η) := by
    refine (Filter.eventually_all_finset _).2 fun r _ => ?_
    by_cases hr : 0 < r
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      filter_upwards [level_upper hC hS 𝓒 (lam := r * η) (by positivity) hη, level_lower hC hS hE
          (lam := r * η) (by positivity) hη]
        with x h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h => absurd h hr
  have hgood := sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2)
      (b := b + a) (by linarith) (by linarith)
    (by linarith))
  filter_upwards [hgrid, hgood] with x h1 G t ht j
  have r1 : ((⌊(t - η) / η⌋₊ : ℕ) : ℝ) * η ≤ t - η := by
    have := Nat.floor_le (show 0 ≤ (t - η) / η from div_nonneg (by linarith [ht.1]) hη.le)
    rwa [le_div_iff₀ hη] at this
  have r2 : t - η < (((⌊(t - η) / η⌋₊ : ℕ) : ℝ) + 1) * η := by
    have := Nat.lt_floor_add_one ((t - η) / η); rwa [div_lt_iff₀ hη] at this
  have r3 : t + η ≤ ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) * η := by
    have := Nat.le_ceil ((t + η) / η); rwa [div_le_iff₀ hη] at this
  have r4 : ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) < (t + η) / η + 1 := Nat.ceil_lt_add_one (div_nonneg (by
      linarith [ht.1]) hη.le)
  have r4' : ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) * η < t + 2 * η := by
    have := mul_lt_mul_of_pos_right r4 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this; linarith
  set r := ⌊(t - η) / η⌋₊
  set r' := ⌈(t + η) / η⌉₊
  have hr'M : r' < M := by
    have : (r' : ℝ) < M := by
      refine r4.trans (lt_trans ?_ hM)
      have : (t + η) / η < (b + 2 * η) / η := div_lt_div_of_pos_right (by linarith [ht.2]) hη
      linarith
    exact_mod_cast this
  have hrr : r < r' := by
    have : (r : ℝ) * η < r' * η := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hη.le
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by
      by_contra h; push Not at h
      nlinarith [ht.1]
    exact_mod_cast this
  have h2 := (h1 r (Finset.mem_range.2 (hrr.trans hr'M)) hr0).2 j t (by linarith)
  have h3 := (h1 r' (Finset.mem_range.2 hr'M) (hr0.trans hrr)).1 j t (by linarith)
  obtain ⟨lam, hl, ω, hω, he⟩ := G.between j (l₁ := r * η) (l₂ := r' * η) ⟨by linarith [ht.1],
      by linarith [ht.2]⟩
    (by linarith) (by linarith [ht.2]) h2 h3
  exact ⟨ω, by rw [hω, abs_le]; constructor <;> linarith [hl.1, hl.2], he⟩

/-- **Proposition 17.9(a), the position**: `w_ρ(tJ)` is near the middle at level `t` of an edge at
`α`. -/
lemma position (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ j, ∃ i, x.1.Z.Same j i ∧ ∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧
      x.1.p x.2 t j = x.1.Z.par i (sJ x.2) ω := by
  set η := min (ε / 2) (a / 2)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ a / 2 := min_le_right _ _
  have h1 := sat_of_real (𝓒 := 𝓒) (lemma_17_3 (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a)
      (ε := ε / 2) (by linarith) (by positivity))
  filter_upwards [h1, level_close hC hS hE (b := b) ha hη] with x h1 h2 t ht j
  obtain ⟨ω, h3, h4⟩ := h2 t ht j
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift] at h4
  rw [← him] at h3
  have h3' := abs_le.1 h3
  have hmov : Mov x.1.Z (x.1.R.pt j (x.1.Z.n * t * x.2)) :=
    by simpa using (x.1.R.movseq j (x.1.Z.n * t * x.2)).mov 0
  have h5 := (h1 _ hmov (j + m * x.1.Z.h) ω₁.re hre ω₁.im ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by rw [re_add_im]; exact h4)).1.1
  refine ⟨j + m * x.1.Z.h, Same.shift j m, ω₁, ?_, h4⟩
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ω₁ - (π + t * I)).re = ω₁.re - π := by simp
  have e2 : (ω₁ - (π + t * I)).im = ω₁.im - t := by simp
  rw [e1, e2]; linarith

end Cyc
end MLC.Near

namespace MLC.Near
open Cyc (E)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-! ## Proposition 17.9(b), (d): the edge of a ray -/

/-- the point `w_ρ(tJ)` of the ray `j` is within `ε` (in the parameter of the collar) of the
middle at level `t` of the edge
`(w_i, w_{i+h})`, an edge at `α_j` -/
def Sat.AtMid (X : Sat C Λ) (J t ε : ℝ) (j i : ℤ) : Prop :=
  X.Z.Same j i ∧ ∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧ X.p J t j = X.Z.par i (sJ J) ω

lemma Sat.AtMid.mono {X : Sat C Λ} {J t ε ε' : ℝ} {j i : ℤ} (h : X.AtMid J t ε j i) (hε : ε ≤ ε')
    : X.AtMid J t ε' j i := by
  obtain ⟨h1, ω, h2, h3⟩ := h; exact ⟨h1, ω, h2.trans hε, h3⟩

lemma same_congr {i j i' j' : ℤ} (hi : (Z.n : ℤ) ∣ i' - i) (hj : (Z.n : ℤ) ∣ j' - j)
    (h : Z.Same j i) : Z.Same j' i' := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [show i' - (j' + m * Z.h) = (i' - i) + (i - (j + m * Z.h)) - (j' - j) by ring]
  exact ((hi.add hm).sub hj)

lemma Sat.AtMid.congr {X : Sat C Λ} {J t ε : ℝ} {j i j' i' : ℤ} (h : X.AtMid J t ε j i)
    (hi : (X.Z.n : ℤ) ∣ i' - i)
    (hj : (X.Z.n : ℤ) ∣ j' - j) : X.AtMid J t ε j' i' := by
  obtain ⟨h1, ω, h2, h3⟩ := h
  refine ⟨same_congr hi hj h1, ω, h2, ?_⟩
  rw [par_congr hi, ← h3, Sat.p, Sat.p, pt_congr X.R hj]

/-- the edge is unique -/
lemma Sat.AtMid.unique {X : Sat C Λ} {J t ε a c b : ℝ} {j i i' : ℤ} (G : Good X.Z (sJ J) a c b)
    (hε : ε ≤ 1) (h1 : a + ε ≤ t)
    (h2 : t + ε ≤ b) (h : X.AtMid J t ε j i) (h' : X.AtMid J t ε j i') : (X.Z.n : ℤ) ∣ i' - i := by
  obtain ⟨-, ω, h3, h4⟩ := h
  obtain ⟨-, ω', h5, h6⟩ := h'
  have him : ∀ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε → ω.im ∈ Icc a b := fun ω hω => by
    have := abs_le.1 ((abs_im_le_norm _).trans hω)
    have e : (ω - (π + t * I)).im = ω.im - t := by simp
    rw [e] at this; constructor <;> linarith
  obtain ⟨m, hm, he⟩ := G.inj i i' ω ω' (him ω h3) (him ω' h5) (h4.symm.trans h6)
  have h7 : ‖ω - ω'‖ ≤ 2 := by
    have := norm_sub_le (ω - (π + t * I)) (ω' - (π + t * I))
    rw [sub_sub_sub_cancel_right] at this; linarith
  have h8 : m = 0 := by
    have h9 := (abs_re_le_norm _).trans h7
    have e : (ω - ω').re = 2 * π * m := by rw [he]; simp
    rw [e] at h9
    have hpi := Real.pi_gt_three
    have h10 := abs_le.1 h9
    have h11 : (m : ℝ) < 1 := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * π)
      linarith [h10.2]
    have h12 : (-1 : ℝ) < m := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * π)
      linarith [h10.1]
    have h11' : m < 1 := by exact_mod_cast h11
    have h12' : -1 < m := by exact_mod_cast h12
    omega
  rw [h8] at hm; simpa using hm

lemma sJ_cont {J : ℝ} (hJ : 0 < J) : ContinuousAt sJ J := by
  have h1 : ContinuousAt (fun J : ℝ => Real.log (1 - Real.exp (-1 / J))) J := by
    refine ContinuousAt.log ?_ (kap_pos hJ).ne'
    exact continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
        continuousAt_id hJ.ne'))
  exact (continuous_ofReal.continuousAt.comp h1).add continuousAt_const

/-- the point depends continuously on `(J, t)` -/
lemma Sat.p_cont (X : Sat C Λ) (j : ℤ) {q : ℝ × ℝ} (hq : 0 < q.1) : ContinuousAt (fun q : ℝ × ℝ =>
    X.p q.1 q.2 j) q := by
  have h1 : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 := one_add_exp_sJ hq
  rw [h2.1] at h2
  have h3 := (X.R.cont j).continuousAt (h1.mem_nhds (show ((X.Z.n * q.2 * q.1, (Real.exp (-1 /
      q.1) : ℂ)) : ℝ × ℂ) ∈
    {p : ℝ × ℂ | ‖p.2‖ < 1} from h2.2))
  have h4 : ContinuousAt (fun q : ℝ × ℝ => ((X.Z.n * q.2 * q.1, (Real.exp (-1 / q.1) : ℂ))
      : ℝ × ℂ)) q := by
    refine ContinuousAt.prodMk (by fun_prop) (continuous_ofReal.continuousAt.comp ?_)
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_fst hq.ne')
  exact ContinuousAt.comp_of_eq (f := fun q : ℝ × ℝ => ((X.Z.n * q.2 * q.1, (Real.exp (-1 / q.1)
      : ℂ)) : ℝ × ℂ)) h3 h4 rfl

/-- **Proposition 17.9(b)**: the edge does not depend on `J` and `t`. -/
lemma edge_const (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ j, ∃ i, ∀ J, K * X.U ≤ J → ∀ t ∈ Icc a b,
        X.AtMid J t ε j i := by
  have hpi := Real.pi_gt_three
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 0, fun X _ _ j => ⟨0, fun J _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hba)⟩⟩
  set η := min ε (min 1 a) / 6
  have hm : 0 < min 1 a := lt_min one_pos ha
  have hη : 0 < η := by positivity
  have hη1 : 6 * η ≤ ε := by simp only [η]; linarith [min_le_left ε (min 1 a)]
  have hη2 : 6 * η ≤ 1 := by simp only [η]; linarith [min_le_right ε (min 1 a), min_le_left 1 a]
  have hη3 : 6 * η ≤ a := by simp only [η]; linarith [min_le_right ε (min 1 a), min_le_right 1 a]
  have h1 := position hC hS hE (a := a) (b := b) ha hη
  have h2 := sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2)
      (b := b + 1) (by linarith) (by linarith)
    (by linarith))
  obtain ⟨d, hd, H⟩ := par_near (C := C) (Λ := Λ) hC hS (a := a / 4) (b := b + 1) (ε := η)
      (by linarith) hη
  have h3 := sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ i : ℤ, ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π)
      → ω.im ∈ Icc (a / 4) (b + 1) → ∀ z,
    ‖Z.chart i (sJ J) z - Z.chart i (sJ J) (Z.par i (sJ J) ω)‖ ≤ d → ∃ ω', Z.par i (sJ J) ω' =
        z ∧ ‖ω' - ω‖ ≤ η) (real_cutoff H)
  obtain ⟨N, K, Hall⟩ := eventually_sat.1 (h1.and (h2.and (h3.and (sat_s.and (sat_J 1)))))
  refine ⟨N, K, fun X hX hk j => ?_⟩
  have Hall := Hall X hX hk
  simp only at Hall
  set P : Set (ℝ × ℝ) := Ici (K * X.U) ×ˢ Icc a b
  have hex : ∀ q : ℝ × ℝ, ∃ i, q ∈ P → X.AtMid q.1 q.2 η j i := fun q => by
    by_cases hq : q ∈ P
    · obtain ⟨i, h4, ω, h5, h6⟩ := (Hall q.1 hq.1).1 q.2 hq.2 j
      exact ⟨i, fun _ => ⟨h4, ω, h5, h6⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose e he using hex
  -- the edge is locally constant
  have hloc : ∀ q ∈ P, ∀ᶠ q' in 𝓝[P] q, (X.Z.n : ℤ) ∣ e q' - e q := by
    intro q hq
    have hJ0 : 0 < q.1 := by linarith [(Hall q.1 hq.1).2.2.2.2]
    have hs := (Hall q.1 hq.1).2.2.2.1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = e q := ⟨_, rfl⟩
    have hq0 := he q hq
    rw [← hi₀] at hq0 ⊢
    obtain ⟨h4, ω, h5, h6⟩ := hq0
    have hre : ω.re ∈ Icc 0 (2 * π) := by
      have := abs_le.1 ((abs_re_le_norm _).trans h5)
      have e : (ω - (π + q.2 * I)).re = ω.re - π := by simp
      rw [e] at this; constructor <;> linarith
    have him : ω.im ∈ Icc (a / 4) (b + 1) := by
      have := abs_le.1 ((abs_im_le_norm _).trans h5)
      have e : (ω - (π + q.2 * I)).im = ω.im - q.2 := by simp
      rw [e] at this; have := hq.2.1; have := hq.2.2; constructor <;> linarith
    have hsc : ContinuousAt (fun q : ℝ × ℝ => sJ q.1) q := ContinuousAt.comp_of_eq (sJ_cont hJ0)
        continuousAt_fst rfl
    have hw : ContinuousAt (fun q : ℝ × ℝ => X.Z.w i₀ (sJ q.1)) q :=
      ContinuousAt.comp_of_eq (X.Z.w_diff i₀ _ hs).continuousAt hsc rfl
    have hδ : ContinuousAt (fun q : ℝ × ℝ => X.Z.δ i₀ (sJ q.1)) q :=
      ContinuousAt.comp_of_eq (δ_diff hs i₀).continuousAt hsc rfl
    have hpar : ContinuousAt (fun q : ℝ × ℝ => X.Z.par i₀ (sJ q.1) ω) q := ContinuousAt.comp_of_eq
        (par_cont_s hs i₀ ω) hsc rfl
    have hφ : ContinuousAt (fun q : ℝ × ℝ => X.Z.chart i₀ (sJ q.1) (X.p q.1 q.2 j) -
        X.Z.chart i₀ (sJ q.1) (X.Z.par i₀ (sJ q.1) ω)) q := by
      unfold chart
      exact (((X.p_cont j hJ0).sub hw).div hδ (δ_ne hs i₀)).sub ((hpar.sub hw).div hδ (δ_ne hs i₀))
    have h7 : ∀ᶠ q' in 𝓝 q, ‖X.Z.chart i₀ (sJ q'.1) (X.p q'.1 q'.2 j) - X.Z.chart i₀ (sJ q'.1)
        (X.Z.par i₀ (sJ q'.1) ω)‖ < d :=
      hφ.norm.eventually_lt continuousAt_const (by rw [h6, sub_self, norm_zero]; exact hd)
    have h8 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.2 - q.2| < η := by
      have : ContinuousAt (fun q' : ℝ × ℝ => |q'.2 - q.2|) q := by fun_prop
      exact this.eventually_lt continuousAt_const (by simpa using hη)
    filter_upwards [nhdsWithin_le_nhds h7, nhdsWithin_le_nhds h8, self_mem_nhdsWithin]
        with q' h7 h8 hq'
    obtain ⟨-, G, hpn, -⟩ := Hall q'.1 hq'.1
    obtain ⟨ω', h9, h10⟩ := hpn i₀ ω hre him _ h7.le
    have h11 : X.AtMid q'.1 q'.2 (3 * η) j i₀ := by
      refine ⟨h4, ω', ?_, h9.symm⟩
      have e1 : ω' - (π + q'.2 * I) = (ω' - ω) + (ω - (π + q.2 * I)) + ((q.2 - q'.2 : ℝ) : ℂ)
          * I := by push_cast; ring
      rw [e1]
      refine (norm_add₃_le).trans ?_
      have : ‖((q.2 - q'.2 : ℝ) : ℂ) * I‖ ≤ η := by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm]; exact h8.le
      linarith
    exact h11.unique G (by linarith) (by linarith [hq'.2.1]) (by linarith [hq'.2.2])
        ((he q' hq').mono (by linarith))
  have hPc : IsPreconnected P := isPreconnected_Ici.prod isPreconnected_Icc
  have hgc : ContinuousOn (fun q => e q % (X.Z.n : ℤ)) P := fun q hq => by
    refine (tendsto_const_nhds (x := e q % (X.Z.n : ℤ))).congr' ?_
    filter_upwards [hloc q hq] with q' h
    exact Int.modEq_iff_dvd.2 h
  have hq₀ : ((K * X.U, a) : ℝ × ℝ) ∈ P := ⟨mem_Ici.2 le_rfl, le_rfl, hab⟩
  refine ⟨e (K * X.U, a), fun J hJ t ht => ?_⟩
  have hq : ((J, t) : ℝ × ℝ) ∈ P := ⟨hJ, ht⟩
  have h4 := (hPc.image _ hgc).subsingleton (Set.mem_image_of_mem _ hq₀) (Set.mem_image_of_mem _ hq)
  have h5 : (X.Z.n : ℤ) ∣ e (K * X.U, a) - e (J, t) := Int.modEq_iff_dvd.1 (h4.symm)
  exact ((he _ hq).mono (by linarith)).congr h5 (by simp)

/-- **Proposition 17.9(d)**, the images of a ray: `f^l`, `0 ≤ l ≤ n`, takes a ray with the edge
`(w_i, w_{i+h})` to a ray with the edge
`(w_{i+l}, w_{i+l+h})`. -/
lemma rotate (hC : 0 < C) (hS : Schottky) (𝓒 : Set (Sat C Λ)) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ ε₀, ε₀ ≤ 1 → ε₀ ≤ a / 2 → ∀ j i, ∀ l ≤ x.1.Z.n,
        x.1.AtMid x.2 t ε₀ j i →
      x.1.AtMid x.2 (t - l / (x.1.Z.n * x.2)) (ε₀ + 2 * ε) (j + l) (i + l) := by
  have hpi := Real.pi_gt_three
  obtain ⟨d, hd, H⟩ := par_near (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a) (ε := ε)
      (by linarith) hε
  obtain ⟨B, hB, HB⟩ := X₀_bound (a := a / 2) (b := b + a) (B := 2 * π) (by linarith)
      (by positivity)
  set e := min 1 (d / 3)
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : 3 * e ≤ d := by linarith [min_le_right 1 (d / 3)]
  have hcut := (H.and (par_close (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a) (by linarith)
      he 1)).and
    (prop_15_5_a (C := C) (Λ := Λ) hC hS (A := B + 1) (ε := e) (by linarith) he)
  obtain ⟨N, J₀, h1, Hc⟩ := real_cutoff hcut
  have hcut' := sat_of_real (𝓒 := 𝓒) (p := fun Z J => N ≤ Z.k ∧ J₀ ≤ J) ⟨N, J₀, h1,
      fun Z hk J hJ => ⟨hk, hJ⟩⟩
  filter_upwards [hcut', sat_s, sat_J 1, sat_J (1 / ε)] with x hx hs hJ1 hJε t ht ε₀ hε₀ hε₀a j i
      l hl hnear
  obtain ⟨X, J⟩ := x
  simp only at hx hs hJ1 hJε hl hnear ⊢
  have hJ0 : 0 < J := by linarith
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  obtain ⟨hsame, ω, h2, h3⟩ := hnear
  have hre : ω.re ∈ Icc 0 (2 * π) := by
    have := abs_le.1 ((abs_re_le_norm _).trans h2)
    have e : (ω - (π + t * I)).re = ω.re - π := by simp
    rw [e] at this; constructor <;> linarith
  have him : ω.im ∈ Icc (a / 2) (b + a) := by
    have := abs_le.1 ((abs_im_le_norm _).trans h2)
    have e : (ω - (π + t * I)).im = ω.im - t := by simp
    rw [e] at this; have := ht.1; have := ht.2; constructor <;> linarith
  have hre' : |ω.re| ≤ 2 * π * (1 : ℕ) := by rw [abs_of_nonneg hre.1]; simpa using hre.2
  obtain ⟨⟨-, c1⟩, r1⟩ := Hc X.Z hx.1 J hx.2 i
  obtain ⟨⟨n2, c2⟩, -⟩ := Hc X.Z hx.1 J hx.2 (i + l)
  have c1 := c1.1 ω hre' him
  have c2 := c2.1 ω hre' him
  simp only at c1 c2 n2 r1
  set y := X.Z.chart i (sJ J) (X.Z.par i (sJ J) ω)
  have hy : ‖y‖ ≤ B + 1 := by
    have := norm_add_le (y - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [HB ω him.1 him.2 (by simpa using hre')]
  have r2 := (r1 l hl).2.2 y hy
  have e1 : X.Z.ret i l (sJ J) y = X.Z.chart (i + l) (sJ J) ((f (X.Z.c (sJ J)))^[l] (X.p J t j))
      := by
    rw [ret, of_chart hs, h3]; rfl
  have hsJ := one_add_exp_sJ hJ0
  have e2 : (f (X.Z.c (sJ J)))^[l] (X.p J t j) = X.p J (t - l / (X.Z.n * J)) (j + l) := by
    have := X.R.iter j (X.Z.n * t * J) hs hsJ.2 l
    rw [hsJ.1] at this
    rw [Sat.p, this, Sat.p]; congr 1; field_simp
  rw [e1, e2] at r2
  obtain ⟨ω', h4, h5⟩ := n2 ω hre him (X.p J (t - l / (X.Z.n * J)) (j + l)) (by
    have t1 := norm_add₃_le (a := X.Z.chart (i + l) (sJ J) (X.p J (t - l / (X.Z.n * J)) (j + l))
        - y) (b := y - X₀ ω)
      (c := X₀ ω - X.Z.chart (i + l) (sJ J) (X.Z.par (i + l) (sJ J) ω))
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (X₀ ω)] at t1
    linarith)
  refine ⟨?_, ω', ?_, h4.symm⟩
  · obtain ⟨m, hm⟩ := hsame
    exact ⟨m, by rw [show i + l - (j + l + m * X.Z.h) = i - (j + m * X.Z.h) by ring]; exact hm⟩
  · have e3 : ω' - (π + (t - l / (X.Z.n * J) : ℝ) * I) = (ω' - ω) + (ω - (π + t * I))
      + ((l / (X.Z.n * J) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e3]
    refine (norm_add₃_le).trans ?_
    have : ‖((l / (X.Z.n * J) : ℝ) : ℂ) * I‖ ≤ ε := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity),
          div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hJε
      have h6 : (l : ℝ) ≤ X.Z.n := by exact_mod_cast hl
      nlinarith
    linarith

/-- the number of the edge of the ray `0`: the edge of the point at level about `1` for all large
`J` -/
noncomputable def Sat.edge (X : Sat C Λ) : ℤ := by
  classical
  exact if h : ∃ i, ∀ᶠ J in atTop, X.AtMid J 1 (1 / 4) 0 i then h.choose else 0

/-- **Proposition 17.9 (levels)**, (a), (b) and (d). The edge of the portrait ray `j` is
`(w_{e+j}, w_{e+j+h})`, with a number
`e = X.edge` that depends on the component only (it does not depend on `J`, on the interval, on `t
= s/J`, or on `ε`). For `k ≥ N`,
`J ≥ K U` and `t` in the interval, the point `w_ρ(s)`, `s = tJ`, of the ray `j` has a level within
`ε` of `t`, and it is within `ε` of the
middle at level `t` of the edge, in its chart; the edge is an edge at the vertex `α_j` of the ray.
The map `j ↦ e + j` of `ℤ/n` is a
bijection, and `f^l` adds `l` on both sides; this is (d). `N` and `K` depend on the class `𝓒`
(through the entry hypothesis), on the
interval and on `ε`, not on the component. -/
theorem prop_17_9 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {a b ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → ∀ t ∈ Icc a b, ∀ j : ℤ,
      X.Z.Same j (X.edge + j) ∧
      (∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧ X.p J t j = X.Z.par (X.edge + j) (sJ J) ω) ∧
      ‖X.Z.chart (X.edge + j) (sJ J) (X.p J t j) - X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge
          + j) (sJ J) (π + t * I))‖ ≤ ε := by
  have hpi := Real.pi_gt_three
  -- an interval that contains `1`
  set a' := min a 1
  set b' := max b 1
  have ha' : 0 < a' := lt_min ha one_pos
  have ha1 : a' ≤ 1 := min_le_right _ _
  have hb1 : 1 ≤ b' := le_max_right _ _
  -- the constant of the chart distance
  set L := 1 / (1 - Real.exp (-(a' / 2))) + 1
  have hL : 0 < 1 - Real.exp (-(a' / 2)) := by
    have : Real.exp (-(a' / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hL1 : 1 ≤ L := by simp only [L]; linarith [one_div_pos.2 hL]
  set η := min (ε / L) (a' / 16)
  have hη : 0 < η := by positivity
  have hη1 : L * η ≤ ε := by
    have := min_le_left (ε / L) (a' / 16); rw [le_div_iff₀ (by linarith)] at this; linarith
  have hη1' : η ≤ ε := by nlinarith
  have hη2 : 16 * η ≤ a' := by linarith [min_le_right (ε / L) (a' / 16)]
  obtain ⟨N₁, K₁, H1⟩ := edge_const hC hS hE (a := a' / 2) (b := b') (by linarith) hη
  obtain ⟨N₂, K₂, H2⟩ := eventually_sat.1 ((rotate hC hS 𝓒 (a := a') (b := b') ha' hη).and
    ((sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a' / 8) (c := a' / 4) (b :=
        b' + 1) (by linarith) (by linarith)
      (by linarith))).and ((sat_J (2 / a')).and (sat_J 1))))
  have hcl := real_cutoff (par_close (C := C) (Λ := Λ) hC hS (a := a' / 2) (b := b' + 1) (ε := 1)
      (by linarith) one_pos 1)
  obtain ⟨N₃, K₃, H3⟩ := eventually_sat.1 (sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ i : ℤ, _) hcl)
  refine ⟨max N₁ (max N₂ N₃), max K₁ (max K₂ K₃), fun X hX hk J hJ t ht j => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 ≤ X.U := by linarith
  have q1 : K₁ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0).trans hJ
  have q2 : K₂ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _
      _)) hU0).trans hJ
  have q3 : K₃ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _
      _)) hU0).trans hJ
  have H1 := H1 X hX hk.1
  obtain ⟨hrot, G, hJa, hJ1⟩ := H2 X hX hk.2.1 J q2
  simp only at hrot G hJa hJ1
  have hJ0 : 0 < J := by linarith
  have ht' : t ∈ Icc a' b' := ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_left _ _)⟩
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  -- the edge of the ray `0`
  obtain ⟨i₀, hi₀⟩ := H1 0
  have hedge : (X.Z.n : ℤ) ∣ X.edge - i₀ := by
    have hex : ∃ i, ∀ᶠ J in atTop, X.AtMid J 1 (1 / 4) 0 i := ⟨i₀, by
      filter_upwards [eventually_ge_atTop (K₁ * X.U)] with J' hJ'
      exact (hi₀ J' hJ' 1 ⟨by linarith, hb1⟩).mono (by linarith)⟩
    have h4 : X.edge = hex.choose := by unfold Sat.edge; exact dite_eq_left hex
    have h5 := hex.choose_spec
    rw [← h4] at h5
    obtain ⟨J', h6, h7, h8⟩ := (h5.and ((eventually_ge_atTop (K₁ * X.U)).and (eventually_ge_atTop
        (K₂ * X.U)))).exists
    have G' := (H2 X hX hk.2.1 J' h8).2.1
    simp only at G'
    exact ((hi₀ J' h7 1 ⟨by linarith, hb1⟩).mono (by linarith)).unique G' (by norm_num)
        (by linarith) (by linarith) h6
  -- the edge of the ray `j`
  obtain ⟨l, hl, hd⟩ := exists_phase X.Z j 0
  rw [zero_add] at hd
  obtain ⟨i₁, hi₁⟩ := H1 l
  have h4 := hrot 1 ⟨ha1, hb1⟩ η (by linarith) (by linarith) 0 i₀ l hl.le (hi₀ J q1 1 ⟨by
      linarith, hb1⟩)
  rw [zero_add] at h4
  have hlJ : (l : ℝ) / (X.Z.n * J) ≤ a' / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha'] at hJa
    have h6 : (l : ℝ) ≤ X.Z.n := by exact_mod_cast hl.le
    nlinarith
  have hlJ0 : 0 ≤ (l : ℝ) / (X.Z.n * J) := by positivity
  have h5 := hi₁ J q1 (1 - l / (X.Z.n * J)) ⟨by linarith, by linarith⟩
  have h6 := (h5.mono (by linarith)).unique G (by linarith) (by linarith) (by linarith) h4
  have h7 : (X.Z.n : ℤ) ∣ X.edge + j - i₁ := by
    rw [show X.edge + j - i₁ = (X.edge - i₀) + (j - l) + (i₀ + l - i₁) by ring]
    exact (hedge.add hd).add h6
  have h8 := (hi₁ J q1 t ⟨by linarith [ht'.1], ht'.2⟩).congr h7 hd
  obtain ⟨h9, ω, h10, h11⟩ := h8
  refine ⟨h9, ⟨ω, h10.trans hη1', h11⟩, ?_⟩
  -- the distance in the chart
  have hre := abs_le.1 ((abs_re_le_norm _).trans h10)
  have him := abs_le.1 ((abs_im_le_norm _).trans h10)
  have e1 : (ω - (π + t * I)).re = ω.re - π := by simp
  have e2 : (ω - (π + t * I)).im = ω.im - t := by simp
  rw [e1] at hre; rw [e2] at him
  have e3 : ((π : ℂ) + t * I).im = t := by simp
  have e4 : ((π : ℂ) + t * I).re = π := by simp
  have c1 := (H3 X hX hk.2.2 J q3 (X.edge + j)).2 ω (π + t * I)
      (by rw [abs_le]; push_cast; constructor <;> linarith)
    (by rw [e4, abs_le]; push_cast; constructor <;> linarith) ⟨by linarith [ht'.1],
        by linarith [ht'.2]⟩
    (by rw [e3]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
  simp only at c1
  have c2 := X₀_lip (a := a' / 2) (by linarith) (ω := ω) (ω' := π + t * I) (by linarith [ht'.1])
      (by rw [e3]; linarith [ht'.1])
  rw [h11]
  set u := X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge + j) (sJ J) ω)
  set v := X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge + j) (sJ J) (π + t * I))
  have c3 := norm_add_le ((u - X₀ ω) - (v - X₀ (π + t * I))) (X₀ ω - X₀ (π + t * I))
  rw [show (u - X₀ ω) - (v - X₀ (π + t * I)) + (X₀ ω - X₀ (π + t * I)) = u - v by ring] at c3
  calc _ ≤ _ := c3
    _ ≤ L * ‖ω - (π + t * I)‖ := by simp only [L]; linarith
    _ ≤ L * η := by gcongr
    _ ≤ ε := hη1

/-- the middles have real part `1/2` -/
lemma X₀_mid_re {t : ℝ} (ht : 0 < t) : (X₀ (π + t * I)).re = 1 / 2 := by
  have hpi := Real.pi_pos
  have h1 : 1 + exp (I * (π + t * I)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [show I * (π + t * I) = π * I + (-t : ℝ) by push_cast; linear_combination (t : ℂ) * I_sq,
        exp_add, exp_pi_mul_I, ← ofReal_exp]
    push_cast; ring
  have h2 : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have h3 : X₀ (π + t * I) = ((1 / 2 : ℝ) : ℂ) + (((t + Real.log (1 - Real.exp (-t))) / (2 * π)
      : ℝ) : ℂ) * I := by
    rw [X₀, h1, ← ofReal_log h2]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast; field_simp; ring
  rw [h3, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **Proposition 17.9(c)**: the disks of radius `1/8` about the middles of different edges at
levels in the interval, each in the chart of
its edge, are disjoint. (The levels may be different.) -/
theorem prop_17_9_c (hC : 0 < C) (hS : Schottky) {a b : ℝ} (ha : 0 < a) : ∃ (N : ℕ) (J₀ : ℝ),
    1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k →
    ∀ J, J₀ ≤ J → ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ i i' : ℤ, ¬ (Z.n : ℤ) ∣ i' - i →
      Disjoint {z | ‖Z.chart i (sJ J) z - Z.chart i (sJ J) (Z.par i (sJ J) (π + t * I))‖ ≤ 1 / 8}
        {z | ‖Z.chart i' (sJ J) z - Z.chart i' (sJ J) (Z.par i' (sJ J) (π + t' * I))‖ ≤ 1 / 8} := by
  have hpi := Real.pi_gt_three
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  set e := 1 / (16 * (K + 3))
  have he : 0 < e := by positivity
  have he1 : e * (K + 3) = 1 / 16 := by simp only [e]; field_simp
  have hev : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(⌈2 * (K + 3) + 1⌉₊ : ℤ)) ⌈2 * (K + 3) + 1⌉₊,
      ‖x.1.pos x.2.2 m x.2.1 - (m : ℂ)‖ < e ∧
      ‖x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1 - 1‖ < e := by
    refine (Filter.eventually_all_finset _).2 fun m _ => ?_
    filter_upwards [Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) e he,
      Metric.tendsto_nhds.1 (ratio_int (C := C) (Λ := Λ) hC hS m) e he] with x h1 h2
    rw [dist_eq_norm_sub] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (((prop_15_6_c (C := C) (Λ := Λ) hC hS (A := K + 3)
      (by linarith)).and hev).and
    ((par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha he 1).and (lim_s Λ)))
  refine ⟨N, J₀, h1, fun Z hk J hJ t ht t' ht' i i' hii => ?_⟩
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_ofPred_eq] at hz hz'
  obtain ⟨⟨hc, hm⟩, hcl, hs⟩ := H Z hk J hJ i
  have hcl' := (H Z hk J hJ i').2.1.1
  simp only at hc hm hs hcl hcl'
  have hre : ∀ t : ℝ, ((π : ℂ) + t * I).re = π := fun t => by simp
  have him : ∀ t : ℝ, ((π : ℂ) + t * I).im = t := fun t => by simp
  have hr : ∀ t : ℝ, |((π : ℂ) + t * I).re| ≤ 2 * π * (1 : ℕ) := fun t => by
    rw [hre, abs_of_pos (by linarith)]; push_cast; linarith
  have b1 := hcl.1 (π + t * I) (hr t) (by rw [him]; exact ht)
  have b2 := hcl' (π + t' * I) (hr t') (by rw [him]; exact ht')
  have b3 : ‖X₀ (π + t * I)‖ ≤ K := HK _ (by rw [him]; exact ht.1) (by rw [him]; exact ht.2)
      (by simpa using hr t)
  have b4 : ‖X₀ (π + t' * I)‖ ≤ K := HK _ (by rw [him]; exact ht'.1) (by rw [him]; exact ht'.2)
      (by simpa using hr t')
  set x := Z.chart i (sJ J) z
  set x' := Z.chart i' (sJ J) z
  have d1 : ‖x - X₀ (π + t * I)‖ ≤ 1 / 8 + e := by
    have := norm_sub_le_norm_sub_add_norm_sub x (Z.chart i (sJ J) (Z.par i (sJ J) (π + t * I)))
        (X₀ (π + t * I)); linarith
  have d2 : ‖x' - X₀ (π + t' * I)‖ ≤ 1 / 8 + e := by
    have := norm_sub_le_norm_sub_add_norm_sub x' (Z.chart i' (sJ J) (Z.par i' (sJ J)
        (π + t' * I))) (X₀ (π + t' * I)); linarith
  have he2 : e ≤ 1 / 48 := by nlinarith
  have d3 : ‖x‖ < K + 3 := by have := norm_add_le (x - X₀ (π + t * I)) (X₀ (π + t * I)); rw
      [sub_add_cancel] at this; linarith
  have d4 : ‖x'‖ < K + 3 := by have := norm_add_le (x' - X₀ (π + t' * I)) (X₀ (π + t' * I)); rw
      [sub_add_cancel] at this; linarith
  have hδ : 0 < ‖Z.δ i (sJ J)‖ := norm_pos_iff.2 (δ_ne hs i)
  have hδ' : 0 < ‖Z.δ i' (sJ J)‖ := norm_pos_iff.2 (δ_ne hs i')
  have e1 := of_chart (Z := Z) hs i z
  have e2 := of_chart (Z := Z) hs i' z
  obtain ⟨m, hm1, hm2⟩ := hc i' (by
    have e3 : Z.w i' (sJ J) - Z.w i (sJ J) = Z.δ i (sJ J) * x - Z.δ i' (sJ J) * x' :=
        by linear_combination e2 - e1
    rw [e3]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, mul_comm (K + 3), mul_comm (K + 3)]
    exact add_lt_add (mul_lt_mul_of_pos_left d3 hδ) (mul_lt_mul_of_pos_left d4 hδ'))
  have hm3 : m ∈ Finset.Icc (-(⌈2 * (K + 3) + 1⌉₊ : ℤ)) ⌈2 * (K + 3) + 1⌉₊ := by
    rw [Finset.mem_Icc, ← abs_le]
    have := hm1.trans (Nat.le_ceil _)
    exact_mod_cast this
  obtain ⟨p1, p2⟩ := hm m hm3
  rw [← δ_congr hm2] at p2
  rw [pos, ← w_congr hm2] at p1
  have h0 := δ_ne (Z := Z) hs i
  set q := (Z.w i' (sJ J) - Z.w i (sJ J)) / Z.δ i (sJ J)
  set ρ := Z.δ i' (sJ J) / Z.δ i (sJ J)
  have e3 : x = q + ρ * x' := by
    simp only [q, ρ]; field_simp; linear_combination e1 - e2
  have e4 : (m : ℂ) = (x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I)) - (q - m) - (ρ - 1)
      * x' + (X₀ (π + t * I) - X₀ (π + t' * I)) := by
    rw [e3]; ring
  have e5 := congrArg re e4
  rw [add_re, sub_re (X₀ _), X₀_mid_re (ha.trans_le ht.1), X₀_mid_re (ha.trans_le ht'.1),
      sub_self, add_zero, intCast_re] at e5
  have e6 : ‖(ρ - 1) * x'‖ ≤ 1 / 16 := by
    rw [norm_mul, ← he1]; gcongr
  have e7 : |(m : ℝ)| < 1 := by
    rw [e5]
    refine (abs_re_le_norm _).trans_lt ?_
    have t1 := norm_sub_le ((x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I)) - (q - m)) ((ρ - 1) * x')
    have t2 := norm_sub_le ((x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I))) (q - m)
    have t3 := norm_sub_le (x - X₀ (π + t * I)) (x' - X₀ (π + t' * I))
    linarith
  have e8 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast e7
    rw [abs_lt] at this; omega
  rw [e8] at hm2
  exact hii (by simpa using hm2)

end Cyc
end MLC.Near

namespace MLC.Near
open MLC.Moving (Based Motion Slodkowski dD)

/-! ## Section 17.3: chains of disks and their lifts -/

/-- one step of a chain: a disk without points of the complement of `Y` lifts, and by Schwarz's
lemma the lifts of its center and of a
point at an eighth of the radius are at hyperbolic distance at most `1`. `l` is a logarithm of `ϖ
- w₀`. -/
lemma step_lift {Y : Set ℂ} {α : ℂ} {ϖ l : ℂ → ℂ} (B : Based Y α ϖ) {w₀ : ℂ} (hw₀ : w₀ ∉ Y)
    (hl : ContinuousOn l (ball 0 1))
    (hle : ∀ v ∈ ball (0 : ℂ) 1, exp (l v) = (ϖ v - w₀) / (ϖ 0 - w₀)) {v z' : ℂ} (hv : ‖v‖ < 1)
    (h : ∀ w ∉ Y, 8 * ‖z' - ϖ v‖ ≤ ‖w - ϖ v‖) :
    ∃ v', ‖v'‖ < 1 ∧ ϖ v' = z' ∧ dD v' v ≤ 1 ∧ l v' - l v = log ((z' - w₀) / (ϖ v - w₀)) := by
  have hv' : v ∈ ball (0 : ℂ) 1 := by simpa using hv
  have hne : ∀ x ∈ Y, x - w₀ ≠ 0 := fun x hx h0 => hw₀ (sub_eq_zero.1 h0 ▸ hx)
  have hvY := B.maps v hv'
  rcases eq_or_ne z' (ϖ v) with rfl | hz
  · exact ⟨v, hv, rfl, by rw [Moving.dD_self]; exact zero_le_one, by rw [sub_self,
      div_self (hne _ hvY), log_one]⟩
  set z := ϖ v
  set r := 8 * ‖z' - z‖
  have hr : 0 < r := by have := norm_pos_iff.2 (sub_ne_zero.2 hz); positivity
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hgY : ∀ t ∈ ball (0 : ℂ) 1, z + r * t ∈ Y := fun t ht => by
    by_contra hcon
    have h1 := h _ hcon
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at h1
    rw [mem_ball_zero_iff] at ht
    nlinarith
  obtain ⟨F, h1, h2, h3, h4⟩ := B.lift isOpen_ball (convex_ball (0 : ℂ) 1) (g := fun t : ℂ => z +
      r * t) (by fun_prop) hgY
    (Moving.zero_D) hv' (by simp [z])
  have hFd : DifferentiableOn ℂ F (ball 0 1) := Moving.hol_of_comp isOpen_ball h1 (q := ϖ) (g :=
      fun t : ℂ => z + r * t) (by fun_prop)
    (fun t ht => ⟨_, B.deriv_ne (h2 t ht), B.hasDerivAt (h2 t ht)⟩) h3
  have hFm : ∀ t : ℂ, ‖t‖ < 1 → ‖F t‖ < 1 := fun t ht => by simpa using h2 t (by simpa using ht)
  set t₀ := (z' - z) / r
  have ht₀ : ‖t₀‖ = 1 / 8 := by
    simp only [t₀]; rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]; simp only [r]
    have := norm_pos_iff.2 (sub_ne_zero.2 hz); field_simp
  have ht₀' : t₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, ht₀]; norm_num
  have ez : z + r * t₀ = z' := by simp only [t₀]; field_simp; ring
  refine ⟨F t₀, hFm _ (by simpa using ht₀'), by rw [h3 _ ht₀', ez], ?_, ?_⟩
  · have h5 := Moving.dD_pick hFd hFm (u := t₀) (v := 0) (by simpa using ht₀') (by simp)
    rw [h4] at h5
    refine h5.trans ?_
    rw [Moving.dD_zero, Pick.E, ht₀, Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢; linarith
  · have hwr : r ≤ ‖w₀ - z‖ := h _ hw₀
    have hz0 : z - w₀ ≠ 0 := hne _ hvY
    have hslit : ∀ t ∈ ball (0 : ℂ) 1, (z + r * t - w₀) / (z - w₀) ∈ slitPlane := fun t ht => by
      have e : (z + r * t - w₀) / (z - w₀) = 1 + r * t / (z - w₀) := by field_simp; ring
      rw [e]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev z,
          div_lt_one (hr.trans_le hwr)]
      rw [mem_ball_zero_iff] at ht; nlinarith
    have hc : ContinuousOn (fun t => l (F t) - l v - log ((z + r * t - w₀) / (z - w₀))) (ball 0 1)
        := by
      refine ((hl.comp h1 h2).sub continuousOn_const).sub (ContinuousOn.clog ?_ hslit)
      fun_prop
    have hexp : ∀ t ∈ ball (0 : ℂ) 1, exp (l (F t) - l v - log ((z + r * t - w₀) / (z - w₀))) =
        1 := fun t ht => by
      have h00 := hne _ (B.maps 0 Moving.zero_D)
      have h01 := hne _ (hgY t ht)
      rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero (hslit t ht)), hle _ (h2 t ht), hle _ hv',
          h3 t ht]
      field_simp
      exact div_self hz0
    have h6 := MLC.Harnack.const_of_exp_eq_one (convex_ball (0 : ℂ) 1).isPreconnected hc hexp ht₀'
        Moving.zero_D
    simp only [h4, mul_zero, add_zero, div_self hz0, log_one, sub_self, ez] at h6
    exact sub_eq_zero.1 h6

/-- the lift of a chain of `N` steps -/
lemma chain_lift {Y : Set ℂ} {α : ℂ} {ϖ l : ℂ → ℂ} (B : Based Y α ϖ) {w₀ : ℂ} (hw₀ : w₀ ∉ Y)
    (hl : ContinuousOn l (ball 0 1))
    (hle : ∀ v ∈ ball (0 : ℂ) 1, exp (l v) = (ϖ v - w₀) / (ϖ 0 - w₀)) {z : ℕ → ℂ} {u : ℂ}
        (hu : ‖u‖ < 1) (h0 : ϖ u = z 0) (N : ℕ)
    (h : ∀ m < N, ∀ w ∉ Y, 8 * ‖z (m + 1) - z m‖ ≤ ‖w - z m‖) :
    ∃ v, ‖v‖ < 1 ∧ ϖ v = z N ∧ dD v u ≤ N ∧ l v - l u = ∑ m ∈ Finset.range N, log ((z (m + 1)
        - w₀) / (z m - w₀)) := by
  induction N with
  | zero => exact ⟨u, hu, h0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨v, h1, h2, h3, h4⟩ := ih fun m hm => h m (by omega)
    obtain ⟨v', h5, h6, h7, h8⟩ := step_lift B hw₀ hl hle h1 (z' := z (N + 1))
        (by rw [h2]; exact h N (by omega))
    refine ⟨v', h5, h6, ?_, ?_⟩
    · have := Moving.dD_tri h5 h1 hu; push_cast; linarith
    · rw [Finset.sum_range_succ, ← h4, ← h2, ← h8]; ring

/-- Schottky's theorem on the disk, along the segment `[0, μ₁]` -/
lemma Cyc.along_disk (hS : Schottky) (K : ℝ) {μ₁ : ℝ} (hμ₁ : μ₁ < 1) : ∃ S : ℝ, ∀ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ∀ μ ∈ Icc 0 μ₁, ‖g μ‖ ≤ K → ∀ ν ∈ Icc 0 μ₁,
        ‖g ν‖ ≤ S := by
  obtain ⟨S, H⟩ := Cyc.along' hS K (1 - μ₁) 1 (by linarith)
  refine ⟨S, fun g hg h01 μ hμ hgμ ν hν => H g μ ν ?_ (fun x hx => ?_) hgμ⟩
  · rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hμ.1, hμ.2,
      hν.1, hν.2]
  · have hx1 : ‖x‖ ≤ μ₁ := by
      have := (convex_closedBall (0 : ℂ) μ₁).segment_subset (x := μ) (y := ν)
        (by rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hμ.1]; exact hμ.2)
        (by rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hν.1]; exact hν.2) hx
      simpa using this
    have hsub : ball x (1 - μ₁) ⊆ ball 0 1 := fun z hz => by
      rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
      have := norm_add_le (z - x) x; rw [sub_add_cancel] at this; linarith
    exact ⟨hg.mono hsub, fun z hz => h01 z (hsub hz)⟩

/-- Schottky's theorem backwards: a function on the disk without the values `0` and `1` that is
small at one point of `[0, μ₁]` is
small on `[0, μ₁]`. -/
lemma schottky_small (hS : Schottky) {μ₁ ε' : ℝ} (hμ₁ : μ₁ < 1) (hε' : 0 < ε') : ∃ ε > 0,
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ∀ μ ∈ Icc 0 μ₁, ‖g μ‖ ≤ ε → ∀ ν ∈ Icc 0 μ₁,
        ‖g ν‖ ≤ ε' := by
  obtain ⟨S, H⟩ := Cyc.along_disk hS (1 / ε') hμ₁
  refine ⟨1 / (|S| + 2), by positivity, fun g hg h01 μ hμ hgμ ν hν => ?_⟩
  by_contra hcon
  push Not at hcon
  have hball : ∀ ν ∈ Icc (0 : ℝ) μ₁, ((ν : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun ν hν => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hν.1]; linarith [hν.2]
  have h1 := H (fun z => (g z)⁻¹) (hg.inv fun z hz => (h01 z hz).1) (fun z hz => ⟨inv_ne_zero (h01
      z hz).1, fun h =>
    (h01 z hz).2 (inv_eq_one.1 h)⟩) ν hν (by rw [norm_inv, one_div]; exact inv_anti₀ hε' hcon.le)
        μ hμ
  have h2 : 0 < ‖g μ‖ := norm_pos_iff.2 (h01 _ (hball μ hμ)).1
  rw [norm_inv, inv_le_comm₀ h2 (by
    have : 0 < ‖g μ‖⁻¹ := inv_pos.2 h2
    linarith)] at h1
  have h3 : 0 < S := by
    by_contra h; push Not at h
    have : S⁻¹ ≤ 0 := inv_nonpos.2 h
    have h4 : ‖g μ‖⁻¹ ≤ S := by
      have := H (fun z => (g z)⁻¹) (hg.inv fun z hz => (h01 z hz).1) (fun z hz => ⟨inv_ne_zero
          (h01 z hz).1, fun h =>
        (h01 z hz).2 (inv_eq_one.1 h)⟩) ν hν (by
        rw [norm_inv, one_div]
        exact inv_anti₀ hε' hcon.le) μ hμ
      rwa [norm_inv] at this
    linarith [inv_pos.2 h2]
  have h4 : 1 / (|S| + 2) < S⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ h3 (by linarith [le_abs_self S])
  linarith

end MLC.Near

namespace MLC.Near
open MLC.Moving (Based Motion Slodkowski dD)

/-! ## Loops, [Jas26b, Lemma 17.5], and their transport to the center -/

/-- one of the circles about `0`, `1`, `2` through a point that is not an integer passes through
no integer -/
lemma circle_free {x : ℂ} (hx : ∀ m : ℤ, x ≠ m) : ∃ m ∈ ({0, 1, 2} : Finset ℤ), ∀ q : ℤ,
    ‖x - m‖ ≠ |(q : ℝ)| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q₀, h0⟩ := hcon 0 (by simp)
  obtain ⟨q₁, h1⟩ := hcon 1 (by simp)
  obtain ⟨q₂, h2⟩ := hcon 2 (by simp)
  have s0 : ‖x - (0 : ℤ)‖ ^ 2 = x.re ^ 2 + x.im ^ 2 :=
    by rw [Complex.sq_norm, normSq_apply]; simp; ring
  have s1 : ‖x - (1 : ℤ)‖ ^ 2 = (x.re - 1) ^ 2 + x.im ^ 2 :=
    by rw [Complex.sq_norm, normSq_apply]; simp; ring
  have s2 : ‖x - (2 : ℤ)‖ ^ 2 = (x.re - 2) ^ 2 + x.im ^ 2 :=
    by rw [Complex.sq_norm, normSq_apply]; simp; ring
  by_cases him : x.im = 0
  · have h3 : |x.re| = |(q₀ : ℝ)| := by
      rw [← h0, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), s0, him, sq_abs]; ring
    rcases abs_eq_abs.1 h3 with h | h
    · exact hx q₀ (Complex.ext (by simpa using h) (by simpa using him))
    · exact hx (-q₀) (Complex.ext (by simpa using h) (by simpa using him))
  · have hpos : 0 < x.im ^ 2 := by positivity
    -- consecutive radii are integers at distance less than `1`
    have key : ∀ (p q : ℤ) (A B t : ℝ), 0 ≤ A → 0 ≤ B → A = |(p : ℝ)| → B = |(q : ℝ)| → A ^ 2 =
        t ^ 2 + x.im ^ 2 →
        B ^ 2 = (t - 1) ^ 2 + x.im ^ 2 → A = B := by
      intro p q A B t hA hB hp hq hA2 hB2
      have h3 : A < B + 1 := by
        by_contra h; push Not at h
        have h4 : (B + 1) ^ 2 ≤ A ^ 2 := by gcongr
        have h5 : B ≤ t - 1 := by nlinarith
        nlinarith
      have h4 : B < A + 1 := by
        by_contra h; push Not at h
        have h4 : (A + 1) ^ 2 ≤ B ^ 2 := by gcongr
        have h5 : A ≤ -t := by nlinarith
        nlinarith
      rw [hp, hq, ← Int.cast_abs, ← Int.cast_abs] at h3 h4 ⊢
      have h3' : |p| < |q| + 1 := by exact_mod_cast h3
      have h4' : |q| < |p| + 1 := by exact_mod_cast h4
      have : |p| = |q| := by omega
      rw [this]
    have e1 := key q₀ q₁ _ _ x.re (norm_nonneg _) (norm_nonneg _) h0 h1 s0 s1
    have e2 := key q₁ q₂ _ _ (x.re - 1) (norm_nonneg _) (norm_nonneg _) h1 h2 s1 (by rw [s2]; ring)
    rw [e1, s1] at s0
    rw [e2, s2] at s1
    nlinarith

/-- on a compact set without integers the circle can be taken at a fixed distance from the
integers -/
lemma circle_unif {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ x ∈ K, ∀ m : ℤ, x ≠ m) : ∃ η > 0,
    ∀ x ∈ K, ∃ m ∈ ({0, 1, 2} : Finset ℤ),
    ∀ q : ℤ, η ≤ |‖x - m‖ - abs (q : ℝ)| := by
  set T : Set ℝ := range (fun q : ℤ => |(q : ℝ)|)
  have hT : IsClosed T := by
    have : T = (Int.cast : ℤ → ℝ) '' {q | 0 ≤ q} := by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨|q|, abs_nonneg q, by simp⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, abs_of_nonneg (by exact_mod_cast hq)⟩
    rw [this]; exact Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have hTne : T.Nonempty := ⟨_, 0, rfl⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  set g : ℂ → ℝ := fun x => max (infDist ‖x - (0 : ℤ)‖ T) (max (infDist ‖x - (1 : ℤ)‖ T)
      (infDist ‖x - (2 : ℤ)‖ T))
  have hg : Continuous g := by
    have : ∀ m : ℤ, Continuous fun x : ℂ => infDist ‖x - m‖ T := fun m => (continuous_infDist_pt
        T).comp (by fun_prop)
    exact (this 0).max ((this 1).max (this 2))
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  have hpos : 0 < g x₀ := by
    obtain ⟨m, hm, h⟩ := circle_free (hK0 x₀ hx₀)
    have h1 : 0 < infDist ‖x₀ - m‖ T := (hT.notMem_iff_infDist_pos hTne).1 fun ⟨q, hq⟩
        => h q hq.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact h1.trans_le (le_max_left _ _)
    · exact h1.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    · exact h1.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨g x₀, hpos, fun x hx => ?_⟩
  have h1 : g x₀ ≤ g x := hmin hx
  have h2 : ∀ m : ℤ, g x₀ ≤ infDist ‖x - m‖ T → ∀ q : ℤ, g x₀ ≤ |‖x - m‖ - abs (q : ℝ)| :=
      fun m hm q => by
    refine hm.trans ?_
    have := infDist_le_dist_of_mem (x := ‖x - m‖) (show |(q : ℝ)| ∈ T from ⟨q, rfl⟩)
    rwa [Real.dist_eq] at this
  rcases le_max_iff.1 h1 with h | h
  · exact ⟨0, by simp, h2 0 h⟩
  · rcases le_max_iff.1 h with h | h
    · exact ⟨1, by simp, h2 1 h⟩
    · exact ⟨2, by simp, h2 2 h⟩

namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-- **Lemma 17.5 (short loops)**, as a statement about circles: through every point of the collar
there is a circle about a point of
`W`, of radius at most `R` in units of the edge, that has distance at least `η` from `W`, in the
same units. (This is the loop
of bounded hyperbolic length of the paper; the hyperbolic length is not needed.) -/
lemma loops (hC : 0 < C) (hS : Schottky) (ha : 0 < a) : ∃ η > 0, ∃ R > 0, ∀ᶠ x in lim C Λ,
    ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∃ i' : ℤ,
      ‖x.1.par x.2.2 x.2.1 ω - x.1.w i' x.2.1‖ ≤ R * ‖x.1.δ x.2.2 x.2.1‖ ∧
      ∀ j : ℤ, η * ‖x.1.δ x.2.2 x.2.1‖ ≤ |‖x.1.w j x.2.1 - x.1.w i' x.2.1‖ - ‖x.1.par x.2.2 x.2.1
          ω - x.1.w i' x.2.1‖| := by
  have hpi := Real.pi_pos
  -- the uncorrected arcs
  set K₀ : Set ℂ := X₀ '' (Icc 0 (2 * π) ×ℂ Icc a b)
  have hK₀ : IsCompact K₀ := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn fun ω hω => ?_
    exact (hasDerivAt_X₀ (ha.trans_le (mem_reProdIm.1 hω).2.1)).continuousAt.continuousWithinAt
  have hK₀i : ∀ x ∈ K₀, ∀ m : ℤ, x ≠ m := by
    rintro _ ⟨ω, hω, rfl⟩ m h
    have h1 : 0 < ω.im := ha.trans_le (mem_reProdIm.1 hω).2.1
    have h2 := norm_E_X₀ h1
    have h3 : E (X₀ ω) = 0 := by
      rw [h, E, exp_neg, sub_eq_zero, eq_comm, inv_eq_one, exp_eq_one_iff]; exact ⟨m, by ring⟩
    rw [h3, norm_zero] at h2
    exact (Real.exp_pos _).ne h2
  obtain ⟨η₀, hη₀, H⟩ := circle_unif hK₀ hK₀i
  obtain ⟨B, hB, HB⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  set η := min 1 (η₀ / 5)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : 5 * η ≤ η₀ := by linarith [min_le_right 1 (η₀ / 5)]
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℝ, B + 9 < A ∧ ∀ m : ℕ, A ≠ m := by
    refine ⟨⌈B + 9⌉₊ + 1 / 2, by linarith [Nat.le_ceil (B + 9)], fun m hm => ?_⟩
    have h1 : (2 * ⌈B + 9⌉₊ + 1 : ℝ) = 2 * m := by linarith
    have h2 : 2 * ⌈B + 9⌉₊ + 1 = 2 * m := by exact_mod_cast h1
    omega
  have hpos : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊, ‖x.1.pos x.2.2 m x.2.1 - (m :
      ℂ)‖ < η :=
    (Filter.eventually_all_finset _).2 fun m _ => by
      filter_upwards [Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) η hη] with x h1
      rwa [dist_eq_norm_sub] at h1
  refine ⟨η, hη, B + 4, by linarith, ?_⟩
  filter_upwards [hpos, mem_disk (C := C) (Λ := Λ) hC hS (A := A) (by linarith) hA2,
    par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hη 1, lim_s Λ] with x h1 h2 h3 hs ω hre
        him
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs ⊢
  obtain ⟨m, hm, h4⟩ := H (X₀ ω) ⟨ω, mem_reProdIm.2 ⟨hre, him⟩, rfl⟩
  have hδ : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hs i)
  have hAc : (9 : ℤ) ≤ ⌈A⌉₊ := by
    have : (9 : ℝ) ≤ ⌈A⌉₊ := by linarith [Nat.le_ceil A]
    exact_mod_cast this
  have hm' : m ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊ ∧ |(m : ℝ)| ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Icc]
    rcases hm with rfl | rfl | rfl
    · exact ⟨by constructor <;> omega, by simp⟩
    · exact ⟨by constructor <;> omega, by norm_num⟩
    · exact ⟨by constructor <;> omega, by norm_num⟩
  have hreg : |ω.re| ≤ 2 * π * (1 : ℕ) := by rw [abs_of_nonneg hre.1]; simpa using hre.2
  have h5 := h3.1 ω hreg him
  have h6 := h1 m hm'.1
  have h7 := HB ω him.1 him.2 (by simpa using hreg)
  set p := Z.par i s ω
  set y := Z.chart i s p
  -- the radius
  have e1 : p - Z.w (i + m * Z.h) s = Z.δ i s * (y - Z.pos i m s) := by
    have := of_chart (Z := Z) hs i p
    rw [← pos_spec hs i m, ← this]; ring
  have r1 : |‖y - Z.pos i m s‖ - ‖X₀ ω - m‖| ≤ 2 * η := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : y - Z.pos i m s - (X₀ ω - m) = (y - X₀ ω) - (Z.pos i m s - m) := by ring
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have r2 : ‖X₀ ω - m‖ ≤ B + 2 := (norm_sub_le _ _).trans (by
    rw [show ‖(m : ℂ)‖ = |(m : ℝ)| by rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]];
        linarith [hm'.2])
  have r3 := abs_le.1 r1
  refine ⟨i + m * Z.h, ?_, fun j => ?_⟩
  · rw [e1, norm_mul, mul_comm]; gcongr; linarith
  · rw [e1, norm_mul]
    by_cases hj : ‖Z.w j s - Z.w i s‖ < A * ‖Z.δ i s‖
    · obtain ⟨m', hm1, hm2⟩ := h2 j hj
      have hm3 : m' ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊ := by
        rw [Finset.mem_Icc, ← abs_le]
        have := hm1.le.trans (Nat.le_ceil A); exact_mod_cast this
      have h8 := h1 m' hm3
      have e2 : Z.w j s - Z.w (i + m * Z.h) s = Z.δ i s * (Z.pos i m' s - Z.pos i m s) := by
        rw [w_congr hm2, ← pos_spec hs i m, ← pos_spec hs i m']; ring
      rw [e2, norm_mul, ← mul_sub, abs_mul, abs_of_pos hδ, mul_comm]
      gcongr
      have r4 : |‖Z.pos i m' s - Z.pos i m s‖ - abs ((m' - m : ℤ) : ℝ)| ≤ 2 * η := by
        have e3 : |((m' - m : ℤ) : ℝ)| = ‖(m' : ℂ) - m‖ := by
          rw [← Real.norm_eq_abs, ← norm_real]; push_cast; rfl
        rw [e3]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        have e : Z.pos i m' s - Z.pos i m s - (m' - m) = (Z.pos i m' s - m') - (Z.pos i m s - m)
            := by ring
        rw [e]; exact (norm_sub_le _ _).trans (by linarith)
      have r5 := h4 (m' - m)
      have r6 := abs_le.1 r4
      rcases le_abs.1 r5 with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    · push Not at hj
      refine le_abs.2 (Or.inl ?_)
      have e4 : ‖Z.w (i + m * Z.h) s - Z.w i s‖ ≤ 3 * ‖Z.δ i s‖ := by
        have : Z.w (i + m * Z.h) s - Z.w i s = Z.pos i m s * Z.δ i s := by rw [pos,
            div_mul_cancel₀ _ (δ_ne hs i)]
        rw [this, norm_mul]; gcongr
        have := norm_add_le (Z.pos i m s - m) (m : ℂ)
        rw [sub_add_cancel, show ‖(m : ℂ)‖ = |(m : ℝ)| by rw [← ofReal_intCast, norm_real,
            Real.norm_eq_abs]] at this
        linarith [hm'.2]
      have e5 := norm_sub_norm_le (Z.w j s - Z.w i s) (Z.w (i + m * Z.h) s - Z.w i s)
      rw [sub_sub_sub_cancel_right] at e5
      have e6 : ‖Z.δ i s‖ * ‖y - Z.pos i m s‖ ≤ ‖Z.δ i s‖ * (B + 4) := by gcongr; linarith
      nlinarith

end Cyc

/-- **The transport of a loop to the center**; this replaces the comparison of hyperbolic
distances by quasiconformal maps in the proof
of Lemma 17.6. Let `M` be a holomorphic motion over the disk that carries the points of `W`. If at
a real `μ ≤ μ₁` the circle
about a point of `W` through `H_μ(π(u))` has a definite distance from `W`, then at the center the
loop lifts to a path from `u` to another
point over `π(u)` at hyperbolic distance at most `N`. -/
lemma transport (hS : Schottky) {μ₁ η R : ℝ} (hμ₁ : μ₁ < 1) (hη : 0 < η) (hR : 0 < R) : ∃ N : ℕ,
    ∀ (W : ℤ → ℂ → ℂ) (M : Motion)
    (α : ℂ) (ϖ : ℂ → ℂ), (∀ s ∈ ball (0 : ℂ) 1, ∀ i, M.H s (W i 0) = W i s) → Based (range fun i
        => W i 0)ᶜ α ϖ →
      ∀ μ ∈ Icc 0 μ₁, ∀ (p : ℂ) (i : ℤ) (d : ℝ), 0 < d → ‖p - W i μ‖ ≤ R * d →
        (∀ j, η * d ≤ |‖W j μ - W i μ‖ - ‖p - W i μ‖|) → ∀ u : ℂ, ‖u‖ < 1 → M.H μ (ϖ u) = p →
          ∃ v, ‖v‖ < 1 ∧ v ≠ u ∧ ϖ v = ϖ u ∧ dD v u ≤ N := by
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, Hε⟩ := schottky_small hS (μ₁ := μ₁) (ε' := 1 / 8) hμ₁ (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 8 (2 * π * R / (η * ε)))
  have hN8 : (8 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hN1 : 2 * π * R < N * (η * ε) := by
    have := (le_max_right 8 _).trans_lt hN; rwa [div_lt_iff₀ (by positivity)] at this
  refine ⟨N, fun W M α ϖ hM B μ hμ p i d hd hp hj u hu hpu => ?_⟩
  have hball : ∀ ν ∈ Icc (0 : ℝ) μ₁, ((ν : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun ν hν => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hν.1]; linarith [hν.2]
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hr : η * d ≤ ‖p - W i μ‖ := by simpa using hj i
  have hr0 : 0 < ‖p - W i μ‖ := by linarith [mul_pos hη hd]
  -- the circle
  set ζ : ℂ := exp (2 * π * I / N)
  have hζn : ‖ζ‖ = 1 := by
    simp only [ζ]; rw [show (2 * π * I / N : ℂ) = ((2 * π / N : ℝ) : ℂ) * I by push_cast; ring];
        exact norm_exp_ofReal_mul_I _
  have hζN : ζ ^ N = 1 := by simp only [ζ]; rw [← exp_natCast_mul, mul_div_cancel₀ _ hNc,
      exp_two_pi_mul_I]
  have hζ1 : ‖ζ - 1‖ ≤ 2 * π / N := by
    simp only [ζ]; rw [show (2 * π * I / N : ℂ) = I * ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hζlog : log ζ = 2 * π * I / N := by
    have e : (2 * π * I / N : ℂ) = ((2 * π / N : ℝ) : ℂ) * I := by push_cast; ring
    have h1 : 2 * π / N ≤ π := by rw [div_le_iff₀ hN0]; nlinarith
    have h2 : 0 < 2 * π / N := by positivity
    simp only [ζ]
    refine log_exp ?_ ?_ <;> rw [e] <;> simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im,
        I_re, mul_zero, add_zero] <;> linarith
  have hζne : ζ ≠ 1 := fun h => by
    rw [h, log_one, eq_comm, div_eq_zero_iff] at hζlog
    exact hζlog.elim two_pi_I_ne' hNc
  set z : ℕ → ℂ := fun l => W i μ + (p - W i μ) * ζ ^ l
  have hzn : ∀ l, ‖z l - W i μ‖ = ‖p - W i μ‖ := fun l => by
    simp only [z]; rw [add_sub_cancel_left, norm_mul, norm_pow, hζn, one_pow, mul_one]
  have hzs : ∀ l, z (l + 1) - z l = (p - W i μ) * ζ ^ l * (ζ - 1) :=
      fun l => by simp only [z]; rw [pow_succ]; ring
  have hzW : ∀ l j, η * d ≤ ‖W j μ - z l‖ := fun l j => by
    refine (hj j).trans ?_
    have := abs_norm_sub_norm_le (W j μ - W i μ) (z l - W i μ)
    rwa [hzn, sub_sub_sub_cancel_right] at this
  -- the moving points
  set Y : ℕ → ℂ → ℂ := fun l ν => M.H ν ((M.H μ).symm (z l))
  have hYd : ∀ l, DifferentiableOn ℂ (Y l) (ball 0 1) := fun l => M.hol _
  have hYμ : ∀ l, Y l μ = z l := fun l => (M.H μ).apply_symm_apply _
  have hWd : ∀ j, DifferentiableOn ℂ (W j) (ball 0 1) := fun j => (M.hol (W j 0)).congr fun s hs
      => (hM s hs j).symm
  have hYW : ∀ l j, ∀ s ∈ ball (0 : ℂ) 1, W j s - Y l s ≠ 0 := fun l j s hs h => by
    rw [sub_eq_zero, ← hM s hs j] at h
    have h1 : W j 0 = (M.H μ).symm (z l) := (M.H s).injective h
    have h2 : W j μ = z l := by rw [← hM μ (hball μ hμ) j, h1, (M.H μ).apply_symm_apply]
    have := hzW l j; rw [h2, sub_self, norm_zero] at this; linarith [mul_pos hη hd]
  have hstep : ∀ l j, ∀ ν ∈ Icc 0 μ₁, 8 * ‖Y (l + 1) ν - Y l ν‖ ≤ ‖W j ν - Y l ν‖ := by
    intro l j ν hν
    have h1 := Hε (fun s => (Y (l + 1) s - Y l s) / (W j s - Y l s)) (((hYd _).sub (hYd _)).div
        ((hWd j).sub (hYd l)) (hYW l j))
      (fun s hs => ⟨div_ne_zero (fun h => ?_) (hYW l j s hs), fun h => ?_⟩) μ hμ ?_ ν hν
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hYW l j _ (hball ν hν)))] at h1; linarith
    · have h2 : z (l + 1) = z l := (M.H μ).symm.injective ((M.H s).injective (sub_eq_zero.1 h))
      have h3 := hzs l
      rw [h2, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at h3
      rcases h3 with (h3 | h3) | h3
      · rw [h3, norm_zero] at hr0; exact lt_irrefl _ hr0
      · exact pow_ne_zero l (exp_ne_zero _) h3
      · exact hζne (sub_eq_zero.1 h3)
    · rw [div_eq_one_iff_eq (hYW l j s hs), sub_left_inj] at h
      exact hYW (l + 1) j s hs (sub_eq_zero.2 h.symm)
    · rw [hYμ, hYμ, hzs, norm_div, norm_mul, norm_mul, norm_pow, hζn, one_pow, mul_one,
        div_le_iff₀ (by linarith [hzW l j, mul_pos hη hd])]
      calc _ ≤ R * d * (2 * π / N) := by gcongr
        _ = 2 * π * R / N * d := by ring
        _ ≤ η * ε * d := by gcongr; rw [div_le_iff₀ hN0]; linarith
        _ = ε * (η * d) := by ring
        _ ≤ _ := by gcongr; exact hzW l j
  -- the winding number about `W i`
  have hYi : ∀ l, ∀ ν ∈ Icc (0 : ℝ) μ₁, Y l ν - W i ν ≠ 0 := fun l ν hν h => hYW l i _ (hball ν
      hν) (by rw [← neg_sub, h, neg_zero])
  have hslit : ∀ l, ∀ ν ∈ Icc (0 : ℝ) μ₁, (Y (l + 1) ν - W i ν) / (Y l ν - W i ν) ∈ slitPlane :=
      fun l ν hν => by
    have h1 := hYi l ν hν
    have e : (Y (l + 1) ν - W i ν) / (Y l ν - W i ν) = 1 + (Y (l + 1) ν - Y l ν) / (Y l ν - W i ν)
        := by field_simp; ring
    rw [e]
    refine mem_slitPlane_of_norm_lt_one ?_
    have h2 := hstep l i ν hν
    rw [norm_sub_rev (W i _)] at h2
    have h3 := norm_pos_iff.2 h1
    rw [norm_div, div_lt_one h3]; linarith
  have hYc : ∀ l, ContinuousOn (fun ν : ℝ => Y l ν) (Icc 0 μ₁) := fun l =>
    (hYd l).continuousOn.comp continuous_ofReal.continuousOn hball
  have hWc : ContinuousOn (fun ν : ℝ => W i ν) (Icc 0 μ₁) := (hWd i).continuousOn.comp
      continuous_ofReal.continuousOn hball
  set T : ℝ → ℂ := fun ν => ∑ l ∈ Finset.range N, log ((Y (l + 1) ν - W i ν) / (Y l ν - W i ν))
  have hTc : ContinuousOn T (Icc 0 μ₁) := continuousOn_finsetSum _ fun l _ =>
    ContinuousOn.clog (((hYc _).sub hWc).div ((hYc _).sub hWc) (hYi l)) (hslit l)
  have hYN : ∀ s, Y N s = Y 0 s := fun s => by
    have : z N = z 0 := by simp only [z]; rw [hζN, pow_zero]
    simp only [Y]; rw [this]
  have hTe : ∀ ν ∈ Icc 0 μ₁, exp (T ν) = 1 := fun ν hν => by
    have h1 : ∀ m : ℕ, exp (∑ l ∈ Finset.range m, log ((Y (l + 1) ν - W i ν) / (Y l ν - W i ν))) =
        (Y m ν - W i ν) / (Y 0 ν - W i ν) := by
      intro m
      induction m with
      | zero => simp [div_self (hYi 0 ν hν)]
      | succ m ih =>
        rw [Finset.sum_range_succ, exp_add, ih, exp_log (slitPlane_ne_zero (hslit m ν hν))]
        have := hYi m ν hν; field_simp
    simp only [T]; rw [h1, hYN, div_self (hYi 0 ν hν)]
  have hTμ : T μ = 2 * π * I := by
    have h1 : ∀ l, log ((Y (l + 1) μ - W i μ) / (Y l μ - W i μ)) = 2 * π * I / N := fun l => by
      rw [← hζlog, hYμ, hYμ]; congr 1
      simp only [z]
      have h2 : p - W i μ ≠ 0 := norm_pos_iff.1 hr0
      have h3 : ζ ^ l ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
      rw [add_sub_cancel_left, add_sub_cancel_left, pow_succ]; field_simp
    simp only [T]; rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; field_simp
  have h0I : (0 : ℝ) ∈ Icc 0 μ₁ := ⟨le_rfl, hμ.1.trans hμ.2⟩
  have hT0 : T 0 = 2 * π * I := by
    rw [← hTμ]
    have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
        NormedSpace.discreteTopology_zmultiples _
    refine isPreconnected_Icc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ)
        : Set ℂ)) ⟨hd⟩ hTc
      (fun ν hν => ?_) h0I hμ
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hTe ν hν)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩
  -- the lift at the center
  have hw₀ : W i 0 ∉ (range fun i => W i 0)ᶜ := fun h => h ⟨i, rfl⟩
  obtain ⟨l, -, hl1, hl2⟩ := MLC.Koebe.exists_log (q := fun v => ϖ v - W i 0) (B.diff.sub_const _)
      fun v hv h =>
    hw₀ (sub_eq_zero.1 h ▸ B.maps v hv)
  have hY0 : ∀ l, Y l 0 = (M.H μ).symm (z l) := fun l => M.start _
  obtain ⟨v, h1, h2, h3, h4⟩ := chain_lift B hw₀ (fun v hv => (hl1 v
      hv).continuousAt.continuousWithinAt) hl2 (z := fun l => Y l 0) hu
    (by rw [hY0]; simp only [z]; rw [pow_zero, mul_one, add_sub_cancel, ← hpu, (M.H
        μ).symm_apply_apply]) N (fun m _ w hw => by
      rw [notMem_compl_iff] at hw
      obtain ⟨j, rfl⟩ := hw
      have := hstep m j 0 h0I
      rwa [ofReal_zero] at this)
  refine ⟨v, h1, fun hvu => ?_, ?_, h3⟩
  · have h5 : T 0 = l v - l u := by rw [h4]; simp only [T, ofReal_zero]
    rw [hvu, sub_self, hT0] at h5
    exact two_pi_I_ne' h5
  · rw [h2, hYN, hY0]; simp only [z]; rw [pow_zero, mul_one, add_sub_cancel, ← hpu,
      (M.H μ).symm_apply_apply]

end MLC.Near

namespace MLC.Near
open MLC.Moving (Based Motion Slodkowski dD)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-- **The cycles over the disk and the based disks at the center**, [Jas26b, proof of Lemma 17.6
and Section 6.1]. ACCEPTED: `W i` and
`B i` are the points of the attracting cycle and the vertices as holomorphic functions of the
multiplier `μ ∈ D` (implicit function
theorem, `D` is simply connected), with the labels of Section 17.1 on `(0, 1)`; the points of each
cycle are distinct, and the two cycles
are disjoint. `cov j` is the universal covering of the plane without `W` at the center, by the
disk, with `cov j 0 = B j 0`.
The points of the external rays escape. -/
structure Disks (X : Sat C Λ) where
  /-- The moving satellite orbit in disk parameters. -/
  W : ℤ → ℂ → ℂ
  /-- The moving vertices in disk parameters. -/
  B : ℤ → ℂ → ℂ
  /-- The based disk covers of the complement of the central satellite orbit. -/
  cov : ℤ → ℂ → ℂ
  W_diff : ∀ i, DifferentiableOn ℂ (W i) (ball 0 1)
  B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1)
  W_per : ∀ i j, (X.Z.n : ℤ) ∣ j - i → W j = W i
  W_ne : ∀ i j, ¬ (X.Z.n : ℤ) ∣ j - i → ∀ s ∈ ball (0 : ℂ) 1, W j s ≠ W i s
  B_same : ∀ i j, X.Z.Same i j → B j = B i
  B_ne : ∀ i j, ¬ X.Z.Same i j → ∀ s ∈ ball (0 : ℂ) 1, B j s ≠ B i s
  B_ne_W : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, B i s ≠ W j s
  W_eq : ∀ i J, 0 < J → (sJ J).re < Λ → W i (Real.exp (-1 / J)) = X.Z.w i (sJ J)
  B_eq : ∀ i J, 0 < J → (sJ J).re < Λ → B i (Real.exp (-1 / J)) = X.A.α i (sJ J)
  based : ∀ j, Based (range fun i => W i 0)ᶜ (B j 0) (cov j)
  esc : ∀ j d i, ∀ s ∈ ball (0 : ℂ) 1, X.R.pt j d s ≠ W i s ∧ X.R.pt j d s ≠ B i s

/-- **Lemma 6.5**, NEW, as a hypothesis on a class of components: `π` is injective on `D_{a₀}`,
`a₀` and the cutoff for `k` are absolute. -/
def InjDisks (𝓒 : Set (Sat C Λ)) (D : ∀ X ∈ 𝓒, Disks X) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∃ k₁ : ℕ,
    ∀ X, ∀ hX : X ∈ 𝓒, k₁ ≤ X.Z.k →
  ∀ j, InjOn ((D X hX).cov j) (ball 0 (1 - a₀ / X.Z.k))

/-- The conclusion of **Lemma 17.4** (Proposition 11.3(b) for all portrait rays) for a class of
components; proved from `OneRay` in
`lemma_17_4`: at the center the points of
depth at least `n K_a U` of a portrait ray at `α` lie in `π(D_a)`, in the based disk at `α`. -/
def RayDisks (𝓒 : Set (Sat C Λ)) (D : ∀ X ∈ 𝓒, Disks X) : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (K : ℝ)
    (N : ℕ), ∀ X, ∀ hX : X ∈ 𝓒, N ≤ X.Z.k →
  ∀ j, ∀ d : ℝ, X.Z.n * K * X.U ≤ d → ∃ u ∈ ball (0 : ℂ) (1 - a / X.Z.k), X.R.pt j d 0 =
      (D X hX).cov j u

/-- one holomorphic motion for `W`, the vertices and one more point, by Słodkowski's theorem -/
lemma Disks.motion (hSl : Slodkowski) {X : Sat C Λ} (D : Disks X) {y : ℂ → ℂ} (hy :
    DifferentiableOn ℂ y (ball 0 1))
    (hyW : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, y s ≠ D.W i s) (hyB : ∀ i, ∀ s ∈ ball (0 : ℂ) 1,
        y s ≠ D.B i s) :
    ∃ M : Motion, ∀ s ∈ ball (0 : ℂ) 1, (∀ i, M.H s (D.W i 0) = D.W i s) ∧ (∀ i, M.H s (D.B i 0) =
        D.B i s) ∧ M.H s (y 0) = y s := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hWi : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, D.W i s = D.W j s → D.W i = D.W j := fun i j s hs h => by
    by_contra hne
    exact D.W_ne j i (fun hd => hne (D.W_per j i hd)) s hs h
  have hBi : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, D.B i s = D.B j s → D.B i = D.B j := fun i j s hs h => by
    by_contra hne
    exact D.B_ne j i (fun hd => hne (D.B_same j i hd)) s hs h
  -- the marked points, as functions
  set T : Set (ℂ → ℂ) := range D.W ∪ range D.B ∪ {y}
  have hTd : ∀ g ∈ T, DifferentiableOn ℂ g (ball 0 1) := by
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    exacts [D.W_diff i, D.B_diff i, hy]
  have hTi : ∀ g ∈ T, ∀ g' ∈ T, ∀ s ∈ ball (0 : ℂ) 1, g s = g' s → g = g' := by
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) g' ((⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl) s hs h
    exacts [hWi i j s hs h, absurd h.symm (D.B_ne_W j i s hs), absurd h.symm (hyW i s hs),
        absurd h (D.B_ne_W i j s hs), hBi i j s hs h,
      absurd h.symm (hyB i s hs), absurd h (hyW j s hs), absurd h (hyB j s hs), rfl]
  have hch : ∀ p : ℂ, ∃ g : ℂ → ℂ, p ∈ (fun g : ℂ → ℂ => g 0) '' T → g ∈ T ∧ g 0 = p := fun p => by
    by_cases h : p ∈ (fun g : ℂ → ℂ => g 0) '' T
    · obtain ⟨g, hg, hp⟩ := h; exact ⟨g, fun _ => ⟨hg, hp⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hch
  obtain ⟨M, hM⟩ := hSl ((fun g : ℂ → ℂ => g 0) '' T) (fun s p => G p s) (fun p hp => (hG p hp).2)
      (fun p hp => hTd _ (hG p hp).1)
    (fun s hs p hp p' hp' h => by
      have := hTi _ (hG p hp).1 _ (hG p' hp').1 s hs h
      rw [← (hG p hp).2, ← (hG p' hp').2, this])
  have key : ∀ g ∈ T, ∀ s ∈ ball (0 : ℂ) 1, M.H s (g 0) = g s := fun g hg s hs => by
    have h1 := hM s hs (g 0) ⟨g, hg, rfl⟩
    have h2 := hG (g 0) ⟨g, hg, rfl⟩
    rw [h1, hTi _ h2.1 g hg 0 h0 h2.2]
  exact ⟨M, fun s hs => ⟨fun i => key _ (Or.inl (Or.inl ⟨i, rfl⟩)) s hs, fun i => key _ (Or.inl
      (Or.inr ⟨i, rfl⟩)) s hs,
    key _ (Or.inr rfl) s hs⟩⟩

/-- **Lemma 17.6 (moved disks)**. `y` is a point of any angle and any depth, as a function of `μ ∈
D`: it moves holomorphically and it
does not meet the two cycles. If at the center it lies in `π(D_a)`, in the based disk at `α_j`,
then at `μ = e^{-1/J}` it lies inside the
curve of level `λ` at `α_j`. The number `a` depends on `λ` and `J₀` only (and on the class through
the absolute constant of Lemma 6.5). -/
theorem lemma_17_6 (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski) {𝓒 : Set (Sat C Λ)}
    {D : ∀ X ∈ 𝓒, Disks X}
    (hI : InjDisks 𝓒 D) {lam : ℝ} (hl : 0 < lam) : ∃ J₁ : ℝ, 1 ≤ J₁ ∧ ∀ J₀, J₁ ≤ J₀ → ∃ a : ℝ,
        1 ≤ a ∧ ∃ N : ℕ, ∀ X, ∀ hX : X ∈ 𝓒, N ≤ X.Z.k →
      ∀ J ∈ Icc J₀ (2 * J₀), ∀ j, ∀ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 1) → (∀ i,
          ∀ s ∈ ball (0 : ℂ) 1, y s ≠ (D X hX).W i s) →
        (∀ i, ∀ s ∈ ball (0 : ℂ) 1, y s ≠ (D X hX).B i s) → y 0 ∈ (D X hX).cov j '' ball 0 (1 - a
            / X.Z.k) →
          y (Real.exp (-1 / J)) ∈ X.Z.inside j (sJ J) lam := by
  obtain ⟨a₀, ha₀, k₁, hinj⟩ := hI
  obtain ⟨η, hη, R, hR, hloop⟩ := loops (C := C) (Λ := Λ) hC hS (a := lam) (b := lam) hl
  obtain ⟨N₁, J₁, h1, H1⟩ := real_cutoff (hloop.and (lim_s Λ))
  obtain ⟨N₂, J₂, h2, H2⟩ := collars_real (C := C) (Λ := Λ) hC hS (a := lam / 4) (c := lam / 2)
      (b := 2 * lam) (by linarith)
    (by linarith) (by linarith)
  refine ⟨max J₁ J₂, h1.trans (le_max_left _ _), fun J₀ hJ₀ => ?_⟩
  have hJ₀1 := (le_max_left _ _).trans hJ₀
  have hJ₀2 := (le_max_right _ _).trans hJ₀
  have hJ₀0 : 0 < J₀ := by linarith
  set μ₁ := Real.exp (-1 / (2 * J₀))
  have hμ₁ : μ₁ < 1 := by
    simp only [μ₁]; rw [Real.exp_lt_one_iff, neg_div]; have : 0 < 1 / (2 * J₀) := by positivity
    linarith
  obtain ⟨N, HN⟩ := transport hS hμ₁ hη hR
  set a := 2 * Real.exp N * a₀ + 1
  have hea : 0 < Real.exp N := Real.exp_pos _
  have ha1 : 1 ≤ a := by simp only [a]; nlinarith
  refine ⟨a, ha1, max k₁ (max N₁ (max N₂ ⌈a + 1⌉₊)), fun X hX hk J hJ j y hy hyW hyB hy0 => ?_⟩
  simp only [max_le_iff] at hk
  have hka : a + 1 ≤ X.Z.k := (Nat.le_ceil _).trans (by exact_mod_cast hk.2.2.2)
  have hk0 : (0 : ℝ) < X.Z.k := by linarith
  have hJ0 : 0 < J := by linarith [hJ.1]
  have col := H2 X.Z hk.2.2.1 J (hJ₀2.trans hJ.1) X.A
  have hs := col.good.hs
  have hμ : Real.exp (-1 / J) ∈ Icc 0 μ₁ := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
    rw [div_le_div_iff₀ hJ0 (by positivity)]; linarith [hJ.2]
  have hμb : ((Real.exp (-1 / J) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hμ.1]; linarith [hμ.2]
  obtain ⟨M, hM⟩ := (D X hX).motion hSl hy hyW hyB
  set μ := Real.exp (-1 / J)
  have B := (D X hX).based j
  have hr : 1 - a / X.Z.k < 1 := by have : 0 < a / X.Z.k := by positivity
                                    linarith
  have hr0 : 0 < 1 - a / X.Z.k := by
    have : a / X.Z.k < 1 := by rw [div_lt_one hk0]; linarith
    linarith
  have hsub : ball (0 : ℂ) (1 - a / X.Z.k) ⊆ ball 0 1 := ball_subset_ball hr.le
  -- the moved disk
  set S := (fun u => M.H μ ((D X hX).cov j u)) '' ball 0 (1 - a / X.Z.k)
  have hSc : IsPreconnected S := (convex_ball (0 : ℂ) _).isPreconnected.image _
    ((M.H μ).continuous.comp_continuousOn (B.diff.continuousOn.mono hsub))
  have hαS : X.A.α j (sJ J) ∈ S := ⟨0, mem_ball_self hr0, by
    simp only; rw [B.zero, (hM _ hμb).2.1 j]; exact (D X hX).B_eq j J hJ0 hs⟩
  have hyS : y μ ∈ S := by
    obtain ⟨u, hu, hu0⟩ := hy0
    exact ⟨u, hu, by simp only; rw [hu0]; exact (hM _ hμb).2.2⟩
  refine Collars.conn_inside hSc ?_ hαS ((col.α_iff j j lam ⟨by linarith, by linarith⟩
      (by linarith)).2 (Same.refl j)) hyS
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨ω, hω, hz⟩
  simp only at hz
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift] at hz
  obtain ⟨i', hl1, hl2⟩ := (H1 X.Z hk.2.1 J (hJ₀1.trans hJ.1) (j + m * X.Z.h)).1 ω₁ hre (by
      rw [him, hω]; exact ⟨le_rfl, le_rfl⟩)
  simp only at hl1 hl2
  have hδ : 0 < ‖X.Z.δ (j + m * X.Z.h) (sJ J)‖ := norm_pos_iff.2 (δ_ne hs _)
  have hu1 : ‖u‖ < 1 := by simpa using hsub hu
  obtain ⟨v, hv1, hvu, hv2, hv3⟩ := HN (D X hX).W M _ _ (fun s hs => (hM s hs).1)
      B μ hμ _ i' _ hδ (by rw [(D X hX).W_eq _ J hJ0 hs]; exact hl1)
    (fun i => by rw [(D X hX).W_eq _ J hJ0 hs, (D X hX).W_eq _ J hJ0 hs]; exact hl2 i) u hu1 hz
  -- the second point lies in the disk where `π` is injective
  rw [mem_ball_zero_iff] at hu
  have hau : a / X.Z.k < 1 - ‖u‖ := by linarith
  have hak : 0 < a / X.Z.k := by positivity
  have t1 := (Moving.dD_zero_bounds hv1).1
  have t2 := (Moving.dD_zero_bounds hu1).2
  have t3 := Moving.dD_tri hv1 hu1 (w := 0) (by simp)
  have hv0 : 0 < 1 - ‖v‖ := by linarith
  have hu0 : 0 < 1 - ‖u‖ := by linarith
  have t4 : Real.log (1 / (1 - ‖v‖)) ≤ Real.log (Real.exp N * (2 / (1 - ‖u‖))) := by
    rw [Real.log_mul hea.ne' (by positivity), Real.log_exp]; linarith
  rw [Real.log_le_log_iff (by positivity) (by positivity), ← mul_div_assoc, div_le_div_iff₀ hv0
      hu0, one_mul] at t4
  have t5 : a₀ / X.Z.k < 1 - ‖v‖ := by
    have : a / X.Z.k < Real.exp N * 2 * (1 - ‖v‖) := hau.trans_le t4
    rw [div_lt_iff₀ hk0] at this ⊢
    have h5 : 2 * Real.exp N * a₀ < 2 * Real.exp N * ((1 - ‖v‖) * X.Z.k) :=
        by simp only [a] at this; nlinarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  have t6 : a₀ / X.Z.k ≤ a / X.Z.k := by
    gcongr; simp only [a]; nlinarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) N)]
  exact hvu (hinj X hX hk.1 j (by rw [mem_ball_zero_iff]; linarith)
      (by rw [mem_ball_zero_iff]; linarith) hv2)

/-- **Proposition 17.7 (entry)**, from Lemma 6.5, Lemma 17.4 (Proposition 11.3(b)) and
Słodkowski's theorem. -/
theorem prop_17_7 (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski) {𝓒 : Set (Sat C Λ)}
    {D : ∀ X ∈ 𝓒, Disks X}
    (hI : InjDisks 𝓒 D) (hR : RayDisks 𝓒 D) : Entry 𝓒 := by
  intro lam hl
  obtain ⟨J₁, h1, H1⟩ := lemma_17_6 hC hS hSl hI hl
  refine ⟨J₁, fun J₀ hJ₀ => ?_⟩
  obtain ⟨a, ha, N, H⟩ := H1 J₀ hJ₀
  obtain ⟨K, N', H'⟩ := hR a ha
  refine ⟨K, max N N', fun X hX hk J hJ j d hd => ?_⟩
  obtain ⟨u, hu, hu0⟩ := H' X hX ((le_max_right _ _).trans hk) j d hd
  exact H X hX ((le_max_left _ _).trans hk) J hJ j _ (fun s hs => (X.R.diff j d s (by simpa using
      hs)).differentiableWithinAt)
    (fun i s hs => ((D X hX).esc j d i s hs).1) (fun i s hs => ((D X hX).esc j d i s hs).2) ⟨u,
        hu, hu0.symm⟩

end Cyc
end MLC.Near

namespace MLC.Near
open MLC.Moving (Based Motion Slodkowski dD)

/-! ## Lemma 17.4: from one ray to all portrait rays -/

/-- a holomorphic solution `y` of `f^j(y) = x` on the disk through a given point, when `x` avoids
the critical orbit -/
lemma root_disk (c : ℂ) : ∀ (j : ℕ) {x : ℂ → ℂ}, DifferentiableOn ℂ x (ball 0 1) →
    (∀ s ∈ ball (0 : ℂ) 1, ∀ l : ℕ, x s ≠ (f c)^[l] 0) → ∀ {y₀ : ℂ}, (f c)^[j] y₀ = x 0 →
      ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 1) ∧ y 0 = y₀ ∧ ∀ s ∈ ball (0 : ℂ) 1, (f c)^[j]
          (y s) = x s
  | 0, x, hx, _, y₀, hy => ⟨x, hx, hy.symm, fun s _ => rfl⟩
  | j + 1, x, hx, hcv, y₀, hy => by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hne : ∀ s ∈ ball (0 : ℂ) 1, x s - c ≠ 0 := fun s hs h => hcv s hs 1 (by
        simpa [f] using sub_eq_zero.1 h)
    obtain ⟨l, hl0, hld, hle⟩ := MLC.Koebe.exists_log (q := fun z => x z - c) (hx.sub_const c) hne
    set v₀ := (f c)^[j] y₀
    have hv₀ : v₀ ^ 2 = x 0 - c := by rw [Function.iterate_succ_apply'] at hy; rw [← hy]; simp [f,
        v₀]
    have h4 : ∀ s ∈ ball (0 : ℂ) 1, f c (v₀ * exp (l s / 2)) = x s := fun s hs => by
      have h1 := hle s hs
      rw [f, mul_pow, ← exp_natCast_mul, hv₀,
          show ((2 : ℕ) : ℂ) * (l s / 2) = l s by push_cast; ring,
          h1, mul_div_cancel₀ _ (hne 0 h0)]
      ring
    have hd : DifferentiableOn ℂ (fun s => v₀ * exp (l s / 2)) (ball 0 1) := fun s hs =>
      ((((hld s hs).differentiableAt.div_const 2).cexp).const_mul v₀).differentiableWithinAt
    obtain ⟨y, a1, a2, a3⟩ := root_disk c j hd (fun s hs l' h => hcv s hs (l' + 1) (by
      rw [Function.iterate_succ_apply', ← h, h4 s hs])) (y₀ := y₀)
          (by simp only [hl0, zero_div, exp_zero, mul_one]; rfl)
    exact ⟨y, a1, a2, fun s hs => by rw [Function.iterate_succ_apply', a3 s hs, h4 s hs]⟩

/-- the iterates of `f` are injective near a point whose orbit does not meet the critical point -/
lemma iter_locInj (c : ℂ) : ∀ (j : ℕ) {y : ℂ}, (∀ l < j, (f c)^[l] y ≠ 0) → ∃ U ∈ 𝓝 y,
    InjOn (f c)^[j] U
  | 0, y, _ => ⟨univ, univ_mem, fun _ _ _ _ h => h⟩
  | j + 1, y, h => by
    obtain ⟨U, hU, hUi⟩ := iter_locInj c j fun l hl => h l (by omega)
    have hd : HasStrictDerivAt (f c) (2 * (f c)^[j] y) ((f c)^[j] y) := by
      have := (hasStrictDerivAt_pow 2 ((f c)^[j] y)).add_const c
      have e : f c = fun z => z ^ 2 + c := by funext z; simp [f]
      rw [e] at this ⊢; simpa using this
    have h3 := hd.hasStrictFDerivAt_equiv (mul_ne_zero two_ne_zero (h j (by omega)))
    set e := h3.toOpenPartialHomeomorph (f c)
    have hV : e.source ∈ 𝓝 ((f c)^[j] y) := e.open_source.mem_nhds
        h3.mem_toOpenPartialHomeomorph_source
    have hc : Continuous ((f c)^[j]) := Continuous.iterate (by unfold f; fun_prop) j
    refine ⟨U ∩ (f c)^[j] ⁻¹' e.source, inter_mem hU (hc.continuousAt.preimage_mem_nhds hV),
        fun p hp q hq hpq => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hpq
    exact hUi hp.1 hq.1 (e.injOn hp.2 hq.2 hpq)

namespace Cyc
variable {C Λ : ℝ}

/-- **The center**. ACCEPTED: at the center `c₀` of the component the cycle `W` contains the
critical point `0`; `f` acts on the
points of the two cycles and on the points of the portrait rays as in `Cyc`, `Vert`, `Rays`, and
the rays land. -/
structure Mid (X : Sat C Λ) (D : Disks X) where
  /-- The center parameter at which the satellite orbit contains zero. -/
  c₀ : ℂ
  crit : ∃ i, D.W i 0 = 0
  W_dyn : ∀ i, f c₀ (D.W i 0) = D.W (i + 1) 0
  B_dyn : ∀ i, f c₀ (D.B i 0) = D.B (i + 1) 0
  pt_dyn : ∀ j d, f c₀ (X.R.pt j d 0) = X.R.pt (j + 1) (d - 1) 0
  land : ∀ j, Tendsto (fun d => X.R.pt j d 0) atTop (𝓝 (D.B j 0))

/-- **Proposition 11.3(b)**, NEW, as a hypothesis on a class of components, for one of the two
rays `R_±` at the vertex of `D_1` that are
adjacent to the arm of `D_1`: `L d` is the lift of the point of depth `d`, that is, the end point
of the lift of the part of the ray
from its landing point, starting at `0`. -/
def OneRay (𝓒 : Set (Sat C Λ)) (D : ∀ X ∈ 𝓒, Disks X) : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (K : ℝ)
    (N : ℕ), ∀ X, ∀ hX : X ∈ 𝓒, N ≤ X.Z.k →
  ∃ (j₁ : ℤ) (L : ℝ → ℂ), ContinuousOn L (Ici (X.Z.n * K * X.U)) ∧ Tendsto L atTop (𝓝 0) ∧
    ∀ d ∈ Ici (X.Z.n * K * X.U), L d ∈ ball (0 : ℂ) (1 - a / X.Z.k) ∧ (D X hX).cov j₁ (L d) =
        X.R.pt j₁ d 0

/-- **Lemma 17.4 (all portrait rays)** -/
theorem lemma_17_4 {𝓒 : Set (Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (P : ∀ X, ∀ hX : X ∈ 𝓒,
    Mid X (D X hX)) (h11 : OneRay 𝓒 D) : RayDisks 𝓒 D := by
  intro a ha
  obtain ⟨K, N, H⟩ := h11 a ha
  refine ⟨K + 1, N, fun X hX hk j d hd => ?_⟩
  obtain ⟨j₁, L, hLc, hL0, hL⟩ := H X hX hk
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  have hk0 : (0 : ℝ) < X.Z.k := by have := X.Z.two_le; exact_mod_cast (by omega : 0 < X.Z.k)
  set c := (P X hX).c₀
  set d₀ := X.Z.n * K * X.U
  -- the time `r` that takes the ray `j` to the ray `j₁`
  obtain ⟨r, hr, hrd⟩ := exists_phase X.Z j₁ j
  have hWit : ∀ i (l : ℕ), (f c)^[l] ((D X hX).W i 0) = (D X hX).W (i + l) 0 := fun i l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Function.iterate_succ_apply', ih, (P X hX).W_dyn]; push_cast; ring_nf
  have hBit : ∀ i (l : ℕ), (f c)^[l] ((D X hX).B i 0) = (D X hX).B (i + l) 0 := fun i l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Function.iterate_succ_apply', ih, (P X hX).B_dyn]; push_cast; ring_nf
  have hpit : ∀ i t (l : ℕ), (f c)^[l] (X.R.pt i t 0) = X.R.pt (i + l) (t - l) 0 := fun i t l => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, (P X hX).pt_dyn]
      push_cast
      congr 1 <;> ring
  obtain ⟨i₀, hi₀⟩ := (P X hX).crit
  have hco : ∀ l : ℕ, (f c)^[l] 0 = (D X hX).W (i₀ + l) 0 := fun l => by rw [← hWit, hi₀]
  have B₁ := (D X hX).based j₁
  have B := (D X hX).based j
  have hB : (D X hX).B j₁ = (D X hX).B (j + r) := (D X hX).B_same _ _ ⟨0, by simpa using hrd⟩
  have hpt : X.R.pt j₁ = X.R.pt (j + r) := pt_congr X.R hrd
  -- the inverse branch on the based disk at `α_{j₁}`
  obtain ⟨x, hx1, hx2, hx3⟩ := root_disk c r B₁.diff (fun s hs l h => B₁.maps s hs ⟨i₀ + l,
      by rw [h]; exact (hco l).symm⟩)
    (y₀ := (D X hX).B j 0) (by rw [B₁.zero, hBit, hB])
  have hxY : ∀ s ∈ ball (0 : ℂ) 1, x s ∈ (range fun i => (D X hX).W i 0)ᶜ := fun s hs ⟨i, hi⟩ => by
    refine B₁.maps s hs ⟨i + r, ?_⟩
    simp only at hi ⊢
    rw [← hx3 s hs, ← hi, hWit]
  -- its lift
  obtain ⟨Φ, h1, h2, h3, h4⟩ := B.lift isOpen_ball (convex_ball (0 : ℂ) 1) hx1.continuousOn hxY h0
      h0 (by rw [B.zero, hx2])
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) := Moving.hol_of_comp isOpen_ball h1 hx1
    (fun t ht => ⟨_, B.deriv_ne (h2 t ht), B.hasDerivAt (h2 t ht)⟩) h3
  have hΦ : ∀ u ∈ ball (0 : ℂ) 1, ‖Φ u‖ ≤ ‖u‖ := fun u hu =>
    norm_le_norm_of_mapsTo_ball hΦd (fun z hz => ball_subset_closedBall (h2 z hz))
        h4 (by simpa using hu)
  -- the point of the ray `j` at depth `d` is the image of the lift
  have hd' : d₀ ≤ d - r := by
    have h5 : (r : ℝ) ≤ X.Z.n := by exact_mod_cast hr.le
    have h6 : X.Z.n * (K + 1) * X.U = d₀ + X.Z.n * X.U := by simp only [d₀]; ring
    have := X.one_le
    nlinarith
  have hLb : ∀ t ∈ Ici d₀, L t ∈ ball (0 : ℂ) 1 := fun t ht => by
    have h5 := (hL t ht).1
    rw [mem_ball_zero_iff] at h5 ⊢
    have : 0 < a / X.Z.k := by positivity
    linarith
  -- both sides as functions of `1/t` on a compact interval, with the landing point at `0`
  set T := max d₀ 1
  have key : ∀ t ∈ Ici d₀, x (L t) = X.R.pt j (t + r) 0 := by
    intro t₁ ht₁
    set q : ℝ → ℝ := fun v => (d₀ - 1) + 1 / v
    set F₁ : ℝ → ℂ := fun v => if v = 0 then (D X hX).B j 0 else x (L (q v))
    set F₂ : ℝ → ℂ := fun v => if v = 0 then (D X hX).B j 0 else X.R.pt j (q v + r) 0
    have hq : ∀ v ∈ Ioc (0 : ℝ) 1, q v ∈ Ici d₀ := fun v hv => by
      have : 1 ≤ 1 / v := by rw [le_div_iff₀ hv.1]; linarith [hv.2]
      simp only [q, mem_Ici]; linarith
    have hqlim : Tendsto q (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun v => (one_div
          v).symm)
    have hqc : ∀ v : ℝ, v ≠ 0 → ContinuousAt q v := fun v hv => by
      simp only [q]; exact continuousAt_const.add (continuousAt_const.div continuousAt_id hv)
    have hcont : ∀ (G : ℝ → ℂ), ContinuousOn G (Ici d₀) → Tendsto G atTop (𝓝 ((D X hX).B j 0)) →
        ContinuousOn (fun v => if v = 0 then (D X hX).B j 0 else G (q v)) (Icc 0 1) := by
      intro G hG hGl v hv
      rcases hv.1.eq_or_lt with h | h
      · rw [← h]
        have h5 : Tendsto (fun v => G (q v)) (𝓝[>] 0) (𝓝 ((D X hX).B j 0)) := hGl.comp hqlim
        rw [ContinuousWithinAt]
        simp only [ite_true]
        have h6 : 𝓝[Icc 0 1] (0 : ℝ) ≤ 𝓝[insert 0 (Ioi 0)] 0 := nhdsWithin_mono _ fun v hv => by
          rcases hv.1.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        refine Tendsto.mono_left ?_ h6
        rw [nhdsWithin_insert, tendsto_sup]
        refine ⟨?_, h5.congr' ?_⟩
        · rw [tendsto_pure_left]; intro s hs; simpa using mem_of_mem_nhds hs
        · filter_upwards [self_mem_nhdsWithin] with v hv
          rw [ite_eq_right (ne_of_gt hv)]
      · have h5 : ContinuousWithinAt (fun v => G (q v)) (Ioc 0 1) v :=
          (hG _ (hq v ⟨h, hv.2⟩)).comp (hqc v h.ne').continuousWithinAt hq
        have h6 : 𝓝[Icc 0 1] v ≤ 𝓝[Ioc 0 1] v := by
          refine nhdsWithin_le_iff.2 ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h), self_mem_nhdsWithin]
              with w hw hw' using ⟨hw, hw'.2⟩
        have h7 : ContinuousWithinAt (fun v => G (q v)) (Icc 0 1) v := h5.mono_left h6
        refine h7.congr_of_eventuallyEq ?_ (by rw [ite_eq_right h.ne'])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with w hw
        rw [ite_eq_right (ne_of_gt hw)]
    have hF₁ : ContinuousOn F₁ (Icc 0 1) := by
      refine hcont (fun t => x (L t)) (hx1.continuousOn.comp hLc hLb) ?_
      have := ((hx1.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt).tendsto.comp hL0
      rwa [hx2] at this
    have hptc : Continuous fun t => X.R.pt j t 0 :=
      (X.R.cont j).comp_continuous (f := fun t : ℝ => ((t, (0 : ℂ)) : ℝ × ℂ)) (by fun_prop)
          (fun t => by simp)
    have hF₂ : ContinuousOn F₂ (Icc 0 1) :=
      hcont (fun t => X.R.pt j (t + r) 0) (hptc.comp (by fun_prop)).continuousOn
        (((P X hX).land j).comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    have hinj : ∀ v ∈ Icc (0 : ℝ) 1, F₁ v = F₂ v → ∃ U ∈ 𝓝 (F₁ v), InjOn (f c)^[r] U :=
        fun v hv h => by
      rw [h]
      refine iter_locInj c r fun l _ => ?_
      by_cases h5 : v = 0
      · simp only [F₂]; rw [ite_eq_left h5, hBit]; exact fun h6 => (D X hX).B_ne_W _ _ 0 h0
          (h6.trans hi₀.symm)
      · simp only [F₂]; rw [ite_eq_right h5, hpit]; exact fun h6 => ((D X hX).esc _ _ _ 0 h0).1
          (h6.trans hi₀.symm)
    have heq : ∀ v ∈ Icc (0 : ℝ) 1, (f c)^[r] (F₁ v) = (f c)^[r] (F₂ v) := fun v hv => by
      by_cases h5 : v = 0
      · simp only [F₁, F₂]; rw [ite_eq_left h5, ite_eq_left h5]
      · have h6 := hq v ⟨lt_of_le_of_ne hv.1 (Ne.symm h5), hv.2⟩
        simp only [F₁, F₂]
        rw [ite_eq_right h5, ite_eq_right h5, hx3 _ (hLb _ h6), (hL _ h6).2, hpit, hpt,
            add_sub_cancel_right]
    have h8 := Moving.uniq isPreconnected_Icc hF₁ hF₂ hinj heq (x₀ := 0) ⟨le_rfl, zero_le_one⟩
        (by simp [F₁, F₂])
    have hv₁ : 1 / (t₁ - (d₀ - 1)) ∈ Icc (0 : ℝ) 1 := by
      have : 1 ≤ t₁ - (d₀ - 1) := by have : d₀ ≤ t₁ := ht₁; linarith
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
    have h9 := h8 hv₁
    have h10 : t₁ - (d₀ - 1) ≠ 0 := by have : d₀ ≤ t₁ := ht₁; linarith
    have h11 : q (1 / (t₁ - (d₀ - 1))) = t₁ := by simp only [q]; rw [one_div_one_div]; ring
    simp only [F₁, F₂] at h9
    rwa [ite_eq_right (one_div_ne_zero h10), ite_eq_right (one_div_ne_zero h10), h11] at h9
  have hu := (hL _ (mem_Ici.2 hd')).1
  refine ⟨Φ (L (d - r)), ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hu ⊢
    exact (hΦ _ (hLb _ hd')).trans_lt hu
  · rw [h3 _ (hLb _ hd'), key _ hd', sub_add_cancel]

/-- **Proposition 17.9 (levels)**, (a), (b), (d), from the inputs of the paper: Lemma 6.5 (`hI`)
and Proposition 11.3(b) (`h11`), NEW, and
the theorems of Schottky and Słodkowski, ACCEPTED. -/
theorem levels (hC : 0 < C) (hS : Schottky) (hSl : Slodkowski) {𝓒 : Set (Sat C Λ)} {D : ∀ X ∈ 𝓒,
    Disks X}
    (P : ∀ X, ∀ hX : X ∈ 𝓒, Mid X (D X hX)) (hI : InjDisks 𝓒 D) (h11 : OneRay 𝓒 D) {a b ε : ℝ}
        (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → ∀ t ∈ Icc a b, ∀ j : ℤ,
      X.Z.Same j (X.edge + j) ∧
      (∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧ X.p J t j = X.Z.par (X.edge + j) (sJ J) ω) ∧
      ‖X.Z.chart (X.edge + j) (sJ J) (X.p J t j) - X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge
          + j) (sJ J) (π + t * I))‖ ≤ ε :=
  prop_17_9 hC hS (prop_17_7 hC hS hSl hI (lemma_17_4 P h11)) ha hε

end Cyc
end MLC.Near
