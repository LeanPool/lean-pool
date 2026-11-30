/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-!
# Stability of avoidance before a selected hit

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Section 2.4,
lines 269–280, and `coord/PROOF_ROUTE.md`, Section 2, items 4–5. The source uses actual
regular passage and a first-return interpretation. This module states the compactness
argument that preserves avoidance of an entire closed moving section patch.
DAG node: `G09E_CompactFirstHitStability`.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- Avoidance of a compact moving target patch before a selected hit persists near the
base parameter, provided hits near the base terminal point have the selected time.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Section 2.4,
lines 269–280; the omitted first-hit persistence argument is expanded in DAG node
`G09E_CompactFirstHitStability`. The conclusion asserts avoidance only; a caller supplies
the selected endpoint separately. The parameter space is arbitrary, and neither an ODE
nor global injectivity of the target parametrization is assumed.

Proof:
1. Set J=[0,T+h] and B=[-R,R]. Pass to the subtypes U, J and B. The two given
ContinuousOn assumptions give continuous restricted maps on U times J and U times B.
Their comparison on U times J times B has open non-equality locus: for unequal values
x,z in the metric space, the balls of radius dist(x,z)/3 are disjoint. This works at
the closed-domain endpoints and requires no extension outside the stated domains.

2. Choose rho=min(R,r0)/2, so 0<rho<R and rho<r0. The set
F={y in B | rho<=abs(y)} is a closed subset of a compact real interval, hence compact.
Use isCompact_iff_compactSpace to give its subtype the compact topology. For each y in F,
the base endpoint differs from sigma(a0,y), since equality would force y=0.
The non-equality locus in (U times J) times F is therefore a neighborhood of
((a0,T),y) for every y in F. Apply IsCompact.mem_prod_nhdsSet_of_forall to compact
univ in F and filter nhds(a0,T). Extract a neighborhood N of (a0,T) such that
N times univ consists of non-equalities.

3. Extract a product neighborhood inside N. Openness of U makes its parameter factor
contain an ambient open U1 with a0 in U1 subset U. Since 0<T<T+h, the time factor
contains (T-delta,T+delta) for some 0<delta<h. Then T-delta>0 and T+delta<T+h.
For a in U1 and abs(t-T)<delta, equality is impossible for every y in F.

4. Put b=T-delta/2, so 0<b<T. The rectangle K=[0,b] times B is compact. On
U times its compact subtype the comparison maps are continuous. Every base comparison
is a non-equality by the no-earlier-base-hit premise. A second application of
IsCompact.mem_prod_nhdsSet_of_forall, with compact univ in K, gives a parameter
neighborhood excluding all these equalities simultaneously. Choose an ambient open
U2 inside U containing a0 with this property. It includes times 0 and b and both
boundary coordinates of B.

5. Continuity of tau and tau(a0)=T give an ambient open U3 inside U containing a0
where abs(tau(a)-T)<delta/4. Let U'=U1 intersection U2 intersection U3. This is open,
contains a0, and lies in U. On it tau(a)>T-h>0 and tau(a)<T+delta/4.

6. Suppose 0<=t<tau(a), y in B, and c(a,t)=sigma(a,y) for a in U'. If t<=b,
step 4 excludes equality. Otherwise T-delta<b<t<tau(a)<T+delta/4<T+delta, so
abs(t-T)<delta and t is in (T-h,T+h). If rho<=abs(y), step 3 excludes equality.
If abs(y)<rho<r0, the assumed local uniqueness implication gives t=tau(a), a
contradiction. These cases exhaust every time and coordinate in the conclusion. -/
theorem compactFirstHitStability {A E : Type*} [TopologicalSpace A] [MetricSpace E]
    (U : Set A) (a₀ : A) (hU : IsOpen U) (ha₀ : a₀ ∈ U)
    (T h R : ℝ) (hT : 0 < T) (hh : 0 < h) (hhT : h < T) (hR : 0 < R)
    (c σ : A → ℝ → E) (τ : A → ℝ)
    (hc : ContinuousOn (fun z : A × ℝ ↦ c z.1 z.2) (U ×ˢ Icc 0 (T + h)))
    (hσ : ContinuousOn (fun z : A × ℝ ↦ σ z.1 z.2) (U ×ˢ Icc (-R) R))
    (hτ : ContinuousOn τ U) (hτ₀ : τ a₀ = T)
    (hτ_mem : ∀ a ∈ U, τ a ∈ Ioo (T - h) (T + h))
    (hend : c a₀ T = σ a₀ 0)
    (havoid : ∀ t ∈ Ico 0 T, ∀ y ∈ Icc (-R) R, c a₀ t ≠ σ a₀ y)
    (hend_unique : ∀ y ∈ Icc (-R) R, c a₀ T = σ a₀ y → y = 0)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hlocal : ∀ a ∈ U, ∀ t ∈ Ioo (T - h) (T + h), ∀ y ∈ Icc (-R) R,
      |y| < r₀ → c a t = σ a y → t = τ a) :
    ∃ U' : Set A, IsOpen U' ∧ a₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ U', ∀ t ∈ Ico 0 (τ a), ∀ y ∈ Icc (-R) R, c a t ≠ σ a y := by
  -- Clipping makes the closed-strip continuity usable at all auxiliary coordinates.
  let C : A → ℝ → E := fun a t ↦ c a (max 0 (min (T + h) t))
  let S : A → ℝ → E := fun a y ↦ σ a (max (-R) (min R y))
  have hCeq (a : A) (t : ℝ) (ht : t ∈ Icc 0 (T + h)) : C a t = c a t := by
    simp only [C, min_eq_right ht.2, max_eq_right ht.1]
  have hSeq (a : A) (y : ℝ) (hy : y ∈ Icc (-R) R) : S a y = σ a y := by
    simp only [S, min_eq_right hy.2, max_eq_right hy.1]
  have hC : ContinuousOn (fun z : A × ℝ ↦ C z.1 z.2) (U ×ˢ univ) := by
    apply hc.comp
      (continuous_fst.prodMk (continuous_const.max
        (continuous_const.min continuous_snd))).continuousOn
    intro z hz
    exact ⟨hz.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hS : ContinuousOn (fun z : A × ℝ ↦ S z.1 z.2) (U ×ˢ univ) := by
    apply hσ.comp
      (continuous_fst.prodMk (continuous_const.max
        (continuous_const.min continuous_snd))).continuousOn
    intro z hz
    exact ⟨hz.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hCa (t : ℝ) : ContinuousAt (fun z : A × ℝ ↦ C z.1 z.2) (a₀, t) :=
    hC.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ha₀, mem_univ _⟩)
  have hSa (y : ℝ) : ContinuousAt (fun z : A × ℝ ↦ S z.1 z.2) (a₀, y) :=
    hS.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ha₀, mem_univ _⟩)
  let ρ := min R r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hR hr₀)
  have hρr : ρ < r₀ :=
    (half_lt_self (lt_min hR hr₀)).trans_le (min_le_right _ _)
  let F : Set ℝ := Icc (-R) R ∩ {y | ρ ≤ |y|}
  have hF : IsCompact F :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hfar : {z : (A × ℝ) × ℝ | C z.1.1 z.1.2 ≠ S z.1.1 z.2} ∈
      nhds (a₀, T) ×ˢ nhdsSet F := by
    apply hF.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    have hc' : ContinuousAt (fun z : (A × ℝ) × ℝ ↦ C z.1.1 z.1.2)
        ((a₀, T), y) :=
      (hCa T).comp (f := fun z : (A × ℝ) × ℝ ↦ z.1) (x := ((a₀, T), y))
        continuous_fst.continuousAt
    have hs' : ContinuousAt (fun z : (A × ℝ) × ℝ ↦ S z.1.1 z.2)
        ((a₀, T), y) :=
      (hSa y).comp (f := fun z : (A × ℝ) × ℝ ↦ (z.1.1, z.2))
        (x := ((a₀, T), y)) (continuous_fst.fst.prodMk continuous_snd).continuousAt
    apply (hc'.ne_iff_eventually_ne hs').mp
    change C a₀ T ≠ S a₀ y
    rw [hCeq a₀ T ⟨hT.le, by linarith⟩, hSeq a₀ y hy.1]
    rw [hend]
    intro heq
    have hy0 := hend_unique y hy.1 (hend.trans heq)
    have hbound : ρ ≤ |y| := hy.2
    simp only [hy0, abs_zero] at hbound
    exact (not_le.mpr hρ) hbound
  obtain ⟨P, hP, Y, hY, hPY⟩ := Filter.mem_prod_iff.mp hfar
  have hFY : F ⊆ Y := subset_of_mem_nhdsSet hY
  rw [nhds_prod_eq] at hP
  obtain ⟨V₀, hV₀, L, hL, hVL⟩ := Filter.mem_prod_iff.mp hP
  obtain ⟨V₁, hV₁V, hV₁, ha₁⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨ε, hε, hεL⟩ := Metric.mem_nhds_iff.mp hL
  let δ := min ε h / 2
  have hδ : 0 < δ := half_pos (lt_min hε hh)
  have hδε : δ < ε := (half_lt_self (lt_min hε hh)).trans_le (min_le_left _ _)
  have hδh : δ < h := (half_lt_self (lt_min hε hh)).trans_le (min_le_right _ _)
  have hnear (a : A) (ha : a ∈ V₁) (t : ℝ) (ht : |t - T| < δ)
      (y : ℝ) (hy : y ∈ F) : C a t ≠ S a y := by
    apply hPY (a := ((a, t), y))
    refine ⟨hVL ⟨hV₁V ha, hεL ?_⟩, hFY hy⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using ht.trans hδε
  let b := T - δ / 2
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hbT : b < T := by dsimp [b]; linarith
  let K : Set (ℝ × ℝ) := Icc 0 b ×ˢ Icc (-R) R
  have hK : IsCompact K := by
    simpa only [Icc_prod_eq] using
      (isCompact_Icc : IsCompact (Icc ((0 : ℝ), -R) (b, R)))
  have hearly : {z : A × (ℝ × ℝ) | C z.1 z.2.1 ≠ S z.1 z.2.2} ∈
      nhds a₀ ×ˢ nhdsSet K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro p hp
    rw [← nhds_prod_eq]
    have hc' : ContinuousAt (fun z : A × (ℝ × ℝ) ↦ C z.1 z.2.1) (a₀, p) :=
      (hCa p.1).comp (f := fun z : A × (ℝ × ℝ) ↦ (z.1, z.2.1))
        (x := (a₀, p)) (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have hs' : ContinuousAt (fun z : A × (ℝ × ℝ) ↦ S z.1 z.2.2) (a₀, p) :=
      (hSa p.2).comp (f := fun z : A × (ℝ × ℝ) ↦ (z.1, z.2.2))
        (x := (a₀, p)) (continuous_fst.prodMk continuous_snd.snd).continuousAt
    apply (hc'.ne_iff_eventually_ne hs').mp
    change C a₀ p.1 ≠ S a₀ p.2
    rw [hCeq a₀ p.1 ⟨hp.1.1, by linarith [hp.1.2]⟩, hSeq a₀ p.2 hp.2]
    exact havoid p.1 ⟨hp.1.1, hp.1.2.trans_lt hbT⟩ p.2 hp.2
  obtain ⟨V₂₀, hV₂₀, Z, hZ, hVZ⟩ := Filter.mem_prod_iff.mp hearly
  obtain ⟨V₂, hV₂V, hV₂, ha₂⟩ := mem_nhds_iff.mp hV₂₀
  have hKZ : K ⊆ Z := subset_of_mem_nhdsSet hZ
  have htau : Filter.Eventually (fun a ↦ τ a < T + δ / 4) (nhds a₀) := by
    exact (hτ.continuousAt (hU.mem_nhds ha₀)).eventually
      (isOpen_Iio.mem_nhds (show τ a₀ < T + δ / 4 by rw [hτ₀]; linarith))
  obtain ⟨V₃, hV₃V, hV₃, ha₃⟩ := mem_nhds_iff.mp htau
  refine ⟨U ∩ V₁ ∩ V₂ ∩ V₃, ((hU.inter hV₁).inter hV₂).inter hV₃,
    ⟨⟨⟨ha₀, ha₁⟩, ha₂⟩, ha₃⟩, fun _ ha ↦ ha.1.1.1, ?_⟩
  intro a ha t ht y hy heq
  have hta : τ a < T + δ / 4 := hV₃V ha.2
  have htstrip : t ∈ Icc 0 (T + h) :=
    ⟨ht.1, (ht.2.trans (hτ_mem a ha.1.1.1).2).le⟩
  have heq' : C a t = S a y := by rw [hCeq a t htstrip, hSeq a y hy]; exact heq
  by_cases htb : t ≤ b
  · exact hVZ (a := (a, (t, y))) ⟨hV₂V ha.1.2, hKZ ⟨⟨ht.1, htb⟩, hy⟩⟩ heq'
  · have htlow : b < t := lt_of_not_ge htb
    have htnear : |t - T| < δ := by
      rw [abs_lt]
      dsimp [b] at htlow
      constructor <;> linarith [ht.2]
    by_cases hyr : ρ ≤ |y|
    · exact hnear a ha.1.1.2 t htnear y ⟨hy, hyr⟩ heq'
    · have hty : t ∈ Ioo (T - h) (T + h) := by
        rcases abs_lt.mp htnear with ⟨hl, hu⟩
        constructor <;> linarith
      have hsmall : |y| < r₀ := (lt_of_not_ge hyr).trans hρr
      exact (ne_of_lt ht.2) (hlocal a ha.1.1.1 t hty y hy hsmall heq)

end Hilbert16
