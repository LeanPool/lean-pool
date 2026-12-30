/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import Mathlib.Topology.Compactness.Compact

/-!
# Finite passage to an entire open signed section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–250,
and §2.4, lines 265–274; `coord/PROOF_ROUTE.md`, Section 2, items 3–4.
DAG node: `G08_OpenSectionFinitePassage`.

This is the finite regular transport step in the source branch continuation. The
separation hypothesis controls the closure of all section coordinates outside each
central interval. It upgrades the closed central patch avoidance of `localPassage`
to avoidance of the entire original `SignedSection.image` before the selected hit.
The statement uses the existing plane and section definitions without replacing the
section by a compact patch or requiring a smooth extension at its endpoints.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

private theorem perpendicular_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : (-v.2, v.1) ≠ (0 : ℝ × ℝ) := by
  intro h
  apply hv
  have h1 : -v.2 = 0 := congrArg Prod.fst h
  have h2 : v.1 = 0 := congrArg Prod.snd h
  exact Prod.ext h2 (neg_eq_zero.1 h1)

private theorem perpendicular_det_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    -v.2 * v.2 - v.1 * v.1 ≠ 0 := by
  intro h
  apply hv
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h1 h2

private theorem deriv_section_coordinates (S : SignedSection) :
    deriv (fun y ↦ ContinuousLinearEquiv.finTwoArrow ℝ ℝ (S.parametrization y)) 0 =
      ContinuousLinearEquiv.finTwoArrow ℝ ℝ (deriv S.parametrization 0) := by
  apply ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 _).deriv
  have hSd : ContDiffAt ℝ ∞ S.parametrization 0 :=
    S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds
      (show 0 ∈ Ioo (-S.radius) S.radius from
        ⟨by linarith [S.radius_pos], S.radius_pos⟩))
  exact (hSd.differentiableAt (by simp)).hasDerivAt

private theorem compact_arc_avoidance {Q : Type*} [NormedAddCommGroup Q]
    {c : Q × ℝ → Plane} {W : Set Q} {J : Set ℝ} {F : Set Plane} {L : ℝ}
    (hc : ContinuousOn c (W ×ˢ J)) (hW : IsOpen W) (hJ : IsOpen J) (h0 : (0 : Q) ∈ W)
    (htime : Icc 0 L ⊆ J) (hF : IsClosed F) (hbase : ∀ t ∈ Icc 0 L, c (0, t) ∈ Fᶜ) :
    {p | c p ∈ Fᶜ} ∈ (nhds (0 : Q)) ×ˢ (nhdsSet (Icc 0 L)) := by
  apply isCompact_Icc.mem_prod_nhdsSet_of_forall
  intro t ht
  rw [← nhds_prod_eq]
  exact (hc.continuousAt ((hW.prod hJ).mem_nhds ⟨h0, htime ht⟩)).preimage_mem_nhds
    (hF.isOpen_compl.mem_nhds (hbase t ht))

/-- A smooth moving seed near a regular reference orbit has a smooth positive first
hit on the entire original open signed section, provided the reference arc is
separated from the closure of every far part of that section.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–250,
and §2.4, lines 265–274; `coord/PROOF_ROUTE.md`, Section 2, items 3–4. This is the
explicit analytic expansion of the omitted finite branch continuation in
`G08_OpenSectionFinitePassage`, not an additional hypothesis on the final target.

Proof:

1. Identify `Plane` with `ℝ × ℝ` using `ContinuousLinearEquiv.finTwoArrow`, and
transport the field, reference path, seed and section through this equivalence.
Let v be the nonzero initial reference velocity, and put n=(-v.2,v.1). The incoming
section i(q,x)=b(q)+x*n is jointly smooth and injective in x; its determinant with v
is -(v.1²+v.2²), hence nonzero. Use the fixed outgoing section o(q,y)=σ(y), whose
injectivity follows from `S.left_inverse`. Choose 0<r₀<S.radius and use field domain
`U ×ˢ univ`. Both entire section products lie in this domain. The given endpoint
determinant is the required outgoing transversality. These data meet every
hypothesis of `Hilbert16.localPassage` (G09E_LocalPassage).

2. Apply that theorem and restrict its input coordinate to x=0. It supplies one
jointly smooth path c(q,t), a smooth time τ(q)=θ(q,0), and smooth signed coordinate
h(q)=(P(q,0)).2. They satisfy the ODE and endpoint identities, τ(0)=L, h(0)=0,
and c(0,t)=γ(t) for 0≤t≤L, on a common open time interval containing [0,L].
Choose 0<η<min(r₀,R), where R is its output chart radius. Every reference hit on
σ '' [-η,η] before L would be a hit on `S.image`, contrary to `hnoHit`.
Apply the last, closed-patch avoidance clause of `localPassage` at this η and
restrict parameters accordingly. It gives |h(q)|<η and excludes all of
σ '' [-η,η] for 0≤t<τ(q). This uses the closed-patch clause, whose proof depends
on G09E_CompactFirstHitStability; selected-window uniqueness alone is insufficient.

3. Return to `Plane` and fix F=closure(σ '' (I \ (-η,η))), where
I=(-S.radius,S.radius). Its complement N is open. By `hfar` and the reference
agreement, c(0,t) lies in N on [0,L]. Since c is defined on an open time extension,
continuity at L yields h₀>0 such that c(0,t) also lies in N for L≤t≤L+h₀;
choose h₀ strictly below the available time margin. The compact interval
[0,L+h₀] therefore lies in the time domain and its entire base path lies in N.
At each of its times joint continuity gives a product neighborhood of (0,t) on
which c stays in N. Apply `IsCompact.mem_prod_nhdsSet_of_forall`
(C08_CompactProductNeighborhood) to get one parameter neighborhood where c stays
in N throughout this compact interval. Intersect with the previously obtained
open parameter domain and take an open neighborhood of zero inside it.

4. Choose δ>0 smaller than h₀ and the left time margin. Shrink the parameter
neighborhood again using continuity of τ and τ(0)=L>0 to ensure 0<τ(q)<L+δ.
Restrict c to J=(-δ,L+δ). All smoothness, ODE, endpoint and reference identities
persist. For a supposed earlier hit c(q,t)=σ(y), y∈I, either |y|≤η, contradicting
the closed central patch avoidance, or |y|>η. In the latter case y belongs to
I \ (-η,η), so σ(y) belongs to F, whereas 0≤t<τ(q)<L+δ<L+h₀ implies
c(q,t)∈N. This is also a contradiction. Thus the path avoids the whole original
section at every time in [0,τ(q)). No assertion about γ outside [0,L], global
flow completeness, compactness of `S.image`, or endpoint extension of σ is used.
-/
theorem openSectionFinitePassage
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) (U ×ˢ univ))
    (L : ℝ) (hL : 0 < L) (γ : ℝ → Plane)
    (hγode : ∀ t ∈ Icc 0 L, HasDerivAt γ (X 0 (γ t)) t)
    (hγregular : ∀ t ∈ Icc 0 L, X 0 (γ t) ≠ 0)
    (b : Q → Plane) (hb : ContDiffOn ℝ ∞ b U) (hbzero : b 0 = γ 0)
    (S : SignedSection) (hcenter : S.parametrization 0 = γ L)
    (htransverse :
      (deriv S.parametrization 0) 0 * X 0 (γ L) 1 -
        (deriv S.parametrization 0) 1 * X 0 (γ L) 0 ≠ 0)
    (hnoHit : ∀ t ∈ Ico 0 L, γ t ∉ S.image)
    (hfar : ∀ η : ℝ, 0 < η → η < S.radius →
      Disjoint (γ '' Icc 0 L)
        (closure (S.parametrization '' (Ioo (-S.radius) S.radius \ Ioo (-η) η)))) :
    ∃ (W : Set Q) (δ : ℝ) (τ h : Q → ℝ) (c : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ τ W ∧ ContDiffOn ℝ ∞ h W ∧
      ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ c p.1 p.2) (W ×ˢ Ioo (-δ) (L + δ)) ∧
      τ 0 = L ∧ h 0 = 0 ∧
      (∀ t ∈ Icc 0 L, c 0 t = γ t) ∧
      ∀ q ∈ W,
        τ q ∈ Ioo 0 (L + δ) ∧ h q ∈ Ioo (-S.radius) S.radius ∧
        c q 0 = b q ∧ c q (τ q) = S.parametrization (h q) ∧
        (∀ t ∈ Ioo (-δ) (L + δ), HasDerivAt (c q) (X q (c q t)) t) ∧
        ∀ t ∈ Ico 0 (τ q), c q t ∉ S.image := by
  classical
  let E : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω' : Set (Q × (ℝ × ℝ)) := U ×ˢ univ
  let X' : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun q z ↦ E (X q (E.symm z))
  let γ' : ℝ → ℝ × ℝ := fun t ↦ E (γ t)
  have hΩ' : IsOpen Ω' := hU.prod isOpen_univ
  have hX' : ContDiffOn ℝ ∞ (fun p : Q × (ℝ × ℝ) ↦ X' p.1 p.2) Ω' :=
    E.contDiff.comp_contDiffOn (hX.comp
      (contDiffOn_fst.prodMk (E.symm.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun _ hp ↦ ⟨hp.1, mem_univ _⟩))
  have hγ' (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt γ' (X' 0 (γ' t)) t := by
    simpa [γ', X', Function.comp_def] using
      E.hasFDerivAt.comp_hasDerivAt t (hγode t ht)
  have hγΩ' (t : ℝ) (_ht : t ∈ Icc 0 L) : (0, γ' t) ∈ Ω' :=
    ⟨hzero, mem_univ _⟩
  have hγreg' (t : ℝ) (ht : t ∈ Icc 0 L) : X' 0 (γ' t) ≠ 0 := by
    simpa [X', γ'] using hγregular t ht
  let v := E (X 0 (γ 0))
  have hv : v ≠ 0 := by
    simpa [v] using hγregular 0 ⟨le_rfl, hL.le⟩
  let n : ℝ × ℝ := (-v.2, v.1)
  have hn : n ≠ 0 := perpendicular_ne_zero hv
  let i : Q → ℝ → ℝ × ℝ := fun q x ↦ E (b q) + x • n
  let o : Q → ℝ → ℝ × ℝ := fun _ y ↦ E (S.parametrization y)
  let r₀ : ℝ := S.radius / 2
  have hr₀ : 0 < r₀ := half_pos S.radius_pos
  have hr₀S : r₀ < S.radius := half_lt_self S.radius_pos
  have hsmall : Ioo (-r₀) r₀ ⊆ Ioo (-S.radius) S.radius := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hr₀S⟩
  have hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U ×ˢ Ioo (-r₀) r₀) :=
    (E.contDiff.comp_contDiffOn (hb.comp (s := U ×ˢ Ioo (-r₀) r₀) contDiffOn_fst (fun _ h ↦
      h.1))).add
      (contDiffOn_snd.smul contDiffOn_const)
  have ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-r₀) r₀) :=
    E.contDiff.comp_contDiffOn
      (S.parametrization_smooth.comp (s := U ×ˢ Ioo (-r₀) r₀) contDiffOn_snd (fun _ h ↦ hsmall h.2))
  have hi_inj : ∀ q ∈ U, InjOn (i q) (Ioo (-r₀) r₀) := by
    intro q _ x _ y _ h
    exact smul_left_injective ℝ hn (add_left_cancel h)
  have ho_inj : ∀ q ∈ U, InjOn (o q) (Ioo (-r₀) r₀) := by
    intro q _ x hx y hy h
    have hxy := congrArg S.coordinate (E.injective h)
    simpa only [S.left_inverse x (hsmall hx), S.left_inverse y (hsmall hy)] using hxy
  have hi_mem : ∀ q ∈ U, ∀ x ∈ Ioo (-r₀) r₀, (q, i q x) ∈ Ω' :=
    fun _ hq _ _ ↦ ⟨hq, mem_univ _⟩
  have ho_mem : ∀ q ∈ U, ∀ y ∈ Ioo (-r₀) r₀, (q, o q y) ∈ Ω' :=
    fun _ hq _ _ ↦ ⟨hq, mem_univ _⟩
  have hi_base : i 0 0 = γ' 0 := by simp [i, γ', hbzero]
  have ho_base : o 0 0 = γ' L := by simp [o, γ', hcenter]
  have hi_trans : (deriv (i 0) 0).1 * (X' 0 (γ' 0)).2 -
      (deriv (i 0) 0).2 * (X' 0 (γ' 0)).1 ≠ 0 := by
    have hd : deriv (i 0) 0 = n := by
      simpa [i] using (((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (E (b 0))).deriv
    rw [hd]
    simp only [X', γ', E.symm_apply_apply]
    exact perpendicular_det_ne_zero hv
  have ho_trans : (deriv (o 0) 0).1 * (X' 0 (γ' L)).2 -
      (deriv (o 0) 0).2 * (X' 0 (γ' L)).1 ≠ 0 := by
    have hd : deriv (o 0) 0 = E (deriv S.parametrization 0) := deriv_section_coordinates S
    rw [hd]
    have hE (z : Plane) : E z = (z 0, z 1) := rfl
    simp only [X', γ', E.symm_apply_apply]
    simpa only [hE] using htransverse
  obtain ⟨V, r, R, w, ε, C, P, θ, c, sign,
      hV, h0V, hVU, hr, hrr₀, hR, hRr₀, hw, hwL, hε, hC, hγC, hregC,
      hsource, htarget, hPfst, hPinvfst, hP, hPinv, hP0, hθ, hθ0, hθmem,
      hc, hc0, hcend, hcderiv, hcC, hcγ, hunique, hderiv, hsign, hpos,
      hinvderiv, hback, hfirst⟩ :=
    localPassage U 0 Ω' X' hU hzero hΩ' hX' L γ' hL hγ' hγΩ' hγreg'
      r₀ hr₀ i o hi ho hi_inj ho_inj hi_mem ho_mem hi_base ho_base hi_trans ho_trans
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀
  have har₀ : a < r₀ := half_lt_self hr₀
  have haS : a < S.radius := har₀.trans hr₀S
  have hano : ∀ t ∈ Ico 0 L, ∀ y ∈ Icc (-a) a, γ' t ≠ o 0 y := by
    intro t ht y hy heq
    apply hnoHit t ht
    refine ⟨y, ⟨?_, ?_⟩, (E.injective heq).symm⟩
    · linarith [hy.1]
    · linarith [hy.2]
  obtain ⟨W₀, d, hW₀, h0W₀, hW₀V, hd, hdr, havoid⟩ := hfirst a ha har₀ hano
  have hWsource (q : Q) (hq : q ∈ W₀) : (q, 0) ∈ P.source := by
    rw [hsource]
    exact ⟨hW₀V hq, ⟨by linarith, hr⟩⟩
  have h0d : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  let τ : Q → ℝ := fun q ↦ θ q 0
  let h : Q → ℝ := fun q ↦ (P (q, 0)).2
  let c₀ : Q → ℝ → Plane := fun q t ↦ E.symm (c q 0 t)
  let J : Set ℝ := Ioo (-ε) (L + w + ε)
  have hτ : ContDiffOn ℝ ∞ τ W₀ :=
    hθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ hWsource q hq)
  have hh : ContDiffOn ℝ ∞ h W₀ :=
    (hP.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ hWsource q hq)).snd
  have hc₀ : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ c₀ p.1 p.2) (W₀ ×ˢ J) :=
    E.symm.contDiff.comp_contDiffOn (hc.comp
      ((contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd)
      (fun p hp ↦ ⟨hWsource p.1 hp.1, hp.2⟩))
  have hc₀γ (t : ℝ) (ht : t ∈ Icc 0 L) : c₀ 0 t = γ t := by
    simp only [c₀, hcγ t ht, γ', E.symm_apply_apply]
  have htime : Icc 0 L ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- One product neighborhood controls the same path on the whole compact reference arc.
  let F : Set Plane :=
    closure (S.parametrization '' (Ioo (-S.radius) S.radius \ Ioo (-a) a))
  have hF : IsClosed F := isClosed_closure
  have hbase (t : ℝ) (ht : t ∈ Icc 0 L) : c₀ 0 t ∈ Fᶜ := by
    rw [hc₀γ t ht]
    exact Set.disjoint_left.mp (hfar a ha haS) ⟨t, ht, rfl⟩
  let Good : Set (Q × ℝ) := {p | c₀ p.1 p.2 ∈ Fᶜ}
  have hGood : Good ∈ (nhds (0 : Q)) ×ˢ (nhdsSet (Icc 0 L)) :=
    compact_arc_avoidance hc₀.continuousOn hW₀ isOpen_Ioo h0W₀ htime hF hbase
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hGood
  obtain ⟨A₀, hA₀A, hA₀, h0A₀⟩ := mem_nhds_iff.mp hA
  have hBL : B ∈ nhds L := mem_nhdsSet_iff_forall.mp hB L ⟨hL.le, le_rfl⟩
  obtain ⟨β, hβ, hβB⟩ := Metric.mem_nhds_iff.mp hBL
  let δ : ℝ := min ε β / 2
  have hδ : 0 < δ := half_pos (lt_min hε hβ)
  have hδε : δ < ε := (half_lt_self (lt_min hε hβ)).trans_le (min_le_left _ _)
  have hδβ : δ < β := (half_lt_self (lt_min hε hβ)).trans_le (min_le_right _ _)
  have hnewtime : Ioo (-δ) (L + δ) ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htimeB (t : ℝ) (ht : t ∈ Ico 0 (L + δ)) : t ∈ B := by
    by_cases htL : t ≤ L
    · exact subset_of_mem_nhdsSet hB ⟨ht.1, htL⟩
    · apply hβB
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
  have hτ0 : τ 0 = L := hθ0
  have hτnear : {q | τ q ∈ Ioo 0 (L + δ)} ∈ nhds (0 : Q) := by
    apply (hτ.continuousOn.continuousAt (hW₀.mem_nhds h0W₀)).preimage_mem_nhds
    apply isOpen_Ioo.mem_nhds
    rw [hτ0]
    exact ⟨hL, by linarith⟩
  obtain ⟨A₁, hA₁sub, hA₁, h0A₁⟩ := mem_nhds_iff.mp hτnear
  let W := W₀ ∩ A₀ ∩ A₁
  have hW : IsOpen W := (hW₀.inter hA₀).inter hA₁
  have h0W : (0 : Q) ∈ W := ⟨⟨h0W₀, h0A₀⟩, h0A₁⟩
  have hWW₀ : W ⊆ W₀ := fun _ hq ↦ hq.1.1
  refine ⟨W, δ, τ, h, c₀, hW, h0W, (fun q hq ↦ hVU (hW₀V (hWW₀ hq))), hδ,
    hτ.mono hWW₀, hh.mono hWW₀, hc₀.mono (Set.prod_mono hWW₀ hnewtime),
    hτ0, ?_, hc₀γ, ?_⟩
  · change (P (0, 0)).2 = 0
    simp only [hP0]
  · intro q hq
    have hq₀ := hWW₀ hq
    have hqP := hWsource q hq₀
    have hτq := hA₁sub hq.2
    have hhq := (havoid q hq₀ 0 h0d).1
    refine ⟨hτq, ⟨by linarith [hhq.1], by linarith [hhq.2]⟩, ?_, ?_, ?_, ?_⟩
    · simp only [c₀, hc0 (q, 0) hqP, i, zero_smul, add_zero, E.symm_apply_apply]
    · simp only [c₀, τ, h, hcend (q, 0) hqP, o, E.symm_apply_apply]
    · intro t ht
      simpa [c₀, Function.comp_def, X'] using
        E.symm.hasFDerivAt.comp_hasDerivAt t (hcderiv (q, 0) hqP t (hnewtime ht))
    · intro t ht hhit
      obtain ⟨y, hy, heq⟩ := hhit
      by_cases hya : y ∈ Icc (-a) a
      · apply (havoid q hq₀ 0 h0d).2 t ht y hya
        change c q 0 t = E (S.parametrization y)
        rw [heq]
        exact (E.apply_symm_apply _).symm
      · have hynot : y ∉ Ioo (-a) a := fun hyo ↦ hya (Ioo_subset_Icc_self hyo)
        have hyF : S.parametrization y ∈ F := subset_closure ⟨y, ⟨hy, hynot⟩, rfl⟩
        have htB := htimeB t ⟨ht.1, ht.2.trans hτq.2⟩
        have hnot := hAB (show (q, t) ∈ A ×ˢ B from ⟨hA₀A hq.1.2, htB⟩)
        exact hnot (heq ▸ hyF)

end Hilbert16.SeparatrixGap
