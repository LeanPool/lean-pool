/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A common smooth domain for normalized positive passages
Source: corrected forward passage in manuscript §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2 item 4. -/

@[expose] public section

open Set
open scoped ContDiff
namespace Hilbert16

/- Compare in the original state coordinate, so competitors need not be positive. -/
private theorem eqOn_exp_of_normalized_ode
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (Ω : Set (Q × ℝ × ℝ)) (hΩ : IsOpen Ω) (E : Q → ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : Q × ℝ × ℝ ↦ E z.1 z.2.1 z.2.2) Ω)
    (p : Q) (r s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (z φ : ℝ → ℝ)
    (hz : ContinuousOn z (Icc s 1)) (hφ : ContinuousOn φ (Icc s 1))
    (hzinit : z s = 1) (hφinit : φ s = 0)
    (hzΩ : ∀ y ∈ Icc s 1, (p, z y, y) ∈ Ω)
    (hφΩ : ∀ y ∈ Icc s 1, (p, Real.exp (φ y), y) ∈ Ω)
    (hzode : ∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-r + E p (z y) y) / y) y)
    (hφode : ∀ y ∈ Ioo s 1, HasDerivAt φ ((-r + E p (Real.exp (φ y)) y) / y) y) :
    ∀ y ∈ Icc s 1, z y = Real.exp (φ y) := by
  intro y hy
  let U : Set ((Q × ℝ) × ℝ × ℝ) :=
    {w | 0 < w.2.1 ∧ (w.1.1, w.2.2, w.2.1) ∈ Ω}
  let G : ((Q × ℝ) × ℝ × ℝ) → ((Q × ℝ) × ℝ × ℝ) :=
    fun w ↦ (0, 1, w.2.2 * (-w.1.2 + E w.1.1 w.2.2 w.2.1) / w.2.1)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd.fst).inter
    (hΩ.preimage (continuous_fst.fst.prodMk
      (continuous_snd.snd.prodMk continuous_snd.fst)))
  have hG : ContDiffOn ℝ 1 G U := by
    have hmap : ContDiff ℝ ∞ (fun w : (Q × ℝ) × ℝ × ℝ ↦
        (w.1.1, w.2.2, w.2.1)) :=
      contDiff_fst.fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)
    have hfield : ContDiffOn ℝ ∞ (fun w : (Q × ℝ) × ℝ × ℝ ↦
        w.2.2 * (-w.1.2 + E w.1.1 w.2.2 w.2.1) / w.2.1) U :=
      (contDiffOn_snd.snd.mul (contDiffOn_fst.snd.neg.add
        (hE.comp (s := U) hmap.contDiffOn (fun _ hw ↦ hw.2)))).div contDiffOn_snd.fst
        (fun w hw ↦ ne_of_gt hw.1)
    exact (contDiffOn_const.prodMk (contDiffOn_const.prodMk hfield)).of_le (by simp)
  have heq := continuousEndpointUniqueness U G hU hG (Icc s 1) ordConnected_Icc
    s ⟨le_rfl, hs1⟩ (fun t ↦ ((p, r), t, z t)) (fun t ↦ ((p, r), t, Real.exp (φ t)))
    (continuousOn_const.prodMk (continuousOn_id.prodMk hz))
    (continuousOn_const.prodMk (continuousOn_id.prodMk
      (Real.continuous_exp.comp_continuousOn hφ)))
    (fun t ht ↦ ⟨lt_of_lt_of_le hs ht.1, hzΩ t ht⟩)
    (fun t ht ↦ ⟨lt_of_lt_of_le hs ht.1, hφΩ t ht⟩)
    (by
      intro t ht
      have ht' : t ∈ Ioo s 1 := by simpa only [interior_Icc] using ht
      exact (hasDerivAt_const t (p, r)).prodMk
        ((hasDerivAt_id t).prodMk (hzode t ht')))
    (by
      intro t ht
      have ht' : t ∈ Ioo s 1 := by simpa only [interior_Icc] using ht
      have hder : HasDerivAt (fun u ↦ Real.exp (φ u))
          (Real.exp (φ t) * (-r + E p (Real.exp (φ t)) t) / t) t := by
        convert (hφode t ht').exp using 1
        ring
      exact (hasDerivAt_const t (p, r)).prodMk ((hasDerivAt_id t).prodMk hder))
    (by rw [hzinit, hφinit, Real.exp_zero])
  exact congrArg (fun w : (Q × ℝ) × ℝ × ℝ ↦ w.2.2) (heq hy)

/-- Glue actual positive reference passages into one smooth independent-rate family.
Source: manuscript §2.4, lines 265–274; positive-orbit proof steps 4–5.

Only the existence of actual reference paths is assumed. Their choice need not depend
continuously on parameters, and `nu` need not be continuous. No compactness of `P` is needed.

Proof:
1. On the open set of `((p,r),y,x)` with `y>0` and `(p,x,y)` in `Ω`, use the smooth
field `x*(-r+E p x y)/y`. Fix a reference `p∈P`, `s∈(0,1)` and use `href` to obtain
a continuous positive reference on `[s,1]`. This graph lies in the field domain and
solves the equation on its interior, exactly as required by smoothNonautonomousFlow.
2. Apply that theorem with parameter `(p,r)`, reference rate `nu p`, initial time `s`
and initial value `1`. Pull its open initial-data neighborhood back under
`(p,r,s) ↦ ((p,r),s,1)`. Restrict to positive initial times. The reference solution is
positive on the compact interval `[s,1]`. Positivity of the local smooth family is
open. The compact-product neighborhood theorem gives an open data neighborhood and
an open time neighborhood of `[s,1]` on whose product the solution stays positive.
Choose a smaller open interval containing `[s,1]` in that time neighborhood and in
the original flow interval; also ensure it consists of positive times. Restrict the
data neighborhood further so every initial time lies in this interval. This is
possible since the reference initial time lies in its interior. Each resulting
product is an open chart with the displayed positivity, original-field ODE and
initial identity. Its reference slice covers the entire `[s,1]`.
3. Take the union of these products over all reference data. On overlaps, two chart
solutions have the same `(p,r,s)` and value `1` at `s`; both time intervals contain
`s`. Smooth ODE uniqueness on their connected intersection identifies the solutions
there. Thus a pointwise choice of a chart value defines one function on the union,
independent of the choice. Extend it arbitrarily outside the union. Near each point
it equals one chart on an open neighborhood, hence the resulting function is jointly
smooth. Uncurry/curry the parameter pair to obtain `Z p r s y`.
4. Each nonempty time fiber is a union of intervals all containing the same `s`, so
it is order-connected. Every chart contains the diagonal `y=s`, where its solution
is `1`; positivity, domain membership and the ODE transfer locally from the chart.
5. For an original datum `p∈P, s∈(0,1)`, one of the reference charts covers `[s,1]`.
Compare any continuous competitor in `Ω` with its local flow, on that entire closed
interval, using the interior ODE. The comparison theorem permits endpoints without
ambient derivatives. Every point of the glued solution equals this reference chart
where both are defined, so the competitor equals `Z p (nu p) s` on `[s,1]`.
If `P` is empty, take the empty domain and an arbitrary total function. No uniform
neighborhood at `s=0`, or for all initial states, is asserted.
-/
theorem normalizedPositiveFlowAtlas
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P : Set Q) (Ω : Set (Q × ℝ × ℝ)) (hΩ : IsOpen Ω)
    (E : Q → ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : Q × ℝ × ℝ ↦ E z.1 z.2.1 z.2.2) Ω)
    (nu : Q → ℝ)
    (href : ∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∃ z : ℝ → ℝ, ContinuousOn z (Icc s 1) ∧ z s = 1 ∧
        (∀ y ∈ Icc s 1, 0 < z y ∧ (p, z y, y) ∈ Ω) ∧
        (∀ y ∈ Ioo s 1,
          HasDerivAt z (z y * (-nu p + E p (z y) y) / y) y)) :
    ∃ (A : Set ((Q × ℝ) × ℝ × ℝ)) (Z : Q → ℝ → ℝ → ℝ → ℝ),
      IsOpen A ∧
      (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc s 1, ((p, nu p), s, y) ∈ A) ∧
      ContDiffOn ℝ ∞
        (fun z : (Q × ℝ) × ℝ × ℝ ↦ Z z.1.1 z.1.2 z.2.1 z.2.2) A ∧
      (∀ (p : Q) (r s : ℝ), OrdConnected {y : ℝ | ((p, r), s, y) ∈ A}) ∧
      (∀ z ∈ A,
        0 < z.2.1 ∧ 0 < z.2.2 ∧ 0 < Z z.1.1 z.1.2 z.2.1 z.2.2 ∧
        (z.1.1, Z z.1.1 z.1.2 z.2.1 z.2.2, z.2.2) ∈ Ω ∧
        (z.1, z.2.1, z.2.1) ∈ A ∧ Z z.1.1 z.1.2 z.2.1 z.2.1 = 1 ∧
        HasDerivAt (Z z.1.1 z.1.2 z.2.1)
          (Z z.1.1 z.1.2 z.2.1 z.2.2 *
            (-z.1.2 + E z.1.1 (Z z.1.1 z.1.2 z.2.1 z.2.2) z.2.2) / z.2.2) z.2.2) ∧
      (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ → ℝ,
        ContinuousOn z (Icc s 1) → z s = 1 →
        (∀ y ∈ Icc s 1, (p, z y, y) ∈ Ω) →
        (∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-nu p + E p (z y) y) / y) y) →
        ∀ y ∈ Icc s 1, z y = Z p (nu p) s y) := by
  classical
  -- Use the same normalized ODE in logarithmic state coordinates. This replaces the
  -- compact positivity shrink in docstring steps 1–2: exponentiation makes every
  -- chart positive, and the flow domain itself forces positive observation times.
  let D : Set ((Q × ℝ) × ℝ × ℝ) :=
    {z | 0 < z.2.1 ∧ (z.1.1, Real.exp z.2.2, z.2.1) ∈ Ω}
  let F : (Q × ℝ) → ℝ → ℝ → ℝ :=
    fun p y u ↦ (-p.2 + E p.1 (Real.exp u) y) / y
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_snd.fst).inter
    (hΩ.preimage (continuous_fst.fst.prodMk
      (Real.continuous_exp.comp continuous_snd.snd |>.prodMk continuous_snd.fst)))
  have hF : ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ × ℝ ↦ F z.1 z.2.1 z.2.2) D := by
    have hmap : ContDiff ℝ ∞ (fun z : (Q × ℝ) × ℝ × ℝ ↦
        (z.1.1, Real.exp z.2.2, z.2.1)) :=
      contDiff_fst.fst.prodMk (contDiff_snd.snd.exp.prodMk contDiff_snd.fst)
    exact ((contDiffOn_fst.snd.neg).add
      (hE.comp (s := D) hmap.contDiffOn (fun _ hz ↦ hz.2))).div contDiffOn_snd.fst
        (fun z hz ↦ ne_of_gt hz.1)
  let R := {d : Q × ℝ // d.1 ∈ P ∧ d.2 ∈ Ioo (0 : ℝ) 1}
  have href' (i : R) := href i.val.1 i.property.1 i.val.2 i.property.2
  choose γ hγ using href'
  have hflows (i : R) := smoothNonautonomousFlow D F hD hF
    i.val.2 1 i.val.2 (i.val.1, nu i.val.1) (fun y ↦ Real.log (γ i y))
    i.property.2.2.le ⟨le_rfl, i.property.2.2.le⟩
    ((hγ i).1.log (fun y hy ↦ ne_of_gt ((hγ i).2.2.1 y hy).1))
    (by
      intro y hy
      have hp := ((hγ i).2.2.1 y (Ioo_subset_Icc_self hy)).1
      convert ((hγ i).2.2.2 y hy).log (ne_of_gt hp) using 1
      dsimp [F]
      rw [Real.exp_log hp]
      field_simp)
    (by
      intro y hy
      refine ⟨lt_of_lt_of_le i.property.2.1 hy.1, ?_⟩
      dsimp
      rw [Real.exp_log ((hγ i).2.2.1 y hy).1]
      exact ((hγ i).2.2.1 y hy).2)
  choose ε W Φ hflow using hflows
  let J (i : R) : Set ℝ := Ioo (i.val.2 - ε i) (1 + ε i)
  have hε (i : R) : 0 < ε i := (hflow i).1
  have hW (i : R) : IsOpen (W i) := (hflow i).2.1
  have hbase (i : R) : ((i.val.1, nu i.val.1), i.val.2, 0) ∈ W i := by
    simpa [(hγ i).2.1] using (hflow i).2.2.1
  have htime (i : R) (d) (hd : d ∈ W i) : d.2.1 ∈ J i :=
    (hflow i).2.2.2.1 d hd
  have hsmooth (i : R) : ContDiffOn ℝ ∞
      (fun z : ((Q × ℝ) × ℝ × ℝ) × ℝ ↦ Φ i z.1 z.2) (W i ×ˢ J i) :=
    (hflow i).2.2.2.2.1
  have hinit (i : R) (d) (hd : d ∈ W i) : Φ i d d.2.1 = d.2.2 :=
    (hflow i).2.2.2.2.2.1 d hd
  have hmaps (i : R) (d) (hd : d ∈ W i) (y) (hy : y ∈ J i) :
      (d.1, y, Φ i d y) ∈ D := (hflow i).2.2.2.2.2.2.1 d hd y hy
  have hode (i : R) (d) (hd : d ∈ W i) (y) (hy : y ∈ J i) :
      HasDerivAt (Φ i d) (F d.1 y (Φ i d y)) y :=
    (hflow i).2.2.2.2.2.2.2.1 d hd y hy
  have hcont (i : R) (d) (hd : d ∈ W i) : ContinuousOn (Φ i d) (J i) :=
    (hsmooth i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hd, hy⟩)
  have hcompat (i j : R) (d) (hi : d ∈ W i) (hj : d ∈ W j)
      (y) (hyi : y ∈ J i) (hyj : y ∈ J j) : Φ i d y = Φ j d y := by
    exact (hflow j).2.2.2.2.2.2.2.2.2 d hj (J i) ordConnected_Ioo (htime i d hi)
      (Φ i d) (hcont i d hi)
      (fun t ht ↦ hode i d hi t (interior_subset ht))
      (hmaps i d hi) (hinit i d hi) y ⟨hyi, hyj⟩
  let B (i : R) : Set ((Q × ℝ) × ℝ × ℝ) :=
    {z | (z.1, z.2.1, (0 : ℝ)) ∈ W i ∧ z.2.2 ∈ J i}
  have hB (i : R) : IsOpen (B i) :=
    ((hW i).preimage (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_const))).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  let A : Set ((Q × ℝ) × ℝ × ℝ) := ⋃ i, B i
  have hA : IsOpen A := isOpen_iUnion hB
  let L : ((Q × ℝ) × ℝ × ℝ) → ℝ := fun z ↦
    if hz : ∃ i, z ∈ B i then Φ (Classical.choose hz) (z.1, z.2.1, 0) z.2.2 else 0
  have hL (i : R) (z) (hz : z ∈ B i) : L z = Φ i (z.1, z.2.1, 0) z.2.2 := by
    have hex : ∃ j, z ∈ B j := ⟨i, hz⟩
    dsimp [L]
    rw [dite_eq_left hex]
    exact hcompat _ i _ (Classical.choose_spec hex).1 hz.1 _
      (Classical.choose_spec hex).2 hz.2
  have hlocal (i : R) (z) (hz : z ∈ B i) :
      Filter.EventuallyEq (nhds z) L (fun w ↦ Φ i (w.1, w.2.1, 0) w.2.2) := by
    filter_upwards [(hB i).mem_nhds hz] with w hw
    exact hL i w hw
  have hLsmooth : ContDiffOn ℝ ∞ L A := by
    apply hA.contDiffOn_iff.mpr
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hcomp : ContDiffOn ℝ ∞ (fun w : (Q × ℝ) × ℝ × ℝ ↦
        Φ i (w.1, w.2.1, 0) w.2.2) (B i) :=
      (hsmooth i).comp
        ((contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).prodMk
          contDiff_snd.snd).contDiffOn (fun w hw ↦ hw)
    exact (hcomp.contDiffAt ((hB i).mem_nhds hi)).congr_of_eventuallyEq (hlocal i z hi)
  let Z : Q → ℝ → ℝ → ℝ → ℝ := fun p r s y ↦ Real.exp (L ((p, r), s, y))
  have hZ (i : R) (p : Q) (r s y : ℝ) (hw : ((p, r), s, 0) ∈ W i)
      (hy : y ∈ J i) : Z p r s y = Real.exp (Φ i ((p, r), s, 0) y) := by
    dsimp [Z]
    rw [hL i _ ⟨hw, hy⟩]
  have hZode (i : R) (p : Q) (r s y : ℝ) (hw : ((p, r), s, 0) ∈ W i)
      (hy : y ∈ J i) : HasDerivAt (Z p r s)
        (Z p r s y * (-r + E p (Z p r s y) y) / y) y := by
    have heq : Filter.EventuallyEq (nhds y) (Z p r s)
        (fun t ↦ Real.exp (Φ i ((p, r), s, 0) t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact hZ i p r s t hw ht
    have hd := (hode i _ hw y hy).exp
    rw [hZ i p r s y hw hy]
    convert hd.congr_of_eventuallyEq heq using 1
    dsimp [F]
    ring
  have hcover (p) (hp : p ∈ P) (s) (hs : s ∈ Ioo (0 : ℝ) 1)
      (y) (hy : y ∈ Icc s 1) : ((p, nu p), s, y) ∈ A := by
    let i : R := ⟨(p, s), hp, hs⟩
    apply mem_iUnion.mpr
    refine ⟨i, hbase i, ?_⟩
    exact ⟨by dsimp [J, i]; linarith [hε i, hy.1],
      by dsimp [J]; linarith [hε i, hy.2]⟩
  refine ⟨A, Z, hA, hcover, hLsmooth.exp, ?_, ?_, ?_⟩
  · intro p r s
    constructor
    intro a ha b hb y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    by_cases hys : y ≤ s
    · exact mem_iUnion.mpr ⟨i, hi.1,
        ordConnected_Ioo.out hi.2 (htime i _ hi.1) ⟨hy.1, hys⟩⟩
    · exact mem_iUnion.mpr ⟨j, hj.1,
        ordConnected_Ioo.out (htime j _ hj.1) hj.2 ⟨(le_of_not_ge hys), hy.2⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hs := htime i _ hi.1
    have hm := hmaps i _ hi.1 _ hi.2
    refine ⟨(hmaps i _ hi.1 _ hs).1, hm.1, Real.exp_pos _, ?_,
      mem_iUnion.mpr ⟨i, hi.1, hs⟩, ?_, hZode i _ _ _ _ hi.1 hi.2⟩
    · rw [hZ i _ _ _ _ hi.1 hi.2]
      exact hm.2
    · rw [hZ i _ _ _ _ hi.1 hs, hinit i _ hi.1]
      exact Real.exp_zero
  · intro p hp s hs z hz hzinit hzΩ hzode y hy
    let i : R := ⟨(p, s), hp, hs⟩
    have hd : ((p, nu p), s, 0) ∈ W i := hbase i
    have hJ : Icc s 1 ⊆ J i := by
      intro t ht
      exact ⟨by dsimp [J, i]; linarith [hε i, ht.1],
        by linarith [hε i, ht.2]⟩
    rw [hZ i p (nu p) s y hd (hJ hy)]
    exact eqOn_exp_of_normalized_ode Ω hΩ E hE p (nu p) s hs.1 hs.2.le z _ hz
      ((hcont i _ hd).mono hJ) hzinit (hinit i _ hd) hzΩ
      (fun t ht ↦ (hmaps i _ hd t (hJ ht)).2) hzode
      (fun t ht ↦ hode i _ hd t (hJ (Ioo_subset_Icc_self ht))) y hy

end Hilbert16
