/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Geometry.SmoothCoordinateChart
public import LeanPool.Hilbert16.Proof.Geometry.QuadrantFrontier
public import LeanPool.Hilbert16.Proof.Geometry.LinearSector
public import Mathlib.Tactic.Linarith

/-!
# Transverse inner sectors for three strict sublevel inequalities

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom`
(4), line 193; transverse intersections in (3), lines 187–189.
DAG node: `G01Q_TransverseSector`.

The coordinate map is exactly the pair of vanishing functions. The negative third
function remains negative on the chart source. The theorem supplies the local domain
and frontier, the two used smooth boundary half-arcs, and their convex tangent sector
with Euclidean aperture strictly between zero and pi.

The functions live on ordinary real pairs. Only the angle calculation uses their
coordinate realization in `EuclideanSpace ℝ (Fin 2)`. In particular, no inner product
is imposed on the default product norm. All auxiliary notation below is local `let`
data; there are no new global definitions or assumed geometric witnesses.

The three proof dependencies `G01Q_SmoothCoordinateChart`, `G01Q_QuadrantFrontier`
and `G01Q_LinearSector` are not yet stated. Their modules belong in the stage-3 proof
when available. This generic result does not import its consumer, ChebyshevGeometry.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set
open scoped ContDiff

/-- Two transverse vanishing factors and one negative factor give an actual inner corner.

Source: §2.1, Lemma `lem:geom` (4), line 193, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01Q_TransverseSector`.

Here smoothness near `p` is expressed by a common open set `W`. The set `Ω` is the
full simultaneous strict sublevel set, even outside `W`. The conclusion only asserts
local identities inside the open chart source. The two boundary curves extend smoothly
through parameter zero; the used branches have parameter in `[0,ρ)`. Their tangent
sector is convex, while no convexity of the nonlinear domain itself is asserted.

Proof (to be formalized in stage 3):

1. Apply `G01Q_SmoothCoordinateChart` on `W`, using the continuity of the smooth K.
   To describe its determinant bridge, write `DF(p)=(a,b)` and `DG(p)=(c,d)` in
   coordinate covectors. The derivative of `Φ=(F,G)` sends `(x,y)` to
   `(ax+by,cx+dy)` and has inverse `(u,v) ↦ ((du-bv)/Δ,(-cu+av)/Δ)`, where
   `Δ=ad-bc≠0`. Thus it is an actual continuous linear equivalence L. Continuity of
   the first derivatives and K gives a smaller open neighborhood on which Δ remains
   nonzero and K remains negative. The inverse function theorem supplies a local
   homeomorphism. Restrict its source to that neighborhood and then its target to
   a square `(-ρ,ρ)²` about zero, for some `ρ>0`. Its forward map is Φ on its
   source. At each target point, apply inverse smoothness to the corresponding
   invertible derivative; this gives a smooth inverse on the entire target square.
   This is stronger than merely knowing that the inverse is smooth at its center.

2. Put `α(t)=e.symm(-t,0)` and `β(t)=e.symm(0,-t)`. The same child gives their
   smoothness and injectivity on `(-ρ,ρ)`, and nonzero derivatives there. Indeed,
   the chain rule applies the inverse derivative to the nonzero coordinate vectors.
   At zero their derivatives are `L.symm(-1,0)` and `L.symm(0,-1)`. Applying L to
   a linear relation between these vectors proves their linear independence.

3. For every `z` in the source, K is negative and `e(z)=(F(z),G(z))`. Thus
   `z∈Ω` if and only if `e(z)` is in the open negative quadrant Q. This is the
   local set correspondence `e.IsImage Ω Q`. Apply `G01Q_QuadrantFrontier`:
   the closure of Q is the closed nonpositive quadrant, Q is open, and its frontier
   is the union B of the two nonpositive semiaxes. Local homeomorphisms preserve
   closure, interior and frontier on their open source and target. Consequently
   `e(source∩Ω)=target∩Q` and `e(source∩frontier Ω)=target∩B`, with the
   corresponding source-restricted preimage identity. Since zero belongs to B and
   `e(p)=0`, the point p lies on `frontier Ω`. No chart-edge boundary is added.

4. In the square target, B consists precisely of `(-t,0)` and `(0,-t)` for
   `0≤t<ρ`. Their inverse images are exactly the used halves of α and β, proving
   the exhaustive local frontier description. Their intersection is only p:
   applying e to `α(t)=β(u)` gives `(-t,0)=(0,-u)`, hence `t=u=0`.
   On the positive half of α, the factor values are `F=-t,G=0,K<0`; on the
   positive half of β they are `F=0,G=-t,K<0`. Thus these are used boundary
   branches rather than the unused positive semiaxes of the algebraic zero curves.

5. Write `v₁=α′(0)` and `v₂=β′(0)`. The derivative L has coordinates DF and DG.
   Apply `G01Q_LinearSector` to L. Every vector v has the unique expansion
   `v=(-DF(p)[v])*v₁+(-DG(p)[v])*v₂`. The simultaneous strict negative
   inequalities therefore define exactly the positive cone of these two rays.
   It is open, convex and nonempty (it contains `v₁+v₂`). The inverse-chart
   derivative identifies the rays with the tangents of the actual boundary arcs;
   the smooth quadrant model identifies their positive cone as the interior sector.

6. The coordinate realization `ι(v)=WithLp.toLp 2 ![v.1,v.2]` preserves the
   linear independence of the two tangent vectors. Their Euclidean angle is in
   `[0,π]`. Angle zero would make the second vector a positive multiple of the
   first, and angle pi would make it a negative multiple. Both contradict
   independence, so `0<θ<π`. This is the angle between boundary rays, not the
   potentially supplementary angle between normal covectors. The positive-cone
   equality selects the interior sector. Assemble these conclusions with the
   chart and exact frontier identities to obtain every stated clause.
-/
theorem transverseSector (F G K : (ℝ × ℝ) → ℝ) (W : Set (ℝ × ℝ)) (p : ℝ × ℝ)
    (hW : IsOpen W) (hp : p ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W)
    (hK : ContDiffOn ℝ ∞ K W) (hFp : F p = 0) (hGp : G p = 0) (hKp : K p < 0)
    (htrans : fderiv ℝ F p (1, 0) * fderiv ℝ G p (0, 1) -
      fderiv ℝ F p (0, 1) * fderiv ℝ G p (1, 0) ≠ 0) :
    let Ω : Set (ℝ × ℝ) := {z | F z < 0 ∧ G z < 0 ∧ K z < 0}
    let C : Set (ℝ × ℝ) := {v | fderiv ℝ F p v < 0 ∧ fderiv ℝ G p v < 0}
    let ι : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 ![v.1, v.2]
    ∃ (ρ : ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      let α : ℝ → ℝ × ℝ := fun t ↦ e.symm (-t, 0)
      let β : ℝ → ℝ × ℝ := fun t ↦ e.symm (0, -t)
      let v₁ : ℝ × ℝ := deriv α 0
      let v₂ : ℝ × ℝ := deriv β 0
      let θ : ℝ := InnerProductGeometry.angle (ι v₁) (ι v₂)
      0 < ρ ∧
      p ∈ e.source ∧ e.source ⊆ W ∧
      e.target = Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ∧
      e p = (0, 0) ∧
      (∀ z ∈ e.source, e z = (F z, G z)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, K z < 0) ∧
      HasFDerivAt (fun z ↦ (F z, G z)) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p ∧
      e '' (e.source ∩ Ω) = e.target ∩ {z | z.1 < 0 ∧ z.2 < 0} ∧
      e '' (e.source ∩ frontier Ω) =
        e.target ∩ {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)} ∧
      e.source ∩ frontier Ω =
        e.source ∩ e ⁻¹' {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)} ∧
      p ∈ frontier Ω ∧
      α 0 = p ∧ β 0 = p ∧
      ContDiffOn ℝ ∞ α (Ioo (-ρ) ρ) ∧ ContDiffOn ℝ ∞ β (Ioo (-ρ) ρ) ∧
      InjOn α (Ioo (-ρ) ρ) ∧ InjOn β (Ioo (-ρ) ρ) ∧
      (∀ t ∈ Ioo (-ρ) ρ, deriv α t ≠ 0 ∧ deriv β t ≠ 0) ∧
      α '' Ico 0 ρ ∩ β '' Ico 0 ρ = {p} ∧
      e.source ∩ frontier Ω = α '' Ico 0 ρ ∪ β '' Ico 0 ρ ∧
      (∀ t ∈ Ioo 0 ρ, F (α t) = -t ∧ G (α t) = 0 ∧ K (α t) < 0) ∧
      (∀ t ∈ Ioo 0 ρ, F (β t) = 0 ∧ G (β t) = -t ∧ K (β t) < 0) ∧
      v₁ = L.symm (-1, 0) ∧ v₂ = L.symm (0, -1) ∧
      LinearIndependent ℝ ![v₁, v₂] ∧
      C = {v | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v = a • v₁ + b • v₂} ∧
      C.Nonempty ∧ IsOpen C ∧ Convex ℝ C ∧ 0 < θ ∧ θ < Real.pi := by
  dsimp only
  obtain ⟨ρ, e, L, hρ, hpU, hUW, htarget, hcoord, hep, hKneg, heSmooth,
    heInvSmooth, hL, hderiv, _, _, ha0, hb0, haSmooth, hbSmooth, haInj,
    hbInj, habDeriv, haDeriv, hbDeriv, habInd⟩ :=
    smoothCoordinateChart F G K W p hW hp hF hG hK.continuousOn hFp hGp hKp htrans
  let Ω : Set (ℝ × ℝ) := {z | F z < 0 ∧ G z < 0 ∧ K z < 0}
  let α : ℝ → ℝ × ℝ := fun t ↦ e.symm (-t, 0)
  let β : ℝ → ℝ × ℝ := fun t ↦ e.symm (0, -t)
  change α 0 = p at ha0
  change β 0 = p at hb0
  change deriv α 0 = L.symm (-1, 0) at haDeriv
  change deriv β 0 = L.symm (0, -1) at hbDeriv
  have himage : e.IsImage Ω {z | z.1 < 0 ∧ z.2 < 0} := by
    intro z hz
    change (e z).1 < 0 ∧ (e z).2 < 0 ↔ F z < 0 ∧ G z < 0 ∧ K z < 0
    rw [hcoord z hz]
    exact ⟨fun h ↦ ⟨h.1, h.2, hKneg z hz⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  obtain ⟨_, _, _, hΩimage, _, hfrontimage, _, _, hfrontpre, hpfront⟩ :=
    quadrantFrontier e Ω himage
  have hatarget (t : ℝ) (ht : t ∈ Ico 0 ρ) : (-t, 0) ∈ e.target := by
    rw [htarget]
    rcases ht with ⟨ht0, htρ⟩
    change (-ρ < -t ∧ -t < ρ) ∧ (-ρ < 0 ∧ 0 < ρ)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hρ⟩⟩
  have hbtarget (t : ℝ) (ht : t ∈ Ico 0 ρ) : (0, -t) ∈ e.target := by
    rw [htarget]
    rcases ht with ⟨ht0, htρ⟩
    change (-ρ < 0 ∧ 0 < ρ) ∧ (-ρ < -t ∧ -t < ρ)
    exact ⟨⟨by linarith, hρ⟩, ⟨by linarith, by linarith⟩⟩
  have hasource (t : ℝ) (ht : t ∈ Ico 0 ρ) : α t ∈ e.source :=
    e.map_target (hatarget t ht)
  have hbsource (t : ℝ) (ht : t ∈ Ico 0 ρ) : β t ∈ e.source :=
    e.map_target (hbtarget t ht)
  have haapply (t : ℝ) (ht : t ∈ Ico 0 ρ) : e (α t) = (-t, 0) :=
    e.right_inv (hatarget t ht)
  have hbapply (t : ℝ) (ht : t ∈ Ico 0 ρ) : e (β t) = (0, -t) :=
    e.right_inv (hbtarget t ht)
  have hinter : α '' Ico 0 ρ ∩ β '' Ico 0 ρ = {p} := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, hat⟩, ⟨u, hu, hbu⟩⟩
      have htu : (-t, (0 : ℝ)) = (0, -u) := by
        rw [← haapply t ht, ← hbapply u hu, hat, hbu]
      have ht0 : t = 0 := by
        have hh := congrArg Prod.fst htu
        dsimp at hh
        linarith
      subst t
      rw [ha0] at hat
      exact mem_singleton_iff.mpr hat.symm
    · intro hz
      obtain rfl := mem_singleton_iff.mp hz
      exact ⟨⟨0, ⟨le_rfl, hρ⟩, ha0⟩, ⟨0, ⟨le_rfl, hρ⟩, hb0⟩⟩
  have hboundary : e.source ∩ frontier Ω = α '' Ico 0 ρ ∪ β '' Ico 0 ρ := by
    rw [hfrontpre]
    ext z
    constructor
    · rintro ⟨hz, hB⟩
      have hzV := e.map_source hz
      rw [htarget] at hzV
      rcases hB with hB | hB
      · right
        refine ⟨-(e z).2, ⟨neg_nonneg.mpr hB.2, ?_⟩, ?_⟩
        · have hh := hzV.2.1
          linarith
        · change e.symm (0, -(-(e z).2)) = z
          rw [neg_neg, ← hB.1]
          exact e.left_inv hz
      · left
        refine ⟨-(e z).1, ⟨neg_nonneg.mpr hB.1, ?_⟩, ?_⟩
        · have hh := hzV.1.1
          linarith
        · change e.symm (-(-(e z).1), 0) = z
          rw [neg_neg, ← hB.2]
          exact e.left_inv hz
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨hasource t ht, ?_⟩
        change ((e (α t)).1 = 0 ∧ (e (α t)).2 ≤ 0) ∨
          ((e (α t)).1 ≤ 0 ∧ (e (α t)).2 = 0)
        rw [haapply t ht]
        exact Or.inr ⟨neg_nonpos.mpr ht.1, rfl⟩
      · refine ⟨hbsource t ht, ?_⟩
        change ((e (β t)).1 = 0 ∧ (e (β t)).2 ≤ 0) ∨
          ((e (β t)).1 ≤ 0 ∧ (e (β t)).2 = 0)
        rw [hbapply t ht]
        exact Or.inl ⟨rfl, neg_nonpos.mpr ht.1⟩
  have halabel (t : ℝ) (ht : t ∈ Ioo 0 ρ) :
      F (α t) = -t ∧ G (α t) = 0 ∧ K (α t) < 0 := by
    have ht' : t ∈ Ico 0 ρ := ⟨le_of_lt ht.1, ht.2⟩
    have hpair : (F (α t), G (α t)) = (-t, 0) :=
      (hcoord _ (hasource t ht')).symm.trans (haapply t ht')
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, hKneg _ (hasource t ht')⟩
  have hblabel (t : ℝ) (ht : t ∈ Ioo 0 ρ) :
      F (β t) = 0 ∧ G (β t) = -t ∧ K (β t) < 0 := by
    have ht' : t ∈ Ico 0 ρ := ⟨le_of_lt ht.1, ht.2⟩
    have hpair : (F (β t), G (β t)) = (0, -t) :=
      (hcoord _ (hbsource t ht')).symm.trans (hbapply t ht')
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, hKneg _ (hbsource t ht')⟩
  obtain ⟨_, _, _, hcone, hnonempty, hopen, hconvex, _, _, _, _, hangle0, hangleπ⟩ :=
    linearSector L
  have hLapply (v : ℝ × ℝ) : L v = (fderiv ℝ F p v, fderiv ℝ G p v) := by
    change (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) v = _
    rw [hL]
    rfl
  simp only [hLapply] at hcone hnonempty hopen hconvex
  rw [← haDeriv, ← hbDeriv] at hcone hangle0 hangleπ
  exact ⟨ρ, e, L, hρ, hpU, hUW, htarget, hep, hcoord, heSmooth, heInvSmooth,
    hKneg, hderiv, hΩimage, hfrontimage, hfrontpre, hpfront p hpU hep,
    ha0, hb0, haSmooth, hbSmooth, haInj, hbInj, habDeriv, hinter, hboundary,
    halabel, hblabel, haDeriv, hbDeriv, habInd, hcone, hnonempty, hopen,
    hconvex, hangle0, hangleπ⟩

end Hilbert16
