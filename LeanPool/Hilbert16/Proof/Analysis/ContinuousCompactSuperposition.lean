/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous superposition with a compact coefficient range

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B1B1_ContinuousCompactSuperposition`.

This is the continuous-function input to the Banach-valued smooth superposition
argument on the parameter-dependent Lyapunov–Perron route. Compactness is used for
finite-dimensional parameter/state/coefficient values. The time domain is arbitrary.
-/

@[expose] public section

noncomputable section

open Set

namespace Hilbert16

/-- A continuous function with a compact coefficient range induces continuous superposition.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded by the eight proof steps of
`G09A2B1B1_ContinuousCompactSuperposition`. This supplies an omitted analytic argument,
not a theorem quoted from the manuscript or an added target assumption.

`X` and `Y` are local abbreviations for Mathlib's bounded continuous path spaces.
Their norms are the sup norms and product norms are max norms. The input `G` is a total
function on `(Q × E) × ℝ`, continuous only on the specified open parameter cylinder.
The output `N` is total on `Q × X`, but its formula, continuity and uniqueness concern
only `V × X`. Restricting this witness to the subtype `V` gives the unique jointly
continuous map in the natural-language statement. There is no prescribed extension
outside `V`, and no smoothness or uniform continuity in time is assumed.

The uniqueness clause requires only the value formula of the competing total family,
not continuity. No new data type or definition with a deferred value is introduced.
The codomain `F` remains an arbitrary real Banach space, so the theorem applies also
to the continuous-linear-map-valued coefficients in the smooth parent's induction.

Proof to be formalized in stage 3:

1. Put Z=(Q×E)×R, U=(V×E)×R and D=V×X. For p∈V and y∈X define a_{p,y}:T→Z by
   a_{p,y}(t)=((p,y(t)),theta(t)). The constant map to p, the continuous underlying function of y
   and the assumed continuous theta give continuity of a_{p,y} by the elementary product rule.
   Every value lies in U. Thus t↦G(a_{p,y}(t)) is continuous: compose ContinuousOn G U with this
   continuous map whose range is contained in U (the standard composition rule requires no
   continuity of G outside U). The path-norm leaf, applied with C=||y||≥0, gives ||y(t)||≤||y||
   for every t. This argument is valid for arbitrary topological T.

2. For fixed p∈V and y∈X, let C0=({p}×closedBall_E(0,||y||))×[0,1]. The singleton is compact by
   the elementary finite-open-subcover argument. FiniteDimensional.proper supplies ProperSpace E;
   apply the general isCompact_closedBall declaration registered by M_G09_CompactParameterBall to
   E. The real interval is compact by M_G01T_CompactRealInterval. Two applications of the compact-
   product leaf make C0 compact. By step 1 and the coefficient range, every a_{p,y}(t) lies in C0;
   also C0⊆U because p∈V. Restrict continuity of G to C0. The general
   IsCompact.exists_bound_of_continuousOn declaration registered by M_G10_CompactContinuousBound
   gives M with ||G(z)||≤M for z∈C0. Replace M by C=max(M,0) to obtain a nonnegative pointwise
   bound on the output path. No compactness of the time domain, of the image of y itself, or of a
   path-space ball is used.

3. Apply BoundedContinuousFunction.ofNormedAddCommGroup to t↦G(a_{p,y}(t)), its continuity from
   step 1 and the bound from step 2. This produces a genuine element N(p,y)∈Y with exactly the
   required underlying function. Choose the finite bound for each p∈V,y if needed; extensionality
   shows that the resulting bounded continuous function does not depend on the chosen bound or
   proof. Define Nbar on all Q×X to equal this path when p∈V and the zero path otherwise. Only
   proofs and finite bounds are chosen; no path data are left unspecified. The branch p∈V gives
   Nbar(p,y)(t)=G((p,y(t)),theta(t)).

4. Fix z0=(p0,y0)∈D. Openness of V supplies r0>0 with ball(p0,r0)⊆V. Let r=r0/2>0; since r<r0,
   closedBall(p0,r)⊆V. Set R=||y0||+1 and C=(closedBall_Q(p0,r)×closedBall_E(0,R))×[0,1]. Finite-
   dimensional properness for Q and E, the generic closed-ball theorem, the real-interval leaf and
   two compact-product applications make C compact. Every point of C lies in U. Thus the
   restriction of G to C is continuous. The standard metric-ball characterization of an open
   neighborhood and r0/2<r0 are elementary steps. C is a fixed value-space compact rectangle
   determined by z0, not a compact subset of X.

5. Given epsilon>0, apply the general Heine–Cantor declaration to ContinuousOn G C and the compact
   C. Use its general normed-source, normed-target version, not merely the scalar specialization
   printed in the existing node prose. The general Metric.uniformContinuousOn_iff declaration with
   tolerance epsilon/2>0 gives delta>0 such that a,b∈C and dist(a,b)<delta imply
   dist(G(a),G(b))<epsilon/2. Both declarations apply to source Z and target F, including
   infinite-dimensional F. This single delta is chosen before p,y or any t.

6. Let eta=min(r,min(1,delta))>0, and let z=(p,y) be any point of the full ambient space Q×X with
   ||z-z0||<eta. In the max product norm, ||p-p0||≤||z-z0||<r and ||y-y0||≤||z-z0||<1. Therefore
   p∈V. For every t, ||y(t)||≤||y||≤||y-y0||+||y0||<R, while ||y0(t)||≤||y0||≤R. It follows that
   a_{p,y}(t) and a_{p0,y0}(t) both lie in C. The scalar coefficient is identical in the two
   arguments, so their distance is max(||p-p0||,||y(t)-y0(t)||). The BCF norm criterion applied to
   the difference y-y0 bounds ||y(t)-y0(t)|| by ||y-y0||. Hence this distance is at most
   ||z-z0||<delta. All inequalities hold simultaneously for every t; no uniform continuity in t
   has been requested.

7. Apply step 5 to the two pointwise arguments from step 6. Since both parameters belong to V, the
   value formula from step 3 gives ||(Nbar(z)-Nbar(z0))(t)||<epsilon/2 for every t. Weaken these
   pointwise strict inequalities to ≤epsilon/2 and apply the BCF norm criterion with its
   nonnegative bound epsilon/2. This yields ||Nbar(z)-Nbar(z0)||≤epsilon/2<epsilon for every
   ambient z with ||z-z0||<eta. Thus the elementary metric epsilon-delta definition gives
   ContinuousAt Nbar z0. Since z0 was arbitrary in D, Nbar is ContinuousOn D, and its restriction
   to V×X is jointly continuous. The half-tolerance is essential to this argument: on noncompact T
   a strict pointwise epsilon bound can have supremum equal to epsilon.

8. If N1 and N2 are any two maps to Y satisfying the prescribed pointwise formula on D, then for
   each p∈V,y∈X and each t, N1(p,y)(t)=G((p,y(t)),theta(t))=N2(p,y)(t). Extensionality of bounded
   continuous functions gives N1(p,y)=N2(p,y), and function extensionality gives uniqueness on
   V×X. This does not require continuity of the competing family. Restrictions of total extensions
   therefore agree on D; conversely step 3 supplies a total extension of the unique restricted
   map, with the continuity on D already proved. No uniqueness or continuity is asserted away from
   D. Empty V makes all restricted claims vacuous, and empty T makes Y the singleton zero path, so
   the same proof and nonnegative norm bounds apply. Zero-dimensional Q or E, theta values 0 and
   1, and constant G are all allowed. The estimates use the norm and topology of F.

Empty `T`, empty `V`, and zero-dimensional parameter or state spaces are allowed.
Both endpoints of the coefficient interval are included. For `G((p,w),u) = |w|` in a
scalar model this is ordinary continuous superposition even though the input need not
be differentiable. For `G((p,w),u) = w^2` it applies without a global Lipschitz bound.
A constant input gives a constant output path.
-/
theorem continuousCompactSuperposition
    {T Q E F : Type*} [TopologicalSpace T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F]
    (V : Set Q) (hV : IsOpen V)
    (theta : T → ℝ) (htheta : Continuous theta)
    (htheta_range : ∀ t : T, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : (Q × E) × ℝ → F)
    (hG : ContinuousOn G ((V ×ˢ univ) ×ˢ univ)) :
    let X := BoundedContinuousFunction T E
    let Y := BoundedContinuousFunction T F
    ∃ N : Q × X → Y,
      (∀ p ∈ V, ∀ y : X, ∀ t : T, N (p, y) t = G ((p, y t), theta t)) ∧
      ContinuousOn N (V ×ˢ univ) ∧
      (∀ N' : Q × X → Y,
        (∀ p ∈ V, ∀ y : X, ∀ t : T, N' (p, y) t = G ((p, y t), theta t)) →
        ∀ p ∈ V, ∀ y : X, N' (p, y) = N (p, y)) := by
  classical
  dsimp only
  have hpath (p : Q) (hp : p ∈ V) (y : BoundedContinuousFunction T E) :
      Continuous (fun t ↦ G ((p, y t), theta t)) :=
    hG.comp_continuous ((continuous_const.prodMk y.continuous).prodMk htheta)
      (fun _ ↦ ⟨⟨hp, mem_univ _⟩, mem_univ _⟩)
  have hbound (p : Q) (hp : p ∈ V) (y : BoundedContinuousFunction T E) :
      ∃ C : ℝ, ∀ t : T, ‖G ((p, y t), theta t)‖ ≤ C := by
    let K := ({p} ×ˢ Metric.closedBall (0 : E) ‖y‖) ×ˢ Icc (0 : ℝ) 1
    have hK : IsCompact K :=
      (isCompact_singleton.prod (isCompact_closedBall (0 : E) ‖y‖)).prod isCompact_Icc
    have hKU : K ⊆ ((V ×ˢ univ) ×ˢ univ) := by
      intro z hz
      have hzp : z.1.1 = p := hz.1.1
      exact ⟨⟨hzp ▸ hp, mem_univ _⟩, mem_univ _⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.mono hKU)
    refine ⟨max C 0, fun t ↦ (hC _ ?_).trans (le_max_left _ _)⟩
    exact ⟨⟨rfl, by simpa only [Metric.mem_closedBall, dist_zero_right] using
      y.norm_coe_le_norm t⟩, htheta_range t⟩
  let N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F := fun z ↦
    if hp : z.1 ∈ V then
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t ↦ G ((z.1, z.2 t), theta t)) (hpath z.1 hp z.2)
        (hbound z.1 hp z.2).choose (hbound z.1 hp z.2).choose_spec
    else 0
  have hN (p : Q) (hp : p ∈ V) (y : BoundedContinuousFunction T E) (t : T) :
      N (p, y) t = G ((p, y t), theta t) := by
    simp only [N, dite_eq_left hp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  refine ⟨N, hN, ?_, ?_⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz.1)
    have hrhalf : 0 < r / 2 := half_pos hr
    have hball : Metric.closedBall z.1 (r / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrV
    let K := (Metric.closedBall z.1 (r / 2) ×ˢ
      Metric.closedBall (0 : E) (‖z.2‖ + 1)) ×ˢ Icc (0 : ℝ) 1
    have hK : IsCompact K :=
      ((isCompact_closedBall z.1 (r / 2)).prod
        (isCompact_closedBall (0 : E) (‖z.2‖ + 1))).prod isCompact_Icc
    have hKU : K ⊆ ((V ×ˢ univ) ×ˢ univ) :=
      fun w hw ↦ ⟨⟨hball hw.1.1, mem_univ _⟩, mem_univ _⟩
    obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (hG.mono hKU)) (ε / 2) (half_pos hε)
    refine ⟨min (r / 2) (min 1 δ), lt_min hrhalf (lt_min zero_lt_one hδ), ?_⟩
    intro w hw
    have hpdist : dist w.1 z.1 ≤ dist w z := le_max_left _ _
    have hydist : dist w.2 z.2 ≤ dist w z := le_max_right _ _
    have hwr : dist w.1 z.1 < r / 2 :=
      hpdist.trans_lt (hw.trans_le (min_le_left _ _))
    have hw1 : dist w.2 z.2 < 1 :=
      hydist.trans_lt (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hwδ : dist w z < δ :=
      hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hwp : w.1 ∈ V := hball (le_of_lt hwr)
    have hwNorm : ‖w.2‖ ≤ ‖z.2‖ + 1 := norm_le_norm_add_const_of_dist_le hw1.le
    have hmem (q : Q) (y : BoundedContinuousFunction T E)
        (hq : dist q z.1 ≤ r / 2) (hy : ‖y‖ ≤ ‖z.2‖ + 1) (t : T) :
        ((q, y t), theta t) ∈ K := by
      exact ⟨⟨hq, by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (y.norm_coe_le_norm t).trans hy⟩, htheta_range t⟩
    have hout : ‖N w - N z‖ ≤ ε / 2 := by
      apply (BoundedContinuousFunction.norm_le (le_of_lt (half_pos hε))).2
      intro t
      change ‖N (w.1, w.2) t - N (z.1, z.2) t‖ ≤ ε / 2
      rw [hN w.1 hwp w.2 t, hN z.1 hz.1 z.2 t]
      have harg : dist ((w.1, w.2 t), theta t) ((z.1, z.2 t), theta t) < δ := by
        rw [dist_prod_same_right, Prod.dist_eq]
        apply lt_of_le_of_lt _ hwδ
        exact max_le hpdist ((BoundedContinuousFunction.dist_coe_le_dist t).trans hydist)
      have hh := hδG _ (hmem w.1 w.2 hwr.le hwNorm t)
        _ (hmem z.1 z.2 (by simpa only [dist_self] using hrhalf.le)
          (le_add_of_nonneg_right zero_le_one) t) harg
      simpa only [dist_eq_norm] using hh.le
    simpa only [dist_eq_norm] using hout.trans_lt (half_lt_self hε)
  · intro N' hN' p hp y
    apply BoundedContinuousFunction.ext
    intro t
    exact (hN' p hp y t).trans (hN p hp y t).symm

end Hilbert16
