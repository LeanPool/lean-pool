/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Consecutive section crossings of a periodic curve in an annular chart

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_AnnularPeriodicCrossings`.

This is the finite-crossing step of the annular capture argument. Positive inverse
phase speed forces positive winding, even when the supplied period repeats an orbit.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- A periodic integral curve confined to a smaller annulus has a finite nonempty cyclic
list of consecutive hits of the broad phase-zero cut.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G14C_AnnularPeriodicCrossings`.
The proof expands the positive-winding argument omitted in the source's isolation step.

The supplied homeomorphism is from the product of `AddCircle T` and the open radial
interval to the actual image of the strip under `H`. Its forward identity specifies
the induced map. The differential of `H` is an actual continuous linear equivalence
from `ℝ × ℝ` to the frozen `Plane`; the positive first coordinate of its inverse
applied to `f` is the phase speed. No ODE equation for the time slices of `H` is assumed.

All functions are total, but `H` is required to be C1 only on the open strip. The curve
`β` is supplied globally, with period `L > 0` and its ODE derivative at every time.
Its entire range lies in the smaller image, with `0 < δ ≤ ε`. Neither image needs to
be invariant and no completeness assumption is made on `f`.

The witnesses `d` and `r` are total natural-indexed sequences constrained through `m`.
The initial elapsed time is zero, the final elapsed time is exactly `L`, and the final
radial coordinate equals the initial one. Consecutive times are strictly increasing,
and every intermediate time avoids the full `ε` cut, not only the smaller `δ` cut.
The supplied period need not be least, so `m` may exceed one.

Proof:

1. Extract continuous quotient coordinates and characterize the broad cut. The ODE derivative
   makes beta continuous. Since 0<delta≤epsilon, U_delta⊆U_epsilon. Regard beta as a continuous
   map into the subtype U_epsilon, then set (phi(t),rho(t))=h.symm(beta(t)). Continuity follows
   from h.symm and the two projections. For each t, the range hypothesis gives u,q with
   |q|<delta and beta(t)=H(u,q). The defining identity for h and injectivity of h identify
   phi(t)=[u] and rho(t)=q, hence |rho(t)|<delta. Conversely h(phi(t),rho(t))=beta(t). The broad
   cut is exactly the set where phi=0: one direction applies h.symm to H(0,q), and the other
   applies h to (0,rho(t)). More generally any real theta with [theta]=phi(t) satisfies
   H(theta,rho(t))=beta(t). The zero-class leaf also gives [u]=[v] iff u-v=n*T for some integer
   n, by applying it to u-v and using coe_sub. Periodicity beta(t+L)=beta(t) implies
   phi(t+L)=phi(t) and rho(t+L)=rho(t).

2. Lift the phase on any nondegenerate compact time interval. Fix b<c and choose theta_b with
   [theta_b]=phi(b), using surjectivity of the quotient map. The map v↦phi(b+(c-b)*v) is a
   continuous unit-interval path, with starting value [theta_b]. Apply the covering-map leaf for
   Real→AddCircle T and the path-lift leaf, supplying the real discrete-zmultiples instance
   recorded by the covering leaf. Obtain a continuous real lift on the unit interval with
   starting value theta_b. Composing with (t-b)/(c-b) on [b,c] gives theta continuous on [b,c],
   theta(b)=theta_b, and [theta(t)]=phi(t) there. Choose any total extension outside [b,c]; it
   is still ContinuousOn [b,c]. Step 1 gives H(theta(t),rho(t))=beta(t) for t∈[b,c]. The
   function g(t)=(theta(t),rho(t)) is continuous on [b,c] and has values in the open strip
   there. No differentiability at the endpoints is claimed.

3. Recover the derivative of the continuous lift. For b<t0<c, the interval [b,c] is a
   neighborhood of t0, so g is ContinuousAt t0 and H∘g=beta eventually at t0. Put z0=g(t0);
   because |rho(t0)|<delta≤epsilon, z0 lies in the assumed strip. Choose the supplied continuous
   linear equivalence A with HasFDerivAt H A z0 and positive first coordinate of
   A.symm(f(H(z0))). Convert HasDerivAt beta (f(beta(t0))) t0 to its Frechet derivative C, where
   C(v)=v • f(beta(t0)). Apply M_G14C_DerivativeFromComposition with left inverse A.symm, using
   A.symm(A(w))=w. It yields HasFDerivAt g (A.symm.comp C) t0. Evaluating this linear map at 1
   converts back to the curve derivative A.symm(f(beta(t0))). Compose with the first-coordinate
   continuous linear projection, using M_C11_CurveChainRule. Thus HasDerivAt theta
   ((A.symm(f(beta(t0)))).1) t0, and this derivative is strictly positive by H(z0)=beta(t0).
   This argument needs only continuity of the topological lift and the explicitly supplied
   invertible pointwise derivative; it does not infer differentiability from path lifting alone.

4. Strict monotonicity forces positive winding over a period. Apply steps 2–3 with [b,c]=[0,L].
   The closed interval is convex, theta is continuous on it, and its derivative is positive on
   its interior (0,L). The strict-monotonicity leaf therefore gives StrictMonoOn theta [0,L] and
   theta(L)>theta(0), since L>0. Step 1 gives phi(L)=phi(0), so [theta(L)-theta(0)]=0. The zero-
   class leaf yields an integer n with theta(L)-theta(0)=n*T. Because T>0 and this difference is
   positive, n>0, and hence n≥1 and theta(L)≥theta(0)+T. No least-period hypothesis is used.

5. Choose a section hit in the first period. Apply the integer-period representative leaf with
   a=theta(0) and b=0. Obtain an integer q with theta(0)≤-q*T<theta(0)+T. Write j=-q. By step 4,
   theta(0)≤j*T≤theta(L). Apply the ascending intermediate value theorem on [0,L] to obtain
   s∈[0,L] with theta(s)=j*T. The zero-class leaf yields phi(s)=0, so beta(s)=H(0,rho(s)). If
   the original starting point is already on the cut, the chosen hit may be s=0; the proof
   allows this boundary case.

6. Restart the lift at the cut and identify its terminal winding. Repeat steps 2–3 on [s,s+L]
   with prescribed initial representative zero, which is permitted by phi(s)=0. Write its lift
   as psi. Positivity of its derivative and the same monotonicity leaf give strict increase on
   [s,s+L], psi(s)=0 and psi(s+L)>0. Periodicity of phi gives [psi(s+L)]=0, so the zero-class
   leaf yields an integer n with psi(s+L)=n*T. Positivity makes n>0; set m=n.toNat, so m>0 and
   (m:Real)=n. Define F(v)=psi(s+v). Then F is continuous and strictly increasing on [0,L],
   F(0)=0 and F(L)=m*T. Translation preserves closed-interval continuity and strict order,
   without any derivative assertion outside the interval.

7. Construct the finite ordered list of level times. For each natural k≤m, positivity of T gives
   0≤k*T≤m*T. Apply the ascending intermediate value theorem to F on [0,L], obtaining a time
   d(k)∈[0,L] with F(d(k))=k*T. Strict monotonicity gives uniqueness of this time: two distinct
   times in the interval have strictly ordered F values. Define d for k≤m by choosing the unique
   witness, and set d(k)=0 for k>m. Since F(0)=0 and F(L)=m*T, uniqueness gives d(0)=0 and
   d(m)=L. For k<m, if d(k+1)≤d(k), monotonicity would imply (k+1)*T≤k*T, contradicting T>0.
   Thus d(k)<d(k+1). This construction uses only finitely many integer levels and never asserts
   finiteness merely from isolated hits.

8. Exclude every broad-cut hit between successive times. Let k<m and d(k)<v<d(k+1). Both
   bracketing times lie in [0,L], hence so does v. Strict increase gives k*T<F(v)<(k+1)*T. If
   beta(s+v) were in the broad cut, step 1 would give phi(s+v)=0. Since psi lifts phi on
   [s,s+L], the zero-class leaf would yield F(v)=j*T for an integer j. Dividing the strict
   inequalities by T>0 gives k<j<k+1, impossible for integers. Therefore no broad-cut point
   occurs between successive d values. The use of epsilon here is essential: the conclusion is
   not restricted to the smaller radial cut.

9. Recover the radial sequence and its closure. For k≤m let r(k)=rho(s+d(k)), and extend r
   arbitrarily for k>m. Step 1 supplies |r(k)|<delta. At each chosen time psi(s+d(k))=k*T, whose
   class is zero by the zero-class leaf, hence beta(s+d(k))=H(0,r(k)). Finally d(0)=0, d(m)=L,
   and L-periodicity of rho give r(m)=rho(s+L)=rho(s)=r(0). The witnesses s,m,d,r satisfy every
   clause of the original statement. No invariance of either annulus, global flow existence, or
   constant/unit phase speed was used.

Edge cases: `δ = ε` is permitted. Initial real phase representatives may be negative
or already integer multiples of `T`, and the chosen start `s` may be zero. Topological
lifts are only continuous on their closed time intervals; derivatives are recovered
at interior times, so no regularity is asserted for an arbitrary extension at the
endpoints. A constant curve would contradict the positive recovered phase derivative.
-/
theorem annularPeriodicCrossings
    (T ε : ℝ) (hT : 0 < T) (_hε : 0 < ε)
    (f : Hilbert16Target.Plane → Hilbert16Target.Plane) (_hf : Continuous f)
    (H : ℝ × ℝ → Hilbert16Target.Plane)
    (_hH_smooth : ContDiffOn ℝ 1 H ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε))
    (_hH_periodic : ∀ t r : ℝ, H (t + T, r) = H (t, r))
    (_hU_open : IsOpen (H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε)))
    (h : (AddCircle T × Set.Ioo (-ε) ε) ≃ₜ
      (H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε)))
    (hh : ∀ (t : ℝ) (r : Set.Ioo (-ε) ε),
      (h ((t : AddCircle T), r) : Hilbert16Target.Plane) = H (t, r))
    (hH_phase : ∀ z ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε),
      ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
        HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) z ∧
        0 < (A.symm (f (H z))).1)
    (δ : ℝ) (_hδ : 0 < δ) (hδε : δ ≤ ε)
    (L : ℝ) (hL : 0 < L)
    (β : ℝ → Hilbert16Target.Plane)
    (hβ_periodic : Function.Periodic β L)
    (hβ_ode : ∀ t, HasDerivAt β (f (β t)) t)
    (hβ_range : Set.range β ⊆ H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ)) :
    ∃ (s : ℝ) (m : ℕ) (d r : ℕ → ℝ),
      s ∈ Set.Icc 0 L ∧ 0 < m ∧ d 0 = 0 ∧ d m = L ∧ r m = r 0 ∧
      (∀ k ≤ m, d k ∈ Set.Icc 0 L ∧ |r k| < δ ∧ β (s + d k) = H (0, r k)) ∧
      (∀ k < m, d k < d (k + 1) ∧
        ∀ v : ℝ, d k < v → v < d (k + 1) →
          β (s + v) ∉ (fun q : ℝ ↦ H (0, q)) '' Set.Ioo (-ε) ε) := by
  classical
  -- Read the quotient coordinates of the curve from the supplied annular chart.
  have hβc : Continuous β := continuous_iff_continuousAt.mpr fun t ↦ (hβ_ode t).continuousAt
  have hβU (t : ℝ) : β t ∈ H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε) := by
    rcases hβ_range ⟨t, rfl⟩ with ⟨⟨u, r⟩, ⟨hu, hr⟩, he⟩
    exact ⟨(u, r), ⟨hu, by constructor <;> linarith [hr.1, hr.2]⟩, he⟩
  let b : ℝ → H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε) := fun t ↦ ⟨β t, hβU t⟩
  let c : ℝ → AddCircle T × Set.Ioo (-ε) ε := fun t ↦ h.symm (b t)
  have hc : Continuous c := h.symm.continuous.comp (hβc.subtype_mk hβU)
  have hcH (t u : ℝ) (r : Set.Ioo (-ε) ε) (he : H (u, r) = β t) :
      c t = ((u : AddCircle T), r) := by
    apply h.injective
    apply Subtype.ext
    simpa [c, b, hh] using he.symm
  have hcr (t : ℝ) : |((c t).2 : ℝ)| < δ := by
    rcases hβ_range ⟨t, rfl⟩ with ⟨⟨u, r⟩, ⟨_, hr⟩, he⟩
    have hrε : r ∈ Set.Ioo (-ε) ε := by constructor <;> linarith [hr.1, hr.2]
    rw [hcH t u ⟨r, hrε⟩ he]
    exact abs_lt.mpr hr
  have hcper (t : ℝ) : c (t + L) = c t := by
    apply congrArg h.symm
    exact Subtype.ext (hβ_periodic t)
  have hHc (t u : ℝ) (hu : (u : AddCircle T) = (c t).1) :
      H (u, ((c t).2 : ℝ)) = β t := by
    rw [← hh u (c t).2, hu]
    exact congrArg Subtype.val (h.apply_symm_apply (b t))
  have hcut (t : ℝ) :
      β t ∈ (fun q : ℝ ↦ H (0, q)) '' Set.Ioo (-ε) ε ↔ (c t).1 = 0 := by
    constructor
    · rintro ⟨r, hr, he⟩
      exact congrArg Prod.fst (hcH t 0 ⟨r, hr⟩ he)
    · intro he
      exact ⟨(c t).2, (c t).2.property, hHc t 0 (by simpa using he.symm)⟩
  -- Use the global version of docstring steps 2–3: the real time axis is contractible,
  -- so one continuous lift works for all times. Its derivative is recovered everywhere.
  -- The shift F below replaces the second lift in step 6.
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective ((c 0).1)
  obtain ⟨θ, ⟨hθ0, hθlift⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe T).existsUnique_continuousMap_lifts
      ⟨fun t ↦ (c t).1, hc.fst⟩ 0 a ha
  have hθ (t : ℝ) : (θ t : AddCircle T) = (c t).1 := congrFun hθlift t
  have hθH (t : ℝ) : H (θ t, ((c t).2 : ℝ)) = β t := hHc t (θ t) (hθ t)
  have hθmono : StrictMono θ := by
    apply strictMono_of_deriv_pos
    intro t
    obtain ⟨A, hA, hpos⟩ := hH_phase (θ t, ((c t).2 : ℝ))
      ⟨Set.mem_univ _, (c t).2.property⟩
    have hg := HasFDerivAt.of_comp_of_leftInverse
      (f'symm := (A.symm : Hilbert16Target.Plane →L[ℝ] (ℝ × ℝ)))
      (θ.continuous.prodMk (continuous_subtype_val.comp hc.snd)).continuousAt
      hA (hβ_ode t).hasFDerivAt (Filter.Eventually.of_forall hθH)
      A.symm_apply_apply
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
    have he : deriv θ t = (A.symm (f (β t))).1 := by
      simpa [Function.comp_def] using hd.deriv
    rw [he]
    simpa [hθH] using hpos
  have hz (x : ℝ) : (x : AddCircle T) = 0 ↔ ∃ n : ℤ, (n : ℝ) * T = x := by
    simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (p := T) (x := x))
  have hwind (t : ℝ) : ∃ n : ℤ, 0 < n ∧ (n : ℝ) * T = θ (t + L) - θ t := by
    have he : ((θ (t + L) - θ t : ℝ) : AddCircle T) = 0 := by
      rw [AddCircle.coe_sub, hθ, hθ, hcper, sub_self]
    obtain ⟨n, hn⟩ := (hz _).mp he
    refine ⟨n, ?_, hn⟩
    have hp : 0 < (n : ℝ) := (mul_pos_iff_of_pos_right hT).mp
      (hn.symm ▸ sub_pos.mpr (hθmono (by linarith : t < t + L)))
    exact_mod_cast hp
  obtain ⟨n₀, hn₀, he₀⟩ := hwind 0
  have hstep : θ 0 + T ≤ θ L := by
    have hn : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    simp only [zero_add] at he₀
    nlinarith
  obtain ⟨q, hq, _⟩ := existsUnique_sub_zsmul_mem_Ico hT (0 : ℝ) (θ 0)
  have hq' : θ 0 ≤ (-(q : ℝ)) * T ∧ (-(q : ℝ)) * T < θ 0 + T := by
    simpa only [zsmul_eq_mul, zero_sub, neg_mul, Set.mem_Ico] using hq
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hL.le θ.continuous.continuousOn
    ⟨hq'.1, hq'.2.le.trans hstep⟩
  have hs0 : (c s).1 = 0 := by
    rw [← hθ s]
    exact (hz _).mpr ⟨-q, by simpa using hst.symm⟩
  obtain ⟨n, hn, hen⟩ := hwind s
  let m := n.toNat
  have hmcast : (m : ℝ) = (n : ℝ) := by
    dsimp [m]
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hm : 0 < m := by
    have : (0 : ℝ) < m := by rw [hmcast]; exact_mod_cast hn
    exact_mod_cast this
  let F : ℝ → ℝ := fun v ↦ θ (s + v) - θ s
  have hFc : Continuous F := (θ.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const
  have hFm : StrictMono F := fun x y hxy ↦ sub_lt_sub_right (hθmono (by linarith)) _
  have hF0 : F 0 = 0 := by simp [F]
  have hFL : F L = (m : ℝ) * T := by simpa [F, hmcast] using hen.symm
  have hFphase (v : ℝ) : (F v : AddCircle T) = (c (s + v)).1 := by
    simp only [F, AddCircle.coe_sub, hθ, hs0, sub_zero]
  have hlevel (k : ℕ) (hk : k ≤ m) :
      ∃ v ∈ Set.Icc 0 L, F v = (k : ℝ) * T := by
    apply intermediate_value_Icc hL.le hFc.continuousOn
    rw [hF0, hFL]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hT.le,
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT.le⟩
  let d : ℕ → ℝ := fun k ↦ if hk : k ≤ m then (hlevel k hk).choose else 0
  have hd (k : ℕ) (hk : k ≤ m) : d k ∈ Set.Icc 0 L ∧ F (d k) = (k : ℝ) * T := by
    simpa only [d, dite_eq_left hk] using (hlevel k hk).choose_spec
  have hd0 : d 0 = 0 := by
    apply hFm.injective
    simpa [hF0] using (hd 0 (Nat.zero_le _)).2
  have hdm : d m = L := hFm.injective ((hd m le_rfl).2.trans hFL.symm)
  let r : ℕ → ℝ := fun k ↦ ((c (s + d k)).2 : ℝ)
  refine ⟨s, m, d, r, hs, hm, hd0, hdm, ?_, ?_, ?_⟩
  · simp only [r, hdm, hd0, add_zero, hcper]
  · intro k hk
    refine ⟨(hd k hk).1, hcr _, ?_⟩
    apply (hHc (s + d k) 0 ?_).symm
    rw [← hFphase, (hd k hk).2]
    exact ((hz _).mpr ⟨(k : ℤ), by simp⟩).symm
  · intro k hk
    have hk' : k + 1 ≤ m := by omega
    have hdk : d k < d (k + 1) := by
      apply hFm.lt_iff_lt.mp
      rw [(hd k hk.le).2, (hd (k + 1) hk').2]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hT
    refine ⟨hdk, ?_⟩
    intro v hv₁ hv₂ hvcut
    have he : (F v : AddCircle T) = 0 := (hFphase v).trans ((hcut _).mp hvcut)
    obtain ⟨j, hj⟩ := (hz _).mp he
    have hlo : (k : ℝ) * T < (j : ℝ) * T := by
      rw [hj, ← (hd k hk.le).2]
      exact hFm hv₁
    have hhi : (j : ℝ) * T < ((k + 1 : ℕ) : ℝ) * T := by
      rw [hj, ← (hd (k + 1) hk').2]
      exact hFm hv₂
    have hlo' : (k : ℤ) < j := by exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hlo
    have hhi' : j < (k : ℤ) + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hhi
    omega

end Hilbert16
