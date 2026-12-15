/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import LeanPool.Hilbert16.Proof.Analysis.CompactLocalODEWindows
public import LeanPool.Hilbert16.Proof.Analysis.FiniteIntervalGluing

/-!
# Continuation of a solution trapped in a compact time-state set

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the finite-time existence
argument in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09C_CompactTrappedContinuation`.

The trapping condition concerns only one initial datum and every existing initial segment.
The resulting solution extends to an open time interval on both sides of the requested
closed interval. No full reference trajectory is assumed in order to construct that solution.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth nonautonomous ODE continues past a finite interval if all its existing
initial segments remain in one compact subset of its open time-state domain.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; manuscript §2.4, lines 265–267.
This is the bounded-derivative endpoint-limit expansion of the omitted continuation step.

The coordinates of `Ω` and `K` are `(time, state)`. The hypothesis `htrap` applies only to
solutions starting from `(s, x₀)`; it does not require invariance for any other initial state.
A competing path is continuous on its closed interval and satisfies the ODE only on the
interior. In particular no ordinary endpoint derivative is required of that path.

The witness `x` is a total function, with smoothness, domain membership and the ODE asserted
on `J = (s - ε, b + ε)`. Values outside `J` are irrelevant. Because `ε > 0`, the conclusion
includes ordinary derivatives at both `s` and `b`. Compact trapping is asserted only on
`[s,b]`. The singleton case `s = b`, equilibrium solutions, and compact sets with empty
interior are allowed. All intervals and containment conditions are explicit; no new ODE
predicate, chosen solution or auxiliary data definition is introduced.

Proof (the twelve steps of DAG node `G09C_CompactTrappedContinuation`):

1. Fix the given E,O,F,s,b,x0,K. To use the existing nonautonomous interface, take a dummy real
parameter p, Omega=Real times O, Fstar(p,t,x)=F(t,x), and p0=0. Omega is open and Fstar is smooth
by composition with the projection. For any already supplied continuous reference path on a closed
interval [a,c] in O, the theorem gives a smooth solution on an open interval containing [a,c],
agrees with the reference on [a,c], and compares it with every continuous O-valued solution on an
order-connected interval containing the initial time, using only the interior ODE. Fixing the data
is smooth by composition. In particular this applies to [a,a] and its constant reference value:
its interior ODE condition is vacuous. All subsequent uses of this interface make this same
explicit specialization.

2. Apply step 1 to [s,s] with value x0; (s,x0) is in K subset O. Obtain a smooth O-valued local
solution on (s-epsilon,s+epsilon), epsilon>0, with value x0 at s. If s=b, this already gives the
requested open interval and smooth solution, its singleton graph belongs to K, and every allowed
competitor has the same singleton value. Hence assume s<b. Put r=s+min(epsilon/2,(b-s)/2), so
s<r<=b and [s,r] is in the local solution interval.

3. Define A to be the set of t in [s,b] for which there exists a total function z:Real->E
continuous on [s,t], with z(s)=x0, (u,z(u)) in O for every u in [s,t], and ordinary derivative
F(u,z(u)) at every u in (s,t). Only its restriction to [s,t] matters. The constant restriction
witnesses s in A; the local solution of step 2 witnesses r in A. Restricting a witness shows
downward closure inside [s,b]. All t in A satisfy t<=b, so A is nonempty and bounded above. The
trapping hypothesis applies verbatim to each witness and gives its whole closed graph in K.

4. Any two witnesses z1,z2 at endpoints t1,t2 agree on [s,min(t1,t2)]. Apply step 1 to z1 on
[s,t1], initial time s, obtaining a smooth extension Phi with reference equality on [s,t1].
Compare z2 on I=[s,t2], which is order-connected and contains s. The comparison conclusion holds
on I intersect the open extension interval J1; this contains [s,min(t1,t2)]. On that closed
interval both z1 and z2 therefore equal Phi. This includes s and the right endpoint even though
neither witness was assumed differentiable at an endpoint.

5. Let T=sSup A. The least-upper-bound property gives r<=T<=b, hence s<T. If s<=u<T, some t in A
satisfies u<t: otherwise u would be an upper bound, forcing T<=u. Choose one witness at such an
endpoint and define x(u) to be its value. Set x arbitrarily, for example x0, outside [s,T). Step 4
makes every value independent of the witness, and x(s)=x0. On each [s,t] with t<T and t in A, x
agrees pointwise with its witness, including at t. More generally every compact subinterval of
[s,T) is covered by a single witness with larger endpoint. Trapping gives (u,x(u)) in K for every
u in [s,T). The only choice here is a pointwise selector; its regularity follows from local
equality in the next step, not from regularity of the selector.

6. For u in (s,T), choose a witness at some t>u. Step 4 implies x equals that witness on (s,t);
step 1 supplies a smooth extension of that witness. Thus x is smooth on a neighborhood of u and
solves the ODE there. Near s from the right it equals the original local solution, again by step
4. Consequently x is continuous on [s,T), and on every [a,c] subset [s,T) it has within derivative
F(u,x(u)) at each point, including a and c. At s use equality on a right neighborhood with the
original local solution; at all other points use the ordinary local derivative. Smoothness outside
[s,T) of the arbitrary total representative is never asserted.

7. F, viewed as a function of (time,state), is continuous on compact K since it is smooth on O and
K subset O. Apply the general IsCompact.exists_bound_of_continuousOn theorem registered by
M_G10_CompactContinuousBound to this K and the E-valued F; the node prose gives a scalar-interval
specialization, but its matched theorem is fully general. Enlarge its bound to B=max(C,0). Then
B>=0 and norm(F(u,x(u)))<=B for s<=u<T. For any s<=u<=v<T, apply the convex within-derivative
mean-value bound on [u,v], using step 6 at both endpoints. It gives norm(x(v)-x(u))<=B*abs(v-u).
Swap u,v when needed. This one bound holds on the whole half-open interval; no bounds or
invariance for other initial states have been used.

8. Set u_n=T-(T-s)/(n+1), with n+1 cast to Real. Then s<=u_n<T, u_0=s, and u_n increases to T by
elementary real arithmetic and 1/(n+1)->0. For every epsilon>0 choose N so T-u_n<epsilon/(2*(B+1))
for n>=N. The step-7 estimate and abs(u_m-u_n)<=abs(u_m-T)+abs(u_n-T) imply
norm(x(u_m)-x(u_n))<epsilon for m,n>=N (also when B=0). This is the metric epsilon criterion for
CauchySeq. M_G09D_FiniteDimensionalProper and its documented complete_of_proper instance make E
complete. Apply M_G09C_CauchySequenceConverges to obtain ell with x(u_n)->ell. The
rational-sequence arithmetic and epsilon estimate are elementary; completeness and Cauchy
convergence are the named dependencies.

9. For fixed u in [s,T), let n tend to infinity in norm(x(u)-x(u_n))<=B*abs(u-u_n). Continuity of
subtraction, norm and absolute value and closedness of the real non-strict order give
norm(x(u)-ell)<=B*(T-u). Thus x(u)->ell as u approaches T from the left: for epsilon>0 use
T-u<epsilon/(B+1). Meanwhile (u_n,x(u_n))->(T,ell), with every term in K. K is closed by
M_G01T_CompactClosed, hence (T,ell) belongs to K subset O. Explicitly, if the limit were outside
K, the open complement would contain a neighborhood eventually containing the sequence,
contradicting its membership in K. Define xbar to equal x on [s,T) and ell at T, with arbitrary
values elsewhere. The displayed estimate proves continuity at T within [s,T], and step 6 proves
continuity at all other points. It solves the original ODE on (s,T); no derivative at T is
required. It is therefore a witness that T belongs to A, since T<=b.

10. Restart step 1 at the singleton [T,T] with value ell, obtaining a smooth O-valued solution y
on (T-delta,T+delta), delta>0. Use its comparison clause with the entire continuous path xbar on
I=[s,T], with initial time T (the right endpoint), initial state ell, and the interior ODE
established in step 9. It gives xbar(u)=y(u) on [s,T] intersect (T-delta,T+delta), hence on an
interval to the left of T as well as at T. This is the essential endpoint-continuous, backward
comparison; forward uniqueness only at s would not justify the gluing. It does not require a
previously proved derivative of xbar at T.

11. If T<b, choose 0<h<min(delta,b-T). Paste xbar for times <=T and y for times >T, restricting
the result to [s,T+h]. On a whole relative neighborhood of T the pasted function equals y by step
10, so it is continuous and has the ordinary ODE derivative at T. Away from T it equals one of the
two actual solutions; at s only continuity is needed. Its graph remains in O and its initial value
is x0. Thus T+h belongs to A. This contradicts that T is an upper bound of A from
M_G09C_RealSupremumLUB. Therefore T=b. Notice that membership of the extension graph in K is not
needed to create the witness: it follows afterwards from the given trapping implication, which
concerns this one initial datum only.

12. The path xbar from step 9 is now a genuine continuous reference solution on [s,b], with graph
in K subset O and the ODE on its interior. Apply step 1 along this already constructed full
interval, with initial time s. For some epsilon>0 the fixed-data slice gives a smooth x on
J=(s-epsilon,b+epsilon), with x(s)=x0, graph in O, ordinary derivative F(t,x(t)) throughout J, and
equality with xbar on [s,b]. Its graph there is in K (also directly by trapping). For any allowed
competitor z on [s,t], use the same comparison clause on I=[s,t]; I subset J and is
order-connected, so z=x everywhere on the closed interval. This proves exactly the original
existence, extension, trapping and uniqueness statement. The final compact-reference theorem is
applied only after existence on [s,b] has been established.
-/
theorem compactTrappedContinuation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)) (F : ℝ → E → E)
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ F z.1 z.2) Ω)
    (s b : ℝ) (x₀ : E) (hsb : s ≤ b)
    (K : Set (ℝ × E)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hstart : (s, x₀) ∈ K)
    (htrap : ∀ t ∈ Icc s b, ∀ z : ℝ → E,
      ContinuousOn z (Icc s t) → z s = x₀ →
      (∀ u ∈ Icc s t, (u, z u) ∈ Ω) →
      (∀ u ∈ Ioo s t, HasDerivAt z (F u (z u)) u) →
      ∀ u ∈ Icc s t, (u, z u) ∈ K) :
    ∃ (ε : ℝ) (x : ℝ → E),
      let J : Set ℝ := Ioo (s - ε) (b + ε)
      0 < ε ∧ Icc s b ⊆ J ∧
        ContDiffOn ℝ ∞ x J ∧ x s = x₀ ∧
        (∀ u ∈ J, (u, x u) ∈ Ω) ∧
        (∀ u ∈ J, HasDerivAt x (F u (x u)) u) ∧
        (∀ u ∈ Icc s b, (u, x u) ∈ K) ∧
        (∀ t ∈ Icc s b, ∀ z : ℝ → E,
          ContinuousOn z (Icc s t) → z s = x₀ →
          (∀ u ∈ Icc s t, (u, z u) ∈ Ω) →
          (∀ u ∈ Ioo s t, HasDerivAt z (F u (z u)) u) →
          ∀ u ∈ Icc s t, z u = x u) := by
  classical
  -- Compact local windows avoid taking a limit of a selector at its maximal endpoint.
  -- Reachable segments carry within derivatives, so finiteIntervalGluing handles every seam.
  obtain ⟨δ, hδ, hlocal⟩ := compactLocalODEWindows Ω F hΩ hF K hK hKΩ
  let A : Set ℝ := {t | t ∈ Icc s b ∧ ∃ z : ℝ → E, z s = x₀ ∧
    IsIntegralCurveOn z F (Icc s t) ∧ ∀ u ∈ Icc s t, (u, z u) ∈ Ω}
  have hsA : s ∈ A := by
    obtain ⟨z, hz0, hzd, hzΩ⟩ := hlocal (s, x₀) hstart
    have hsub : Icc s s ⊆ Icc s (s + δ) := by
      intro u hu
      exact ⟨hu.1, hu.2.trans (le_add_of_nonneg_right hδ.le)⟩
    exact ⟨⟨le_rfl, hsb⟩, z, hz0,
      fun u hu ↦ (hzd u (hsub hu)).mono hsub, fun u hu ↦ hzΩ u (hsub hu)⟩
  have hAne : A.Nonempty := ⟨s, hsA⟩
  have hAbdd : BddAbove A := ⟨b, fun t ht ↦ ht.1.2⟩
  have hsup : sSup A ≤ b := csSup_le hAne (fun t ht ↦ ht.1.2)
  obtain ⟨t, ht, hnear⟩ := exists_lt_of_lt_csSup hAne
    (sub_lt_self (sSup A) (half_pos hδ))
  obtain ⟨htsb, z, hz0, hzd, hzΩ⟩ := ht
  have hzK : ∀ u ∈ Icc s t, (u, z u) ∈ K :=
    htrap t htsb z hzd.continuousOn hz0 hzΩ
      (fun u hu ↦ (hzd u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  obtain ⟨w, hw0, hwd, hwΩ⟩ := hlocal (t, z t) (hzK t ⟨htsb.1, le_rfl⟩)
  let u : ℝ := min b (t + δ)
  have htu : t ≤ u := le_min htsb.2 (le_add_of_nonneg_right hδ.le)
  have hub : u ≤ b := min_le_left _ _
  have hsub : Icc t u ⊆ Icc t (t + δ) :=
    fun r hr ↦ ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  obtain ⟨v, hvd, hvz, hvw⟩ := finiteIntervalGluing F s t u htsb.1 htu z w hzd
    (fun r hr ↦ (hwd r (hsub hr)).mono hsub) hw0.symm
  have hvΩ : ∀ r ∈ Icc s u, (r, v r) ∈ Ω := by
    intro r hr
    by_cases hrt : r ≤ t
    · rw [hvz ⟨hr.1, hrt⟩]
      exact hzΩ r ⟨hr.1, hrt⟩
    · rw [hvw ⟨(not_le.mp hrt).le, hr.2⟩]
      exact hwΩ r (hsub ⟨(not_le.mp hrt).le, hr.2⟩)
  have hv0 : v s = x₀ := (hvz ⟨le_rfl, htsb.1⟩).trans hz0
  have huA : u ∈ A := ⟨⟨htsb.1.trans htu, hub⟩, v, hv0, hvd, hvΩ⟩
  have huT : u ≤ sSup A := le_csSup hAbdd huA
  have hubEq : u = b := by
    dsimp only [u] at huT ⊢
    by_cases h : b ≤ t + δ
    · exact min_eq_left h
    · rw [min_eq_right (not_le.mp h).le] at huT
      linarith
  have hvd' : IsIntegralCurveOn v F (Icc s b) := hubEq ▸ hvd
  have hvΩ' : ∀ r ∈ Icc s b, (r, v r) ∈ Ω := hubEq ▸ hvΩ
  have hvode : ∀ r ∈ Ioo s b, HasDerivAt v (F r (v r)) r :=
    fun r hr ↦ (hvd' r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hvK : ∀ r ∈ Icc s b, (r, v r) ∈ K :=
    htrap b ⟨hsb, le_rfl⟩ v hvd'.continuousOn hv0 hvΩ' hvode
  -- Only now is a full reference trajectory available for the final smooth extension.
  let Ω' : Set (ℝ × ℝ × E) := {z | z.2 ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage continuous_snd
  have hF' : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × E ↦ F z.2.1 z.2.2) Ω' :=
    hF.comp contDiffOn_snd (fun z hz ↦ hz)
  obtain ⟨ε, W, Φ, hε, hW, hbase, _, hsm, hi, hm, hd, href, huniq⟩ :=
    smoothNonautonomousFlow Ω' (fun _ ↦ F) hΩ' hF' s b s 0 v hsb ⟨le_rfl, hsb⟩
      hvd'.continuousOn hvode hvΩ'
  have hJ : Icc s b ⊆ Ioo (s - ε) (b + ε) := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  refine ⟨ε, Φ (0, s, v s), hε, hJ,
    hsm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun r hr ↦ ⟨hbase, hr⟩),
    (hi _ hbase).trans hv0, hm _ hbase, hd _ hbase, ?_, ?_⟩
  · intro r hr
    rw [href r hr]
    exact hvK r hr
  · intro r hr y hy hy0 hyΩ hyode q hq
    exact huniq _ hbase (Icc s r) ordConnected_Icc ⟨le_rfl, hr.1⟩ y hy
      (by simpa only [interior_Icc] using hyode) hyΩ (hy0.trans hv0.symm) q
      ⟨hq, hJ ⟨hq.1, hq.2.trans hr.2⟩⟩

end Hilbert16
