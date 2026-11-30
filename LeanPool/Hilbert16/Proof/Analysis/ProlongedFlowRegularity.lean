/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import LeanPool.Hilbert16.Proof.Analysis.C1FlowVariationalIdentity
public import LeanPool.Hilbert16.Proof.Analysis.CompactFlowGluing
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-!
# Finite-order regularity of the actual prolonged solution map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274
(variational equations and regular transitions); `coord/PROOF_ROUTE.md`, Section 2,
item 4. DAG node: `G09D_ProlongedFlowRegularity`.

This is the transfer step in the source's expanded local smooth-ODE argument. Local
Cⁿ solution maps for the prolonged field are explicit inputs. Compact flow gluing
and uniqueness identify their restrictions with the given flow and its actual state
derivative. The parent obtains those inputs by induction over finite smoothness orders.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Local Cⁿ solution maps of the prolonged field make the actual lift of any supplied
jointly C¹ solution map jointly Cⁿ on its original open product.

Source: §2.4, lines 265–274, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 4; the nine proof steps of
`G09D_ProlongedFlowRegularity`. This proof expands the source's omitted finite-order
prolongation argument.

The prolonged space is `F = E × (E →L[ℝ] E)` and its open domain is `O = Ω ×ˢ univ`.
Its field is `G(z,A) = (X z, (fderiv ℝ X z).comp A)`. The hypothesis `hlocal`
quantifies over every point of `O`, including singular operator components. It asks
for a local map separately at each point and imposes no continuity on that choice.
A general open time neighborhood of zero can be restricted to the symmetric interval
displayed here. The condition `V ⊆ O` also follows from the initial identity and range
at time zero. These clauses match the pointwise local-flow assumption of the node.

The conclusion uses the actual derivative `fderiv ℝ (Φ t) x`. Its regularity is not
assumed. All functions are total representatives with assertions restricted to their
specified domains; the original `h` and `U` occur unchanged in the conclusion.
The natural number `n` is fixed and positive. No simultaneous choice of neighborhoods
for all differentiability orders is required.

Proof (to be formalized in stage 3):

1. Put `I=(-h,h)`, `D=I×U`, `J(t,x)=fderiv ℝ (Φ t) x`, and use `F,O,G` as above.
   `ContinuousLinearMap.finiteDimensional` gives finite-dimensional `End(E)`.
   The finite bases `(eᵢ,0)` and `(0,Aⱼ)` from bases of the two factors span `F`
   and are linearly independent, so `F` is finite-dimensional as well. Its norm
   is the product maximum norm, and `O` is open. Since `h>0`, zero belongs to `I`;
   the initial identity and range of `Φ` imply `U ⊆ Ω`. Thus `e(x)=(x,Id)` belongs
   to `O` for every `x∈U`.

2. Apply `ContDiffOn.fderiv_of_isOpen` on `Ω` at input and output order infinity;
   the order condition is `∞+1≤∞`. Thus `DX=fderiv ℝ X` is smooth on `Ω`.
   The two projections from `F` are bounded linear and smooth, with constant first
   derivatives and zero higher derivatives. The first projection maps `O` into `Ω`.
   Compose `X` and `DX` with it; `ContDiffOn.clm_comp` gives smoothness of
   `(z,A) ↦ DX(z).comp A`, and `ContDiffOn.prodMk` pairs this with `X(z)`.
   Hence `G` is smooth on `O`, in particular C¹. This uses only smoothness of `X`.

3. Lower the regularity of `X` to C¹ and apply `Hilbert16.c1FlowVariationalIdentity`
   to the given `Φ` on `D`. It supplies joint continuity of `J`, `J(0,x)=Id`, and
   its operator-valued time derivative `DX(Φ(t,x)).comp J(t,x)`. The supplied C¹
   regularity makes `Φ` jointly continuous. Pairing in the product norm and
   restricting along `t ↦ (t,x)` gives a continuous path
   `qₓ(t)=(Φ(t,x),J(t,x))` on `I` for each `x∈U`. Pair the given time derivative
   of `Φ` with that of `J`, using `HasFDerivAt.prodMk` with domain `ℝ`.
   The resulting derivative sends `τ` to `τ • G(qₓ(t))`, so
   `HasDerivAt qₓ (G(qₓ(t))) t`. The range lies in `O` and `qₓ(0)=e(x)`.
   No higher state regularity of `J` has been inferred yet.

4. Fix the given `n` and use `k=(n:ℕ∞)` in compact flow gluing; `1≤k` follows
   from `hn`. Choose the radius, open initial neighborhood and local map from
   `hlocal` at each `ξ∈O`. Classical choice gives the three families required
   by `Hilbert16.compactFlowGluing`. Extend them arbitrarily outside `O`, for
   example by radius one, empty neighborhood and zero map. The gluing premises
   concern only centers in `O`, so these extensions impose no conditions.
   Each chosen map has exactly the required Cⁿ regularity, identity at zero,
   range in `O` and actual `G`-ODE. The choice need not depend continuously on `ξ`.

5. Fix `(t*,x*)∈D`, set `a=min(0,t*)`, `b=max(0,t*)`, and `γ=qₓ*`.
   Since both endpoints lie in the interval `I`, `[a,b] ⊆ I`. Also `a≤b` and
   both zero and `t*` belong to `[a,b]`. Restrict step 3 to get continuity and
   range on this closed interval and the `G`-ODE on its interior. Apply
   `Hilbert16.compactFlowGluing` on `F` with field `G`, domain `O`, order `k`,
   the families from step 4, and initial time zero. It gives `ε>0`, an open
   `V ⊆ O` containing `γ(0)=e(x*)`, and a map `Q` jointly Cⁿ on `K×V`, where
   `K=(a-ε,b+ε)`. This map solves `G`, takes values in `O`, and has `Q(0,ξ)=ξ`.
   Both zero and `t*` lie in `K`. The gluing theorem covers `a=b` and an initial
   time at either endpoint, so this also covers `t*=0` and `t*<0`.

6. Let `W=U ∩ e⁻¹(V)` and `H=I∩K`. The map `e(x)=(x,Id)` is continuous,
   since `‖e(x)-e(y)‖=‖x-y‖`. Hence `W` is open, contains `x*`, lies in `U`,
   and maps into `V` under `e`. The intersection `H` is an open order-connected
   interval containing zero and `t*`. Thus `H×W` is a full open neighborhood of
   `(t*,x*)` contained in `D`. No invariance of these initial domains is needed.

7. Set `A(t,x)=(t,(x,Id))` and `R(t,x)=Q(t,e(x))`. The affine map `A` is smooth:
   its fixed linear derivative sends `(τ,v)` to `(τ,(v,0))`, with norm at most one,
   all higher derivatives vanish, and its first-order remainder is zero. It can
   also be assembled by pairing smooth projections and the constant identity
   operator. Since `A(H×W) ⊆ K×V`, `ContDiffOn.comp` gives Cⁿ regularity of `R`
   on `H×W`. This implies joint continuity and hence continuity of
   `rₓ(t)=Q(t,e(x))` on `H` for every `x∈W`. Gluing gives its `G`-ODE, range
   in `O`, and initial value `rₓ(0)=e(x)` directly, without differentiating `J` in `x`.

8. For each `x∈W`, the paths `qₓ` and `rₓ` are continuous on `H`, take values
   in `O`, solve the C¹ field `G` on the interior of `H`, and agree at zero.
   `Hilbert16.continuousEndpointUniqueness` in `F` gives equality on all of `H`.
   Since this applies to every `x∈W`, `(Φ(t,x),J(t,x))=R(t,x)` throughout `H×W`.
   Equality only on the single reference trajectory would not suffice here.

9. Apply `ContDiffOn.contDiffAt` to `R` on the neighborhood `H×W` of `(t*,x*)`.
   The equality in step 8 holds on that full neighborhood, so
   `ContDiffAt.congr_of_eventuallyEq` transfers the Cⁿ germ to the actual lift
   `(Φ,J)`. The point was arbitrary in `D`. Restrict every such germ with
   `ContDiffAt.contDiffWithinAt`; the pointwise definition of `ContDiffOn`
   now gives the conclusion on the whole original `D`.

Empty `U` gives a vacuous conclusion; if `Ω` is empty the assumptions force `U`
empty. Zero-dimensional spaces, equilibria, and `n=1` are included. The time domain
may be intersected with `K` during comparison, but no final domain is shrunk and no
regularity is asserted at `±h`. No flow inverse, operator inverse, or smoothness of
the local-map selection is needed. Neither the smooth-flow bootstrap nor a theorem
depending on this transfer lemma is used in the proof.
-/
theorem prolongedFlowRegularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (h : ℝ) (U : Set E) (Φ : ℝ → E → E) (hh : 0 < h) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ Φ p.1 p.2) (Ioo (-h) h ×ˢ U))
    (hinit : ∀ x ∈ U, Φ 0 x = x)
    (hrange : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U, Φ t x ∈ Ω)
    (hode : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U,
      HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    (n : ℕ) (hn : 1 ≤ n)
    (hlocal :
      let F := E × (E →L[ℝ] E)
      let O : Set F := Ω ×ˢ univ
      let G : F → F := fun p ↦ (X p.1, (fderiv ℝ X p.1).comp p.2)
      ∀ ξ ∈ O, ∃ (r : ℝ) (V : Set F) (θ : ℝ → F → F),
        0 < r ∧ IsOpen V ∧ ξ ∈ V ∧ V ⊆ O ∧
        ContDiffOn ℝ n (fun p : ℝ × F ↦ θ p.1 p.2) (Ioo (-r) r ×ˢ V) ∧
        (∀ η ∈ V, θ 0 η = η) ∧
        (∀ t ∈ Ioo (-r) r, ∀ η ∈ V, θ t η ∈ O) ∧
        (∀ t ∈ Ioo (-r) r, ∀ η ∈ V,
          HasDerivAt (fun s ↦ θ s η) (G (θ t η)) t)) :
    ContDiffOn ℝ n
      (fun p : ℝ × E ↦ (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2)) (Ioo (-h) h ×ˢ U) := by
  classical
  let F := E × (E →L[ℝ] E)
  let O : Set F := Ω ×ˢ univ
  let G : F → F := fun p ↦ (X p.1, (fderiv ℝ X p.1).comp p.2)
  let I : Set ℝ := Ioo (-h) h
  let J : ℝ → E → (E →L[ℝ] E) := fun t x ↦ fderiv ℝ (Φ t) x
  let q : E → ℝ → F := fun x t ↦ (Φ t x, J t x)
  let e : E → F := fun x ↦ (x, ContinuousLinearMap.id ℝ E)
  have hO : IsOpen O := hΩ.prod isOpen_univ
  have hDX : ContDiffOn ℝ ∞ (fderiv ℝ X) Ω :=
    hX.fderiv_of_isOpen hΩ (by simp)
  have hG : ContDiffOn ℝ ∞ G O :=
    (hX.comp (s := O) contDiffOn_fst (fun _ hp ↦ hp.1)).prodMk
      ((hDX.comp (s := O) contDiffOn_fst (fun _ hp ↦ hp.1)).clm_comp contDiffOn_snd)
  obtain ⟨_, _, hvar, _⟩ :=
    c1FlowVariationalIdentity Ω X hΩ (hX.of_le (by simp)) h U Φ hh hU hΦ
      hinit hrange hode
  have hzero : (0 : ℝ) ∈ I := ⟨by linarith, hh⟩
  have hqinit (x : E) (hx : x ∈ U) : q x 0 = e x :=
    Prod.ext (hinit x hx) (hvar x hx).1
  have hqode (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (q x) (G (q x t)) t :=
    (hode t ht x hx).prodMk ((hvar x hx).2 t ht)
  have hqcont (x : E) (hx : x ∈ U) : ContinuousOn (q x) I :=
    fun t ht ↦ (hqode x hx t ht).continuousAt.continuousWithinAt
  have hqrange (x : E) (hx : x ∈ U) : MapsTo (q x) I O :=
    fun t ht ↦ ⟨hrange t ht x hx, mem_univ _⟩
  -- Choice removes proof-dependent witnesses; no regularity of this selection is needed.
  dsimp only at hlocal
  choose! r V θ hdata using hlocal
  have hn' : 1 ≤ (n : ℕ∞) := by exact_mod_cast hn
  change ContDiffOn ℝ n (fun p : ℝ × E ↦ q p.2 p.1) (I ×ˢ U)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hseg : Icc (min 0 t) (max 0 t) ⊆ I :=
    ordConnected_Ioo.uIcc_subset hzero ht
  obtain ⟨ε, W, Q, hε, hW, hxW, _, hQ, _, _, _, _, hQuniq, _⟩ :=
    compactFlowGluing O G hO (hG.of_le (by simp)) (n : ℕ∞) hn' r V θ
      (by intro z hz; exact hdata z hz)
      (min 0 t) (max 0 t) 0 (q x) (min_le_max)
      ⟨min_le_left _ _, le_max_left _ _⟩
      ((hqcont x hx).mono hseg)
      (fun s hs ↦ hqode x hx s (hseg (Ioo_subset_Icc_self hs)))
      ((hqrange x hx).mono_left hseg)
  let K : Set ℝ := Ioo (min 0 t - ε) (max 0 t + ε)
  let H : Set ℝ := I ∩ K
  let W₀ : Set E := U ∩ e ⁻¹' W
  have he : ContDiff ℝ n e := contDiff_id.prodMk contDiff_const
  have hW₀ : IsOpen W₀ := hU.inter (hW.preimage he.continuous)
  have hxW₀ : x ∈ W₀ := ⟨hx, by
    change e x ∈ W
    simpa only [hqinit x hx] using hxW⟩
  have hH : IsOpen H := isOpen_Ioo.inter isOpen_Ioo
  have htK : t ∈ K := by
    constructor
    · linarith [min_le_right (0 : ℝ) t]
    · linarith [le_max_right (0 : ℝ) t]
  have hR : ContDiffOn ℝ n (fun p : ℝ × E ↦ Q p.1 (e p.2)) (H ×ˢ W₀) :=
    hQ.comp (contDiffOn_fst.prodMk (he.comp contDiff_snd).contDiffOn)
      (fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)
  have heq : ∀ p ∈ H ×ˢ W₀, q p.2 p.1 = Q p.1 (e p.2) := by
    intro p hp
    -- The gluing conclusion already packages endpoint-continuous uniqueness.
    exact hQuniq (e p.2) hp.2.2 I ordConnected_Ioo hzero (q p.2)
      (hqcont p.2 hp.2.1) (hqrange p.2 hp.2.1)
      (fun s hs ↦ hqode p.2 hp.2.1 s (interior_subset hs))
      (hqinit p.2 hp.2.1) p.1 hp.1
  have hnbhd : H ×ˢ W₀ ∈ nhds (t, x) :=
    (hH.prod hW₀).mem_nhds ⟨⟨ht, htK⟩, hxW₀⟩
  exact ((hR.contDiffAt hnbhd).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hnbhd heq)).contDiffWithinAt

end Hilbert16
