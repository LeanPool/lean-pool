/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FiniteLocalFlowChain
public import LeanPool.Hilbert16.Proof.Analysis.FiniteIntervalMesh
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Compactness.Compact

/-!
# Gluing local solution maps along a compact reference trajectory

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4; DAG node `G09D_CompactFlowGluing`.
This expands the finite-time ODE argument underlying the source's regular transitions.
The local maps are supplied data; this lemma does not construct their differentiability.
All functions are total, with their properties restricted to the indicated open products.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Local `Cᵏ` solution maps glue around a compact reference solution, with a common open
initial-state domain and uniform continuous dependence on each compact time subinterval.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4. The finite gluing argument is the expansion
recorded in `G09D_CompactFlowGluing`, not an additional hypothesis of the parent smooth
ODE dependence theorem.

For each `z ∈ Ω`, the supplied `φ z` is a local solution map on `(-h z,h z) × U z`.
There is no regularity requirement on the selection `z ↦ (h z, U z, φ z)`. Such a family
can be chosen from the pointwise existence assumption. Restriction to a symmetric time
interval loses no generality. The order `k : ℕ∞` includes every positive finite order
and infinity, with no analyticity assertion.

The final witnesses encode the finite composition rather than just its existence:
`τ` is a mesh including `t₀`, `c i` selects one of the supplied local maps, and `F i`
is the initial-state map at mesh time `τ i`. The forward and backward recurrences
start at `F m = id`. All these compositions are legal on the same open set `W`.
The strip formulas hold on their entire open intervals, so they agree on open
overlaps. They cover `J` and extend past both reference endpoints.

Proof:
1. The reference image `γ '' [a,b]` is compact and nonempty. The open sets `U z`,
   for `z ∈ Ω`, cover it. By `IsCompact.elim_finite_subcover`, choose finitely many
   of them. Their positive time radii have a positive minimum. Let `ε` be half
   this minimum, so every selected local map is defined throughout `(-ε,ε)`.
2. Subdivide `[a,t₀]` and `[t₀,b]` separately into finitely many equal pieces of
   length less than `ε/2`, retaining the shared point `t₀` once. This gives a
   strictly increasing mesh `τ : Fin (N+1) → ℝ` and `m` with `τ m = t₀`.
   If `a = b`, take `N = 0`. Select a covering center `c i` with
   `γ (τ i) ∈ U (c i)` at each mesh point.
3. On each closed mesh interval compare the reference curve with the solution
   starting at either endpoint using the corresponding selected map. Both paths
   are continuous on the closed interval, solve `X` in its interior and have the
   same initial value. `G09D_ContinuousEndpointUniqueness` identifies them in both
   directions. In particular the two adjacent compatibility identities hold.
   No derivative of `γ` at `a` or `b` is used.
4. Apply `G09D_FiniteLocalFlowChain` to the selected maps restricted to the common
   radius `ε`. Starting with `F m = id`, its finite forward and backward
   compositions give the displayed recurrences. Each further domain restriction
   is the open preimage of the next `U (c i)` and contains `γ t₀`, so finitely many
   restrictions retain an open neighborhood `W`. This proves legality, `Cᵏ`
   regularity, and `F i (γ t₀) = γ (τ i)` for every endpoint map.
5. The chain lemma identifies neighboring solution strips on open overlaps by
   uniqueness, not merely at joining times. Equal strip radii and ordered centers
   imply that a point in two strips lies in every intermediate strip, giving
   agreement on all overlaps. Their union is exactly `(a-ε,b+ε)`. The resulting
   map `Ψ` is locally one of the `Cᵏ` strip formulas, hence jointly `Cᵏ`, takes
   values in `Ω`, and solves the actual `X`-ODE. Its `m`-strip gives the initial
   identity. If `N = 0` this is just the one supplied local solution map.
6. Endpoint-continuous uniqueness identifies `Ψ(·,γ t₀)` with `γ` on `[a,b]`.
   For any comparison interval `I`, apply the same uniqueness lemma on `I ∩ J`.
   This intersection is order-connected, contains `t₀`, and its interior is
   contained in the interior of `I`; both paths meet all the lemma's hypotheses.
   This proves uniqueness including any endpoints belonging to the intersection.
7. Joint `Cᵏ` regularity implies joint continuity. Fix `x ∈ W`, a compact interval
   `L ⊆ J`, and `η > 0`. In parameter/time order, the set of `(y,t) ∈ W × J`
   with `‖Ψ t y - Ψ t x‖ < η` is open and contains `{x} × L`.
   Apply `IsCompact.mem_prod_nhdsSet_of_forall` to obtain one neighborhood of `x`
   working for every `t ∈ L`, and choose an open subneighborhood `V ⊆ W`.
   This is the asserted uniform continuous dependence. For an empty `L`, use `W`.
-/
theorem compactFlowGluing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (k : ℕ∞) (hk : 1 ≤ k)
    (h : E → ℝ) (U : E → Set E) (φ : E → ℝ → E → E)
    (hlocal : ∀ z ∈ Ω,
      0 < h z ∧ IsOpen (U z) ∧ z ∈ U z ∧ U z ⊆ Ω ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ φ z p.1 p.2) (Ioo (-h z) (h z) ×ˢ U z) ∧
      (∀ x ∈ U z, φ z 0 x = x) ∧
      (∀ t ∈ Ioo (-h z) (h z), ∀ x ∈ U z, φ z t x ∈ Ω) ∧
      (∀ t ∈ Ioo (-h z) (h z), ∀ x ∈ U z,
        HasDerivAt (fun s ↦ φ z s x) (X (φ z t x)) t))
    (a b t₀ : ℝ) (γ : ℝ → E)
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContinuousOn γ (Icc a b))
    (hγode : ∀ t ∈ Ioo a b, HasDerivAt γ (X (γ t)) t)
    (hγΩ : MapsTo γ (Icc a b) Ω) :
    ∃ (ε : ℝ) (W : Set E) (Ψ : ℝ → E → E),
      let J : Set ℝ := Ioo (a - ε) (b + ε)
      0 < ε ∧ IsOpen W ∧ γ t₀ ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ Ψ p.1 p.2) (J ×ˢ W) ∧
      (∀ x ∈ W, Ψ t₀ x = x) ∧
      (∀ t ∈ J, ∀ x ∈ W, Ψ t x ∈ Ω) ∧
      (∀ t ∈ J, ∀ x ∈ W, HasDerivAt (fun s ↦ Ψ s x) (X (Ψ t x)) t) ∧
      (∀ t ∈ Icc a b, Ψ t (γ t₀) = γ t) ∧
      (∀ x ∈ W, ∀ I : Set ℝ, OrdConnected I → t₀ ∈ I →
        ∀ y : ℝ → E, ContinuousOn y I → MapsTo y I Ω →
          (∀ t ∈ interior I, HasDerivAt y (X (y t)) t) →
          y t₀ = x → ∀ t ∈ I ∩ J, y t = Ψ t x) ∧
      (∀ l u : ℝ, Icc l u ⊆ J → ∀ x ∈ W, ∀ η : ℝ, 0 < η →
        ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
          ∀ y ∈ V, ∀ t ∈ Icc l u, ‖Ψ t y - Ψ t x‖ < η) ∧
      (∃ (N : ℕ) (τ : Fin (N + 1) → ℝ) (m : Fin (N + 1))
          (c : Fin (N + 1) → E) (F : Fin (N + 1) → E → E),
        StrictMono τ ∧ τ 0 = a ∧ τ (Fin.last N) = b ∧ τ m = t₀ ∧
        (∀ i : Fin N, τ i.succ - τ i.castSucc < ε) ∧
        (∀ i, c i ∈ Ω ∧ ε < h (c i) ∧ γ (τ i) ∈ U (c i)) ∧
        (∀ i, ContDiffOn ℝ k (F i) W ∧ MapsTo (F i) W (U (c i)) ∧
          F i (γ t₀) = γ (τ i)) ∧
        (∀ x ∈ W, F m x = x) ∧
        (∀ i : Fin N, m ≤ i.castSucc → ∀ x ∈ W,
          F i.succ x = φ (c i.castSucc) (τ i.succ - τ i.castSucc) (F i.castSucc x)) ∧
        (∀ i : Fin N, i.succ ≤ m → ∀ x ∈ W,
          F i.castSucc x = φ (c i.succ) (τ i.castSucc - τ i.succ) (F i.succ x)) ∧
        J = ⋃ i, Ioo (τ i - ε) (τ i + ε) ∧
        (∀ i, ∀ t ∈ Ioo (τ i - ε) (τ i + ε), ∀ x ∈ W,
          Ψ t x = φ (c i) (t - τ i) (F i x))) := by
  classical
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hγ).elim_finite_subcover
    (fun z : Ω ↦ U z.val) (fun z ↦ (hlocal z.val z.property).2.1) (by
      rintro z ⟨t, ht, rfl⟩
      exact mem_iUnion.mpr ⟨⟨γ t, hγΩ ht⟩, (hlocal _ (hγΩ ht)).2.2.1⟩)
  have hradius : ∀ T : Finset Ω, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ T, r < h z.val := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert z T hz ih =>
      obtain ⟨r, hr, hrT⟩ := ih
      refine ⟨min r (h z.val / 2), lt_min hr (half_pos (hlocal z.val z.property).1), ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with heq | hw
      · subst w
        exact (min_le_right _ _).trans_lt (half_lt_self (hlocal z.val z.property).1)
      · exact (min_le_left _ _).trans_lt (hrT w hw)
  obtain ⟨ε, hε, hεS⟩ := hradius S
  obtain ⟨N, τ, m, hτ, hτa, hτb, hτm, hτmem, hgap⟩ :=
    finiteIntervalMesh a b t₀ ε hab ht₀ hε
  have hcover (i : Fin (N + 1)) : ∃ c : Ω, c ∈ S ∧ γ (τ i) ∈ U c.val := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hS (mem_image_of_mem γ (hτmem i)))
    obtain ⟨hcS, hcU⟩ := mem_iUnion.mp hc
    exact ⟨c, hcS, hcU⟩
  choose c hcS hcU using hcover
  have hsmall (i : Fin (N + 1)) : Ioo (-ε) ε ⊆ Ioo (-h (c i).val) (h (c i).val) := by
    intro t ht
    have := hεS (c i) (hcS i)
    exact ⟨by linarith [ht.1], ht.2.trans this⟩
  have hloc (i : Fin (N + 1)) :
      IsOpen (U (c i).val) ∧ γ (τ i) ∈ U (c i).val ∧ U (c i).val ⊆ Ω ∧
      ContDiffOn ℝ k (fun p : ℝ × E ↦ φ (c i).val p.1 p.2)
        (Ioo (-ε) ε ×ˢ U (c i).val) ∧
      (∀ x ∈ U (c i).val, φ (c i).val 0 x = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U (c i).val, φ (c i).val t x ∈ Ω) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U (c i).val,
        HasDerivAt (fun s ↦ φ (c i).val s x) (X (φ (c i).val t x)) t) := by
    obtain ⟨_, ho, _, hsub, hc, hi, hm, hd⟩ := hlocal (c i).val (c i).property
    exact ⟨ho, hcU i, hsub, hc.mono (prod_mono (hsmall i) Subset.rfl), hi,
      fun t ht ↦ hm t (hsmall i ht), fun t ht ↦ hd t (hsmall i ht)⟩
  -- Compare a selected local solution with the reference on any legal closed segment.
  have hsegment (i : Fin (N + 1)) (v w : ℝ) (hv : a ≤ v) (hw : w ≤ b)
      (hcenter : τ i ∈ Icc v w)
      (htimes : ∀ t ∈ Icc v w, t - τ i ∈ Ioo (-ε) ε) :
      EqOn (fun t ↦ φ (c i).val (t - τ i) (γ (τ i))) γ (Icc v w) := by
    have hder (t) (ht : t ∈ Icc v w) :
        HasDerivAt (fun s ↦ φ (c i).val (s - τ i) (γ (τ i)))
          (X (φ (c i).val (t - τ i) (γ (τ i)))) t := by
      simpa only [Function.comp_def, one_smul] using!
        ((hloc i).2.2.2.2.2.2 _ (htimes t ht) _ (hcU i)).scomp t
          ((hasDerivAt_id t).sub_const (τ i))
    apply continuousEndpointUniqueness Ω X hΩ hX (Icc v w) ordConnected_Icc (τ i)
      hcenter _ _
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (hγ.mono (fun t ht ↦ ⟨hv.trans ht.1, ht.2.trans hw⟩))
      (fun t ht ↦ (hloc i).2.2.2.2.2.1 _ (htimes t ht) _ (hcU i))
      (fun t ht ↦ hγΩ ⟨hv.trans ht.1, ht.2.trans hw⟩)
      (fun t ht ↦ hder t (interior_subset ht))
      (fun t ht ↦ hγode t ?_)
    · simpa using (hloc i).2.2.2.2.1 _ (hcU i)
    · rw [interior_Icc] at ht
      exact ⟨hv.trans_lt ht.1, ht.2.trans_le hw⟩
  have hforward (i : Fin N) :
      φ (c i.castSucc).val (τ i.succ - τ i.castSucc) (γ (τ i.castSucc)) = γ (τ i.succ) := by
    have hij := hτ (Fin.castSucc_lt_succ (i := i))
    apply hsegment i.castSucc (τ i.castSucc) (τ i.succ)
      (hτmem _).1 (hτmem _).2 ⟨le_rfl, hij.le⟩ _ ⟨hij.le, le_rfl⟩
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2, hgap i]⟩
  have hbackward (i : Fin N) :
      φ (c i.succ).val (τ i.castSucc - τ i.succ) (γ (τ i.succ)) = γ (τ i.castSucc) := by
    have hij := hτ (Fin.castSucc_lt_succ (i := i))
    apply hsegment i.succ (τ i.castSucc) (τ i.succ)
      (hτmem _).1 (hτmem _).2 ⟨hij.le, le_rfl⟩ _ ⟨le_rfl, hij.le⟩
    intro t ht
    exact ⟨by linarith [ht.1, hgap i], by linarith [ht.2]⟩
  obtain ⟨W, F, Ψ, hW, hbase, hWU, hF, hFm, hFforward, hFbackward,
      hunion, hΨ, hinit, hmaps, hode, hstrips⟩ :=
    finiteLocalFlowChain Ω X hΩ hX k hk N τ m hτ ε hε hgap
      (fun i ↦ U (c i).val) (fun i ↦ γ (τ i)) (fun i ↦ φ (c i).val)
      hloc hforward hbackward
  rw [hτa, hτb] at hunion hΨ hmaps hode
  rw [hτm] at hbase hF hinit
  let J : Set ℝ := Ioo (a - ε) (b + ε)
  have hIJ : Icc a b ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont (x) (hx : x ∈ W) : ContinuousOn (fun t ↦ Ψ t x) J :=
    hΨ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht ↦ ⟨ht, hx⟩)
  have href : ∀ t ∈ Icc a b, Ψ t (γ t₀) = γ t := by
    apply continuousEndpointUniqueness Ω X hΩ hX (Icc a b) ordConnected_Icc t₀ ht₀
      _ γ ((hcont _ hbase).mono hIJ) hγ
      (fun t ht ↦ hmaps t (hIJ ht) _ hbase) hγΩ
      (fun t ht ↦ hode t (hIJ (interior_subset ht)) _ hbase)
      (fun t ht ↦ hγode t (by simpa only [interior_Icc] using ht))
      (hinit _ hbase)
  have huniq : ∀ x ∈ W, ∀ I : Set ℝ, OrdConnected I → t₀ ∈ I →
      ∀ y : ℝ → E, ContinuousOn y I → MapsTo y I Ω →
        (∀ t ∈ interior I, HasDerivAt y (X (y t)) t) →
        y t₀ = x → ∀ t ∈ I ∩ J, y t = Ψ t x := by
    intro x hx I hI ht y hy hyΩ hyode hyinit
    apply continuousEndpointUniqueness Ω X hΩ hX (I ∩ J)
      (hI.inter ordConnected_Ioo) t₀ ⟨ht, hIJ ht₀⟩ y _
      (hy.mono inter_subset_left) ((hcont x hx).mono inter_subset_right)
      (fun t ht ↦ hyΩ ht.1) (fun t ht ↦ hmaps t ht.2 x hx)
      (fun t ht ↦ hyode t (interior_mono inter_subset_left ht))
      (fun t ht ↦ hode t (interior_subset ht).2 x hx)
      (by rw [hyinit, hinit x hx])
  refine ⟨ε, W, Ψ, hε, hW, hbase, hWU.trans (hloc m).2.2.1,
    hΨ, hinit, hmaps, hode, href, huniq, ?_, ?_⟩
  · intro l u hL x hx η hη
    let B : Set (E × ℝ) := {p | p ∈ W ×ˢ J ∧ ‖Ψ p.2 p.1 - Ψ p.2 x‖ < η}
    have htube : B ∈ nhds x ×ˢ nhdsSet (Icc l u) := by
      apply isCompact_Icc.mem_prod_nhdsSet_of_forall
      intro t ht
      rw [← nhds_prod_eq]
      have hc : ContinuousAt (fun p : ℝ × E ↦ Ψ p.1 p.2) (t, x) :=
        hΨ.continuousOn.continuousAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hL ht, hx⟩)
      have hc₁ : ContinuousAt (fun p : E × ℝ ↦ Ψ p.2 p.1) (x, t) := by
        exact hc.comp (f := fun p : E × ℝ ↦ (p.2, p.1)) (x := (x, t))
          (continuous_snd.prodMk continuous_fst).continuousAt
      have hc₂ : ContinuousAt (fun p : E × ℝ ↦ Ψ p.2 x) (x, t) := by
        exact hc.comp (f := fun p : E × ℝ ↦ (p.2, x)) (x := (x, t))
          (continuous_snd.prodMk continuous_const).continuousAt
      have hn : ContinuousAt (fun p : E × ℝ ↦ ‖Ψ p.2 p.1 - Ψ p.2 x‖) (x, t) :=
        (hc₁.sub hc₂).norm
      have he := hn (isOpen_Iio.mem_nhds (show ‖Ψ t x - Ψ t x‖ < η by simpa using hη))
      have hd : W ×ˢ J ∈ nhds (x, t) :=
        (hW.prod isOpen_Ioo).mem_nhds ⟨hx, hL ht⟩
      filter_upwards [hd, he] with p hp hnorm
      exact ⟨hp, hnorm⟩
    obtain ⟨D, hD, T, hT, hDT⟩ := Filter.mem_prod_iff.mp htube
    obtain ⟨V, hVD, hVo, hxV⟩ := mem_nhds_iff.mp hD
    refine ⟨V ∩ W, hVo.inter hW, ⟨hxV, hx⟩, inter_subset_right, ?_⟩
    intro y hy t ht
    exact (hDT (show (y, t) ∈ D ×ˢ T from ⟨hVD hy.1,
      mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hT t ht)⟩)).2
  · exact ⟨N, τ, m, fun i ↦ (c i).val, F, hτ, hτa, hτb, hτm, hgap,
      fun i ↦ ⟨(c i).property, hεS (c i) (hcS i), hcU i⟩,
      hF, hFm, hFforward, hFbackward, hunion, hstrips⟩

end Hilbert16
