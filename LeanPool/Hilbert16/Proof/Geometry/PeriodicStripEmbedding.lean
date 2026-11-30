/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Embedding a periodic strip around a simple core

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_PeriodicStripEmbedding`.

This is the topological ingredient in the annular neighborhood used to isolate the
periodic orbits obtained from section fixed points. Local inverse charts descend to
the circle quotient, and compactness of its simple core gives one common strip width.
The proof below expands an argument omitted by the source.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A periodic C1 local diffeomorphism with a simple core embeds a sufficiently narrow
quotient cylinder as an open neighborhood of the core.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G14C_PeriodicStripEmbedding`.

The total function `H` is C1 only on the open strip of radius `ρ`. Its first variable
is globally `T`-periodic, and its core is injective on `[0,T)`. The derivative on the
strip is an actual continuous linear equivalence from `ℝ × ℝ` to `E`. No completeness
of `E` or continuity outside the strip is assumed. The conclusion retains both
directions of the collision criterion modulo integer multiples of `T` and the exact
forward formula of a homeomorphism onto each smaller strip's image, including `δ = ε`.

Proof:

1. Integer periodicity and the quotient equality criterion. Write pi(t)=(t:AddCircle T). For every
   fixed r, induction on k:Nat gives H(t+k*T,r)=H(t,r). Substituting t-T in the given period
   identity gives H(t-T,r)=H(t,r), so a second induction gives the identity for negative integers
   as well. Consequently H(t+n*T,r)=H(t,r) for all n:Int. By the definition AddCircle
   T=Real/(zmultiples T), pi(t)=pi(u) iff t-u belongs to zmultiples T, equivalently t-u=n*T for
   some integer n. One can also obtain this from pi(t-u)=pi(t)-pi(u) and
   AddCircle.coe_eq_zero_iff. Thus equal quotient representatives give the same H value at every
   fixed radius. This step is algebraic and does not use any continuity.

2. Define a total descended function with an exact representative formula. Install Fact(0<T). For
   c:AddCircle T let a(c) be the real value of AddCircle.equivIco T 0 c. Its defining inverse
   identity gives pi(a(c))=c and 0<=a(c)<T. Define F:(AddCircle T)×Real→E by F(c,r)=H(a(c),r).
   This is an actual total function, including radii outside the smooth strip. Step 1 gives
   F(pi(t),r)=H(t,r) for every t,r, because pi(a(pi(t)))=pi(t). Neither the function a nor F is
   asserted globally continuous. The half-open representative is used only for algebraic
   identities and core injectivity.

3. Obtain a Euclidean inverse chart at every point of the real strip. For z=(t,r) in S_rho, the
   set S_rho is open and the hypothesis ContDiffOn Real 1 H S_rho gives ContDiffAt Real 1 H z.
   Choose the continuous linear equivalence A supplied at z. The domain Real×Real is complete, so
   M_G11_C1InverseChartSource supplies e:OpenPartialHomeomorph (Real×Real) E, with forward map H
   and z in e.source. In particular e restricts to a homeomorphism from its open source to its
   open target. No completeness of E is used.

4. Transport each chart through a local quotient chart, including the seam. Fix y=(c,r) with
   |r|<rho and use t=a(c), so y=(pi(t),r). The real subgroup zmultiples T is discrete (Mathlib
   real-multiples instance); M_G14C_AddCircleCovering and its local-homeomorphism consequence give
   a quotient chart q through t whose forward map is pi. Take its product Q with the identity
   chart on Real, so Q(s,v)=(pi(s),v). Let e be the chart from step 3 at (t,r). Put N=Q.source
   intersect e.source intersect S_rho. This is an open neighborhood of (t,r). Since Q is a
   homeomorphism on its source, V=Q image N is open in (AddCircle T)×Real, contains y and is
   contained in D_rho={(c,v): |v|<rho}. Likewise O=H image N=e image N is open in E. On V the
   function F agrees with H composed with Q.symm, by step 2. This gives a homeomorphism V→O with
   inverse w↦Q(e.symm(w)). The two inverse identities follow because Q.symm(Q(z))=z and
   e.symm(H(z))=z for z in N; for w in O, e.symm(w) lies in N. Products and these restrictions use
   only the defining properties of homeomorphisms. Thus F is locally a homeomorphism at every
   point of D_rho, even where the [0,T) representative jumps.

5. Extract the precise ambient continuity, local injectivity and restricted openness. For each y
   in D_rho take the open set V and homeomorphism of step 4. Its forward map equals F on V; hence
   F is continuous at y in the full ambient cylinder and injective on the neighborhood V. Also,
   for any ambient open A contained in D_rho, write A as the union of A intersect V_y over y in A.
   Each F image (A intersect V_y) is open in O_y, therefore open in E since O_y is open. Their
   union is F image A, so this image is open. This proves openness of every restricted strip map
   used below without asserting that F is continuous or open outside D_rho.

6. Upgrade simple-core injectivity to a common open neighborhood. By M_G14C_AddCircleCompact, the
   whole AddCircle T is compact. Its continuous image under c↦(c,0) is the compact core
   K={(c,0):c:AddCircle T}. If F(c,0)=F(d,0), then H(a(c),0)=H(a(d),0) with both representatives
   in [0,T); the given core injectivity yields a(c)=a(d), and applying pi gives c=d. Thus F is
   injective on K. Since rho>0, K is contained in D_rho, so step 5 gives ambient continuity and an
   injective neighborhood at every point of K. E is Hausdorff. Apply
   M_G11A_CompactInjectiveNeighborhood to F and K to get an open W containing K on which F is
   injective. Replace W by W intersect D_rho; it remains an open injective neighborhood of K.

7. Choose one positive radial width using compactness. Let Wswap={(r,c):(c,r) belongs to W}. It is
   open and contains (0,c) for every c:AddCircle T. Thus Wswap belongs to (nhds 0)×(nhds c) for
   every c in the compact set univ. Apply C08_CompactProductNeighborhood with X=Real, Y=AddCircle
   T, l=nhds 0 and K=univ. Extract J in nhds 0 and an open V containing univ such that J×V is
   contained in Wswap. Necessarily V=univ. Choose b>0 with (-b,b) contained in J, and set
   epsilon=min(rho,b). Then 0<epsilon<=rho and D_epsilon={(c,r): |r|<epsilon} is contained in W.
   Consequently F is injective on D_epsilon. Strict membership in the radial intervals ensures
   epsilon=b or epsilon=rho is harmless.

8. Prove both directions of the collision characterization. For |r|,|q|<epsilon, rewrite
   H(t,r)=H(u,q) as F(pi(t),r)=F(pi(u),q) by step 2. Injectivity on D_epsilon gives
   (pi(t),r)=(pi(u),q), hence r=q and pi(t)=pi(u). Step 1 translates the last equality into
   t-u=n*T for some n:Int. Conversely, if r=q and t-u=n*T, then t=u+n*T and integer periodicity
   from step 1 gives H(t,r)=H(u,q). This establishes exactly the stated equivalence for arbitrary
   real times, not only a chosen fundamental interval.

9. Package every smaller strip as an open image with the required homeomorphism. Fix
   0<delta<=epsilon and set D_delta={(c,r): |r|<delta}. It is an ambient open subset of D_epsilon
   and D_rho. F is injective there by step 7 and continuous there by step 5. Every open subset of
   the subtype D_delta corresponds to an ambient open subset contained in D_delta, because D_delta
   is open; step 5 shows its F-image is open in E. Hence the domain-restricted map is an open map.
   Form the partial equivalence (Set.InjOn.toPartialEquiv F D_delta hinj), whose source is exactly
   D_delta and target exactly F image D_delta; its required Nonempty domain has witness (0,0).
   Apply M_G11A_OpenInjectiveMapChart with this partial equivalence, the restricted continuity and
   openness, and openness of D_delta. Restrict the resulting OpenPartialHomeomorph to its source
   and target, using toHomeomorphSourceTarget (or directly its forward/inverse fields). This
   produces a homeomorphism D_delta ≃ₜ F image D_delta. The explicit source identification sends
   (c, r:Ioo(-delta,delta)) to ((c,r),proof); its inverse projects c and the radius with its
   bound, and both maps are continuous subtype/product maps. By step 2, H image S_delta equals F
   image D_delta: send (t,r) to (pi(t),r) in one direction and use (a(c),r) in the other.
   Transporting the target across this equality gives h_delta with (h_delta(pi(t),r):E)=H(t,r).
   The target is open by the open-partial-homeomorphism construction (also by step 5), and it
   contains H(t,0) for all t since delta>0. The argument includes delta=epsilon without any
   assumption on the closed radial boundary.

Edge cases: `T` and `ρ` are positive; injectivity is on the half-open period, since the
closed-period endpoints agree. Local quotient charts handle the seam where the chosen
half-open representative is discontinuous. All radial intervals are open, so neither
closed-boundary injectivity nor global injectivity away from the final strip is asserted.
-/
theorem periodicStripEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T ρ : ℝ) (hT : 0 < T) (hρ : 0 < ρ)
    (H : ℝ × ℝ → E)
    (hH_smooth : ContDiffOn ℝ 1 H ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ρ) ρ))
    (hH_periodic : ∀ t r : ℝ, H (t + T, r) = H (t, r))
    (hcore : Set.InjOn (fun t : ℝ ↦ H (t, 0)) (Set.Ico 0 T))
    (hderiv : ∀ z ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ρ) ρ),
      ∃ A : (ℝ × ℝ) ≃L[ℝ] E, HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] E) z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧
      (∀ t u r q : ℝ, |r| < ε → |q| < ε →
        (H (t, r) = H (u, q) ↔ r = q ∧ ∃ n : ℤ, t - u = (n : ℝ) * T)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ ε →
        let U : Set E := H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ)
        IsOpen U ∧ Set.range (fun t : ℝ ↦ H (t, 0)) ⊆ U ∧
          ∃ e : (AddCircle T × Set.Ioo (-δ) δ) ≃ₜ U,
            ∀ (t : ℝ) (r : Set.Ioo (-δ) δ),
              (e ((t : AddCircle T), r) : E) = H (t, r)) := by
  classical
  have : Fact (0 < T) := ⟨hT⟩
  let S : Set (ℝ × ℝ) := univ ×ˢ Ioo (-ρ) ρ
  let D : Set (AddCircle T × ℝ) := univ ×ˢ Ioo (-ρ) ρ
  let P : ℝ × ℝ → AddCircle T × ℝ := fun z ↦ (z.1, z.2)
  let hp : ∀ r : ℝ, Function.Periodic (fun t ↦ H (t, r)) T := fun r t ↦ hH_periodic t r
  let F : AddCircle T × ℝ → E := fun z ↦ (hp z.2).lift z.1
  have hFP (t r : ℝ) : F ((t : AddCircle T), r) = H (t, r) := rfl
  let a : AddCircle T → ℝ := fun c ↦ AddCircle.equivIco T 0 c
  have ha (c : AddCircle T) : a c ∈ Ico 0 T := by
    simpa [a] using (AddCircle.equivIco T 0 c).property
  have hca (c : AddCircle T) : (a c : AddCircle T) = c := AddCircle.coe_equivIco
  have hFa (c : AddCircle T) (r : ℝ) : F (c, r) = H (a c, r) := by
    rw [← hFP, hca]
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hHloc : IsLocalHomeomorphOn H S := by
    intro z hz
    obtain ⟨A, hA⟩ := hderiv z hz
    have hc := hH_smooth.contDiffAt (hS.mem_nhds hz)
    exact ⟨hc.toOpenPartialHomeomorph H hA (by simp),
      hc.mem_toOpenPartialHomeomorph_source hA (by simp), rfl⟩
  have hPloc : IsLocalHomeomorphOn P S := by
    intro z _
    obtain ⟨e, he, hcoe⟩ := (AddCircle.isCoveringMap_coe T).isLocalHomeomorph z.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, mem_univ _⟩, ?_⟩
    funext z
    change ((z.1 : AddCircle T), z.2) = (e z.1, z.2)
    rw [← hcoe]
  have hPD : P '' S = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨(a z.1, z.2), hz, by simp [P, hca]⟩
  have hFloc : IsLocalHomeomorphOn F D := by
    have hc : IsLocalHomeomorphOn (F ∘ P) S := hHloc
    rw [← hPD]
    exact hc.of_comp_right hPloc
  have hopen : ∀ V : Set (AddCircle T × ℝ), IsOpen V → V ⊆ D → IsOpen (F '' V) := by
    intro V hV hVD
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨e, he, heq⟩ := hFloc x (hVD hx)
    have ho := e.isOpen_image_of_subset_source (e.open_source.inter hV) inter_subset_left
    have hm : F x ∈ e '' (e.source ∩ V) := ⟨x, ⟨he, hx⟩, by rw [← heq]⟩
    refine Filter.mem_of_superset (ho.mem_nhds hm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, by rw [heq]⟩
  let K : Set (AddCircle T × ℝ) := univ ×ˢ {0}
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hKD : K ⊆ D := by
    rintro ⟨c, r⟩ ⟨_, hr⟩
    have hr0 : r = 0 := hr
    subst r
    exact ⟨mem_univ _, neg_lt_zero.mpr hρ, hρ⟩
  have hKin : InjOn F K := by
    rintro ⟨c, r⟩ ⟨_, hr⟩ ⟨d, q⟩ ⟨_, hq⟩ he
    have hr0 : r = 0 := hr
    have hq0 : q = 0 := hq
    subst r
    subst q
    have had : a c = a d := hcore (ha c) (ha d) (by simpa only [hFa] using he)
    have hcd : c = d := by rw [← hca c, ← hca d, had]
    exact Prod.ext hcd rfl
  obtain ⟨W, hW, hKW, hWin⟩ := hKin.exists_isOpen_superset hK
    (fun z hz ↦ hFloc.continuousAt (hKD hz)) (by
      intro z hz
      obtain ⟨e, he, heq⟩ := hFloc z (hKD hz)
      exact ⟨e.source, e.open_source.mem_nhds he, heq ▸ e.injOn⟩)
  have hprod : Prod.swap ⁻¹' W ∈ (nhds (0 : ℝ)) ×ˢ
      (nhdsSet (univ : Set (AddCircle T))) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro c _
    rw [← nhds_prod_eq]
    exact (hW.preimage continuous_swap).mem_nhds (hKW ⟨mem_univ c, rfl⟩)
  obtain ⟨J, hJ, B, hB, hJB⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨b, hb, hbJ⟩ := Metric.mem_nhds_iff.mp hJ
  obtain ⟨V, _, hUV, hVB⟩ := mem_nhdsSet_iff_exists.mp hB
  let ε : ℝ := min ρ b
  have hε : 0 < ε := lt_min hρ hb
  have hερ : ε ≤ ρ := min_le_left _ _
  have hstripW : ∀ c r, |r| < ε → (c, r) ∈ W := by
    intro c r hr
    apply hJB (a := (r, c))
    exact ⟨hbJ (by simpa [Real.dist_eq] using lt_of_lt_of_le hr (min_le_right ρ b)),
      hVB (hUV (mem_univ c))⟩
  have hcoe (t u : ℝ) : (t : AddCircle T) = (u : AddCircle T) ↔
      ∃ n : ℤ, t - u = (n : ℝ) * T := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, eq_comm]
  refine ⟨ε, hε, hερ, ?_, ?_⟩
  · intro t u r q hr hq
    constructor
    · intro he
      have hz := hWin (hstripW (t : AddCircle T) r hr)
        (hstripW (u : AddCircle T) q hq) he
      exact ⟨congrArg Prod.snd hz, (hcoe t u).mp (congrArg Prod.fst hz)⟩
    · rintro ⟨rfl, hn⟩
      rw [← hFP t r, ← hFP u r, (hcoe t u).mpr hn]
  · intro δ hδ hδε
    let Dδ : Set (AddCircle T × ℝ) := univ ×ˢ Ioo (-δ) δ
    have hDδ : IsOpen Dδ := isOpen_univ.prod isOpen_Ioo
    have hδD : Dδ ⊆ D := by
      intro z hz
      exact ⟨mem_univ _, (abs_lt.mp
        (lt_of_lt_of_le (abs_lt.mpr hz.2) (hδε.trans hερ)))⟩
    have hδW : Dδ ⊆ W := fun z hz ↦
      hstripW z.1 z.2 (lt_of_lt_of_le (abs_lt.mpr hz.2) hδε)
    have hin : InjOn F Dδ := hWin.mono hδW
    have hc : ContinuousOn F Dδ := hFloc.continuousOn.mono hδD
    have ho : IsOpenMap (Dδ.domRestrict F) := by
      intro A hA
      have hAo : IsOpen (Subtype.val '' A) := hDδ.isOpenMap_subtype_val A hA
      have hsub : Subtype.val '' A ⊆ D := by
        rintro _ ⟨x, _, rfl⟩
        exact hδD x.property
      have heq : (Dδ.domRestrict F) '' A = F '' (Subtype.val '' A) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [heq]
      exact hopen (Subtype.val '' A) hAo hsub
    let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
      (hin.toPartialEquiv F Dδ) hc ho hDδ
    have himage : F '' Dδ = H '' ((univ : Set ℝ) ×ˢ Ioo (-δ) δ) := by
      ext y
      constructor
      · rintro ⟨⟨c, r⟩, hz, rfl⟩
        exact ⟨(a c, r), hz, (hFa c r).symm⟩
      · rintro ⟨⟨t, r⟩, hz, rfl⟩
        exact ⟨((t : AddCircle T), r), hz, hFP t r⟩
    refine ⟨himage ▸ e.open_target, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩, rfl⟩
    · let src : (AddCircle T × Ioo (-δ) δ) ≃ₜ Dδ :=
        ((Homeomorph.Set.univ (AddCircle T)).symm.prodCongr
          (Homeomorph.refl (Ioo (-δ) δ))).trans (Homeomorph.Set.prod univ (Ioo (-δ) δ)).symm
      let dst : (F '' Dδ) ≃ₜ (H '' ((univ : Set ℝ) ×ˢ Ioo (-δ) δ)) :=
        Homeomorph.setCongr himage
      refine ⟨(src.trans e.toHomeomorphSourceTarget).trans dst, ?_⟩
      intro t r
      exact hFP t r

end Hilbert16
