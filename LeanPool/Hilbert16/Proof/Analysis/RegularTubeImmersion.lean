/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.TransverseFlowDifferential
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.Linarith

/-!
# The immersed finite-time flow tube

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. This is the analytic part of the regular
flow-tube construction. It produces a local diffeomorphism, with no global injectivity
claim. In particular a periodic reference path is permitted here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Construct a smooth family of actual trajectories whose augmented differential is
invertible on an open neighborhood of the compact central arc.

Source: source §2.4, lines 269–280; the analytic expansion in
`G11A_RegularTubeConstruction`, steps 1–5. Complete proof plan:

1. On the open reference time domain, the ODE makes γ continuous. The preimage of the
prescribed open O, intersected with that domain and (a−η,b+η), contains [a,b]. Compactness
provides a positive margin. Choose a−η<A<a<0<b<B<b+η and a still larger closed interval
inside this intersection. The latter interval supplies the time margin used below.

2. Lift Ω to the open set of (p,t,z) with (p,z) in Ω, and set F(p,t,z)=X(p,z).
Apply smoothODEDependence to the reference solution on the larger compact interval,
with parameter zero and initial time zero. Write its solution map as Φ(p,s,ξ;t) and set
Ψ(p,t,r)=Φ(p,0,σ(r);t). The section is smooth near zero, σ(0)=γ(0), and the initial-data
neighborhood is open. Thus this composition is defined and smooth on an open product
containing every (0,t,0), A≤t≤B. Its initial identity and ODE are those of Φ. The reference
identity follows directly from the reference clause, since [A,B] is inside the larger
interval. All times are original physical times, and all trajectories stay in Ω.

3. For each fixed t in [A,B], the state map F_t(ξ)=Φ(0,0,ξ;t) has a smooth local inverse.
Indeed apply smoothODEDependence once more with initial time t and state γ(t), on the
same larger interval, and evaluate this solution at zero to obtain B_t. Shrink state
neighborhoods so both compositions are defined. The two relevant solutions agree at time
t, or at time zero, respectively. Uniqueness on their common connected time interval
proves B_t(F_t(ξ))=ξ near γ(0) and F_t(B_t(y))=y near γ(t). Differentiating these local
identities makes D F_t and D B_t mutual inverses, hence continuous linear equivalences.

4. For h near zero, the translated solution u↦γ(u+h) is defined on the entire interval
between zero and t because of the time buffer. Autonomy and uniqueness imply
F_t(γ(h))=γ(t+h). Differentiation at h=0 gives
D F_t(γ(0))[X(0,γ(0))]=X(0,γ(t)). The time and transverse columns of D_(t,r)Ψ at (0,t,0)
are consequently D F_t applied to X(0,γ(0)) and σ′(0). The given determinant is nonzero,
so these columns form a basis of the plane. For H(p,t,r)=(p,Ψ(p,t,r)), the full derivative
is the triangular block map (v,w)↦(v,C_t v+B_t w), with invertible spatial block B_t.
Its explicit inverse is (v,z)↦(v,B_t⁻¹(z−C_t v)); this also works in parameter dimension zero.

5. On the open smooth domain the derivative of H is continuous. Invertible continuous
linear maps form an open set, so its inverse image is an open neighborhood of the compact
central arc. Intersect with the existing solution domain and Ψ⁻¹(O). The central arc stays
inside by steps 1, 2 and 4. Call the resulting open set D. Restrict all identities and
smoothness to D. No injectivity of γ or Ψ is needed, no inverse chart is assumed, and no
intersection of infinitely many differentiability-order neighborhoods is used.
-/
theorem regularTubeImmersion
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set (ℝ × ℝ)) (Ω : Set (Q × (ℝ × ℝ)))
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (hUΩ : ∀ z ∈ U, (0, z) ∈ Ω)
    (a b η : ℝ) (ha : a < 0) (hb : 0 < b) (hη : 0 < η)
    (J₀ : Set ℝ) (hJ₀ : IsOpen J₀) (hbuffer : Icc (a - η) (b + η) ⊆ J₀)
    (γ : ℝ → ℝ × ℝ)
    (hγode : ∀ t ∈ J₀, HasDerivAt γ (X 0 (γ t)) t)
    (hγU : MapsTo γ (Icc (a - η) (b + η)) U)
    (_hγregular : ∀ t ∈ Icc (a - η) (b + η), X 0 (γ t) ≠ 0)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (σ : ℝ → ℝ × ℝ)
    (hσ : ContDiffOn ℝ ∞ σ (Ioo (-r₀) r₀))
    (_hσU : MapsTo σ (Ioo (-r₀) r₀) U) (hσbase : σ 0 = γ 0)
    (htransverse : (X 0 (σ 0)).1 * (deriv σ 0).2 -
      (X 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hγO : MapsTo γ (Icc a b) O) :
    ∃ (A B : ℝ) (D : Set (Q × (ℝ × ℝ))) (Ψ : Q → ℝ → ℝ → ℝ × ℝ),
      a - η < A ∧ A < a ∧ b < B ∧ B < b + η ∧ IsOpen D ∧
      (∀ t ∈ Icc A B, (0, t, 0) ∈ D) ∧
      ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ (z.1, Ψ z.1 z.2.1 z.2.2)) D ∧
      (∀ z ∈ D, ∃ L : (Q × (ℝ × ℝ)) ≃L[ℝ] (Q × (ℝ × ℝ)),
        HasFDerivAt (fun w : Q × (ℝ × ℝ) ↦ (w.1, Ψ w.1 w.2.1 w.2.2))
          (L : (Q × (ℝ × ℝ)) →L[ℝ] (Q × (ℝ × ℝ))) z) ∧
      (∀ p r, (p, 0, r) ∈ D → Ψ p 0 r = σ r) ∧
      (∀ t ∈ Icc A B, Ψ 0 t 0 = γ t) ∧
      (∀ z ∈ D,
        HasDerivAt (fun u ↦ Ψ z.1 u z.2.2) (X z.1 (Ψ z.1 z.2.1 z.2.2)) z.2.1 ∧
        (z.1, Ψ z.1 z.2.1 z.2.2) ∈ Ω ∧ Ψ z.1 z.2.1 z.2.2 ∈ O) := by
  have hab : a ≤ b := (ha.trans hb).le
  have hzero : (0 : ℝ) ∈ Icc (a - η) (b + η) := by constructor <;> linarith
  have hγcont : ContinuousOn γ J₀ := fun t ht ↦ (hγode t ht).continuousAt.continuousWithinAt
  let Ω' : Set (Q × ℝ × (ℝ × ℝ)) := {z | (z.1, z.2.2) ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_fst.prodMk continuous_snd.snd)
  have hX' : ContDiffOn ℝ ∞
      (fun z : Q × ℝ × (ℝ × ℝ) ↦ X z.1 z.2.2) Ω' :=
    hX.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ hz ↦ hz)
  obtain ⟨ε, W, Φ, hε, hW, hWbase, hWtime, hΦ, hΦbase, hΦΩ, hΦode,
    hΦref, _⟩ := smoothODEDependence Ω' (fun p _ z ↦ X p z) hΩ' hX'
      (a - η) (b + η) 0 (0 : Q) γ (by linarith) hzero
      (hγcont.mono hbuffer)
      (fun t ht ↦ hγode t (hbuffer ⟨ht.1.le, ht.2.le⟩))
      (fun t ht ↦ hUΩ _ (hγU ht))
  let J : Set ℝ := Ioo (a - η - ε) (b + η + ε)
  have hbufferJ : Icc (a - η) (b + η) ⊆ J := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let S : Set (Q × ℝ) := univ ×ˢ Ioo (-r₀) r₀
  let g : Q × ℝ → Q × ℝ × (ℝ × ℝ) := fun pr ↦ (pr.1, 0, σ pr.2)
  have hg : ContDiffOn ℝ ∞ g S :=
    contDiffOn_fst.prodMk (contDiffOn_const.prodMk
      (hσ.comp contDiffOn_snd (fun _ hz ↦ hz.2)))
  let V := S ∩ g ⁻¹' W
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo) hW
  have h0V : ((0 : Q), (0 : ℝ)) ∈ V := by
    refine ⟨⟨mem_univ _, ⟨neg_lt_zero.mpr hr₀, hr₀⟩⟩, ?_⟩
    change (0, 0, σ 0) ∈ W
    simpa only [hσbase] using hWbase
  let Ψ : Q → ℝ → ℝ → ℝ × ℝ := fun p t r ↦ Φ (p, 0, σ r) t
  let D₀ : Set (Q × (ℝ × ℝ)) := {z | (z.1, z.2.2) ∈ V ∧ z.2.1 ∈ J}
  have hD₀ : IsOpen D₀ :=
    (hV.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
      (isOpen_Ioo.preimage continuous_snd.fst)
  have hdata : ContDiffOn ℝ ∞
      (fun z : Q × (ℝ × ℝ) ↦ ((z.1, (0 : ℝ), σ z.2.2), z.2.1)) D₀ := by
    exact ((hg.comp (s := D₀) (contDiffOn_fst.prodMk contDiffOn_snd.snd)
      (fun _ hz ↦ hz.1.1)).prodMk contDiffOn_snd.fst)
  have hΨ : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ Ψ z.1 z.2.1 z.2.2) D₀ :=
    hΦ.comp hdata (fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
  let H : Q × (ℝ × ℝ) → Q × (ℝ × ℝ) := fun z ↦ (z.1, Ψ z.1 z.2.1 z.2.2)
  have hH : ContDiffOn ℝ ∞ H D₀ := contDiffOn_fst.prodMk hΨ
  have hbase : ∀ p r, (p, r) ∈ V → Ψ p 0 r = σ r :=
    fun p r hr ↦ hΦbase (p, 0, σ r) hr.2
  have href : ∀ t ∈ Icc (a - η) (b + η), Ψ 0 t 0 = γ t := by
    intro t ht
    simpa only [Ψ, hσbase] using hΦref t ht
  have hode : ∀ p t r, (p, r) ∈ V → t ∈ J →
      HasDerivAt (fun u ↦ Ψ p u r) (X p (Ψ p t r)) t ∧ (p, Ψ p t r) ∈ Ω := by
    intro p t r hr ht
    exact ⟨hΦode (p, 0, σ r) hr.2 t ht, hΦΩ (p, 0, σ r) hr.2 t ht⟩
  -- The two variational columns retain a nonzero determinant along physical time.
  have hd := transverseFlowDifferential Ω X hΩ hX V J hV isOpen_Ioo h0V
    (hbufferJ hzero) (ordConnected_Ioo) Ψ σ hH (hbase 0) hode htransverse
  -- Choose the time buffer inside O, which need not contain the original η-buffer.
  let T : Set ℝ := (J₀ ∩ γ ⁻¹' O) ∩ Ioo (a - η) (b + η)
  have hT : IsOpen T :=
    (hγcont.isOpen_inter_preimage hJ₀ hO).inter isOpen_Ioo
  have hI : Icc a b ⊆ T := by
    intro t ht
    have ht' : t ∈ Icc (a - η) (b + η) := by constructor <;> linarith [ht.1, ht.2]
    exact ⟨⟨hbuffer ht', hγO ht⟩, by constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨d, hdpos, hdsub⟩ := isCompact_Icc.exists_thickening_subset_open hT hI
  have hext : Icc (a - d / 2) (b + d / 2) ⊆ T := by
    intro t ht
    apply hdsub
    apply Metric.mem_thickening_iff.mpr
    by_cases hta : t < a
    · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hta)]
      linarith [ht.1]
    · by_cases hbt : b < t
      · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbt)]
        linarith [ht.2]
      · exact ⟨t, ⟨le_of_not_gt hta, le_of_not_gt hbt⟩, by simpa using hdpos⟩
  let A := a - d / 2
  let B := b + d / 2
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hA : a - η < A := (hext ⟨le_rfl, hAB⟩).2.1
  have hB : B < b + η := (hext ⟨hAB, le_rfl⟩).2.2
  have hABbuf : Icc A B ⊆ Icc (a - η) (b + η) := by
    intro t ht
    exact ⟨hA.le.trans ht.1, ht.2.trans hB.le⟩
  -- The invertible derivative locus is open, as is the confinement condition.
  let D₁ := D₀ ∩ (fderiv ℝ H) ⁻¹' {L | L.IsInvertible}
  have hD₁ : IsOpen D₁ :=
    (hH.continuousOn_fderiv_of_isOpen hD₀ (by simp)).isOpen_inter_preimage hD₀
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let D := D₁ ∩ (fun z : Q × (ℝ × ℝ) ↦ Ψ z.1 z.2.1 z.2.2) ⁻¹' O
  have hD : IsOpen D := (hΨ.mono inter_subset_left).continuousOn.isOpen_inter_preimage hD₁ hO
  refine ⟨A, B, D, Ψ, hA, ?_, ?_, hB, hD, ?_, hH.mono (fun _ hz ↦ hz.1.1),
    ?_, ?_, ?_, ?_⟩
  · dsimp [A]; linarith
  · dsimp [B]; linarith
  · intro t ht
    have htJ := hbufferJ (hABbuf ht)
    obtain ⟨L, hL⟩ := hd t htJ
    refine ⟨⟨⟨h0V, htJ⟩, ?_⟩, ?_⟩
    · exact ⟨L, hL.fderiv.symm⟩
    · change Ψ 0 t 0 ∈ O
      rw [href t (hABbuf ht)]
      exact (hext ht).1.2
  · intro z hz
    obtain ⟨L, hL⟩ := hz.1.2
    refine ⟨L, ?_⟩
    rw [hL]
    exact ((hH.contDiffAt (hD₀.mem_nhds hz.1.1)).differentiableAt (by simp)).hasFDerivAt
  · intro p r hpr
    exact hbase p r hpr.1.1.1
  · intro t ht
    exact href t (hABbuf ht)
  · intro z hz
    exact ⟨(hode z.1 z.2.1 z.2.2 hz.1.1.1 hz.1.1.2).1,
      (hode z.1 z.2.1 z.2.2 hz.1.1.1 hz.1.1.2).2, hz.2⟩

end Hilbert16
