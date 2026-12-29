/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import LeanPool.Hilbert16.Paper.SmoothSaddleEigenframe
public import LeanPool.Hilbert16.Proof.Analysis.ParametricInvariantGraphs
public import LeanPool.Hilbert16.Proof.Analysis.GraphStraightening
public import LeanPool.Hilbert16.Proof.Analysis.SmoothAxisDivision

/-! # Construction of factorized saddle coordinates
Source: §2.4, proof of `lem:dulac`, lines 265–267; PROOF_ROUTE Section 2 item 4.
This is the coordinate-construction part of G09A, before the compact estimates,
complete axis trajectories, confinement characterization and section intersections.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

private theorem restricted_composed_chart_image {m : ℕ}
    (U V₃ V : Set (Fin m → ℝ)) (B₀ B : Set (ℝ × ℝ))
    (hV₃ : IsOpen V₃) (hV : IsOpen V) (hB : IsOpen B)
    (hV₃U : V₃ ⊆ U) (hVV₃ : V ⊆ V₃) (hBB₀ : B ⊆ B₀)
    (e : (Fin m → ℝ) → ℝ × ℝ)
    (L : (Fin m → ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (he : ContDiffOn ℝ ∞ e U)
    (hLi : ContDiffOn ℝ ∞
      (fun p ↦ ((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V₃)
    (K : (Fin m → ℝ) → (ℝ × ℝ) → ℝ × ℝ)
    (Khome H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hKleft : ∀ p ∈ V₃, ∀ z ∈ B₀, (Khome p).symm (K p z) = z)
    (hH : ∀ p ∈ V₃, ∀ z, H p z = e p + L p (K p z))
    (hHinv : ∀ p y, (H p).symm y = (Khome p).symm ((L p).symm (y - e p)))
    (T₀ : Set ((Fin m → ℝ) × (ℝ × ℝ)))
    (hT₀ : T₀ = {q | q.1 ∈ V₃ ∧ q.2 ∈ K q.1 '' B₀})
    (hT : IsOpen T₀)
    (hKi : ContDiffOn ℝ ∞ (fun q ↦ (Khome q.1).symm q.2) T₀) :
    let TH := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B}
    IsOpen TH ∧ ContDiffOn ℝ ∞ (fun q ↦ (H q.1).symm q.2) TH := by
  subst T₀
  dsimp only
  let T₀ := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V₃ ∧ q.2 ∈ K q.1 '' B₀}
  let A := fun p w ↦ e p + L p w
  -- Restrict the actual image using the jointly smooth inverse of the graph chart.
  let TK := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ K q.1 '' B}
  have hTK_eq : TK = T₀ ∩
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (q.1, (Khome q.1).symm q.2)) ⁻¹' (V ×ˢ B) := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨hp, z, hz, heqz⟩
      dsimp only at heqz
      subst y
      refine ⟨⟨hVV₃ hp, z, hBB₀ hz, rfl⟩, hp, ?_⟩
      change (Khome p).symm (K p z) ∈ B
      rwa [hKleft p (hVV₃ hp) z (hBB₀ hz)]
    · rintro ⟨⟨hp, z, hz, heqz⟩, hpV', hzB⟩
      dsimp only at heqz
      subst y
      exact ⟨hpV', z, (hKleft p hp z hz) ▸ hzB, rfl⟩
  have hTK : IsOpen TK := by
    rw [hTK_eq]
    exact (continuousOn_fst.prodMk hKi.continuousOn).isOpen_inter_preimage hT
      (hV.prod hB)
  let F := fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
    (q.1, (L q.1).symm (q.2 - e q.1))
  have hFs : ContDiffOn ℝ ∞ F (V₃ ×ˢ (univ : Set (ℝ × ℝ))) := by
    exact contDiffOn_fst.prodMk
      ((hLi.comp (s := V₃ ×ˢ univ) contDiffOn_fst (fun _ hq ↦ hq.1)).clm_apply
        (contDiffOn_snd.sub (he.comp (s := V₃ ×ˢ univ) contDiffOn_fst
          (fun _ hq ↦ hV₃U hq.1))))
  let TH := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B}
  have hFA : ∀ p w, (L p).symm (A p w - e p) = w := by
    intro p w
    simp [A]
  have hTH_eq : TH = (V₃ ×ˢ univ) ∩ F ⁻¹' TK := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨hp, z, hz, heqz⟩
      dsimp only at heqz
      subst y
      refine ⟨⟨hVV₃ hp, mem_univ _⟩, hp, z, hz, ?_⟩
      change K p z = (L p).symm (H p z - e p)
      rw [hH p (hVV₃ hp), hFA]
    · rintro ⟨_, hp, z, hz, heqz⟩
      refine ⟨hp, z, hz, ?_⟩
      change K p z = (L p).symm (y - e p) at heqz
      rw [hH p (hVV₃ hp)]
      dsimp [A]
      rw [heqz, (L p).apply_symm_apply]
      abel
  have hTH : IsOpen TH := by
    rw [hTH_eq]
    exact hFs.continuousOn.isOpen_inter_preimage (hV₃.prod isOpen_univ) hTK
  have hTHsub : TH ⊆ V₃ ×ˢ (univ : Set (ℝ × ℝ)) := by
    rw [hTH_eq]
    exact inter_subset_left
  have hFT : MapsTo F TH T₀ := by
    intro q hq
    have hq' := (Set.ext_iff.mp hTH_eq q).mp hq
    exact ⟨hVV₃ hq'.2.1, Set.image_mono hBB₀ hq'.2.2⟩
  have hHis : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
      (H q.1).symm q.2) TH := by
    have hh := hKi.comp (hFs.mono hTHsub) hFT
    apply hh.congr
    intro q _
    exact hHinv q.1 q.2
  exact ⟨hTH, hHis⟩

private theorem ball_prod_square_subset_ball {P : Type*} [PseudoMetricSpace P] (p₀ : P)
    {d : ℝ} (hd : 0 < d) :
    Metric.ball p₀ (d / 2) ×ˢ (Ioo (-(d / 2)) (d / 2) ×ˢ Ioo (-(d / 2)) (d / 2)) ⊆
      Metric.ball (p₀, (0 : ℝ × ℝ)) d := by
  rintro ⟨p, x, y⟩ ⟨hp, hx, hy⟩
  rw [← ball_prod_same]
  refine ⟨hp.trans (half_lt_self hd), ?_⟩
  rw [← ball_prod_same]
  constructor
  · simp only [Metric.mem_ball, Real.dist_eq, Prod.fst_zero, sub_zero, abs_lt]
    exact ⟨lt_trans (by linarith) hx.1, hx.2.trans (half_lt_self hd)⟩
  · simp only [Metric.mem_ball, Real.dist_eq, Prod.snd_zero, sub_zero, abs_lt]
    exact ⟨lt_trans (by linarith) hy.1, hy.2.trans (half_lt_self hd)⟩

private theorem fderiv_affine_chart (c : ℝ × ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    {H K : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hH : ∀ w, H w = c + L (K w))
    (hK : DifferentiableAt ℝ K z) :
    fderiv ℝ H z = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp (fderiv ℝ K z) := by
  have hA : HasFDerivAt (fun w ↦ c + L w) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K z) :=
    L.hasFDerivAt.const_add c
  rw [show H = (fun w ↦ c + L w) ∘ K from funext hH]
  exact (hA.comp z hK.hasFDerivAt).fderiv

/-- Construct the smooth local chart and the factorized field from a moving saddle.
Source: §2.4, lines 265–267; G09A6_FactorizedSaddleChartConstruction.

Proof: apply smooth_saddle_eigenframe to obtain smooth positive rates and an affine
frame A_p(w)=e(p)+L(p)w on an open parameter neighborhood. Its inverse is explicitly
L(p)^(-1)(z-e(p)), hence jointly smooth. In this frame the field is the diagonal
linear part plus a smooth remainder with zero value and state derivative at zero.
Apply parametricInvariantGraphs to that remainder on its open product domain.
The returned graph jets and tangency identities satisfy graphStraightening exactly;
shrink its domain to stay inside the affine-frame domain. This yields K, a jointly
smooth inverse on its actual open image, and a smooth field Z with invariant axes
and the same diagonal derivative. Define H_p as K_p followed by A_p. It is an open
partial homeomorphism; restrict to the common square when necessary. Composition
and the chain rule give its joint forward/inverse smoothness and exact conjugacy.
The full product map (p,z)↦(p,H_p(z)) is a diffeomorphism of open sets, so its actual
image T is open, including after restricting the source to a product.

Apply smooth_axis_division to Z on this square. Its explicit integral factors have
values -mu and lam at zero. Subtract these constants to obtain f,g, jointly smooth
and zero at zero. The resulting exact factorization and the two chain rules give
the stated conjugacy for H. Since DK_p(0)=I, DH_p(0)=L(p); the eigenframe identity
therefore gives the stated linearization. For any other positive diagonalizing
rates use the nonzero eigenvectors L'(1,0), L'(0,1) in the eigenframe uniqueness
clause. They are nonzero because L' is injective. This proves equality of the rates.

At (p0,0), mu-f and lam+g are positive. By joint continuity choose one smaller open
parameter neighborhood and coordinate square on which both exceed a fixed c>0.
All previous conclusions restrict to this product; the image remains open under
the product diffeomorphism. Choose a positive-radius closed parameter ball strictly
inside this open neighborhood. The compactness, half-orbit and section conclusions
are deliberately absent here and are proved by separate generic chart lemmas.
Zero-dimensional parameters and resonant positive ratios are included. No global
linearization or orthogonal eigenframe is required.
-/
theorem factorizedSaddleChartConstruction {m : ℕ}
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ U)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (hX : ContDiffOn ℝ ∞ (fun q ↦ X q.1 q.2) Ω)
    (e : (Fin m → ℝ) → (ℝ × ℝ)) (he : ContDiffOn ℝ ∞ e U)
    (heΩ : ∀ p ∈ U, (p, e p) ∈ Ω) (hXe : ∀ p ∈ U, X p (e p) = 0)
    (hsaddle : ∃ mu₀ lam₀ : ℝ, 0 < mu₀ ∧ 0 < lam₀ ∧
      ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ z : ℝ × ℝ,
        fderiv ℝ (X p₀) (e p₀) (L z) = L (-mu₀ * z.1, lam₀ * z.2)) :
    ∃ (V : Set (Fin m → ℝ)) (r radius c : ℝ) (mu lam : (Fin m → ℝ) → ℝ)
      (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ),
      let P := Metric.closedBall p₀ r
      let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
      let _C := Icc (-radius / 2) (radius / 2) ×ˢ Icc (-radius / 2) (radius / 2)
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < r ∧ P ⊆ V ∧ 0 < radius ∧ 0 < c ∧
      ContDiffOn ℝ ∞ mu V ∧ ContDiffOn ℝ ∞ lam V ∧
      (∀ p ∈ V, 0 < mu p ∧ 0 < lam p) ∧
      (∀ p ∈ V, B ⊆ (H p).source ∧ H p 0 = e p) ∧
      (∀ p ∈ V, ∀ z ∈ B, (p, H p z) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun q ↦ H q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
        {q | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B} ∧
      ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2) (V ×ˢ B) ∧
      (∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0) ∧
      (∀ p ∈ V, ∀ z ∈ B, c ≤ mu p - f p z ∧ c ≤ lam p + g p z) ∧
      (∀ p ∈ V, ∀ z ∈ B,
        fderiv ℝ (H p) z (z.1 * (-mu p + f p z), z.2 * (lam p + g p z)) =
          X p (H p z)) ∧
      (∀ p ∈ V, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        fderiv ℝ (H p) 0 = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∧
        ∀ z : ℝ × ℝ, fderiv ℝ (X p) (e p) (L z) = L (-mu p * z.1, lam p * z.2)) ∧
      (∀ p ∈ V, ∀ mu' lam' : ℝ, 0 < mu' → 0 < lam' →
        ∀ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (∀ z : ℝ × ℝ, fderiv ℝ (X p) (e p) (L z) = L (-mu' * z.1, lam' * z.2)) →
          mu' = mu p ∧ lam' = lam p) ∧
      IsOpen {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B} := by
  obtain ⟨V₁, a, mu, lam, L, hV₁, hp₁, hV₁U, ha, hmu, hlam, hpos,
    hL, hLi, hdiag, hdom, hA, hY, hN, hjet, _, huniq⟩ :=
    smooth_saddle_eigenframe U hU p₀ hp₀ Ω hΩ X hX e he heΩ hXe hsaddle
  let A := fun p w ↦ e p + L p w
  let Y := fun p w ↦ (L p).symm (X p (A p w))
  let N := fun p w ↦ Y p w - (-mu p * w.1, lam p * w.2)
  let O := V₁ ×ˢ Metric.ball (0 : ℝ × ℝ) a
  have hO : IsOpen O := hV₁.prod Metric.isOpen_ball
  have hzero : ∀ p ∈ V₁, (p, (0 : ℝ × ℝ)) ∈ O :=
    fun p hp ↦ ⟨hp, Metric.mem_ball_self ha⟩
  have heq : (fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z) = Y := by
    funext p z
    dsimp [N]
    abel
  obtain ⟨V₂, R, r₂, beta, C₂, hs, hu, hV₂, hp₂, hV₂V₁,
    hR, _, _, _, _, _, _, hhs, hhu, hjets, _, htang, _⟩ :=
    parametricInvariantGraphs V₁ hV₁ p₀ hp₁ O hO hzero mu lam hmu hlam hpos
      N hN (fun p hp ↦ (hjet p hp).1) (fun p hp ↦ (hjet p hp).2)
  rw [heq] at htang
  have hY0 : ∀ p ∈ V₂, Y p 0 = 0 := by
    intro p hp
    simp [Y, A, hXe p (hV₁U (hV₂V₁ hp))]
  have hYD : ∀ p ∈ V₂, ∀ z : ℝ × ℝ,
      fderiv ℝ (Y p) 0 z = (-mu p * z.1, lam p * z.2) := by
    intro p hp z
    have hAf : HasFDerivAt (A p) (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 :=
      (L p).hasFDerivAt.const_add (e p)
    have hXf : DifferentiableAt ℝ (X p) (e p) :=
      ((hX.contDiffAt (hΩ.mem_nhds (heΩ p (hV₁U (hV₂V₁ hp))))).comp (e p)
        (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    have hXf' : HasFDerivAt (X p) (fderiv ℝ (X p) (e p)) (A p 0) := by
      simpa [A] using hXf.hasFDerivAt
    have hd := (L p).symm.hasFDerivAt.comp (0 : ℝ × ℝ)
      (hXf'.comp (0 : ℝ × ℝ) hAf)
    have hd' : HasFDerivAt (Y p)
        (((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((fderiv ℝ (X p) (e p)).comp (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) 0 := by
      simpa [Y, A, Function.comp_def] using hd
    rw [hd'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hdiag p (hV₂V₁ hp), ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨V₃, b, ε, δ, Khome, hV₃, hp₃, hV₃V₂, hb, _, _, _, _, _, hT,
    _, hKh, hKd, hKs, hKi, hZs, hK0, haxes, _, hconj, hZD⟩ :=
    graphStraightening V₂ hV₂ p₀ hp₂ O hO (fun p hp ↦ hzero p (hV₂V₁ hp))
      Y hY hY0 mu lam hYD R hR hs hu hhs hhu hjets htang
  let K := fun (p : Fin m → ℝ) (z : ℝ × ℝ) ↦ (z.1 + hu p z.2, z.2 + hs p z.1)
  let Z := fun (p : Fin m → ℝ) (z : ℝ × ℝ) ↦
    (((Y p (K p z)).1 - deriv (hu p) z.2 * (Y p (K p z)).2) /
      (1 - deriv (hu p) z.2 * deriv (hs p) z.1),
     ((Y p (K p z)).2 - deriv (hs p) z.1 * (Y p (K p z)).1) /
      (1 - deriv (hu p) z.2 * deriv (hs p) z.1))
  let B₀ := Ioo (-b) b ×ˢ Ioo (-b) b
  have hB₀ : IsOpen B₀ := isOpen_Ioo.prod isOpen_Ioo
  have h0B₀ : (0 : ℝ × ℝ) ∈ B₀ := ⟨⟨by simpa using hb, hb⟩, ⟨by simpa using hb, hb⟩⟩
  have hV₃V₁ : V₃ ⊆ V₁ := hV₃V₂.trans hV₂V₁
  obtain ⟨_, _, _, hf, hg, hfg0, hfactor, _⟩ :=
    (SmoothAxisDivision.smooth_axis_division V₃ hV₃ b hb Z hZs
      (fun p hp t ht ↦ (haxes p hp t ht).2.2)).2.2.2.2.2 mu lam hZD
  let f := SmoothAxisDivision.normalizedFirstFactor Z mu
  let g := SmoothAxisDivision.normalizedSecondFactor Z lam
  have hmu₃ := hmu.mono hV₃V₁
  have hlam₃ := hlam.mono hV₃V₁
  let c := min (mu p₀) (lam p₀) / 2
  have hc : 0 < c := half_pos (lt_min (hpos p₀ hp₁).1 (hpos p₀ hp₁).2)
  have hcμ : c < mu p₀ := (half_lt_self (lt_min (hpos p₀ hp₁).1
    (hpos p₀ hp₁).2)).trans_le (min_le_left _ _)
  have hc_lam : c < lam p₀ := (half_lt_self (lt_min (hpos p₀ hp₁).1
    (hpos p₀ hp₁).2)).trans_le (min_le_right _ _)
  let speed := fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
    (mu q.1 - f q.1 q.2, lam q.1 + g q.1 q.2)
  have hspeed : ContinuousOn speed (V₃ ×ˢ B₀) :=
    (((hmu₃.comp (s := V₃ ×ˢ B₀) contDiffOn_fst (fun _ hq ↦ hq.1)).sub hf).prodMk
      ((hlam₃.comp (s := V₃ ×ˢ B₀) contDiffOn_fst (fun _ hq ↦ hq.1)).add hg)).continuousOn
  let W := (V₃ ×ˢ B₀) ∩ speed ⁻¹' (Ioi c ×ˢ Ioi c)
  have hW : IsOpen W := hspeed.isOpen_inter_preimage (hV₃.prod hB₀)
    (isOpen_Ioi.prod isOpen_Ioi)
  have hpW : (p₀, (0 : ℝ × ℝ)) ∈ W := by
    refine ⟨⟨hp₃, h0B₀⟩, ?_⟩
    change c < mu p₀ - f p₀ (0, 0) ∧ c < lam p₀ + g p₀ (0, 0)
    simpa only [f, g, (hfg0 p₀ hp₃).1, (hfg0 p₀ hp₃).2, sub_zero, add_zero]
      using And.intro hcμ hc_lam
  obtain ⟨d, hd, hdW⟩ := Metric.isOpen_iff.mp hW (p₀, 0) hpW
  let V := Metric.ball p₀ (d / 2)
  let radius := d / 2
  let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  have hradius : 0 < radius := half_pos hd
  have hBV : V ×ˢ B ⊆ W := (ball_prod_square_subset_ball p₀ hd).trans hdW
  have h0B : (0 : ℝ × ℝ) ∈ B :=
    ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, ⟨neg_lt_zero.mpr hradius, hradius⟩⟩
  have hpV : p₀ ∈ V := Metric.mem_ball_self hradius
  have hVV₃ : V ⊆ V₃ := fun p hp ↦ (hBV (show (p, (0 : ℝ × ℝ)) ∈ V ×ˢ B from ⟨hp, h0B⟩)).1.1
  have hBB₀ : B ⊆ B₀ := fun z hz ↦ (hBV (show (p₀, z) ∈ V ×ˢ B from ⟨hpV, hz⟩)).1.2
  have hVB : V ×ˢ B ⊆ V₃ ×ˢ B₀ := Set.prod_mono hVV₃ hBB₀
  let Ahome := fun p ↦ (L p).toHomeomorph.trans (Homeomorph.addLeft (e p))
  let H := fun p ↦ (Khome p).trans (Ahome p).toOpenPartialHomeomorph
  have hH : ∀ p ∈ V₃, ∀ z, H p z = A p (K p z) := by
    intro p hp z
    exact congrArg (A p) ((hKh p hp).2.2 z)
  have hHs : ∀ p ∈ V₃, (H p).source = B₀ := by
    intro p hp
    simp [H, Ahome, (hKh p hp).1, B₀]
  have hHsmooth : ContDiffOn ℝ ∞ (fun q ↦ H q.1 q.2) (V₃ ×ˢ B₀) := by
    have h := hA.comp (contDiffOn_fst.prodMk hKs) (fun q hq ↦ (hKd q.1 hq.1 q.2 hq.2).1)
    exact h.congr (fun q hq ↦ hH q.1 hq.1 q.2)
  have hKf : ∀ p ∈ V₃, ∀ z ∈ B₀, DifferentiableAt ℝ (K p) z := fun p hp z hz ↦
    ((hKs.contDiffAt ((hV₃.prod hB₀).mem_nhds ⟨hp, hz⟩)).comp z
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have hHconj : ∀ p ∈ V₃, ∀ z ∈ B₀,
      fderiv ℝ (H p) z (Z p z) = X p (H p z) := by
    intro p hp z hz
    rw [fderiv_affine_chart (e p) (L p) (hH p hp) (hKf p hp z hz),
      ContinuousLinearMap.comp_apply, hconj p hp z hz, hH p hp]
    exact (L p).apply_symm_apply _
  have hHD : ∀ p ∈ V₃, fderiv ℝ (H p) 0 =
      (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    intro p hp
    rw [fderiv_affine_chart (e p) (L p) (hH p hp) (hKf p hp 0 h0B₀), (hK0 p hp).2.2]
    exact ContinuousLinearMap.comp_id _
  have hKleft : ∀ p ∈ V₃, ∀ z ∈ B₀, (Khome p).symm (K p z) = z := by
    intro p hp z hz
    rw [← show Khome p z = K p z from (hKh p hp).2.2 z]
    exact (Khome p).left_inv ((hKh p hp).1.symm ▸ hz)
  have hHinv (p : Fin m → ℝ) (y : ℝ × ℝ) :
      (H p).symm y = (Khome p).symm ((L p).symm (y - e p)) := by
    change (Khome p).symm ((L p).symm (-e p + y)) = _
    congr 2
    abel
  obtain ⟨hTH, hHis⟩ :=
    restricted_composed_chart_image U V₃ V B₀ B hV₃ Metric.isOpen_ball
      (isOpen_Ioo.prod isOpen_Ioo) (hV₃V₁.trans hV₁U) hVV₃ hBB₀ e L he
      (hLi.mono hV₃V₁) K Khome H hKleft hH hHinv _ rfl hT hKi
  refine ⟨V, radius / 2, radius, c, mu, lam, H, f, g,
    Metric.isOpen_ball, hpV, hVV₃.trans (hV₃V₁.trans hV₁U), half_pos hradius,
    Metric.closedBall_subset_ball (half_lt_self hradius), hradius, hc,
    hmu₃.mono hVV₃, hlam₃.mono hVV₃, (fun p hp ↦ hpos p (hV₃V₁ (hVV₃ hp))),
    ?_, ?_, hHsmooth.mono hVB, hHis, hf.mono hVB, hg.mono hVB,
    (fun p hp ↦ hfg0 p (hVV₃ hp)), ?_, ?_, ?_, ?_, hTH⟩
  · intro p hp
    refine ⟨(hHs p (hVV₃ hp)).symm ▸ hBB₀, ?_⟩
    rw [hH p (hVV₃ hp), show K p 0 = 0 from (hK0 p (hVV₃ hp)).1]
    simp [A]
  · intro p hp z hz
    rw [hH p (hVV₃ hp)]
    exact hdom p (hV₃V₁ (hVV₃ hp)) _ (hKd p (hVV₃ hp) z (hBB₀ hz)).1.2
  · intro p hp z hz
    have hh := (hBV (show (p, z) ∈ V ×ˢ B from ⟨hp, hz⟩)).2
    exact ⟨hh.1.le, hh.2.le⟩
  · intro p hp z hz
    rw [← hfactor p (hVV₃ hp) z (hBB₀ hz)]
    exact hHconj p (hVV₃ hp) z (hBB₀ hz)
  · intro p hp
    exact ⟨L p, hHD p (hVV₃ hp), hdiag p (hV₃V₁ (hVV₃ hp))⟩
  · intro p hp mu' lam' hmu' hlam' L' hD'
    apply huniq p (hV₃V₁ (hVV₃ hp)) mu' lam' hmu' hlam'
      (L' (1, 0)) (L' (0, 1))
    · exact fun hh ↦ (by norm_num : (1, 0) ≠ (0 : ℝ × ℝ)) (L'.injective (hh.trans L'.map_zero.symm))
    · exact fun hh ↦ (by norm_num : (0, 1) ≠ (0 : ℝ × ℝ)) (L'.injective (hh.trans L'.map_zero.symm))
    · simpa [← map_smul, Prod.smul_mk, smul_eq_mul] using hD' (1, 0)
    · simpa [← map_smul, Prod.smul_mk, smul_eq_mul] using hD' (0, 1)

end Hilbert16
