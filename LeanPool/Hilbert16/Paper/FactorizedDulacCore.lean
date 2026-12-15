/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.Hilbert16.Paper.FactorizedDulacExistence
public import LeanPool.Hilbert16.Proof.Analysis.FirstExitUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Genuine Dulac passages in supplied saddle charts

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), lines 265–274, with the
corrected direction
and axis normalization in `coord/PROOF_ROUTE.md`, Section 2, items 4–5.
This interface isolates the analysis after separatrix straightening. It deliberately
uses raw functions, so the parent can bundle it without an import cycle. The two local
predicates below expand the parent's existing passage/expansion interfaces verbatim;
they introduce no new global definition or alternative mathematical notion.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- Construct genuine forward passages with weighted estimates in factorized saddle charts.

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), lines 265–274, corrected and
expanded by
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: G09F_FactorizedDulacCore.
The stable-manifold construction is not part of this lemma: the supplied chart conjugates
an actual smooth field to `(u*(-mu+f),v*(lam+g))` on an open parameter rectangle.
The compact parameter set need not have interior, and may be empty.

Proof: If P is empty choose arbitrary positive section sizes smaller than radius,
positive constants and arbitrary functions. Otherwise compactness and positivity bound
nu=mu/lam between positive nu_min and finite nu_max. Set A=(mu-f)/(lam+g).
The speed bound makes A positive and smooth near the compact parameter-origin set.
Apply G09B_AxisNormalization on P to obtain oriented coordinates U=Phi(u), V=Psi(v)
tangent to the identity, with transformed equation d log U/d log V=-nu+E and
|E|+|U E_U| <= M U V on a common closed positive square. Choose
0<eta<c<nu_min with eta<1 and shrink that square until nu-E>=c.
Choose fixed positive u0,v0 so their transformed coordinates U0(p),V0(p) lie inside
the square for every p in P. Compactness bounds U0,V0 away from zero. Rescale
x=U/U0, y=V/V0, s=Psi(t)/V0. The transformed error E(p,U0*x,V0*y) is smooth on
an open neighborhood of P times the unit square, has the same mixed bound with a
larger M, and satisfies nu-E>=c there.

G09C_LogPassageEstimate gives the unique solution X(p,s,y), x(s)=1, through y=1,
and d(p,s)=s^nu*(1+e(p,s)), with |e|+s|e_s|<=K*s^eta, plus joint continuity
of d,e and their input derivatives. Its integral proof bounds x by (s/y)^c and
integrates E/y and x*E_x/y using integral_s^1 x dy <= s^eta/(1-eta).
All these assertions follow from that existing theorem; no passage or estimate is
assumed here. Smooth mu,lam give its parameter-continuity premise.

Undo the axis maps to define
D(p,t)=Phi_inverse(p,U0(p)*d(p,Psi(p,t)/V0(p))).
The coefficient before undoing coordinates is U0*V0^(-nu). G09B's Taylor bounds
and G09E_RegularSectionTransport's scalar clause, applied to Psi/V0 and Phi_inverse,
give the expansion for D with the same eta, positive continuous coefficient, and
joint continuity of D and its derivative. Compactness chooses one t0<v0. The
coefficient ratio limit follows from continuity and a positive denominator.

For each t>0, the orbit on v in [t,v0] has positive u and positive vertical speed.
Integrate 1/(v*(lam+g(p,u(v),v))) from t to v. This is a smooth strictly increasing
finite clock, with positive derivative, hence has a smooth inverse on an interval
slightly larger than its closed passage interval. G09D_SmoothODEDependence supplies
local extensions and uniqueness. The inverse clock gives a coordinate solution with
ordinary derivatives also at the endpoints. The speed inequalities make u strictly
decrease and v strictly increase, giving 0<D<u0 and no earlier exit. The chart's
conjugacy and the chain rule give the original-field ODE. ODE uniqueness identifies
any other admissible path until the smaller exit time; strict vertical monotonicity
then forces equal exit times, endpoints and paths on the whole interval.

The scalar transport of these completed passages through arbitrary additional section
changes is handled separately by G09F_FactorizedDulacTransport. It is not part of this
remaining obligation. The coefficient ratio here follows directly from continuity of C.

Edge checks: for (-2u,v) with identity chart, D=u0*(t/v0)^2. Exponents below one
and resonances are admitted by eta<min(1,nu_min); no derivative at t=0 is claimed.
The outgoing offset is unrestricted, both scalar slopes are strictly positive, and
uniqueness refers only to the closed finite passage interval, not to path extensions.
-/
theorem factorized_dulac_core {m : ℕ}
    (V P : Set (Fin m → ℝ)) (hV : IsOpen V) (hP : IsCompact P) (hPV : P ⊆ V)
    (radius c : ℝ) (hradius : 0 < radius) (hc : 0 < c)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, 0 < mu p ∧ 0 < lam p)
    (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (_hΩ : IsOpen Ω)
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (_hX : ContDiffOn ℝ ∞ (fun q ↦ X q.1 q.2) Ω)
    (_hsource : ∀ p ∈ V, Ioo (-radius) radius ×ˢ Ioo (-radius) radius ⊆ (H p).source)
    (_himage : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      (p, H p z) ∈ Ω)
    (hH : ContDiffOn ℝ ∞ (fun q ↦ H q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (_hHinv : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
      {q | q.1 ∈ V ∧ q.2 ∈ H q.1 '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)})
    (hf : ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hg : ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hzero : ∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0)
    (hspeed : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ mu p - f p z ∧ c ≤ lam p + g p z)
    (hconj : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      fderiv ℝ (H p) z (z.1 * (-mu p + f p z), z.2 * (lam p + g p z)) =
        X p (H p z)) :
    let expansion := fun (delta C : (Fin m → ℝ) → ℝ)
      (R : (Fin m → ℝ) → ℝ → ℝ) (a η K : ℝ) ↦
      0 < a ∧ 0 < η ∧ 0 < K ∧ ContinuousOn delta P ∧ ContinuousOn C P ∧
      (∀ p ∈ P, 0 < C p) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (R p) (Ioo 0 a)) ∧
      ContinuousOn (fun z ↦ R z.1 z.2) (P ×ˢ Ioo 0 a) ∧
      ContinuousOn (fun z ↦ deriv (R z.1) z.2) (P ×ˢ Ioo 0 a) ∧
      (∃ e : (Fin m → ℝ) → ℝ → ℝ,
        (∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 a)) ∧
        ContinuousOn (fun z ↦ e z.1 z.2) (P ×ˢ Ioo 0 a) ∧
        ContinuousOn (fun z ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 a) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a,
          R p t = delta p + C p * t ^ (mu p / lam p) * (1 + e p t)) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a, |e p t| + t * |deriv (e p) t| ≤ K * t ^ η)) ∧
      (∀ p₀ ∈ P,
        Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ C z.1 / C z.2)
          (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1))
    let isPassage := fun (p : Fin m → ℝ) (u₀ v₀ t d T : ℝ)
      (path : ℝ → ℝ × ℝ) ↦
      0 < T ∧ path 0 = (u₀, t) ∧ path T = (d, v₀) ∧ 0 < d ∧ d < u₀ ∧
      (∀ s ∈ Ico 0 T, 0 < (path s).1 ∧ (path s).1 ≤ u₀ ∧
        0 < (path s).2 ∧ (path s).2 < v₀) ∧
      (∀ s ∈ Icc 0 T, HasDerivAt path
        ((path s).1 * (-mu p + f p (path s)),
          (path s).2 * (lam p + g p (path s))) s) ∧
      (∀ s ∈ Icc 0 T, HasDerivAt (fun a ↦ H p (path a))
        (X p (H p (path s))) s)
    ∃ (u₀ v₀ t₀ nu_min eta K : ℝ) (C : (Fin m → ℝ) → ℝ)
      (D : (Fin m → ℝ) → ℝ → ℝ),
      0 < u₀ ∧ 0 < v₀ ∧ u₀ < radius ∧ v₀ < radius ∧ t₀ < v₀ ∧
      0 < nu_min ∧ (∀ p ∈ P, nu_min ≤ mu p / lam p) ∧
      eta < 1 ∧ eta < nu_min ∧ expansion (fun _ ↦ 0) C D t₀ eta K ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, ∃ T path,
        isPassage p u₀ v₀ t (D p t) T path ∧
        ∀ T' path' d', isPassage p u₀ v₀ t d' T' path' →
          T' = T ∧ d' = D p t ∧ ∀ s ∈ Icc 0 T, path' s = path s) := by
  dsimp only
  obtain ⟨u₀, v₀, t₀, nu_min, eta, K, C, D, hu, hv, hur, hvr, htv,
    hmin, hbound, heta_one, heta_nu, hexp, hpass⟩ :=
    factorized_dulac_existence V P hV hP hPV radius c hradius hc mu lam hmu hlam
      hrates f g hf hg hzero hspeed
  refine ⟨u₀, v₀, t₀, nu_min, eta, K, C, D, hu, hv, hur, hvr, htv,
    hmin, hbound, heta_one, heta_nu, hexp, ?_⟩
  intro p hp t ht
  obtain ⟨T, path, hT, hstart, hend, hd, hdu, hbefore, hode⟩ := hpass p hp t ht
  let B : Set (ℝ × ℝ) := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  let R : Set (ℝ × ℝ) := Icc 0 u₀ ×ˢ Icc 0 v₀
  let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦
    (z.1 * (-mu p + f p z), z.2 * (lam p + g p z))
  have hRB : R ⊆ B := by
    intro z hz
    exact ⟨⟨(neg_neg_of_pos hradius).trans_le hz.1.1, hz.1.2.trans_lt hur⟩,
      ⟨(neg_neg_of_pos hradius).trans_le hz.2.1, hz.2.2.trans_lt hvr⟩⟩
  have hmem : ∀ (d S : ℝ) (q : ℝ → ℝ × ℝ), q S = (d, v₀) →
      0 < d → d < u₀ →
      (∀ s ∈ Ico 0 S, 0 < (q s).1 ∧ (q s).1 ≤ u₀ ∧
        0 < (q s).2 ∧ (q s).2 < v₀) → MapsTo q (Icc 0 S) R := by
    intro d S q hq hd hdu hbefore s hs
    rcases hs.2.eq_or_lt with he | he
    · subst s
      rw [hq]
      exact ⟨⟨hd.le, hdu.le⟩, hv.le, le_rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hbefore s ⟨hs.1, he⟩
      exact ⟨⟨h₁.le, h₂⟩, h₃.le, h₄.le⟩
  have hpath_mem := hmem _ _ _ hend hd hdu hbefore
  have hfp : ContDiffOn ℝ ∞ (f p) B :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hPV hp, hz⟩)
  have hgp : ContDiffOn ℝ ∞ (g p) B :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hPV hp, hz⟩)
  have hFp : ContDiffOn ℝ ∞ F B :=
    (contDiffOn_fst.mul (contDiffOn_const.add hfp)).prodMk
      (contDiffOn_snd.mul (contDiffOn_const.add hgp))
  obtain ⟨L, hLip⟩ := (hFp.mono hRB).exists_lipschitzOnWith (by simp)
    ((convex_Icc (0 : ℝ) u₀).prod (convex_Icc (0 : ℝ) v₀))
    (isCompact_Icc.prod isCompact_Icc)
  have hHp : ContDiffOn ℝ ∞ (H p) B :=
    hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hPV hp, hz⟩)
  refine ⟨T, path, ⟨hT, hstart, hend, hd, hdu, hbefore, hode, ?_⟩, ?_⟩
  · intro s hs
    have hz := hRB (hpath_mem hs)
    have hregular := hHp.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
    have hder := (hregular.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s (hode s hs)
    convert hder using 1
    · rfl
    · exact (hconj p (hPV hp) (path s) hz).symm
  · intro T' path' d' hother
    obtain ⟨hT', hstart', hend', hd', hdu', hbefore', hode', _⟩ := hother
    have hpath'_mem := hmem _ _ _ hend' hd' hdu' hbefore'
    obtain ⟨hTT, hpaths⟩ := first_exit_unique hLip hT.le hT'.le hode hode'
      hpath_mem hpath'_mem (hstart.trans hstart'.symm) Prod.snd v₀
      (congrArg Prod.snd hend) (congrArg Prod.snd hend')
      (fun s hs ↦ (hbefore s hs).2.2.2) (fun s hs ↦ (hbefore' s hs).2.2.2)
    refine ⟨hTT, ?_, hpaths⟩
    have he := hpaths ⟨hT.le, le_rfl⟩
    rw [← hTT, hend'] at he
    rw [hTT, hend] at he
    exact congrArg Prod.fst he

end Hilbert16
