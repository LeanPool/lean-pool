/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WeightInjA
public import LeanPool.MandelbrotLocalConnectivity.WeightUnif
public import LeanPool.MandelbrotLocalConnectivity.CanonI

/-!
# The dilatation of `χ`, and the arc of the image ([Jas26a, Section 2.3(c), Section 4.1])

`χ : S r → S (h i)` is the lift of `f ∘ G`, `f = F^t`, as in `MLC/WeightInjA.lean`, where `F^N ∘
G` is holomorphic (`Surf.TCov.hol`).

* `Setup.chi_dil`, `chi_dil_iter`: `χ` is differentiable, with dilatation at most `κ`, off a
  countable set `C`, the set of the points over critical points of `F^{N-t}`. `S r \ C` is open.
  (`C`
  itself is in general not closed in the plane: over a critical point outside `𝒦` its points
  accumulate at the upper line of the strip.)
* `far_arc`: for a path `γ` whose lift joins a non-trivial pair of ideal intervals, the path `f ∘
  γ` joins the pair of an arc of `U \ 𝒦`, in the sense of `CanonProof.Arc.Joins`.

All is proved. `Sys`, the system of all annular covers of `U \ 𝒦`, is a hypothesis of `far_arc`;
it comes from the uniformization theorem (`MLC/CanonI.lean`).
-/

public section

open Set Filter Topology Complex Metric Function
open scoped ContDiff

noncomputable section
namespace MLC.WeightInj
open MLC.Surf
open Funnel (S isOpen_S S_mono)
open Pseudo (QR)

/-! ## 1. The dilatation -/

/-- If `Q ∘ χ = E` with `E` holomorphic, and `Q` is a local diffeomorphism of dilatation at most
`κ`, then `χ` has dilatation at most `κ`. -/
theorem dil_lift {κ : ℝ} {χ Q E : ℂ → ℂ} {z₀ : ℂ} (hχ : ContinuousAt χ z₀) (hQ : ContDiffAt ℝ ∞ Q
    (χ z₀)) (hQd : 0 < (fderiv ℝ Q (χ z₀)).det ∧ QR κ (fderiv ℝ Q (χ z₀)))
    (hE : DifferentiableAt ℂ E z₀) (he : ∀ᶠ z in 𝓝 z₀, Q (χ z) = E z) : DifferentiableAt ℝ χ z₀ ∧
        ‖fderiv ℝ χ z₀‖ ^ 2 ≤ κ * (fderiv ℝ χ z₀).det := by
  obtain ⟨e, he'⟩ := PlanarPairs.det_ne_equiv hQd.1.ne'
  have h1 : HasStrictFDerivAt Q (e : ℂ →L[ℝ] ℂ) (χ z₀) := by
    rw [he']
    exact hQ.hasStrictFDerivAt_fderiv (by simp)
  have h2 : ∀ᶠ z in 𝓝 z₀, χ z = h1.localInverse Q e (χ z₀) (E z) := by
    filter_upwards [he, hχ.eventually h1.eventually_left_inverse] with z hz hz'
    rw [← hz, hz']
  have h3 := h1.to_localInverse.hasFDerivAt
  rw [he.self_of_nhds] at h3
  have hd : DifferentiableAt ℝ χ z₀ := ((h3.comp z₀ (hE.hasDerivAt.hasFDerivAt.restrictScalars
      ℝ)).congr_of_eventuallyEq h2).differentiableAt
  refine ⟨hd, ?_⟩
  -- the chain rule for `Q ∘ χ = E`
  have h4 : ∀ v, fderiv ℝ Q (χ z₀) (fderiv ℝ χ z₀ v) = deriv E z₀ * v := fun v => by
    have h5 := (hQ.differentiableAt (by simp)).hasFDerivAt.comp z₀ hd.hasFDerivAt
    have h6 := h5.unique ((hE.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq he)
    have h7 := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h6
    simpa [mul_comm] using h7
  by_cases hr : deriv E z₀ = 0
  · have h5 : fderiv ℝ χ z₀ = 0 := by
      ext v
      have h6 := h4 v
      rw [hr, zero_mul, ← he'] at h6
      simpa using h6
    rw [h5, Pseudo.det_eq]; simp
  · exact (CoverFacts.QR_inv hr h4 hQd).2

/-- the points of the strip over a countable set are countably many -/
lemma countable_fiber {V A B : Set ℂ} {G : ℂ → ℂ} {h : ℝ} (C : ACov V A B G h) {Z : Set ℂ}
    (hZ : Z.Countable) : {z ∈ S h | G z ∈ Z}.Countable :=
  by
  have h1 : ∀ a : ↥(V \ A), (C.maps.restrict ⁻¹' { a }).Countable := fun a =>
    by
    have := (C.cov a).discreteTopology_fiber
    exact
      countable_coe_iff.1
        (countable_of_Lindelof_of_discrete (X := ↥(C.maps.restrict ⁻¹' { a })))
  have h2 :
    (⋃ a ∈ ((↑) ⁻¹' Z : Set ↥(V \ A)),
        ((↑) : S h → ℂ) '' (C.maps.restrict ⁻¹' { a })).Countable :=
    (hZ.preimage Subtype.val_injective).biUnion fun a _ => (h1 a).image _
  refine h2.mono fun z hz => ?_
  rw [mem_iUnion₂]
  exact ⟨⟨G z, C.maps hz.1⟩, hz.2, ⟨z, hz.1⟩, rfl, rfl⟩

variable {f : ℂ → ℂ} {U V' 𝒦 B B₂ : Set ℂ} {G P : ℂ → ℂ} {r h₂ : ℝ}

/-- **The dilatation of `χ`** [Jas26a, Section 2.3(c)]: `g ∘ f ∘ G` is holomorphic, and `g` has
dilatation at most `κ` off the finite set `Z`. -/
theorem Setup.chi_dil (X : Setup f U V' 𝒦 B B₂ G P r h₂) {χ : ℂ → ℂ} (c : Chg (f ∘ G) r P h₂ χ) {g
    : ℂ → ℂ} {κ : ℝ} {Z : Set ℂ} (hZ : Z.Finite) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ y ∈ V' \ Z, 0 < (fderiv ℝ g y).det ∧ QR κ (fderiv ℝ g y)) (hol : DifferentiableOn ℂ
        (fun z => g (f (G z))) (S r)) (hP : DifferentiableOn ℂ P (S h₂))
    (hP' : ∀ z ∈ S h₂, deriv P z ≠ 0) :
    ∃ C : Set ℂ, C.Countable ∧ IsOpen (S r \ C) ∧ ∀ z ∈ S r \ C, DifferentiableAt ℝ χ z ∧ ‖fderiv
        ℝ χ z‖ ^ 2 ≤ κ * (fderiv ℝ χ z).det := by
  refine ⟨{z ∈ S r | f (G z) ∈ Z}, ?_, ?_, fun z hz => ?_⟩
  · -- `χ` maps it into the fibers of `P`
    refine countable_of_injective_of_countable_image ((X.chi_inj c).mono fun z hz => hz.1)
        ((countable_fiber X.C₂ hZ.countable).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨c.maps hz.1, by rw [c.eq z hz.1]; exact hz.2⟩
  · have h1 : S r \ {z ∈ S r | f (G z) ∈ Z} = S r ∩ (f ∘ G) ⁻¹' Zᶜ := by
      ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_apply,
          mem_compl_iff]; tauto
    rw [h1]
    exact (X.cont.comp_continuousOn X.C.cont).isOpen_inter_preimage (isOpen_S r)
        hZ.isClosed.isOpen_compl
  · have hz1 := hz.1
    have hz2 : f (G z) ∉ Z := fun h => hz.2 ⟨hz1, h⟩
    have e0 : P (χ z) = f (G z) := c.eq z hz1
    have hPa : DifferentiableAt ℂ P (χ z) := hP.differentiableAt ((isOpen_S _).mem_nhds (c.maps
        hz1))
    have hPan : ContDiffAt ℝ ∞ P (χ z) := ((hP.contDiffOn (isOpen_S _)).contDiffAt ((isOpen_S
        _).mem_nhds (c.maps hz1))).restrict_scalars ℝ
    have hd : fderiv ℝ (fun y => g (P y)) (χ z) = (fderiv ℝ g (P (χ z))).comp (fderiv ℝ P (χ z)) :=
      ((hg.differentiable (by simp) _).hasFDerivAt.comp _ (hPan.differentiableAt (by
          simp)).hasFDerivAt).fderiv
    have hPv : ∀ v, fderiv ℝ P (χ z) v = deriv P (χ z) * v := fun v => by
      rw [Height.fderiv_real hPa.hasDerivAt]
      simp [mul_comm]
    have hq := hgd (f (G z)) ⟨(X.maps hz1).1, hz2⟩
    refine dil_lift (Q := fun y => g (P y)) (E := fun z => g (f (G z))) (c.cont.continuousAt
        ((isOpen_S r).mem_nhds hz1)) (hg.contDiffAt.comp _ hPan) ?_
      (hol.differentiableAt ((isOpen_S r).mem_nhds hz1)) ?_
    · rw [hd, e0]
      refine ⟨?_, ?_⟩
      · rw [Height.det_comp, Height.fderiv_real hPa.hasDerivAt, Height.det_mul]
        have := norm_pos_iff.2 (hP' _ (c.maps hz1))
        exact mul_pos hq.1 (by positivity)
      · simpa using hq.2.comp (Pseudo.QR_holo hPv)
    · filter_upwards [(isOpen_S r).mem_nhds hz1] with y hy
      rw [c.eq y hy]; rfl

/-- `chi_dil` for a planar pair: `f = F^t`, `g = F^{N-t}`. -/
theorem chi_dil_iter {F : ℂ → ℂ} {x₀ : ℂ} {N M t : ℕ} {κ : ℝ} (H : Height.PlanarPair F U x₀)
    (hκ : 1 ≤ κ) (hd : Height.DilLE F U M κ) (hN : N ≤ M) (ht : t ≤ N)
    (X : Setup F^[t] U (F^[N - t] ⁻¹' U) 𝒦 B B₂ G P r h₂) {χ : ℂ → ℂ}
    (c : Chg (F^[t] ∘ G) r P h₂ χ) (hol : DifferentiableOn ℂ (fun z => F^[N] (G z)) (S r))
    (hP : DifferentiableOn ℂ P (S h₂)) (hP' : ∀ z ∈ S h₂, deriv P z ≠ 0) :
    ∃ C : Set ℂ,
      C.Countable ∧
        IsOpen (S r \ C) ∧
          ∀ z ∈ S r \ C,
            DifferentiableAt ℝ χ z ∧ ‖fderiv ℝ χ z‖ ^ 2 ≤ κ * (fderiv ℝ χ z).det :=
  by
  refine
    X.chi_dil c (WeightUnif.finite_Cr H (N - t)) (Surf.contDiff_iter H.smooth (N - t))
      (fun y hy => ?_) (hol.congr fun z _ => ?_) hP hP'
  · have h1 := hd (N - t) (by omega) y hy.1
    have h2 : (fderiv ℝ F^[N - t] y).det ≠ 0 := fun h => hy.2 ⟨hy.1, h⟩
    have h3 : 0 ≤ κ * (fderiv ℝ F^[N - t] y).det := (sq_nonneg _).trans h1
    exact ⟨lt_of_le_of_ne (nonneg_of_mul_nonneg_right h3 (by linarith)) h2.symm, h1⟩
  · show F^[N - t] (F^[t] (G z)) = F^[N] (G z)
    rw [← iterate_add_apply, Nat.sub_add_cancel ht]

/-! ## 2. The arc of the image -/

lemma lowS_tendsto {φ : ℝ → ℂ} {r : ℝ} (hm : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ∈ S r) (L : LowS φ) :
    Tendsto (fun u => (φ u).im) (𝓝[>] 0) (𝓝 0) :=
  by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, h1, h2⟩ := L ε hε
  refine ⟨min δ 1, lt_min h1 one_pos, fun u hu hd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hd
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu, hd.trans_le (min_le_right _ _)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hm u hu').1]
  exact h2 u hu' (hd.trans_le (min_le_left _ _))

lemma lowE_tendsto {φ : ℝ → ℂ} {r : ℝ} (hm : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ∈ S r) (L : LowE φ) :
    Tendsto (fun u => (φ u).im) (𝓝[<] 1) (𝓝 0) :=
  by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, h1, h2⟩ := L ε hε
  refine ⟨min δ 1, lt_min h1 one_pos, fun u hu hd => ?_⟩
  have hu1 : u < 1 := hu
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hd
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hd.trans_le (min_le_right δ 1)], hu1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hm u hu').1]
  exact h2 u hu' (hd.trans_le (min_le_left _ _))

/-- **The arc of the image** `f ∘ γ` in `U \ 𝒦`. `γ` lifts to `φ`, which joins the lower line of
`S r` to the ideal interval of `Θ`, and the pair is not trivial: `φ` tends to the upper line at
its end
(`Surf.run_ne`). Then `Θ₂`, with `χ' ∘ Θ = Θ₂ ∘ χ`, is an arc `b` from `K i` to `K j`, and `χ ∘ φ`
is a lift of `f ∘ γ` that joins its ideal intervals. The index `none` of the system `Sy` is the
outer end. -/
theorem far_arc {p : ℕ} {Y : Set ℂ} {Fl : Option (ZMod p) → Filter ℂ} {P : ZMod p → ℂ → ℂ}
    {h : ZMod p → ℝ} {P₀ : ℂ → ℂ} {h₀ : ℝ}
    (Sy : CanonProof.Sys Y Fl (CanonProof.allP P P₀) (CanonProof.allh h h₀)) {i j : ZMod p}
        {B' B₂' : Set ℂ} {G' : ℂ → ℂ} {r' : ℝ} (X : Setup f U V' 𝒦 B B₂ G (P i) r (h i))
    (X' : Setup f U V' 𝒦 B' B₂' G' (P j) r' (h j)) {χ χ' : ℂ → ℂ} (c : Chg (f ∘ G) r (P i) (h i)
        χ) (c' : Chg (f ∘ G') r' (P j) (h j) χ')
    (hlow : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S r, z.im < δ → (χ z).im < ε) (hlow' : ∀ ε > 0, ∃ δ > 0,
        ∀ z ∈ S r', z.im < δ → (χ' z).im < ε) {Θ : ℂ → ℂ} (T : Chg G r G' r' Θ)
    {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ) (hE : HighE r φ) :
    ∃ b : CanonProof.Arc P h, b.e = i ∧ b.f = j ∧ (∀ z ∈ S r, χ' (Θ z) = b.T (χ z)) ∧ Joins (P i)
        (h i) b.T (fun u => f (γ u)) (fun u => χ (φ u)) ∧ b.Joins fun u => f (γ u) := by
  obtain ⟨z₀, hz₀, -⟩ := strip_ne X.C.pos one_pos
  have e : ∀ z ∈ S r, P j (χ' (Θ z)) = P i (χ z) := fun z hz => by rw [c'.eq _ (T.maps hz),
      c.eq z hz, comp_apply, comp_apply, T.eq z hz]
  obtain ⟨T₂, T₂', L, t2⟩ : ∃ T₂ T₂', CanonProof.Lift (P i) (P j) (h i) (h j) T₂ T₂' ∧ T₂ (χ z₀) =
      χ' (Θ z₀) :=
    (Sy.af (some i)).exists_lift (Sy.af (some j)) (c.maps hz₀) (c'.maps (T.maps hz₀))
        (e z₀ hz₀).symm
  have hT : ∀ z ∈ S r, χ' (Θ z) = T₂ (χ z) := X'.C₂.uniq (Strips.convex_S r).isPreconnected
      (c'.cont.comp T.cont T.maps) (L.d.continuousOn.comp c.cont c.maps)
    (fun z hz => c'.maps (T.maps hz)) (fun z hz => L.m (c.maps hz)) (fun z hz => by rw [e z hz,
        L.c _ (c.maps hz)]) hz₀ t2.symm
  have J₂ : Joins (P i) (h i) T₂ (fun u => f (γ u)) (fun u => χ (φ u)) := chi_joins c hlow hlow' T
      hT J
  -- the pair of `T₂` is not trivial
  have N : CanonProof.Nt (h i) (h j) T₂ := by
    refine (Sy.dich (e := some i) (f := some j) L).resolve_right fun ⟨_, n, hn⟩ => ?_
    have hn' : ∀ z ∈ S (h i), T₂ z = z + n := hn
    obtain ⟨δ, d1, d2⟩ := X.chi_low_iff c hlow (r / 2) (half_pos X.C.pos)
    obtain ⟨η, k1, k2⟩ := J₂.high δ d1
    obtain ⟨η', k1', k2'⟩ := hE (r / 2) (half_lt_self X.C.pos)
    obtain ⟨m, hm⟩ : ∃ m, m = min (min η η') 1 / 2 := ⟨_, rfl⟩
    have m0 : 0 < min (min η η') 1 := lt_min (lt_min k1 k1') one_pos
    have m1 := min_le_right (min η η') 1
    have m2 := (min_le_left (min η η') 1).trans (min_le_left _ _)
    have m3 := (min_le_left (min η η') 1).trans (min_le_right _ _)
    have hu : 1 - m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := k2 _ hu (by linarith)
    have h2 := k2' _ hu (by linarith)
    have hφ := J.lf.mem _ hu
    have h3 : (T₂ (χ (φ (1 - m)))).im = (χ (φ (1 - m))).im := by rw [hn' _ (c.maps hφ)]; simp
    have h4 : (T₂ (χ (φ (1 - m)))).im < δ := h1
    rw [h3] at h4
    exact lt_asymm h2 (d2 _ hφ h4)
  refine ⟨⟨i, j, T₂, T₂', L, N⟩, rfl, rfl, hT, J₂, fun u => χ (φ u), J₂.lf.cont, fun u hu =>
      ⟨J₂.lf.mem u hu, J₂.lf.eq u hu⟩, lowS_tendsto J₂.lf.mem J₂.low, ?_⟩
  exact lowE_tendsto (φ := fun u => T₂ (χ (φ u))) (fun u hu => L.m (J₂.lf.mem u hu)) J₂.high

end MLC.WeightInj
