/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOC
public import LeanPool.MandelbrotLocalConnectivity.DhC
public import LeanPool.MandelbrotLocalConnectivity.DhF

/-!
# Package G of `Bounds-blueprint.md`, second part: a uniform straightening near one parameter

`DL-frame.md`, 2.1. Let `τ` be the tuning map of a small copy of period `n`, and `x₀ ≠ 1/4`.
* `green_eq`: the straightenings of two model maps that agree near infinity have the same Green
  function there;
* `green_low`: so the straightenings of the maps near a given one have one lower bound of the
  Green function outside the unit disk;
* `local_copy`: **for all `x` near `x₀`, a map `Φ ∘ h⁻¹`, `h` a `K`-quasiconformal homeomorphism
  of the plane and `Φ` holomorphic and injective, takes `{G_x < δ}` into a given neighbourhood of
  `K_n(τ x₀)`, and `K(f_x)` to `K_n(τ x)`,
  and conjugates `f_x` to the `n`-th iterate**, with one `K` and one `δ`.
No Beltrami coefficient depends on the parameter in a continuous way here; only the constants are
uniform.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Wd
open MLC.FinOrb MLC.Str MLC.TnE MLC.Dh NoWanderingDomains
open MLC.HC (QL Kf Cls Hyb)
open MLC.Tun (Po Co Tuned Kn HRes q4)
open MLC.LitRen (SameOrb)

/-! ## 1. Growth at infinity -/

/-- a homeomorphism of the plane that is holomorphic near infinity does not shrink much -/
lemma far_low {D : ℂ ≃ₜ ℂ} {S : ℝ} (hd : ∀ z : ℂ, S < ‖z‖ → DifferentiableAt ℂ D z) :
    ∃ C > 0, ∃ S', ∀ z : ℂ, S' < ‖z‖ → ‖z‖ ≤ C * ‖D z‖ :=
  by
  have hinf : Tendsto D (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact D.isClosedEmbedding.tendsto_cocompact
  set g : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (D ζ⁻¹)⁻¹ with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hgz : ∀ {ζ : ℂ}, ζ ≠ 0 → g ζ = (D ζ⁻¹)⁻¹ := fun h => by simp [hg, h]
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝 0) :=
    by
    have h1 : Tendsto (fun ζ : ℂ => (D ζ⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (hinf.comp tendsto_inv₀_nhdsNE_zero)
    exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hgz hζ).symm)
  have hgc : ContinuousAt g 0 := by rw [continuousAt_iff_punctured_nhds, hg0]; exact hgt
  have hda : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g ζ :=
    by
    have h1 : ∀ᶠ z in Bornology.cobounded ℂ, S < ‖z‖ ∧ D z ≠ 0 :=
      ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop S).and
        (hinf.eventually (Bornology.eventually_ne_cobounded (0 : ℂ)))
    filter_upwards [(tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually h1,
      self_mem_nhdsWithin] with ζ h2 hζ
    have hz : ζ ≠ 0 := hζ
    exact
      (((hd _ h2.1).comp ζ (differentiableAt_inv hz)).inv h2.2).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ne.mem_nhds hz] with u hu using hgz hu)
  have hg1 : DifferentiableAt ℂ g 0 :=
    (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hda
        hgc).differentiableAt
  obtain ⟨C, hC, h1⟩ := (hg1.hasDerivAt.isBigO_sub).exists_pos
  obtain ⟨ε, ε0, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1.bound
  obtain ⟨S₂, -, h3⟩ :=
    (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (hinf.eventually (Bornology.eventually_ne_cobounded (0 : ℂ)))
  refine ⟨C, hC, max ε⁻¹ S₂, fun z hz => ?_⟩
  have e1 := (le_max_left _ _).trans_lt hz
  have e2 := (le_max_right _ _).trans_lt hz
  have h0 : 0 < ‖z‖ := (inv_pos.2 ε0).trans e1
  have h4 := h2 z⁻¹ (by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ ε0 e1)
  rw [hg0, sub_zero, sub_zero, hgz (inv_ne_zero (norm_pos_iff.1 h0)), inv_inv, norm_inv,
    norm_inv] at h4
  have h5 : 0 < ‖D z‖ := norm_pos_iff.2 (h3 (show S₂ ≤ ‖z‖ from e2.le))
  rw [← div_eq_mul_inv, le_div_iff₀ h0, inv_mul_le_iff₀ h5] at h4
  linarith

/-- and does not grow much -/
lemma far_high {D : ℂ ≃ₜ ℂ} {S : ℝ} (hd : ∀ z : ℂ, S < ‖z‖ → DifferentiableAt ℂ D z) :
    ∃ C > 0, ∃ S', ∀ z : ℂ, S' < ‖z‖ → ‖D z‖ ≤ C * ‖z‖ :=
  by
  have hO : IsOpen {z : ℂ | S < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hinf : ∀ E : ℂ ≃ₜ ℂ, Tendsto E (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    fun E => by
      rw [Metric.cobounded_eq_cocompact]
      exact E.isClosedEmbedding.tendsto_cocompact
  obtain ⟨S₁, -, h1⟩ :=
    (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      ((hinf D.symm).eventually
        ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop S))
  obtain ⟨C, hC, S₂, h2⟩ :=
    far_low (D := D.symm) (S := S₁) fun w hw =>
      by
      have hz : S < ‖D.symm w‖ := h1 (show S₁ ≤ ‖w‖ from hw.le)
      refine
        (HasDerivAt.of_local_left_inverse (f := D) (f' := deriv D (D.symm w))
            D.symm.continuous.continuousAt (hd _ hz).hasDerivAt ?_
            (Eventually.of_forall D.apply_symm_apply)).differentiableAt
      exact
        Koebe.deriv_ne_zero_of_injOn hO (fun z hz => (hd z hz).differentiableWithinAt)
          D.injective.injOn hz
  obtain ⟨S₃, -, h3⟩ :=
    (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      ((hinf D).eventually ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop S₂))
  refine ⟨C, hC, S₃, fun z hz => ?_⟩
  have := h2 (D z) (h3 (show S₃ ≤ ‖z‖ from hz.le))
  rwa [D.symm_apply_apply] at this

/-! ## 2. The Green function of a model map -/

lemma green_le {H H' : ℂ ≃ₜ ℂ} {x x' : ℂ} {r : ℝ} {Q : ℂ → ℂ} (hm : ∀ z : ℂ, r < ‖z‖ → r < ‖Q z‖)
    (he : ∀ z : ℂ, r < ‖z‖ → Tendsto (fun j : ℕ => Q^[j] z) atTop (Bornology.cobounded ℂ))
    (hd : ∀ z : ℂ, r < ‖z‖ → DifferentiableAt ℂ H z) (hd' : ∀ z : ℂ, r < ‖z‖ → DifferentiableAt ℂ
        H' z) (hc : ∀ z : ℂ, r < ‖z‖ → H (Q z) = f x (H z)) (hc' : ∀ z : ℂ, r < ‖z‖ → H' (Q z) =
        f x' (H' z)) {u : ℂ} (hu : r < ‖u‖) :
    Gr x' (H' u) ≤ Gr x (H u) := by
  obtain ⟨C, hC, S, h1⟩ := far_low hd
  obtain ⟨C', hC', S', h2⟩ := far_high hd'
  have horb : ∀ j, r < ‖Q^[j] u‖ := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih => rw [Function.iterate_succ_apply']; exact hm _ ih
  have hit : ∀ j, Gr x (H (Q^[j] u)) = 2 ^ j * Gr x (H u) ∧ Gr x' (H' (Q^[j] u)) =
      2 ^ j * Gr x' (H' u) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hc _ (horb j), hc' _ (horb j), Gr_f, Gr_f,
        ih.1, ih.2, pow_succ]; constructor <;> ring
  set B : ℝ := Real.log (max 1 (C' * C)) + Real.log (1 + ‖x‖) + Real.log (1 + ‖x'‖) with hB
  have key : ∀ z : ℂ, S < ‖z‖ → S' < ‖z‖ → Gr x' (H' z) ≤ Gr x (H z) + B := fun z hz hz' => by
    have e1 : max 1 ‖H' z‖ ≤ max 1 (C' * C) * max 1 ‖H z‖ := by
      have a1 := le_max_left 1 (C' * C); have a2 := le_max_right 1 (C' * C)
      have b1 := le_max_left 1 ‖H z‖; have b2 := le_max_right 1 ‖H z‖
      refine max_le (by nlinarith) ?_
      calc ‖H' z‖ ≤ C' * ‖z‖ := h2 z hz'
        _ ≤ C' * (C * ‖H z‖) := mul_le_mul_of_nonneg_left (h1 z hz) hC'.le
        _ = C' * C * ‖H z‖ := by ring
        _ ≤ _ := by gcongr
    have p1 : (0 : ℝ) < max 1 ‖H z‖ := one_pos.trans_le (le_max_left _ _)
    have p2 : (0 : ℝ) < max 1 (C' * C) := one_pos.trans_le (le_max_left _ _)
    have e2 := Real.log_le_log (one_pos.trans_le (le_max_left _ _)) e1
    rw [Real.log_mul p2.ne' p1.ne'] at e2
    have e3 := Gr_le x' (H' z)
    have e4 := CoverFacts.Lp_le x (H z)
    unfold FinOrb.Lp at e3 e4
    linarith
  have h3 : ∀ᶠ j : ℕ in atTop, Gr x' (H' u) ≤ Gr x (H u) + B / 2 ^ j := by
    have h4 := (tendsto_norm_cobounded_atTop (E := ℂ)).comp (he u hu)
    filter_upwards [h4.eventually_gt_atTop S, h4.eventually_gt_atTop S'] with j a1 a2
    have h5 := key _ a1 a2
    rw [(hit j).1, (hit j).2] at h5
    have p : (0 : ℝ) < 2 ^ j := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ p]; linarith
  refine ge_of_tendsto (x := atTop) (f := fun j : ℕ => Gr x (H u) + B / 2 ^ j) ?_ h3
  have h6 : Tendsto (fun j : ℕ => B / (2 : ℝ) ^ j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa using h6.const_add (Gr x (H u))

/-- **the Green function is bounded below outside the unit disk** -/
lemma green_low {H : ℂ ≃ₜ ℂ} {x : ℂ} {r : ℝ} {Q : ℂ → ℂ} (hr : r < 1)
    (hm : ∀ z : ℂ, r < ‖z‖ → r < ‖Q z‖)
    (he : ∀ z : ℂ, r < ‖z‖ → Tendsto (fun j : ℕ => Q^[j] z) atTop (Bornology.cobounded ℂ))
    (hc : ∀ z : ℂ, r < ‖z‖ → H (Q z) = f x (H z)) :
    ∃ δ > 0, ∀ u : ℂ, 1 ≤ ‖u‖ → δ ≤ Gr x (H u) :=
  by
  have hinf : ∀ E : ℂ ≃ₜ ℂ, Tendsto E (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    fun E => by
      rw [Metric.cobounded_eq_cocompact]
      exact E.isClosedEmbedding.tendsto_cocompact
  obtain ⟨R₁, h1⟩ := LitRen.Gr_far x
  obtain ⟨S₁, -, h2⟩ :=
    (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      ((hinf H).eventually ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop R₁))
  have hpos : ∀ u : ℂ, r < ‖u‖ → 0 < Gr x (H u) := fun u hu =>
    by
    have horb : ∀ j, r < ‖Q^[j] u‖ ∧ Gr x (H (Q^[j] u)) = 2 ^ j * Gr x (H u) := fun j => by
      induction j with
      | zero => simpa using hu
      | succ j ih =>
        rw [Function.iterate_succ_apply', hc _ ih.1, Gr_f, ih.2, pow_succ]
        exact ⟨hm _ ih.1, by ring⟩
    obtain ⟨j, hj⟩ :=
      (((tendsto_norm_cobounded_atTop (E := ℂ)).comp (he u hu)).eventually_ge_atTop
          S₁).exists
    have h3 := h1 _ (h2 hj)
    rw [(horb j).2] at h3
    have p : (0 : ℝ) < 2 ^ j := by positivity
    by_contra! h; nlinarith
  have hK : IsCompact (closedBall (0 : ℂ) S₁ ∩ (ball 0 1)ᶜ) :=
    (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hcont : Continuous fun u => Gr x (H u) := (Delay.Gr_continuous x).comp H.continuous
  rcases (closedBall (0 : ℂ) S₁ ∩ (ball 0 1)ᶜ).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun u hu => h1 _ (h2 (show S₁ ≤ ‖u‖ from ?_))⟩
    by_contra! h
    exact
      (h0 ▸
          (⟨mem_closedBall_zero_iff.2 h.le, fun h' => by
              rw [mem_ball_zero_iff] at h'
              linarith⟩ :
            u ∈ closedBall (0 : ℂ) S₁ ∩ (ball 0 1)ᶜ) :
        u ∈ (∅ : Set ℂ))
  obtain ⟨a, ha, ha'⟩ := hK.exists_isMinOn h0 hcont.continuousOn
  have ha1 : 1 ≤ ‖a‖ := not_lt.1 (mt mem_ball_zero_iff.2 ha.2)
  refine ⟨min 1 (Gr x (H a)), lt_min one_pos (hpos a (by linarith)), fun u hu => ?_⟩
  by_cases h : S₁ ≤ ‖u‖
  · exact (min_le_left _ _).trans (h1 _ (h2 h))
  · exact
      (min_le_right _ _).trans
        (ha'
          ⟨mem_closedBall_zero_iff.2 (not_le.1 h).le, fun h' => by
            rw [mem_ball_zero_iff] at h'; linarith⟩)

/-! ## 3. The straightening of one map -/

/-- `Dh.cj_of` with the constant -/
lemma cj_k {p : ℂ → ℂ} {R ρ s KL : ℝ} {L : ℂ ≃ₜ ℂ} {O : Set ℂ} (P : Pair p R ρ)
    (hs0 : 0 < s) (hs : (1 + ρ) / 2 ≤ s ^ 2) (hsR : s < R) (hM : Mod L (p '' ball 0 s) O)
    (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) (hK : IsQCGeometric L KL) (h0 : p 0 ∈ Kp p) :
    ∃ (H : ℂ ≃ₜ ℂ) (y : ℂ),
      y ∈ M ∧
        Cj p ρ ((1 + (KL - 1) / (KL + 1)) / (1 - (KL - 1) / (KL + 1))) H y ∧
          Hl p H ∧ (∀ z, H (Qm L z) = f y (H z)) ∧ DifferentiableOn ℂ H O :=
  by
  have hKA := kp_eq P hs0 (by linarith [P.lt_one]) hsR hL
  obtain ⟨H, y, hqc, -, hdyn, hz, hhol⟩ := straightenO hM hK
  have him := hM.image_K hdyn
  rw [← hKA] at him
  have hz0 : L.symm 0 = p 0 := by rw [Homeomorph.symm_apply_eq]; exact (hL 0
    (by rw [norm_zero]; exact hs0)).symm
  rw [hz0] at hz
  refine ⟨H, y, ?_, ⟨hqc, hz, fun w hw => ?_, him⟩, ?_, hdyn, ?_⟩
  · have h1 := mem_image_of_mem H h0
    rw [him, hz] at h1; exact h1
  · rw [← hdyn, Qm, hL w (lt_of_pow_lt_pow_left₀ 2 hs0.le (hw.trans_le hs))]
  · rw [Hl, hKA]; exact hhol.mono fun z h1 h2 => h1 (.inl h2)
  · exact hol_on hqc hM.openO (hhol.mono fun z h1 h2 => dz_hol (h1 (.inr h2)))

/-- the conjugacy in the coordinate, with the point `β` -/
theorem dat_cj {n : ℕ} {t t' : ℝ} {r c : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r)
    (hr : c ≠ r) {ψ φ χ p : ℂ → ℂ} {W X : Set ℂ} {R ρ K : ℝ}
    (S : TnE.Co (f c)^[n] ψ φ χ p W X R ρ) {x : M} (hC : Cls x (f c)^[n] W) {h : ℂ ≃ₜ ℂ}
    (C : Cj p ρ K h x) (hd : ∀ w : ℂ, ‖w‖ < 1 → h (w ^ 2) = f x (h (p w))) :
    ∃ β, Lev.Dat Btt.Rb c n x W X W (fun z => h (χ z)) β :=
  by
  have hn := Tn.npos P
  obtain ⟨y, y', α, U', W', e, β, Z⟩ := Tn.exists_zero P hc hr
  obtain ⟨U, D⟩ := Z.D
  have hy : Pseudo.Lands Btt.Rb c t y := D.crit.land
  obtain ⟨A, V', h1, h2, h3, h4, h5, h6, -, -, h7, h8⟩ := Tn.resOff_beta P hc hr hy rfl
  have hK : Kf (f c)^[n] A = Kf (f c)^[n] W := by rw [← h4, Tn.kn_of hn S.ql hC.1 hC.2.1]
  have hWX : W ⊆ X := S.ql.subset
  have hχi : InjOn χ X := fun a ha b hb e => by rw [← S.right a ha, ← S.right b hb, e]
  have cc : ContinuousOn (fun z => h (χ z)) W :=
    h.continuous.comp_continuousOn (S.dχ.continuousOn.mono hWX)
  have ci : InjOn (fun z => h (χ z)) W := fun a ha b hb e =>
    hχi (hWX ha) (hWX hb) (h.injective e)
  have cj : ∀ z ∈ W, (f c)^[n] z ∈ W → h (χ ((f c)^[n] z)) = f x (h (χ z)) := fun z hz _ =>
    by
    rw [← S.src.image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [S.dyn w hw, S.left _ (HC.sq_mem_ball hw), S.eq w hw, hd w (mem_ball_zero_iff.1 hw)]
  have im : (fun z => h (χ z)) '' Kf (f c)^[n] W = Prim.fill (x : ℂ) := by
    rw [← image_image h, S.kf.1, C.img]; rfl
  have hWo : IsOpen W := S.ql.isOpen
  have hKW : Kf (f c)^[n] W ⊆ W := fun z hz => hz 0
  obtain ⟨m, hm⟩ := P.per
  rw [hK] at h5
  refine
    ⟨_, Lit.topQL S.ql, hC.1, hC.2.1, hWo, hKW, cc, ci, cj, im, h5, h6, ?_,
      fun i hi j hj hij z hz => ?_⟩
  · exact
      Tn.ray_conj hn (Lit.topQL S.ql) hC.1 hWo hKW cc ci cj im (θ := 2 ^ (n - 1) * t) (m :=
        2 ^ (n - 1) * m) (by push_cast; linear_combination (2 : ℝ) ^ (n - 1) * hm) h5
        ((Tn.hyps.dyn hc.1).ld_iter hy (n - 1))
  · rw [← hK] at hz
    by_cases hs : SameOrb t t'
    · have B := h8 hs
      rcases lt_or_gt_of_ne hij with h | h
      · exact B.meet i j h hj z hz
      · exact (B.meet j i h hi z hz.symm).symm
    · have D := h7 hs
      rcases lt_or_gt_of_ne hij with h | h
      · exact (disjoint_left.1 (D i j h hj) hz.1 hz.2).elim
      · exact (disjoint_left.1 (D j i h hi) hz.2 hz.1).elim

/-- the coordinate and back -/
lemma back {g ψ φ χ p : ℂ → ℂ} {W X : Set ℂ} {R ρ : ℝ} (S : TnE.Co g ψ φ χ p W X R ρ)
    (h : ℂ ≃ₜ ℂ) {A : Set ℂ} (hA : A ⊆ X) : φ '' (h ⁻¹' ((fun z => h (χ z)) '' A)) = A :=
  by
  ext z; constructor
  · rintro ⟨u, ⟨z, hz, e⟩, rfl⟩; rw [← h.injective e, S.right z (hA hz)]; exact hz
  · exact fun hz => ⟨χ z, ⟨z, hz, rfl⟩, S.right z (hA hz)⟩

/-- `Tn.hdat_img` for topological data -/
lemma dat_img {c : ℂ} {x y : M} {n q : ℕ} {U V N U' V' N₂ : Set ℂ} {ψ φ : ℂ → ℂ} {β β' : ℂ}
    (hn : 0 < n) (hq : 2 ≤ q) (A : Lev.Dat Btt.Rb c n x U V N ψ β)
    (B : Lev.Dat Btt.Rb x q y U' V' N₂ φ β') :
    Kn c (n * q) ⊆ Kf (f c)^[n] U ∧ ψ '' Kn c (n * q) = Kn x q :=
  by
  obtain ⟨W, W', N₃, γ, D, h1, h2, h3, h4, h5⟩ := Tn.dat_comp hn hq x.property y.property A B
  have hp : 0 < n * q := Nat.mul_pos hn (by omega)
  have e : Kn c (n * q) = Kf (f c)^[n * q] W :=
    Tn.kn_of hp (LitRen.ql_of_top Tn.hyps.riem hp D.ql) D.zero D.conn
  have e' : Kn x q = Kf (f x)^[q] U' :=
    Tn.kn_of (by omega) (LitRen.ql_of_top Tn.hyps.riem (by omega) B.ql) B.zero B.conn
  rw [e, e']
  refine ⟨h3, Subset.antisymm h4.image_subset fun w hw => ?_⟩
  have h6 : φ w ∈ (φ ∘ ψ) '' Kf (f c)^[n * q] W :=
    by rw [D.img, ← B.img]; exact mem_image_of_mem _ hw
  obtain ⟨z, hz, hz'⟩ := h6
  exact ⟨z, hz, B.inj (B.sub (h4 hz)) (B.sub hw) hz'⟩

/-! ## 4. The uniform copy -/

/--
`Φ ∘ h⁻¹` is a copy of `{G_x < δ}` around the little filled Julia set `K_n(c)`, in `Z`; `h` is
`K`-quasiconformal, `Φ` is holomorphic
-/
structure Cpy (c : ℂ) (n : ℕ) (x : ℂ) (K δ : ℝ) (Z : Set ℂ) (h : ℂ ≃ₜ ℂ) (Φ : ℂ → ℂ) :
    Prop where
  qc : IsQCGeometric h K
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (ball 0 1)
  near : ∀ u, Gr x (h u) < δ → u ∈ ball (0 : ℂ) 1
  maps : ∀ u, Gr x (h u) < δ → Φ u ∈ Z
  dyn : ∀ u, Gr x (h u) < δ → ∃ u', h u' = f x (h u) ∧ Φ u' = (f c)^[n] (Φ u)
  top : Φ '' (h ⁻¹' {z | Gr x z = 0}) = Kn c n
  kn :
    ∀ q,
      2 ≤ q →
        ∀ (y : M) U V N ψ β,
          Lev.Dat Btt.Rb x q y U V N ψ β → Φ '' (h ⁻¹' Kn x q) = Kn c (n * q)

/-- **the maps near one map have such copies with one `K` and one `δ`** -/
theorem local_copy {n : ℕ} {t t' : ℝ} {r : ℂ} {τ : M → M} (P : Po n t t' r)
    (T : Tuned n t t' r τ) {x₀ : M} (hx₀ : x₀ ≠ q4) {N₀ : Set ℂ} (hN₀ : IsOpen N₀)
    (hK₀ : Kn (τ x₀ : M) n ⊆ N₀) :
    ∃ K δ Z,
      0 < δ ∧ IsCompact Z ∧ Z ⊆ N₀ ∧ ∀ᶠ x : M in 𝓝 x₀, ∃ h Φ, Cpy (τ x : M) n x K δ Z h Φ :=
  by
  have hn := Tn.npos P
  have hco : ∀ x : M, ((τ x : M) : ℂ) ∈ Co n t t' r := fun x => by
    rw [← T.img]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have hne : ∀ x : M, x ≠ q4 → ((τ x : M) : ℂ) ≠ r := fun x hx e =>
    hx
      (T.inj (Subtype.ext (e.trans T.root.symm)))
        -- a restriction of the base map in `N₀`
  obtain ⟨U₀, V₀, hQ₀, hC₀⟩ := T.cls x₀ (.inl hx₀)
  have hk₀ := Tn.kn_of hn hQ₀ hC₀.1 hC₀.2.1
  obtain ⟨A, V₁, hA, hAs, -⟩ := hQ₀.deep hC₀.1 hN₀ (by rwa [← hk₀])
  have hAU : A ⊆ U₀ := fun z hz => (hAs (subset_closure hz)).2
  have hkA : Kn (τ x₀ : M) n = Kf (f (τ x₀ : M))^[n] A := by rw [hk₀]; exact (McM.mcm511 _ _ _ _ _
      hQ₀ hA hAU).symm
  obtain
    ⟨φ, χ, p, c₀, a, R, ρ, Z, N, hφ, c1, c3, c4, ha, ha1, Pp, hZ, hZp, h0Z, hZA, hN, hKN,
      hNZ, hfr⟩ :=
    frame hA
  have hR := Pp.one_lt
  have hρ := Pp.lt_one
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  set s := (1 + R) / 2 with hs
  have s1 : 1 < s := by linarith
  have s2 : 1 < s ^ 2 := by nlinarith
  have sR : s < R := by linarith
  have r1 : ρ < ρ₁ := by linarith
  have r2 : ρ₁ < 1 := by
    linarith
      -- the model of the base pair and its straightening
  obtain ⟨L, KL, hKL, hM, hL, -⟩ := model Pp r1 (by linarith) (by linarith) sR
  obtain ⟨H₀, y₀, hq₀, -, hd₀, -, hh₀⟩ := straightenO hM hKL
  have hh₀' := hol_on hq₀ hM.openO (hh₀.mono fun z h1 h2 => dz_hol (h1 (.inr h2)))
  obtain ⟨δ, hδ, hlow⟩ :=
    green_low (H := H₀) (x := y₀) (Q := Qm L) r2 (fun z hz => hM.maps hz)
      (fun z hz => hM.esc z hz) fun z _ => hd₀ z
  obtain ⟨d₀, hd0, htub⟩ := tubing Pp r1 r2 s1 sR
  obtain ⟨ε, hε, Λ, hΛ, hfr⟩ := hfr (d₀ / 2) (half_pos hd0)
  set K₁ := KL * ((1 + 1 / 2) / (1 - 1 / 2)) with hK₁
  refine
    ⟨(1 + (K₁ - 1) / (K₁ + 1)) / (1 - (K₁ - 1) / (K₁ + 1)), δ / 2, Z, half_pos hδ, hZ,
      fun z hz => (hAs (subset_closure (hZA hz))).1, ?_⟩
      -- the maps near the base map
  have hcont : Continuous fun x : M => ((τ x : M) : ℂ) := continuous_subtypeVal.comp T.cont
  have ev1 : ∀ᶠ x : M in 𝓝 x₀, Kn (τ x : M) n ⊆ N :=
    (tendsto_nhdsWithin_iff.2 ⟨hcont.tendsto x₀, .of_forall hco⟩ :
          Tendsto (fun x : M => ((τ x : M) : ℂ)) (𝓝 x₀)
            (𝓝[Co n t t' r] (τ x₀ : M))).eventually
      (Tn.semi n t t' r P _ (hco x₀) (hne x₀ hx₀) N hN (by rw [hkA]; exact hKN))
  have ev2 : ∀ᶠ x : M in 𝓝 x₀, ∀ z ∈ Z, ‖(f (τ x : M))^[n] z - (f (τ x₀ : M))^[n] z‖ ≤ ε :=
    HC.tube hZ (P := fun (x : M) z => ‖(f (τ x : M))^[n] z - (f (τ x₀ : M))^[n] z‖ ≤ ε)
      fun z _ =>
      by
      have h1 :
        Continuous fun q : M × ℂ => ‖(f (τ q.1 : M))^[n] q.2 - (f (τ x₀ : M))^[n] q.2‖ :=
        (((Tn.joint n).comp ((hcont.comp continuous_fst).prodMk continuous_snd)).sub
            ((Pseudo.f_iter_diff _ n).continuous.comp continuous_snd)).norm
      have h2 :=
        (h1.tendsto (x₀, z)).eventually
          (ge_mem_nhds
            (show ‖(f (τ x₀ : M))^[n] z - (f (τ x₀ : M))^[n] z‖ < ε by
              rwa [sub_self, norm_zero]))
      rwa [nhds_prod_eq] at h2
  filter_upwards [ev1, ev2, isOpen_ne.mem_nhds hx₀] with x e1 e2 hx
  set c : ℂ := ((τ x : M) : ℂ) with hcd
  obtain ⟨U, V, hQ, hC⟩ := T.cls x (.inl hx)
  have hk := Tn.kn_of hn hQ hC.1 hC.2.1
  have hCl : Cl (f (τ x₀ : M))^[n] (f c)^[n] A Z ε :=
    ⟨(Pseudo.f_iter_diff c n).differentiableOn, deriv_ql hQ, e2⟩
  obtain ⟨v, v', q, q', ⟨n1, -⟩, ⟨n2, -⟩, ⟨n3, -⟩, -, n5, -⟩ :=
    hfr _ _ hCl hCl 0 fun z _ => by simp
  have S := n1.co ha hφ c1 c3 fun z hz => (c4 z hz).2
  set W := Nr.W φ q a v with hW
  have horb : ∀ k, ((f c)^[n])^[k] 0 ∈ Kf (f c)^[n] U := fun k => by
    induction k with
    | zero => exact hC.1
    | succ k ih => rw [Function.iterate_succ_apply']; exact HC.Kf_maps ih
  have hk0 : (0 : ℂ) ∈ Kf (f c)^[n] W := fun k => n2 (e1 (by rw [hk]; exact horb k))
  have hKK : Kf (f c)^[n] U = Kf (f c)^[n] W :=
    McL.mcM71 n c _ _ _ _ hn hQ S.ql hC.1 hC.2.1 hk0
  have hCW : Cls x (f c)^[n] W := by
    unfold Cls at hC ⊢
    rwa [← hKK]
      -- the tubing and the model
  obtain ⟨h₀, b, t1, t2, t3, t4⟩ :=
    htub p q Pp.diff n1.pair.diff (fun w _ => by simp [hd0.le])
      (fun w hw => (n5 w hw).1.trans (by linarith)) (d₀ / 2) (half_pos hd0) (by linarith)
      fun w hw => (n5 w hw).1
  have t2' : b.normInf ≤ 1 / 2 := t2.trans_eq (by field_simp)
  have hg₀ := geo_le t1 t2' (by norm_num)
  obtain ⟨m1, m2, -⟩ :=
    model_push n1.pair r1 sR hM hL hg₀ (fun w hw => t3 w (mem_ball_zero_iff.2 hw)) t4
  have m3 : IsQCGeometric (h₀.symm.trans L) K₁ := hKL.comp (symm_geometric hg₀)
  obtain ⟨h, y, hy, C, Lh, hdy, hol⟩ :=
    cj_k n1.pair (by linarith) (by linarith) sR m1 m2 m3 (S.zero hk0)
  obtain rfl : y = x :=
    strUnique _ _ _ ⟨y, hy⟩ x S.ql (S.cls hk0 hy C Lh) hCW |> congrArg Subtype.val
  have hid : ∀ z : ℂ, ρ₁ < ‖z‖ → h₀.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq]; exact (t4 z hz.le).symm
  have hO : IsOpen {z : ℂ | ρ₁ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have near : ∀ u, Gr x (h u) < δ → ‖u‖ < 1 := fun u hu =>
    by
    by_contra! h1
    have h2 :=
      green_le (H := h) (H' := H₀) (x := x) (x' := y₀) (Q := Qm L) (r := ρ₁)
        (fun z hz => hM.maps hz) (fun z hz => hM.esc z hz)
        (fun z hz => hol.differentiableAt (hO.mem_nhds hz))
        (fun z hz => hh₀'.differentiableAt (hO.mem_nhds hz))
        (fun z hz => by rw [← hdy, Qm, Qm, Homeomorph.trans_apply, hid z hz])
        (fun z _ => hd₀ z) (u := u) (by linarith)
    linarith [hlow u h1]
      -- the dynamics
  have step :
    ∀ u, Gr x (h u) < δ / 2 → ∃ w : ℂ, ‖w‖ < 1 ∧ u = q w ∧ h (w ^ 2) = f x (h u) :=
    fun u hu =>
    by
    have h1 := near (Qm (h₀.symm.trans L) u) (by rw [hdy, Gr_f]; linarith)
    rw [Qm, norm_pow] at h1
    have h2 : ‖h₀.symm.trans L u‖ < 1 :=
      lt_of_pow_lt_pow_left₀ 2 one_pos.le (by simpa using h1)
    exact ⟨_, h2, (h₀.symm.trans L).injective (m2 _ (h2.trans s1)).symm, by rw [← hdy]; rfl⟩
  obtain ⟨β, hD⟩ :=
    dat_cj P (hco x) (hne x hx) S hCW C fun w hw => by rw [← hdy, Qm, m2 w (hw.trans s1)]
  have hWX := S.ql.subset
  refine
    ⟨h, _, C.qc, S.tgt.diff, S.tgt.inj, fun u hu =>
      mem_ball_zero_iff.2 (near u (by linarith)), fun u hu => ?_, fun u hu => ?_, ?_,
      fun k hk2 y U V N ψ β B => ?_⟩
  · obtain ⟨w, w1, rfl, -⟩ := step u hu
    exact n3 ⟨w, mem_ball_zero_iff.2 w1, rfl⟩
  · obtain ⟨w, w1, rfl, w3⟩ := step u hu
    have hw := mem_ball_zero_iff.2 w1
    refine ⟨w ^ 2, w3, ?_⟩
    rw [S.φp hw, S.dyn w hw]
  · rw [hk, hKK, ← Tn.fill_eq, ← hD.img]
    exact back S h fun z hz => hWX (hz 0)
  · obtain ⟨i1, i2⟩ := dat_img hn hk2 hD B
    rw [← i2]
    exact back S h fun z hz => hWX (i1 hz 0)

end MLC.Wd
