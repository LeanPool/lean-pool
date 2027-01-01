/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyC
public import LeanPool.MandelbrotLocalConnectivity.LyB4

/-! # Boundary parameters, III: the direction

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P7a (revised).
* `Fam.lim`: along an ultrafilter `(I j - id) / d j → α` and `(G j - g) / d j → v`, and `v = α ∘ g
  - g' α`;
* `cls_inj`: a quadratic-like map has one class;
* `direction`: the direction `e` of a slice, `e = α ∘ g - g' α` outside the filled Julia set, with
  `α ≠ 0` of linear growth.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Str MLC.Lit NoWanderingDomains

variable {g : ℂ → ℂ} {K A U₀ U₁ : Set ℂ} {G I : ℕ → ℂ → ℂ} {d : ℕ → ℝ}

lemma cderiv2 {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ g 0) (hF' : Nrm F)
    (hg' : Nrm g) (c : ℂ) :
    deriv (fun z => (F z - g z) / c) 0 = 0 ∧ deriv (deriv fun z => (F z - g z) / c) 0 = 0 :=
  by
  have h1 : deriv (fun z => (F z - g z) / c) =ᶠ[𝓝 0] fun z => (deriv F z - deriv g z) / c :=
    by
    filter_upwards [hF.eventually_analyticAt, hg.eventually_analyticAt] with z a b
    exact
      ((a.differentiableAt.hasDerivAt.sub b.differentiableAt.hasDerivAt).div_const c).deriv
  refine ⟨by rw [h1.self_of_nhds]; simp [hF'.deriv.deriv, hg'.deriv.deriv], ?_⟩
  rw [h1.deriv_eq]
  have h2 :=
    (hF.deriv.differentiableAt.hasDerivAt.sub
          hg.deriv.differentiableAt.hasDerivAt).div_const
      c
  rw [nrm_two hF hF', nrm_two hg hg', sub_self, zero_div] at h2
  exact h2.deriv

/-- **the limits** -/
theorem Fam.lim (S : Fam g K A U₀ U₁ G I d) (hG : ∀ j, Nrm (G j)) (hg : Nrm g) :
    ∃ α v : ℂ → ℂ, DifferentiableOn ℂ α Kᶜ ∧ DifferentiableOn ℂ v A ∧ (∃ C : ℝ, ∀ᶠ z in cocompact
        ℂ, ‖α z‖ ≤ C * ‖z‖) ∧ (∃ z ∉ K, α z ≠ 0) ∧
      (∀ z ∈ A, z ∉ K → v z = α (g z) - deriv g z * α z) ∧ deriv v 0 = 0 ∧ deriv (deriv v) 0 =
          0 := by
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ with h𝒰
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hKo := S.compK.isClosed.isOpen_compl
  have hAU : A ⊆ U₁ := subset_closure.trans S.AU
  have hAU₀ : A ⊆ U₀ := hAU.trans S.sub
  have h0A : (0 : ℂ) ∈ A := S.KA S.zero
  have hdn : ∀ j, ‖(d j : ℂ)‖ = d j := fun j => by rw [norm_real, Real.norm_of_nonneg (S.d0 j).le]
  have hd0 : ∀ j, (d j : ℂ) ≠ 0 := fun j => by exact_mod_cast (S.d0 j).ne'
  obtain ⟨r, hr, hout⟩ := S.out
  obtain ⟨A', C₃, hA'o, hA', hAU', hv⟩ := S.v_bd
  -- the limits exist
  obtain ⟨α, hα, hαl⟩ := Ident.montel (𝒰 := 𝒰) hKo (F := fun j z => (I j z - z) / d j)
      fun x hx => by
    obtain ⟨C, hC⟩ := S.lb x hx
    obtain ⟨p, hp, q, hq, h1⟩ := eventually_prod_iff.1 hC
    obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem hq (hKo.mem_nhds hx))
    refine ⟨ρ, hρ, C, (hp.filter_mono hU).mono fun j hj => ⟨(((S.Id j).mono fun w hw => (h2
        hw).2).sub differentiableOn_id).div_const _, fun w hw => ?_⟩⟩
    rw [norm_div, hdn, div_le_iff₀ (S.d0 j)]; exact h1 hj (h2 hw).1
  obtain ⟨v, hvd, hvl⟩ := Ident.montel (𝒰 := 𝒰) S.openA (F := fun j z => (G j z - g z) / d j)
      fun x hx => by
    obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.1 S.openA x hx
    refine ⟨ρ, hρ, C₃, (hv.filter_mono hU).mono fun j hj => ⟨(((S.Gd j).sub S.gd).mono (h2.trans
        hAU₀)).div_const _, fun w hw => ?_⟩⟩
    rw [norm_div, hdn, div_le_iff₀ (S.d0 j)]; exact hj w (hA' (subset_closure (h2 hw)))
  refine ⟨α, v, hα, hvd, ⟨1 / r, ?_⟩, ?_, fun z hz hzK => ?_, ?_⟩
  · -- the growth
    filter_upwards [S.bddA.isCompact_closure.compl_mem_cocompact] with z hz
    have hzA : z ∉ A := fun h => hz (subset_closure h)
    refine le_of_tendsto (hαl.tendsto_at fun h => hzA (S.KA h)).norm (Eventually.of_forall fun j
        => ?_)
    rw [norm_div, hdn, div_le_iff₀ (S.d0 j)]
    calc _ ≤ _ := hout j z hzA
      _ = _ := by ring
  · -- the limit is not zero
    choose z hz hzd using S.dat
    obtain ⟨x, hx, hxl⟩ := (S.fc S.bddA).ultrafilter_le_nhds (𝒰.map z) (le_principal_iff.2
        (mem_map.2 (Eventually.of_forall hz)))
    have hxK := S.fK hx
    have h1 : Tendsto z 𝒰 (𝓝 x) := hxl
    have h2 := hαl.tendsto_comp (hα.continuousOn x hxK) hxK (tendsto_nhdsWithin_iff.2 ⟨h1,
        Eventually.of_forall fun j => S.fK (hz j)⟩)
    refine ⟨x, hxK, fun h0 => ?_⟩
    rw [h0] at h2
    have h3 := h2.norm
    rw [norm_zero] at h3
    have h4 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun j => by rw
        [norm_div, hdn, hzd, div_self (S.d0 j).ne']) h3
    exact one_ne_zero h4
  · -- the equation
    have hzU := hAU hz
    have h1 : Tendsto (fun j => (I j (g z) - g z) / d j) 𝒰 (𝓝 (α (g z))) := hαl.tendsto_at (S.gK z
        hzU hzK)
    have h2 : Tendsto (fun j => (I j z - z) / d j) 𝒰 (𝓝 (α z)) := hαl.tendsto_at hzK
    have h3 : Tendsto (fun j => I j z) 𝒰 (𝓝 z) := (S.Il.tendsto_at hzK).mono_left hU
    have h4 : Tendsto (fun j => (G j (I j z) - g (I j z)) / d j) 𝒰 (𝓝 (v z)) := by
      refine hvl.tendsto_comp (hvd.continuousOn z hz) hz (tendsto_nhdsWithin_iff.2 ⟨h3,
          h3.eventually (S.openA.mem_nhds hz)⟩)
    have h5 : Tendsto (fun j => dslope g z (I j z)) 𝒰 (𝓝 (deriv g z)) := by
      have h6 : ContinuousAt (dslope g z) z := continuousAt_dslope_same.2 (S.gd.differentiableAt
          (S.open₀.mem_nhds (S.sub hzU)))
      have := h6.tendsto.comp h3
      rwa [dslope_same] at this
    refine tendsto_nhds_unique h4 ((h1.sub (h5.mul h2)).congr fun j => ?_)
    obtain ⟨-, h7⟩ := S.rel j z hzU hzK
    have h8 : (I j z - z) * dslope g z (I j z) = g (I j z) - g z := by
      have := sub_smul_dslope g z (I j z)
      rwa [smul_eq_mul] at this
    rw [h7, mul_div_assoc', mul_comm (dslope g z (I j z)), h8, ← sub_div]; congr 1; ring
  · -- the two derivatives
    have hda : ∀ j, DifferentiableOn ℂ (fun z => (G j z - g z) / d j) A := fun j => (((S.Gd j).sub
        S.gd).mono hAU₀).div_const _
    have hga := S.gd.analyticAt (S.open₀.mem_nhds (hAU₀ h0A))
    have hGa := fun j => (S.Gd j).analyticAt (S.open₀.mem_nhds (hAU₀ h0A))
    have h1 := hvl.deriv (Eventually.of_forall hda) S.openA
    have h2 := h1.deriv (Eventually.of_forall fun j => (hda j).deriv S.openA) S.openA
    exact ⟨tendsto_nhds_unique (h1.tendsto_at h0A) (tendsto_const_nhds.congr fun j => ((cderiv2
        (hGa j) hga (hG j) hg _).1).symm),
      tendsto_nhds_unique (h2.tendsto_at h0A) (tendsto_const_nhds.congr fun j => ((cderiv2 (hGa j)
          hga (hG j) hg _).2).symm)⟩

/-! ## quadratic-like maps -/

/-- a boundary point of the source is not mapped into the target -/
lemma ql_bdry {A₁ : Set ℂ} (h : QL g A A₁) {z : ℂ} (hc : ContinuousAt g z)
    (hz : z ∈ frontier A) : g z ∉ A₁ := fun h1 =>
  by
  rw [h.isOpen.frontier_eq] at hz
  have hA₁ : IsOpen A₁ := by
    obtain ⟨⟨ψ, φ, -, h2, -⟩, -⟩ := h
    rw [← h2.image]; exact (inv_R h2.diff h2.inj).1
  obtain ⟨C, hC, hzC, hCA⟩ := exists_compact_subset hA₁ h1
  have h3 := McM.proper h hC hCA
  have h4 : ∃ᶠ w in 𝓝 z, w ∈ A := mem_closure_iff_frequently.1 hz.1
  have h5 : ∃ᶠ w in 𝓝 z, w ∈ {z | z ∈ A ∧ g z ∈ C} :=
    (h4.and_eventually (hc.eventually (isOpen_interior.mem_nhds hzC))).mono fun w hw =>
      ⟨hw.1, interior_subset hw.2⟩
  exact hz.2 (h3.isClosed.closure_subset (mem_closure_iff_frequently.2 h5)).1

/-- the only critical point of a quadratic-like map is `0` -/
lemma ql_deriv {V' V : Set ℂ} (h : QL g V' V) {z : ℂ} (hz : z ∈ V') (hz0 : z ≠ 0) :
    deriv g z ≠ 0 := fun h0 => by
  have hd := h.diff
  have ho := h.isOpen
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 t := isOpen_ball.mem_nhds ht
  have ht2 : t ^ 2 ∈ ball (0 : ℂ) 1 := sq_mem_ball ht
  have ht0 : t ≠ 0 := fun h => hz0 (by rw [h, h1.zero])
  have hψ : ψ t ∈ V' := by rw [← h1.image]; exact mem_image_of_mem ψ ht
  have a1 := (h1.diff.differentiableAt hn).hasDerivAt
  have a2 := (hd.differentiableAt (ho.mem_nhds hψ)).hasDerivAt
  have a3 := (h2.diff.differentiableAt (isOpen_ball.mem_nhds ht2)).hasDerivAt
  have a4 :=
    (a2.comp t a1).unique
      ((HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t a3
            (hasDerivAt_pow 2 t)).congr_of_eventuallyEq
        (by filter_upwards [hn] with t ht using h3 t ht))
  rw [h0, zero_mul] at a4
  have := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj ht2
  simp [ht0, this] at a4

/-- **a quadratic-like map has one class** -/
lemma cls_inj {V' V : Set ℂ} {y y' : M} (hQ : QL g V' V) (h : Cls y g V')
    (h' : Cls y' g V') : y = y' :=
  by
  obtain ⟨H, O, S⟩ := glob hQ h
  obtain ⟨H', O', S'⟩ := glob hQ h'
  obtain ⟨L, hL⟩ := S.qc
  obtain ⟨L', hL'⟩ := S'.qc
  set D : ℂ ≃ₜ ℂ := H.symm.trans H' with hD
  have hDa : ∀ z, D (H z) = H' z := fun z => by
    rw [hD, Homeomorph.trans_apply, H.symm_apply_apply]
  have hDq : IsQCGeometric D (L' * L) := hL'.comp (symm_geometric hL)
  refine
    Subtype.ext
      (eq_of_hyb (D := D) (O := H '' (O ∩ O')) y.property y'.property hDq
        (H.isOpenMap _ (S.openO.inter S'.openO))
        (by rw [← S.img]; exact image_mono (subset_inter S.sub S'.sub)) ?_ ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    rw [← S.dyn z hz.1, hDa, hDa, S'.dyn z hz.2]
  · rw [← S.img, ← S'.img, image_image]; simp only [hDa]
  · filter_upwards [ae_symm hL S.hol, ae_symm hL S'.hol, ae_symm hL (ae_det hL)] with w a1
      a2 a3 hw
    have hwK : H.symm w ∈ Kf g V' := by rw [← S.iff, H.apply_symm_apply]; exact hw
    have b1 := a1 hwK
    have b2 : HasDerivAt H.symm (deriv H (H.symm w))⁻¹ w :=
      HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt b1.hasDerivAt
        (deriv_ne b1 a3.2) (Eventually.of_forall H.apply_symm_apply)
    exact DifferentiableAt.comp (g := H') w (a2 hwK) b2.differentiableAt

lemma cls_sub {V' V A₁ : Set ℂ} {y : ℂ} (hQ : QL g V' V) (hA : QL g A A₁) (hs : A ⊆ V') :
    Cls y g V' ↔ Cls y g A := by rw [Cls, Cls, McM.mcm511 g V' V A A₁ hQ hA hs]

/-! ## the direction -/

/-- there are parameters of `M` that converge to a given one -/
lemma exists_seq (y : M) : ∃ q : ℕ → M, Tendsto q atTop (𝓝 y) ∧ ∀ n, q n ≠ y :=
  by
  have h1 : ConnectedSpace M := isConnected_iff_connectedSpace.1 Btt.conn_M
  have h2 : (0 : ℂ) ∈ M :=
    mem_M_iff.2 fun n => by
      rw [show (f 0)^[n] 0 = 0 from Function.iterate_fixed (by simp [f]) n, norm_zero];
      norm_num
  have : Nontrivial M :=
    ⟨⟨0, h2⟩, ⟨1 / 4, quarter_mem_M⟩, fun h => by have := congrArg Subtype.val h; norm_num at this⟩
  obtain ⟨q, h4⟩ := exists_seq_tendsto (𝓝[≠] y)
  obtain ⟨h5, h6⟩ := tendsto_nhdsWithin_iff.1 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 h6
  exact
    ⟨fun n => q (n + N), h5.comp (tendsto_add_atTop_nat N), fun n =>
      hN _ (Nat.le_add_left _ _)⟩

/-- if `I j` is the identity on the boundary of `A`, then `G = g` on `A` -/
lemma eq_of_zero {J F : ℂ → ℂ} (hK : K ⊆ A) (hA : IsOpen A) (hb : Bornology.IsBounded A)
    (h0 : (0 : ℂ) ∈ A) (hJ : DifferentiableOn ℂ J Kᶜ)
    (ha : ∃ a, Tendsto (fun z => J z / z) (cocompact ℂ) (𝓝 a))
    (hf : ∀ z ∈ frontier A, ‖J z - z‖ ≤ 0) (hg : DifferentiableOn ℂ g (closure A))
    (hF : DifferentiableOn ℂ F (closure A)) (hgA : ∀ z ∈ frontier A, g z ∉ closure A)
    (hrel : ∀ z ∈ frontier A, J (g z) = F (J z)) : EqOn F g A :=
  by
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hA 0 h0
  have h1 := out1 hK hA h0 hJ ha le_rfl hf hr hrA
  refine Complex.eqOn_of_eqOn_frontier hb hF.diffContOnCl hg.diffContOnCl fun z hz => ?_
  have h2 := hrel z hz
  have h3 := h1 (g z) fun h => hgA z hz (subset_closure h)
  rw [zero_div, zero_mul] at h3
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 (hf z hz)),
    sub_eq_zero.1 (norm_le_zero_iff.1 h3)] at h2
  exact h2.symm

/-- **the direction** -/
theorem direction {y₀ : M} {V' V : Set ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (hQ : QL g V' V)
    (hn : Nrm g) (hC : Cls y₀ g V') :
    ∃ N₀ : Set ℂ,
      IsOpen N₀ ∧
        Kf g V' ⊆ N₀ ∧
          ∀ U : Set ℂ,
            U ⊆ N₀ ∩ V' →
              IsOpen U →
                (0 : ℂ) ∈ U →
                  ∃ (e : Tan U) (α : ℂ → ℂ),
                    DifferentiableOn ℂ α (Kf g V')ᶜ ∧
                      (∃ C : ℝ, ∀ᶠ z in cocompact ℂ, ‖α z‖ ≤ C * ‖z‖) ∧
                        (∃ z ∉ Kf g V', α z ≠ 0) ∧
                          ∀ z ∈ U,
                            z ∉ Kf g V' → fn e z - z ^ 2 = α (g z) - deriv g z * α z :=
  by
  obtain ⟨q, hq, hqn⟩ := exists_seq y₀
  obtain ⟨U₀, U₁, G, I, hU₀, hU₁, hKU, h10, h0V, hGl, hIl, hev⟩ :=
    mating y₀ g V' V q hy hQ hn hC hq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  obtain ⟨A, A₁, hA, hAN, hKA⟩ := hQ.deep hC.1 hU₁ hKU
  obtain ⟨B, B₁, hB, hBN, hKB⟩ := hQ.deep hC.1 hA.isOpen hKA
  have hAU : closure A ⊆ U₁ := hAN.trans inter_subset_left
  have hAV : closure A ⊆ V' := hAN.trans inter_subset_right
  have hAb : Bornology.IsBounded A := hA.2.1.isBounded.subset subset_closure
  have h1V : U₁ ⊆ V' := h10.trans h0V
  have hs : ∀ j, n₀ ≤ j + n₀ := fun j => Nat.le_add_left _ _
  have hsh := tendsto_add_atTop_nat n₀
  have hgo : ∀ z ∈ frontier A, g z ∉ closure A := fun z hz h =>
    ql_bdry hA
      (hQ.diff.differentiableAt
          (hQ.isOpen.mem_nhds (hAV (frontier_subset_closure hz)))).continuousAt
      hz (hA.2.2 h)
  have hfK : frontier A ⊆ (Kf g V')ᶜ := fun z hz h => by
    rw [hA.isOpen.frontier_eq] at hz
    exact hz.2 (hKA h)
  have hfc : IsCompact (frontier A) :=
    hA.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfn : (frontier A).Nonempty :=
    nonempty_frontier_iff.2
      ⟨⟨0, hA.zero_mem⟩, fun h =>
        NoncompactSpace.noncompact_univ (X := ℂ)
          (by have h1 := hA.2.1; rwa [h, closure_univ] at h1)⟩
  have hd :
    ∀ j,
      ∃ d : ℝ,
        0 < d ∧
          (∀ z ∈ frontier A, ‖I (j + n₀) z - z‖ ≤ d) ∧
            ∃ z ∈ frontier A, ‖I (j + n₀) z - z‖ = d :=
    fun j =>
    by
    obtain ⟨k1, k2, ⟨E, P, k3, k4, k5, k6, -⟩, k7, k8, k9, k10⟩ := hn₀ (j + n₀) (hs j)
    obtain ⟨z, hz, hm⟩ :=
      hfc.exists_isMaxOn hfn ((k7.continuousOn.mono hfK).sub continuousOn_id).norm
    refine
      ⟨_, (norm_nonneg _).lt_of_ne' fun h0 => hqn (j + n₀) ?_, fun w hw => hm hw, z, hz,
        rfl⟩
    have e : EqOn (G (j + n₀)) g A :=
      eq_of_zero hKA hA.isOpen hAb hA.zero_mem k7 k9 (fun w hw => (hm hw).trans h0.le)
        (hQ.diff.mono hAV) (k1.mono (hAU.trans h10)) hgo fun w hw =>
        (k10 w ⟨hAU (frontier_subset_closure hw), hfK hw⟩).2
    have hQA : QL (G (j + n₀)) A A₁ := hA.congr e.symm
    have hCA : Cls y₀ g A := (cls_sub hQ hA (subset_closure.trans hAV)).1 hC
    have hCG : Cls y₀ (G (j + n₀)) A := hCA.transfer (Kf_congr e) hA.isOpen Kf_subset e.symm
    exact cls_inj k3 k6 ((cls_sub k3 hQA ((subset_closure.trans hAU).trans k4)).2 hCG)
  choose d d1 d2 d3 using hd
  have S : Fam g (Kf g V') A U₀ U₁ (fun j => G (j + n₀)) (fun j => I (j + n₀)) d :=
    { compK := hQ.isCompact_Kf
      zero := hC.1
      openA := hA.isOpen
      bddA := hAb
      KA := hKA
      AU := hAU
      open₁ := hU₁
      sub := h10
      open₀ := hU₀
      gd := hQ.diff.mono h0V
      gA := hgo
      gK := fun z hz hzK h =>
        hzK fun n => by
          cases n with
          | zero => exact h1V hz
          | succ n => exact h n
      g' := fun z hz hzK => ql_deriv hQ (h1V hz) fun h => hzK (h ▸ hC.1)
      esc := fun z _ hzK => by
        by_contra hcon
        push Not at hcon
        exact hzK fun n => hAV (hcon n)
      Gd := fun j => (hn₀ _ (hs j)).1
      Gl := fun u hu => hsh.eventually (hGl u hu)
      Id := fun j => (hn₀ _ (hs j)).2.2.2.1
      Il := fun u hu z hz => by
        obtain ⟨t, ht, h⟩ := hIl u hu z hz
        exact ⟨t, ht, hsh.eventually h⟩
      Ia := fun j => (hn₀ _ (hs j)).2.2.2.2.2.1
      rel := fun j z hz hzK => (hn₀ _ (hs j)).2.2.2.2.2.2 z ⟨hz, hzK⟩
      d0 := d1
      dle := d2
      dat := d3 }
  obtain ⟨α, v, h1, h2, h3, h4, h5, h6, h7⟩ := S.lim (fun j => (hn₀ _ (hs j)).2.1) hn
  refine ⟨B, hB.isOpen, hKB, fun U hU hUo hU0 => ?_⟩
  have hUA : closure U ⊆ A :=
    (closure_mono (hU.trans inter_subset_left)).trans (hBN.trans inter_subset_left)
  have hva : AnalyticAt ℂ v 0 :=
    h2.analyticAt (hA.isOpen.mem_nhds (hUA (subset_closure hU0)))
  obtain ⟨e, he⟩ :=
    exists_tan (U := U) (F := v) (hAb.subset (subset_closure.trans hUA))
      (h2.mono hUA).diffContOnCl ((taylor2 hva h6).congr_left fun z => by rw [h7]; ring)
  refine ⟨e, α, h1, h3, h4, fun z hz hzK => ?_⟩
  rw [fn_of e (subset_closure hz), he ⟨z, subset_closure hz⟩, add_sub_cancel_right]
  exact h5 z (hUA (subset_closure hz)) hzK

end MLC.Ly
