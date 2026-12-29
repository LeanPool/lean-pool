/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyB
public import LeanPool.MandelbrotLocalConnectivity.LyA

/-! # Boundary parameters, II: mating with nearby parameters, the limit

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P6.
* `Jt`: locally uniform convergence, as joint convergence;
* `taylor2`, `nrm_of`, `nrm_two`: `Nrm` is a condition on two derivatives;
* `sublim`: homeomorphisms `D k` for parameters `y k → y` subconverge, with the inverse maps;
* `lim_aff`: if `y ∈ ∂M`, the limit `D` satisfies `D ∘ H = a z` outside the filled Julia set, and
  the second derivative at `0` of the conjugate maps converges to `2 / a`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

variable {y y' : ℂ} {K : ℝ}

/-! ## 1. Joint convergence -/

/-- joint convergence at `z` -/
def Jt (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (z : ℂ) : Prop :=
  Tendsto (fun u : ℕ × ℂ => F u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z))

lemma Jt.at {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ} (h : Jt F G z) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {w : ι → ℂ} (hn : Tendsto n l atTop) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => F (n i) (w i)) l (𝓝 (G z)) :=
  Tendsto.comp h (hn.prodMk hw)

lemma Jt.pt {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ} (h : Jt F G z) :
    Tendsto (fun n => F n z) atTop (𝓝 (G z)) :=
  h.at tendsto_id tendsto_const_nhds

lemma jt_loc {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hG : ContinuousOn G U)
    (h : ∀ z ∈ U, Jt F G z) : TendstoLocallyUniformlyOn F G atTop U :=
  by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1 : Tendsto (fun u : ℕ × ℂ => G u.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (G z)) :=
    (hG z hz).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun u : ℕ × ℂ => F u.1 u.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (G z)) :=
    (h z hz).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

/-- joint convergence on a compact set is uniform -/
lemma jt_unif {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {C : Set ℂ} (hC : IsCompact C)
    (hG : ContinuousOn G C) (h : ∀ z ∈ C, Jt F G z) : TendstoUniformlyOn F G atTop C :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 (jt_loc hG h)

/-- a joint limit of holomorphic maps is holomorphic, and the derivatives converge -/
lemma jt_hol {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ} (hG : Continuous G) (h : ∀ w, Jt F G w)
    (hF : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (F u.1) u.2) :
    ∃ B : Set ℂ,
      IsOpen B ∧
        z ∈ B ∧
          (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) B) ∧
            DifferentiableOn ℂ G B ∧ TendstoLocallyUniformlyOn F G atTop B :=
  by
  obtain ⟨p, hp, q, hq, h1⟩ := eventually_prod_iff.1 hF
  obtain ⟨B, hB, hBo, hz⟩ := _root_.mem_nhds_iff.1 hq
  have h2 := jt_loc hG.continuousOn fun w (_ : w ∈ B) => h w
  have h3 : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) B :=
    hp.mono fun n hn w hw => (h1 hn (hB hw)).differentiableWithinAt
  exact ⟨B, hBo, hz, h3, h2.differentiableOn h3 hBo, h2⟩

/-! ## 2. The normalization -/

lemma taylor2 {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) (h1 : deriv g 0 = 0) :
    (fun z => g z - g 0 - deriv (deriv g) 0 / 2 * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3 :=
  by
  set c := deriv (deriv g) 0 / 2 with hc
  set q : ℂ → ℂ := fun z => g z - g 0 - c * z ^ 2 with hq
  have hqa : AnalyticAt ℂ q 0 :=
    (h.sub analyticAt_const).sub (analyticAt_const.mul (analyticAt_id.pow 2))
  have d1 : deriv q =ᶠ[𝓝 0] fun z => deriv g z - c * (2 * z) :=
    by
    filter_upwards [h.eventually_analyticAt] with z hz
    have :=
      (hz.differentiableAt.hasDerivAt.sub_const (g 0)).sub
        ((hasDerivAt_pow 2 z).const_mul c)
    rw [show deriv q z = _ from this.deriv]; simp
  have d2 : deriv (deriv q) 0 = 0 := by
    rw [d1.deriv_eq]
    have :=
      h.deriv.differentiableAt.hasDerivAt.sub
        (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_mul c)
    rw [show deriv (fun z => deriv g z - c * (2 * z)) 0 = _ from this.deriv, hc]; ring
  have h3 : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt q 0 :=
    by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hqa]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, hq]; simp
    · rw [iteratedDeriv_one, d1.self_of_nhds]; simp [h1]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, d2]
  obtain ⟨u, hu, he⟩ := (natCast_le_analyticOrderAt hqa).1 h3
  have h4 : (fun z : ℂ => z ^ 3 * u z) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
    simpa using
      (Asymptotics.isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).mul
        (hu.continuousAt.tendsto.isBigO_one ℂ)
  refine h4.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with z hz
  rw [hz, sub_zero, smul_eq_mul]

lemma nrm_of {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) (h1 : deriv g 0 = 0)
    (h2 : deriv (deriv g) 0 = 2) : Nrm g :=
  by
  have := taylor2 h h1
  rw [h2] at this
  exact this.congr_left fun z => by norm_num

lemma nrm_two {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) (hn : Nrm g) : deriv (deriv g) 0 = 2 :=
  by
  have h1 := (hn.sub (taylor2 h hn.deriv.deriv)).norm_right
  obtain ⟨C, hC⟩ := h1.bound
  set c := deriv (deriv g) 0 / 2 - 1 with hc
  have h2 : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖c‖ ≤ C * ‖z‖ :=
    by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz
      (hz0 : z ≠ 0)
    have h3 : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
    rw [show g z - g 0 - z ^ 2 - (g z - g 0 - deriv (deriv g) 0 / 2 * z ^ 2) = c * z ^ 2 by
        rw [hc]; ring,
      norm_mul, norm_pow, norm_norm, norm_pow] at hz
    refine le_of_mul_le_mul_right ?_ h3
    linarith [hz, (by ring : C * ‖z‖ * ‖z‖ ^ 2 = C * ‖z‖ ^ 3)]
  have h3 : Tendsto (fun z : ℂ => C * ‖z‖) (𝓝[≠] 0) (𝓝 0) :=
    by
    have : Continuous fun z : ℂ => C * ‖z‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : ‖c‖ ≤ 0 := ge_of_tendsto h3 h2
  have h5 : c = 0 := norm_le_zero_iff.1 h4
  rw [hc] at h5; linear_combination 2 * h5

/-! ## 3. Subsequences -/

/-- **the homeomorphisms subconverge, with the inverse maps** -/
theorem sublim {D : ℕ → ℂ ≃ₜ ℂ} (hD : ∀ n, IsQCGeometric (D n) K) (h0 : ∀ n, D n 0 = 0)
    (h1 : ∀ n, D n 1 = 1) :
    ∃ (φ : ℕ → ℕ) (E : ℂ ≃ₜ ℂ),
      StrictMono φ ∧
        IsQCGeometric E K ∧
          (∀ z, Jt (fun n => D (φ n)) E z) ∧ ∀ z, Jt (fun n => (D (φ n)).symm) E.symm z :=
  by
  obtain ⟨φ, G, hφ, hG, hl⟩ :=
    exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ := fun n => D n) hD
      (zero_ne_one (α := ℂ)) (zero_ne_one (α := ℂ)) h0 h1
  obtain ⟨τ, G', hτ, hG', hl'⟩ :=
    exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ := fun n => (D (φ n)).symm)
      (fun n => symm_geometric (hD (φ n))) (zero_ne_one (α := ℂ)) (zero_ne_one (α := ℂ))
      (fun n => by rw [Homeomorph.symm_apply_eq, h0])
      (fun n => by rw [Homeomorph.symm_apply_eq, h1])
  set E : ℂ ≃ₜ ℂ := hG.2.1.isHomeomorph.homeomorph G with hE
  have hEG : ∀ z, E z = G z := fun z => rfl
  have j1 : ∀ z, Jt (fun n => D (φ n)) E z := (loc_iff hG.2.1.isHomeomorph.continuous).1 hl
  have j2 : ∀ z, Jt (fun n => (D (φ (τ n))).symm) G' z :=
    (loc_iff hG'.2.1.isHomeomorph.continuous).1 hl'
  have j3 : ∀ z, Jt (fun n => D (φ (τ n))) E z := fun z =>
    (j1 z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have e : ∀ z, E (G' z) = z := fun z =>
    tendsto_nhds_unique ((j3 (G' z)).at tendsto_id (j2 z).pt)
      (tendsto_const_nhds.congr fun n => ((D (φ (τ n))).apply_symm_apply z).symm)
  have e' : G' = E.symm := funext fun z => by rw [← E.symm_apply_apply (G' z), e]
  refine ⟨fun n => φ (τ n), E, hφ.comp hτ, hG, j3, fun z => ?_⟩
  rw [← e']; exact j2 z

/-- the conjugate maps converge -/
lemma gm_jt {D : ℕ → ℂ ≃ₜ ℂ} {E : ℂ ≃ₜ ℂ} {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 y))
    (h : ∀ z, Jt (fun n => D n) E z) (h' : ∀ z, Jt (fun n => (D n).symm) E.symm z) (z : ℂ) :
    Jt (fun n => Gm (p n) (D n)) (Gm y E) z :=
  by
  have h2 : Tendsto (fun u : ℕ × ℂ => (D u.1).symm u.2) (atTop ×ˢ 𝓝 z) (𝓝 (E.symm z)) :=
    h' z
  have h3 : Tendsto (fun u : ℕ × ℂ => p u.1) (atTop ×ˢ 𝓝 z) (𝓝 y) := hp.comp tendsto_fst
  have h1 :
    Tendsto (fun u : ℕ × ℂ => f (p u.1) ((D u.1).symm u.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (f y (E.symm z))) :=
    by simpa only [f] using (h2.pow 2).add h3
  exact (h _).at tendsto_fst h1

lemma gr_ev {ι : Type*} {l : Filter ι} {p w : ι → ℂ} {a : ℂ} {δ : ℝ}
    (hp : Tendsto p l (𝓝 y)) (hw : Tendsto w l (𝓝 a)) (h : Gr y a < δ) :
    ∀ᶠ i in l, Gr (p i) (w i) < δ :=
  by
  have h0 : IsOpen {x : ℂ × ℂ | Gr x.1 x.2 < δ} :=
    isOpen_lt LitRen.Gr_joint continuous_const
  exact
    (hp.prodMk_nhds hw).eventually
      (h0.mem_nhds (show (y, a) ∈ {x : ℂ × ℂ | Gr x.1 x.2 < δ} from h))

lemma gm_pt {D H : ℂ ≃ₜ ℂ} {g : ℂ → ℂ} {O : Set ℂ} {δ : ℝ} (hD : Dt y y' H D K) (hy : y ∈ M)
    (hy' : y' ∈ M) (hg : DifferentiableOn ℂ g O) (hO : IsOpen O)
    (hdyn : ∀ z ∈ O, H (g z) = f y (H z)) (hδ : {z | Gr y z < δ} ⊆ H '' O) {w : ℂ}
    (hw : Gr y' (D.symm w) < δ) : DifferentiableAt ℂ (Gm y' D) w :=
  by
  have := hD.gm_diff hy hy' hg hO hdyn hδ _ hw
  rwa [D.apply_symm_apply] at this

/-- the conjugate maps are holomorphic near `E w`, for `w` of small potential -/
lemma gm_ev {D : ℕ → ℂ ≃ₜ ℂ} {E H : ℂ ≃ₜ ℂ} {p : ℕ → ℂ} {g : ℂ → ℂ} {O : Set ℂ} {δ : ℝ}
    (hy : y ∈ M) (hpM : ∀ n, p n ∈ M) (hp : Tendsto p atTop (𝓝 y))
    (hD : ∀ n, Dt y (p n) H (D n) K) (h' : ∀ z, Jt (fun n => (D n).symm) E.symm z)
    (hg : DifferentiableOn ℂ g O) (hO : IsOpen O) (hdyn : ∀ z ∈ O, H (g z) = f y (H z))
    (hδ : {z | Gr y z < δ} ⊆ H '' O) {w : ℂ} (hw : Gr y (E.symm w) < δ) :
    ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 w, DifferentiableAt ℂ (Gm (p u.1) (D u.1)) u.2 :=
  by
  have h2 : Tendsto (fun u : ℕ × ℂ => (D u.1).symm u.2) (atTop ×ˢ 𝓝 w) (𝓝 (E.symm w)) :=
    h' w
  have h3 : Tendsto (fun u : ℕ × ℂ => p u.1) (atTop ×ˢ 𝓝 w) (𝓝 y) := hp.comp tendsto_fst
  exact (gr_ev h3 h2 hw).mono fun u hu => gm_pt (hD u.1) hy (hpM u.1) hg hO hdyn hδ hu

/-- two holomorphic maps that are equal outside a compact set are equal on it -/
lemma eq_across {P R : ℂ → ℂ} {N C : Set ℂ} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hP : DifferentiableOn ℂ P N) (hR : DifferentiableOn ℂ R N)
    (h : ∀ z ∈ N, z ∉ C → P z = R z) : ∀ z ∈ N, P z = R z :=
  by
  have h2 : ∀ z ∈ frontier C, P z = R z := fun z hz =>
    by
    have hzK := hC.isClosed.frontier_subset hz
    have h3 : (𝓝[Cᶜ] z).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]; rw [frontier_eq_closure_inter_closure]
          at hz; exact hz.2
    have a1 :=
      ((hP.differentiableAt (hN.mem_nhds (hCN hzK))).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Cᶜ))
    have a2 :=
      ((hR.differentiableAt (hN.mem_nhds (hCN hzK))).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Cᶜ))
    refine tendsto_nhds_unique (a1.congr' ?_) a2
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hN.mem_nhds (hCN hzK))] with u hu huN using h u huN hu
  have hcl : closure (interior C) ⊆ N :=
    (closure_minimal interior_subset hC.isClosed).trans hCN
  have h3 : EqOn P R (interior C) :=
    Complex.eqOn_of_eqOn_frontier (hC.isBounded.subset interior_subset)
      (hP.mono hcl).diffContOnCl (hR.mono hcl).diffContOnCl fun z hz =>
      h2 z (frontier_interior_subset hz)
  intro z hz
  by_cases hzK : z ∈ C
  · by_cases hzi : z ∈ interior C
    · exact h3 hzi
    · exact h2 z ⟨subset_closure hzK, hzi⟩
  · exact h z hz hzK

/-- the conjugate map has no critical point but `E 0` -/
lemma crit_ne {E : ℂ ≃ₜ ℂ} {δ : ℝ}
    (hGl : ∀ w, Gr y (E.symm w) < δ → DifferentiableAt ℂ (Gm y E) w) {q : ℂ} (hq0 : q ≠ 0)
    (hq : Gr y q < δ) : deriv (Gm y E) (E q) ≠ 0 :=
  by
  set S := HP q ∩ {z | Gr y z < δ} with hS
  have hSo : IsOpen S :=
    (HP_open q).inter (isOpen_lt (Delay.Gr_continuous y) continuous_const)
  have hqS : q ∈ S := ⟨mem_HP hq0, hq⟩
  refine
    Koebe.deriv_ne_zero_of_injOn (f := Gm y E) (E.isOpenMap _ hSo) ?_ ?_
      (mem_image_of_mem E hqS)
  · rintro _ ⟨z, hz, rfl⟩;
    exact (hGl _ (by rw [E.symm_apply_apply]; exact hz.2)).differentiableWithinAt
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    simp only [Gm, E.symm_apply_apply] at e
    rw [HP_inj q hz.1 hw.1 (add_right_cancel (E.injective e))]

/-- the second derivative of a map conjugate to a normalized one by `z ↦ a z` -/
lemma second {G g : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (hG0 : AnalyticAt ℂ G 0)
    (hga : AnalyticAt ℂ g 0) (hn : Nrm g)
    (he : ∀ᶠ z in 𝓝 0, G (a * z) = a * g z) : deriv (deriv G) 0 = 2 / a :=
  by
  have t0 : ∀ z : ℂ, HasDerivAt (fun z : ℂ => a * z) a z := fun z => by
    simpa using (hasDerivAt_id z).const_mul a
  have t1 : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ G (a * z) :=
    by
    have : Tendsto (fun z : ℂ => a * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul a).tendsto (0 : ℂ)
    exact this.eventually hG0.eventually_analyticAt
  have t2 : deriv (fun z => G (a * z)) =ᶠ[𝓝 0] fun z => deriv G (a * z) * a :=
    by
    filter_upwards [t1] with z hz
    exact (HasDerivAt.comp z hz.differentiableAt.hasDerivAt (t0 z)).deriv
  have t3 : deriv (deriv fun z => G (a * z)) 0 = deriv (deriv G) 0 * a * a :=
    by
    rw [t2.deriv_eq]
    have h2 : HasDerivAt (deriv G) (deriv (deriv G) 0) (a * 0) := by
      rw [mul_zero]; exact hG0.deriv.differentiableAt.hasDerivAt
    exact ((HasDerivAt.comp 0 h2 (t0 0)).mul_const a).deriv
  have t4 : deriv (fun z => a * g z) =ᶠ[𝓝 0] fun z => a * deriv g z := by
    filter_upwards [hga.eventually_analyticAt] with z hz using
      (hz.differentiableAt.hasDerivAt.const_mul a).deriv
  have t5 : deriv (deriv fun z => a * g z) 0 = a * 2 :=
    by
    rw [t4.deriv_eq, ← nrm_two hga hn]
    exact (hga.deriv.differentiableAt.hasDerivAt.const_mul a).deriv
  have t6 := (EventuallyEq.deriv he).deriv_eq
  rw [t3, t5] at t6
  rw [eq_div_iff ha]
  exact mul_right_cancel₀ ha (by rw [t6]; ring)

/-! ## 4. The limit is affine -/

variable {g : ℂ → ℂ} {V' V O : Set ℂ} {H E : ℂ ≃ₜ ℂ} {δ : ℝ}

/-- **the limit of the homeomorphisms** -/
theorem lim_aff {y : M} (hy : (y : ℂ) ∈ frontier M) (hQ : QL g V' V) (hn : Nrm g)
    (hC : Cls y g V') (hG : Gl g V' y H O) (hδ0 : 0 < δ) (hδ : {z | Gr y z < δ} ⊆ H '' O)
    {p : ℕ → ℂ} {D : ℕ → ℂ ≃ₜ ℂ} (hpM : ∀ n, p n ∈ M) (hp : Tendsto p atTop (𝓝 (y : ℂ)))
        (hD : ∀ n, Dt y (p n) H (D n) K) (hE : IsQCGeometric E K)
    (h : ∀ z, Jt (fun n => D n) E z) (h' : ∀ z, Jt (fun n => (D n).symm) E.symm z) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ z ∉ Kf g V', E (H z) = a * z) ∧ Tendsto (fun n => deriv (deriv (Gm (p n)
        (D n))) 0) atTop (𝓝 (2 / a)) := by
  have hyM : (y : ℂ) ∈ M := y.property
  obtain ⟨K₁, hK₁⟩ := hG.qc
  have hKc : IsCompact (Kf g V') := hQ.isCompact_Kf
  have hKo : IsOpen (Kf g V')ᶜ := hKc.isClosed.isOpen_compl
  have hoff : ∀ {z}, z ∉ Kf g V' → H z ∉ FJ y := fun hz h => hz (hG.iff.1 h)
  have hpre : H ⁻¹' (FJ y)ᶜ = (Kf g V')ᶜ := by ext z; exact not_congr hG.iff
  have hgO : DifferentiableOn ℂ g O := hQ.diff.mono hG.le
  have hE0 : E 0 = 0 := tendsto_nhds_unique (h 0).pt (tendsto_const_nhds.congr fun n => ((hD
      n).zero).symm)
  -- the limit is holomorphic outside the filled Julia set
  set X : ℂ ≃ₜ ℂ := H.trans E with hX
  have hXa : ∀ z, X z = E (H z) := fun z => rfl
  have hXh : DifferentiableOn ℂ X (Kf g V')ᶜ := by
    have h1 : TendstoLocallyUniformlyOn (fun n z => D n (Bc y (p n) (H z))) X atTop (Kf g V')ᶜ :=
        jt_loc X.continuous.continuousOn fun z hz =>
      (h (H z)).at tendsto_fst (bc_lim hyM (hp.comp tendsto_fst) ((H.continuous.tendsto z).comp
          tendsto_snd) (hoff hz))
    exact h1.differentiableOn (Eventually.of_forall fun n => hpre ▸ (hD n).out) hKo
  -- the limit map
  have hGj := gm_jt hp h h'
  have hGl : ∀ w, Gr y (E.symm w) < δ → DifferentiableAt ℂ (Gm y E) w := fun w hw => by
    obtain ⟨B, b1, b2, -, b3, -⟩ := jt_hol (gm_cont E) hGj (gm_ev hyM hpM hp hD h' hgO hG.openO
        hG.dyn hδ hw)
    exact b3.differentiableAt (b1.mem_nhds b2)
  set N : Set ℂ := {z | Gr y (H z) < δ} with hN
  have hNo : IsOpen N := isOpen_lt ((Delay.Gr_continuous y).comp H.continuous) continuous_const
  have hKN : Kf g V' ⊆ N := fun z hz => by change Gr y (H z) < δ; rw [fj0.1 (hG.iff.2 hz)]; exact
      hδ0
  have hNO : N ⊆ O := fun z hz => by
    obtain ⟨u, hu, e⟩ := hδ (show Gr y (H z) < δ from hz)
    rwa [← H.injective e]
  have hNG : ∀ z ∈ N, DifferentiableAt ℂ (Gm y E) (X z) := fun z hz => hGl _
      (by rw [hXa, E.symm_apply_apply]; exact hz)
  have hdyn : ∀ z ∈ N, X (g z) = Gm y E (X z) := fun z hz => by rw [hXa, hXa, Gm,
      E.symm_apply_apply, hG.dyn z (hNO hz)]
  have hXq : IsQCGeometric X (K * K₁) := hE.comp hK₁
  obtain ⟨a, b, ha, hab⟩ := affine_off (X := X) (g₁ := Gm y E) hy hQ hC hXq hNo hKN (by
      rintro _ ⟨z, hz, rfl⟩; exact (hNG z hz).differentiableWithinAt) hdyn hXh
  -- the affine map takes the filled Julia set to its image
  have hT : ∀ z ∈ Kf g V', ∃ u ∈ Kf g V', X u = a * z + b := fun z hz => by
    obtain ⟨u, hu⟩ := X.surjective (a * z + b)
    refine ⟨u, by_contra fun hcon => hcon ?_, hu⟩
    rw [hab u hcon] at hu
    rwa [mul_left_cancel₀ ha (add_right_cancel hu)]
  have hTN : ∀ z ∈ N, DifferentiableAt ℂ (Gm y E) (a * z + b) := fun z hz => by
    by_cases hzK : z ∈ Kf g V'
    · obtain ⟨u, hu, e⟩ := hT z hzK; rw [← e]; exact hNG u (hKN hu)
    · rw [← hab z hzK]; exact hNG z hz
  have hTd : ∀ z, HasDerivAt (fun z => a * z + b) a z :=
    fun z => by simpa using ((hasDerivAt_id z).const_mul a).add_const b
  set P : ℂ → ℂ := fun z => Gm y E (a * z + b) with hP
  set R : ℂ → ℂ := fun z => a * g z + b with hR
  have hPd : DifferentiableOn ℂ P N := fun z hz => (DifferentiableAt.comp (g := Gm y E) (f :=
      fun z => a * z + b) z (hTN z hz) (hTd z).differentiableAt).differentiableWithinAt
  have hRd : DifferentiableOn ℂ R N := ((hgO.mono hNO).const_mul a).add_const b
  have e1 : ∀ z ∈ N, z ∉ Kf g V' → P z = R z := fun z hz hzK => by
    have h2 : g z ∉ Kf g V' := fun h3 => hzK fun n => by
      cases n with
      | zero => exact hG.le (hNO hz)
      | succ n => exact h3 n
    have h3 := hdyn z hz
    rw [hab z hzK, hab _ h2] at h3
    exact h3.symm
  have e2 := eq_across hKc hNo hKN hPd hRd e1
  have h0K : (0 : ℂ) ∈ Kf g V' := hC.1
  have h0N := hKN h0K
  have hNe : P =ᶠ[𝓝 0] R := by filter_upwards [hNo.mem_nhds h0N] with z hz using e2 z hz
  have hga : AnalyticAt ℂ g 0 := (hgO.mono hNO).analyticAt (hNo.mem_nhds h0N)
  -- the critical point
  have hb : b = 0 := by
    by_contra hb0
    have d1 : HasDerivAt P (deriv (Gm y E) (a * 0 + b) * a) 0 := HasDerivAt.comp (h₂ := Gm y E)
        (h := fun z => a * z + b) 0 (hTN 0 h0N).hasDerivAt (hTd 0)
    have d2 : HasDerivAt R (a * 0) 0 := (hn.deriv.const_mul a).add_const b
    have d3 := d1.unique (d2.congr_of_eventuallyEq hNe)
    simp only [mul_zero, zero_add] at d3
    have d4 : deriv (Gm y E) b = 0 := (mul_eq_zero.1 d3).resolve_right ha
    obtain ⟨u, hu, e⟩ := hT 0 h0K
    rw [mul_zero, zero_add, hXa] at e
    have hq0 : H u ≠ 0 := fun h => hb0 (by rw [← e, h, hE0])
    exact crit_ne hGl hq0 (hKN hu) (by rw [e]; exact d4)
  subst hb
  refine ⟨a, ha, fun z hz => by rw [← hXa, hab z hz, add_zero], ?_⟩
  -- the second derivative
  have hs0 : Gr y (E.symm 0) < δ := by rw [show E.symm 0 = 0 by rw
      [Homeomorph.symm_apply_eq, hE0], Btt.Gr_M hyM]; exact hδ0
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := jt_hol (gm_cont E) hGj (gm_ev hyM hpM hp hD h' hgO hG.openO
      hG.dyn hδ hs0)
  have b6 := b5.deriv b3 b1
  have b7 := b6.deriv (b3.mono fun n hn => hn.deriv b1) b1
  have b8 := b7.tendsto_at b2
  have hG0 : AnalyticAt ℂ (Gm y E) 0 := b4.analyticAt (b1.mem_nhds b2)
  have c1 : deriv (deriv (Gm y E)) 0 = 2 / a := second ha hG0 hga hn (hNe.mono fun z hz => by
      simpa only [hP, hR, add_zero] using hz)
  rw [← c1]
  exact b8

end MLC.Ly
