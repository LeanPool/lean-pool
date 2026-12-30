/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyB3
public import LeanPool.MandelbrotLocalConnectivity.LyItf

/-! # Boundary parameters, II: `Mating` is a theorem

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P6.
* `Fin1`: the conclusions of `Mating` for one index; `mate_nm`: they hold for all large indices,
  for homeomorphisms that are normalized and convergent;
* `nmz`: the normalization by a factor; `mate_sub`: every sequence of parameters has a subsequence
  with the conclusions;
* `mating`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

variable {y y' : ℂ} {K δ : ℝ} {g : ℂ → ℂ} {V' V O U Q A : Set ℂ} {H : ℂ ≃ₜ ℂ}

/-- the conclusions for one index -/
def Fin1 (g : ℂ → ℂ) (V' U A : Set ℂ) (c : ℂ) (G I : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G U ∧
    Nrm G ∧
      (∃ E P, QL G E P ∧ A ⊆ E ∧ E ⊆ U ∧ Cls c G E ∧ I '' (Kf g V')ᶜ = (Kf G E)ᶜ) ∧
        DifferentiableOn ℂ I (Kf g V')ᶜ ∧
          InjOn I (Kf g V')ᶜ ∧
            (∃ a, Tendsto (fun z => I z / z) (cocompact ℂ) (𝓝 a)) ∧
              ∀ z ∈ A \ Kf g V', I z ∈ U ∧ I (g z) = G (I z)

/-- the conjugacy -/
def Im (y y' : ℂ) (H E : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := E (Bc y y' (H z))

lemma gm_an {D : ℂ ≃ₜ ℂ} (hD : Dt y y' H D K) (hy : y ∈ M) (hy' : y' ∈ M)
    (hg : DifferentiableOn ℂ g O) (hO : IsOpen O) (hdyn : ∀ z ∈ O, H (g z) = f y (H z))
    (hδ0 : 0 < δ) (hδ : {z | Gr y z < δ} ⊆ H '' O) : AnalyticAt ℂ (Gm y' D) 0 :=
  by
  rw [analyticAt_iff_eventually_differentiableAt]
  have h0 : D.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, hD.zero]
  have h1 : Tendsto D.symm (𝓝 0) (𝓝 0) := by simpa [h0] using D.symm.continuous.tendsto 0
  exact
    (gr_ev tendsto_const_nhds h1 (by rw [Btt.Gr_M hy']; exact hδ0)).mono fun w hw =>
      gm_pt hD hy hy' hg hO hdyn hδ hw

/-- **the conclusions for normalized convergent homeomorphisms** -/
theorem mate_nm {y : M} (hQL : QL g V' V) (hG : Gl g V' y H O) (hδ0 : 0 < δ) (hδ : {z | Gr y z <
    δ} ⊆ H '' O)
    {h₀ : Tan U} {ψ φ : ℂ → ℂ} {R : ℝ} (S : Slice y U Q h₀) (cl : Collar g ψ φ R Q)
        (he : ∀ z ∈ closure U, fn h₀ z = g z) (hU : ∀ z ∈ closure U, Gr y (H z) < δ)
    {δ₁ : ℝ} (h1 : δ₁ ≤ 1) (h10 : 0 < δ₁) (h1Q : ∀ z, Gr y (H z) ≤ δ₁ → z ∈ Q) (hA :
        IsPreconnected A) (hA0 : 0 ∈ A) (hAc : IsCompact (closure A)) (hAO : A ⊆ O)
        (hAQ : ∀ z ∈ closure A, g z ∈ Q) (hAl : ∀ z ∈ A, Gr y (H z) ≤ δ₁)
    {p : ℕ → ℂ} {E' : ℕ → ℂ ≃ₜ ℂ} {E : ℂ ≃ₜ ℂ} (hpM : ∀ n, p n ∈ M) (hp : Tendsto p atTop (𝓝 (y :
        ℂ))) (hE' : ∀ n, Dt y (p n) H (E' n) K)
    (h : ∀ z, Jt (fun n => E' n) E z) (h' : ∀ z, Jt (fun n => (E' n).symm) E.symm z)
        (hid : ∀ z ∉ Kf g V', E (H z) = z) (h2 : ∀ᶠ n in atTop, deriv (deriv (Gm (p n) (E' n)))
        0 = 2) :
    TendstoUniformlyOn (fun n => Gm (p n) (E' n)) g atTop U ∧ TendstoLocallyUniformlyOn (fun n =>
        Im y (p n) H (E' n)) id atTop (Kf g V')ᶜ ∧ ∀ᶠ n in atTop, Fin1 g V' U A (p n) (Gm (p n)
        (E' n)) (Im y (p n) H (E' n)) := by
  have hyM : (y : ℂ) ∈ M := y.property
  have hKc : IsCompact (Kf g V') := hQL.isCompact_Kf
  have hoff : ∀ {z}, z ∉ Kf g V' → H z ∉ FJ y := fun hz h => hz (hG.iff.1 h)
  have hpre : H ⁻¹' (FJ y)ᶜ = (Kf g V')ᶜ := by ext z; exact not_congr hG.iff
  have hgO : DifferentiableOn ℂ g O := hQL.diff.mono hG.le
  obtain ⟨V₀, hUq⟩ := S.src
  have hUo := hUq.isOpen
  have hU0 : (0 : ℂ) ∈ U := hUq.zero_mem
  have hUc : IsCompact (closure U) := hUq.2.1
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have hQo : IsOpen Q := by
    have hs := ball_subset_ball (x := (0 : ℂ)) cl.hR.le
    rw [← cl.im]; exact (inv_R (cl.φd.mono hs) (cl.φi.mono hs)).1
  have heU : EqOn (fn h₀) g U := fun z hz => he z (subset_closure hz)
  -- the inverse of the limit
  have hs1 : ∀ w ∉ Kf g V', E.symm w = H w := fun w hw => by rw [Homeomorph.symm_apply_eq, hid w hw]
  have hs2 : ∀ w ∈ Kf g V', Gr y (E.symm w) = 0 := fun w hw => by
    rw [← fj0]; by_contra hcon
    obtain ⟨z, hz⟩ := H.surjective (E.symm w)
    have hzK : z ∉ Kf g V' := fun h => hcon (by rw [← hz]; exact hG.iff.2 h)
    have := hid z hzK
    rw [hz, E.apply_symm_apply] at this
    exact hzK (this ▸ hw)
  have hsl : ∀ {w ε : _}, 0 < ε → Gr y (H w) < ε → Gr y (E.symm w) < ε := fun {w ε} h0 hw => by
    by_cases hwK : w ∈ Kf g V'
    · rw [hs2 w hwK]; exact h0
    · rw [hs1 w hwK]; exact hw
  -- the limit map
  have hGj := gm_jt hp h h'
  have hGl : ∀ w, Gr y (E.symm w) < δ → DifferentiableAt ℂ (Gm y E) w := fun w hw => by
    obtain ⟨B, b1, b2, -, b3, -⟩ := jt_hol (gm_cont E) hGj (gm_ev hyM hpM hp hE' h' hgO hG.openO
        hG.dyn hδ hw)
    exact b3.differentiableAt (b1.mem_nhds b2)
  set N : Set ℂ := {z | Gr y (H z) < δ} with hN
  have hNo : IsOpen N := isOpen_lt ((Delay.Gr_continuous y).comp H.continuous) continuous_const
  have hKN : Kf g V' ⊆ N := fun z hz => by change Gr y (H z) < δ; rw [fj0.1 (hG.iff.2 hz)]; exact
      hδ0
  have hNO : N ⊆ O := fun z hz => by
    obtain ⟨u, hu, e⟩ := hδ (show Gr y (H z) < δ from hz)
    rwa [← H.injective e]
  have hlim : ∀ z ∈ N, Gm y E z = g z := eq_across hKc hNo hKN (fun z hz => (hGl z (hsl hδ0
      hz)).differentiableWithinAt) (hgO.mono hNO) fun z hz hzK => by
    have h3 : g z ∉ Kf g V' := fun h3 => hzK fun n => by
      cases n with
      | zero => exact hG.le (hNO hz)
      | succ n => exact h3 n
    rw [Gm, hs1 z hzK, ← hG.dyn z (hNO hz), hid _ h3]
  have hgj : ∀ z ∈ N, Jt (fun n => Gm (p n) (E' n)) g z := fun z hz => by have := hGj z; rwa [Jt,
      hlim z hz] at this
  have hun : TendstoUniformlyOn (fun n => Gm (p n) (E' n)) g atTop (closure U) :=
      jt_unif hUc (hgO.continuousOn.mono fun z hz => hNO (hU z hz)) fun z hz => hgj z (hU z hz)
  refine ⟨hun.mono subset_closure, jt_loc continuousOn_id fun z hz => ?_, ?_⟩
  · have h3 : Tendsto (fun u : ℕ × ℂ => Bc y (p u.1) (H u.2)) (atTop ×ˢ 𝓝 z) (𝓝 (H z)) :=
      bc_lim hyM (hp.comp tendsto_fst) ((H.continuous.tendsto z).comp tendsto_snd) (hoff hz)
    have h4 : Tendsto (fun u : ℕ × ℂ => E' u.1 (Bc y (p u.1) (H u.2))) (atTop ×ˢ 𝓝 z)
        (𝓝 (E (H z))) := (h (H z)).at tendsto_fst h3
    rw [hid z hz] at h4; exact h4
  -- large indices
  have e1 : ∀ᶠ n in atTop, ∀ z ∈ closure U, DifferentiableAt ℂ (Gm (p n) (E' n)) z :=
    tube (P := fun n z => DifferentiableAt ℂ (Gm (p n) (E' n)) z) hUc fun z hz => gm_ev hyM hpM hp
        hE' h' hgO hG.openO hG.dyn hδ (hsl hδ0 (hU z hz))
  have e2 : ∀ᶠ n in atTop, ∀ z ∈ closure A, Gm (p n) (E' n) z ∈ Q := tube (P := fun n z => Gm (p
      n) (E' n) z ∈ Q) hAc fun z hz => by
    have h3 := hGj z
    have h4 : Gm y E z ∈ Q := by
      have h7 : Gr y (H z) ≤ δ₁ := closure_minimal (s := A) (t := {z | Gr y (H z) ≤ δ₁})
          hAl (isClosed_le ((Delay.Gr_continuous y).comp H.continuous) continuous_const) hz
      rw [hlim z (hU z (subset_closure (hQU (h1Q z h7))))]; exact hAQ z hz
    exact h3.eventually (hQo.mem_nhds h4)
  have e3 : ∀ᶠ n in atTop, ∀ w, Gr (p n) w ≤ δ₁ → E' n w ∈ Q := lev hpM hp h hQo h1 fun w hw => by
    by_cases hwJ : w ∈ FJ y
    · by_contra hcon
      have h3 : E w ∉ Kf g V' := fun h4 => hcon (h1Q _ (by rw [fj0.1 (hG.iff.2 h4)]; exact h10.le))
      have h4 := hs1 _ h3
      rw [E.symm_apply_apply] at h4
      exact h3 (hG.iff.1 (h4 ▸ hwJ))
    · obtain ⟨z, rfl⟩ := H.surjective w
      rw [hid z fun h => hwJ (hG.iff.2 h)]
      exact h1Q z hw
  -- the maps in the slice
  have e4 : ∀ᶠ n in atTop, QL (Gm (p n) (E' n)) (cs (Gm (p n) (E' n)) U Q) Q := by
    obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff.1 (cl.continued hUo S.subQ heU one_lt_two)
    filter_upwards [e1, h2, Metric.tendstoUniformlyOn_iff.1 hun (ε / 2) (half_pos hε)]
        with n a1 a2 a3
    have hGa : AnalyticAt ℂ (Gm (p n) (E' n)) 0 := gm_an (hE' n) hyM (hpM n) hgO hG.openO hG.dyn
        hδ0 hδ
    have hnr : Nrm (Gm (p n) (E' n)) := nrm_of hGa (gm_crit (hE' n).zero hGa) a2
    obtain ⟨k, hk⟩ := exists_tan (U := U) (F := fun z => Gm (p n) (E' n) z - z ^ 2)
        (hUc.isBounded.subset subset_closure)
      (DifferentiableOn.diffContOnCl fun z hz => ((a1 z hz).sub (differentiable_pow
          2).differentiableAt).differentiableWithinAt) (hnr.congr_left fun z => by ring)
    have hke : ∀ z ∈ closure U, fn k z = Gm (p n) (E' n) z :=
        fun z hz => by rw [fn_of k hz, hk ⟨z, hz⟩]; ring
    have hkU : EqOn (fn k) (Gm (p n) (E' n)) U := fun z hz => hke z (subset_closure hz)
    have h3 : dist k h₀ < ε := by
      rw [dist_eq_norm]
      refine (tan_dist_le (half_pos hε).le fun z hz => ?_).trans_lt (half_lt_self hε)
      rw [hke z hz, he z hz, ← dist_eq_norm, dist_comm]; exact (a3 z hz).le
    have h4 := (hB h3).1
    rw [cs_congr hkU] at h4
    refine h4.congr fun z hz => hkU ?_
    exact (connectedComponentIn_subset _ _ hz).1
  filter_upwards [e1, h2, e2, e3, e4] with n a1 a2 a3 a4 a5
  set Gn := Gm (p n) (E' n) with hGn
  have hGa : AnalyticAt ℂ Gn 0 := gm_an (hE' n) hyM (hpM n) hgO hG.openO hG.dyn hδ0 hδ
  have hnr : Nrm Gn := nrm_of hGa (gm_crit (hE' n).zero hGa) a2
  have hFQ : ∀ w ∈ FJ (p n), E' n w ∈ Q := fun w hw => a4 w (by rw [fj0.1 hw]; exact h10.le)
  have hFs : E' n '' FJ (p n) ⊆ cs Gn U Q := by
    refine ((fj_conn (hpM n)).image _ (E'
        n).continuous.continuousOn).isPreconnected.subset_connectedComponentIn ⟨0, hpM n,
        (hE' n).zero⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hQU (hFQ w hw), ?_⟩
    rw [hGn, Gm, (E' n).symm_apply_apply]; exact hFQ _ (fj_iff.2 hw)
  have hkf : Kf Gn (cs Gn U Q) = E' n '' FJ (p n) := kf_gm (a5.2.1.isBounded.subset
      subset_closure) hFs
  have hId : DifferentiableOn ℂ (Im y (p n) H (E' n)) (Kf g V')ᶜ := hpre ▸ (hE' n).out
  have hIi : InjOn (Im y (p n) H (E' n)) (Kf g V')ᶜ := fun a ha b hb e => H.injective (bc_inj hyM
      (hpM n) (hoff ha) (hoff hb) ((E' n).injective e))
  refine ⟨fun z hz => (a1 z (subset_closure hz)).differentiableWithinAt, hnr, ⟨_, _, a5, ?_,
      fun z hz => (connectedComponentIn_subset _ _ hz).1, gm_cls (hpM n) (hE' n) a5 hFs, ?_⟩, hId,
      hIi, ?_, ?_⟩
  · exact hA.subset_connectedComponentIn hA0 fun z hz => ⟨hQU (h1Q z (hAl z hz)),
      a3 z (subset_closure hz)⟩
  · rw [hkf, ← image_compl_eq (E' n).bijective, ← bc_img hyM (hpM n), ← hpre]
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨H z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ := H.surjective u
      exact ⟨z, hu, rfl⟩
  · refine pole hKc hId hIi ?_
    exact (E' n).isClosedEmbedding.tendsto_cocompact.comp ((bc_inf hyM (hpM n)).comp
        H.isClosedEmbedding.tendsto_cocompact)
  · intro z hz
    have hzJ := hoff hz.2
    refine ⟨hQU (a4 _ ?_), gm_dyn hyM (hpM n) (hG.dyn z (hAO hz.1)) hzJ⟩
    rw [bc_gr hyM (hpM n) hzJ]; exact hAl z hz.1

/-! ## the normalization -/

lemma gm_mul (D : ℂ ≃ₜ ℂ) {c : ℂ} (hc : c ≠ 0) : Gm y' (mulH D hc) = fun w => c * Gm y' D (w / c)
    := by
  funext w; rw [Gm, mulH_apply, mulH_symm]; rfl

lemma scale2 {G : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hG : AnalyticAt ℂ G 0) :
    deriv (deriv fun w => c * G (w / c)) 0 = deriv (deriv G) 0 / c :=
  by
  have t0 : ∀ z : ℂ, HasDerivAt (fun z : ℂ => z / c) (1 / c) z := fun z =>
    (hasDerivAt_id z).div_const c
  have t1 : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ G (z / c) :=
    by
    have : Tendsto (fun z : ℂ => z / c) (𝓝 0) (𝓝 0) := by
      simpa using (t0 0).continuousAt.tendsto
    exact this.eventually hG.eventually_analyticAt
  have t2 : deriv (fun w => c * G (w / c)) =ᶠ[𝓝 0] fun z => deriv G (z / c) :=
    by
    filter_upwards [t1] with z hz
    have h5 : HasDerivAt (fun w => G (w / c)) (deriv G (z / c) * (1 / c)) z :=
      HasDerivAt.comp (h₂ := G) (h := fun z => z / c) z
        hz.differentiableAt.hasDerivAt (t0 z)
    rw [(h5.const_mul c).deriv]; field_simp
  rw [t2.deriv_eq]
  have h2 : HasDerivAt (deriv G) (deriv (deriv G) 0) (0 / c) := by
    rw [zero_div]; exact hG.deriv.differentiableAt.hasDerivAt
  have h5 :
    HasDerivAt (fun w => deriv G (w / c)) (deriv (deriv G) 0 * (1 / c)) 0 :=
    HasDerivAt.comp (h₂ := deriv G) (h := fun z => z / c) 0 h2 (t0 0)
  rw [h5.deriv]; ring

/-- the normalization: the second derivative of the conjugate map at `0` is `2` -/
def nmz (y' : ℂ) (D : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := by
  classical exact if h : deriv (deriv (Gm y' D)) 0 / 2 ≠ 0 then mulH D h else D

lemma nmz_of {D : ℂ ≃ₜ ℂ} (h : deriv (deriv (Gm y' D)) 0 / 2 ≠ 0) : nmz y' D = mulH D h :=
  by rw [nmz, dite_eq_left h]

lemma nmz_dt {D : ℂ ≃ₜ ℂ} (hD : Dt y y' H D K) : Dt y y' H (nmz y' D) K := by
  by_cases h : deriv (deriv (Gm y' D)) 0 / 2 ≠ 0
  · rw [nmz_of h]; exact hD.mul h
  · rw [nmz, dite_eq_right h]; exact hD

lemma nmz_two {D : ℂ ≃ₜ ℂ} (h : deriv (deriv (Gm y' D)) 0 / 2 ≠ 0)
    (hG : AnalyticAt ℂ (Gm y' D) 0) : deriv (deriv (Gm y' (nmz y' D))) 0 = 2 :=
  by
  rw [nmz_of h, gm_mul, scale2 h hG, div_div_cancel₀]
  intro h0; exact h (by rw [h0, zero_div])

/-- the normalized homeomorphisms converge -/
lemma nmz_lim {p : ℕ → ℂ} {D : ℕ → ℂ ≃ₜ ℂ} {E₀ : ℂ ≃ₜ ℂ} {a : ℂ} (ha : a⁻¹ ≠ 0)
    (h : Tendsto (fun n => deriv (deriv (Gm (p n) (D n))) 0) atTop (𝓝 (2 / a)))
    (hG : ∀ n, AnalyticAt ℂ (Gm (p n) (D n)) 0) (j1 : ∀ z, Jt (fun n => D n) E₀ z)
    (j2 : ∀ z, Jt (fun n => (D n).symm) E₀.symm z) :
    (∀ z, Jt (fun n => nmz (p n) (D n)) (mulH E₀ ha) z) ∧
      (∀ z, Jt (fun n => (nmz (p n) (D n)).symm) (mulH E₀ ha).symm z) ∧
        ∀ᶠ n in atTop, deriv (deriv (Gm (p n) (nmz (p n) (D n)))) 0 = 2 :=
  by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ n, deriv (deriv (Gm (p n) (D n))) 0 / 2 = c n :=
    ⟨_, fun _ => rfl⟩
  have hcl : Tendsto c atTop (𝓝 a⁻¹) :=
    by
    have h1 := (h.div_const 2).congr hc
    rwa [show 2 / a / 2 = a⁻¹ by have := inv_ne_zero ha; rw [inv_inv] at this; field_simp] at
      h1
  have hc0 : ∀ᶠ n in atTop, c n ≠ 0 := hcl.eventually_ne ha
  have hcp : ∀ z : ℂ, Tendsto (fun u : ℕ × ℂ => c u.1) (atTop ×ˢ 𝓝 z) (𝓝 a⁻¹) := fun z =>
    hcl.comp tendsto_fst
  have hc1 : ∀ z : ℂ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, c u.1 ≠ 0 := fun z =>
    tendsto_fst.eventually hc0
  have k1 : ∀ n, c n ≠ 0 → ∀ z, nmz (p n) (D n) z = c n * D n z := fun n hn z => by
    rw [nmz_of (by rw [hc]; exact hn), mulH_apply, hc]
  have k2 : ∀ n, c n ≠ 0 → ∀ z, (nmz (p n) (D n)).symm z = (D n).symm (z / c n) :=
    fun n hn z => by rw [nmz_of (by rw [hc]; exact hn), mulH_symm, hc]
  refine
    ⟨fun z => ?_, fun z => ?_, hc0.mono fun n hn => nmz_two (by rw [hc]; exact hn) (hG n)⟩
  · have h3 : Tendsto (fun u : ℕ × ℂ => D u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (E₀ z)) := j1 z
    exact ((hcp z).mul h3).congr' ((hc1 z).mono fun u hu => (k1 _ hu _).symm)
  · have h3 : Tendsto (fun u : ℕ × ℂ => u.2 / c u.1) (atTop ×ˢ 𝓝 z) (𝓝 (z / a⁻¹)) :=
      tendsto_snd.div (hcp z) ha
    have h4 :
      Tendsto (fun u : ℕ × ℂ => (D u.1).symm (u.2 / c u.1)) (atTop ×ˢ 𝓝 z)
        (𝓝 (E₀.symm (z / a⁻¹))) :=
      (j2 _).at tendsto_fst h3
    rw [Jt, mulH_symm]
    exact h4.congr' ((hc1 z).mono fun u hu => (k2 _ hu _).symm)

/--
what holds along a subsequence of every sequence of parameters holds along every sequence -/
lemma subs {y : M} {P : M → Prop}
    (h : ∀ q : ℕ → M, Tendsto q atTop (𝓝 y) → ∃ φ : ℕ → ℕ, ∀ᶠ n in atTop, P (q (φ n)))
    {q : ℕ → M} (hq : Tendsto q atTop (𝓝 y)) : ∀ᶠ n in atTop, P (q n) :=
  by
  by_contra hcon
  obtain ⟨τ, hτ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨φ, h2⟩ := h _ (hq.comp hτ.tendsto_atTop)
  obtain ⟨n, hn⟩ := h2.exists
  exact h1 (φ n) hn

/-- **`Mating` is a theorem** -/
theorem mating : Mating := by
  intro y g V' V q hy hQL hn hC hq
  have hyM : (y : ℂ) ∈ M := y.property
  obtain ⟨H, O, hG⟩ := glob hQL hC
  obtain ⟨K₀, hK₀⟩ := hG.qc
  have hgO : DifferentiableOn ℂ g O := hQL.diff.mono hG.le
  have hKl : ∀ z ∈ Kf g V', Gr y (H z) = 0 := fun z hz => fj0.1 (hG.iff.2 hz)
  have hGc : Continuous fun z => Gr y (H z) := (Delay.Gr_continuous y).comp H.continuous
  obtain ⟨δ, hδ0, hδ⟩ := exists_level hyM (H.isOpenMap _ hG.openO)
      (by rw [← hG.img]; exact image_mono hG.sub)
  have hKN : Kf g V' ⊆ {z | Gr y (H z) < δ} :=
    fun z hz => by change Gr y (H z) < δ; rw [hKl z hz]; exact hδ0
  obtain ⟨U, Q, h₀, ψ, φ, R, S, cl, hU, hKQ, he⟩ := exists_slice hQL hn hC (isOpen_lt hGc
      continuous_const) hKN
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have hQo : IsOpen Q := by
    have hs := ball_subset_ball (x := (0 : ℂ)) cl.hR.le
    rw [← cl.im]; exact (inv_R (cl.φd.mono hs) (cl.φi.mono hs)).1
  obtain ⟨δ₂, h20, h2⟩ := exists_level hyM (H.isOpenMap _ hQo)
      (by rw [← hG.img]; exact image_mono hKQ)
  set δ₁ := min (δ₂ / 2) 1 with hδ₁
  have h10 : 0 < δ₁ := lt_min (half_pos h20) one_pos
  have h1Q : ∀ z, Gr y (H z) ≤ δ₁ → z ∈ Q := fun z hz => by
    obtain ⟨u, hu, e⟩ := h2 (show Gr y (H z) < δ₂ from (hz.trans (min_le_left _ _)).trans_lt
        (half_lt_self h20))
    rwa [← H.injective e]
  -- the small neighborhood
  obtain ⟨A, V₁, hA, hAN, hKA⟩ := hQL.deep hC.1 ((isOpen_lt hGc continuous_const : IsOpen {z | Gr
      y (H z) < δ₁}).inter (hgO.continuousOn.isOpen_inter_preimage hG.openO hQo))
    (fun z hz => ⟨by change Gr y (H z) < δ₁; rw [hKl z hz]; exact h10, hG.sub hz, hKQ (Kf_maps hz)⟩)
  have hAN' := subset_closure.trans hAN
  -- the homeomorphisms
  obtain ⟨K, hK⟩ := exists_dt (y := y) hK₀ hyM
  choose! D hD hD1 using hK
  set E : M → ℂ ≃ₜ ℂ := fun x => nmz x (D x) with hE
  have hEd : ∀ x : M, Dt y x H (E x) K := fun x => nmz_dt (hD x x.property)
  have hUO : ∀ z ∈ closure U, Gr y (H z) < δ := fun z hz => (hU hz).1
  have main : ∀ q : ℕ → M, Tendsto q atTop (𝓝 y) → ∃ φ : ℕ → ℕ, TendstoUniformlyOn (fun n => Gm (q
      (φ n)) (E (q (φ n)))) g atTop U ∧
      TendstoLocallyUniformlyOn (fun n => Im y (q (φ n)) H (E (q (φ n)))) id atTop (Kf g V')ᶜ ∧ ∀ᶠ
          n in atTop, Fin1 g V' U A (q (φ n)) (Gm (q (φ n)) (E (q (φ n)))) (Im y (q (φ n))
          H (E (q (φ n)))) := fun q hq => by
    obtain ⟨φ, E₀, hφ, hE₀, j1,
        j2⟩ := sublim (D := fun n => D (q n)) (fun n => (hD _ (q n).property).qc)
        (fun n => (hD _ (q n).property).zero) (fun n => hD1 _ (q n).property)
    have hp : Tendsto (fun n => ((q (φ n) : M) : ℂ)) atTop (𝓝 (y : ℂ)) :=
        (continuous_subtypeVal.tendsto y).comp (hq.comp hφ.tendsto_atTop)
    obtain ⟨a, ha, a1, a2⟩ := lim_aff hy hQL hn hC hG hδ0 hδ (p := fun n => (q (φ n) : ℂ))
        (fun n => (q (φ n)).property) hp (fun n => hD _ (q (φ n)).property) hE₀ j1 j2
    have hai : a⁻¹ ≠ 0 := inv_ne_zero ha
    obtain ⟨b1, b2, b3⟩ := nmz_lim (p := fun n => (q (φ n) : ℂ)) (D := fun n => D (q (φ n)))
        hai a2 (fun n => gm_an (hD _ (q (φ n)).property) hyM (q (φ n)).property hgO hG.openO hG.dyn
            hδ0 hδ) j1 j2
    exact ⟨φ, mate_nm (E := mulH E₀ hai) (E' := fun n => E (q (φ n))) hQL hG hδ0 hδ S cl he hUO
        (min_le_right _ _) h10 h1Q hA.isPreconnected hA.zero_mem hA.2.1 (fun z hz => (hAN'
        hz).1.2.1) (fun z hz => (hAN hz).1.2.2)
      (fun z hz => (hAN' hz).1.1.le) (fun n => (q (φ n)).property) hp (fun n => hEd _) b1 b2
          (fun z hz =>
          by rw [mulH_apply, a1 z hz, inv_mul_cancel_left₀ ha]) b3⟩
  -- all sequences
  have hKo : IsOpen (Kf g V')ᶜ := hQL.isCompact_Kf.isClosed.isOpen_compl
  refine ⟨U, A, fun n => Gm (q n) (E (q n)), fun n => Im y (q n) H (E (q n)),
      S.src.choose_spec.isOpen, hA.isOpen, hKA, fun z hz => hQU (h1Q z (hAN' hz).1.1.le),
      fun z hz => (hU (subset_closure hz)).2, ?_, ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => subs (P := fun x => ∀ z ∈ U, dist (g z)
      (Gm x (E x) z) < ε) (fun q hq => ?_) hq
    obtain ⟨φ, b1, -, -⟩ := main q hq
    exact ⟨φ, Metric.tendstoUniformlyOn_iff.1 b1 ε hε⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hKo]
    intro C hC hCc
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => subs (P := fun x => ∀ z ∈ C, dist (id z)
        (Im y x H (E x) z) < ε) (fun q hq => ?_) hq
    obtain ⟨φ, -, b1, -⟩ := main q hq
    exact ⟨φ, Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact
        hKo).1 b1 C hC hCc) ε hε⟩
  · refine subs (P := fun x => Fin1 g V' U A x (Gm x (E x)) (Im y x H (E x))) (fun q hq => ?_) hq
    obtain ⟨φ, -, -, b1⟩ := main q hq
    exact ⟨φ, b1⟩

end MLC.Ly
