/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEE
public import LeanPool.MandelbrotLocalConnectivity.PbEE

/-!
# Tools for the pull-back argument (`Tun.PullBack`), XXIV: lifts of quasiconformal homeomorphisms

Proof: `notes-review/PullBack-proof.md`, 6.1.
* `qc_lift`: a quasiconformal homeomorphism `H` of the plane has a lift `D`, `H ∘ f_x = f_{H x} ∘
  D`, with the same dilatation bound;
* `sign_eq`: two lifts that agree up to sign on `f^{-k}(Z)`, and at large potentials, are equal on
  `f^{-k}(Z)`;
* `exists_seq`: **the sequence of lifts**. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open NoWanderingDomains

/-- **the lift of a quasiconformal homeomorphism by quadratic polynomials** -/
theorem qc_lift (x : ℂ) {H : ℂ ≃ₜ ℂ} {κ : ℝ} (hH : IsQCGeometric H κ) : ∃ D : ℂ ≃ₜ ℂ,
    IsQCGeometric D κ ∧ D 0 = 0 ∧ ∀ z, H (f x z) = f (H x) (D z) := by
  obtain ⟨b, hbk, hb⟩ := isQCAnalytic_of_isQCGeometric hH.1 hH
  have hκ := hH.1
  set k := (κ - 1) / (κ + 1) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := by rw [hk, div_lt_one (by linarith)]; linarith
  have hkκ : (1 + k) / (1 - k) = κ := by rw [hk]; field_simp; ring
  have hfc : Continuous (f x) := by unfold f; fun_prop
  -- the coefficient of the lift
  have hb1 : ∀ᵐ z, ‖b.μ z‖ ≤ b.normInf := by
    filter_upwards [TnE.ae_bd hb, TnE.ae_det hH, hb.2.2] with z a1 a2 a3
    rw [a3, norm_mul] at a1
    exact le_of_mul_le_mul_right a1 (norm_pos_iff.2 (Mr.dz_ne_zero a2.2))
  obtain ⟨b', hb', hbk'⟩ := Str.exists_beltrami (μ := fun z => b.μ (f x z) * conj (2 * z)
      / (2 * z)) (k := k) (((b.measurable.comp hfc.measurable).mul (by fun_prop)).div (by
      fun_prop)) hk0 hk1 (by
    filter_upwards [TnE.ae_f (x := x) hb1] with z hz
    rw [norm_div, norm_mul, RCLike.norm_conj]
    by_cases h0 : ‖2 * z‖ = 0
    · rw [h0, div_zero]; exact hk0
    · rw [mul_div_cancel_right₀ _ h0]; exact hz.trans hbk)
  obtain ⟨g, hg⟩ := mrmt_exists b'
  set E : ℂ ≃ₜ ℂ := hg.1.1.homeomorph g with hEdef
  have hE : IsQCAnalytic E b' := hg
  -- the quotient is a quadratic polynomial
  obtain ⟨L, hL⟩ := Str.mqc_global hb
  have hc : ∀ᵐ z, dzbar (fun u => H (f x u)) z = b'.μ z * dz (fun u => H (f x u)) z := by
    have h1 : ∀ᵐ z, DifferentiableAt ℝ H z ∧ dzbar H z = b.μ z * dz H z := by
      filter_upwards [IsQCAnalytic.ae_differentiableAt hb, hb.2.2] with z a1 a3 using ⟨a1, a3⟩
    have h2 : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [TnE.ae_f (x := x) h1, h2] with z ⟨a1, a2⟩ a3
    obtain ⟨e1, e2⟩ := Str.comp_right (F := H) (G := f x) a1 (TnE.df z)
    rw [e1, e2, a2, hb']; field_simp
  set P : ℂ → ℂ := fun ζ => H (f x (E.symm ζ)) with hP
  have hPd : ∀ ζ, ζ ≠ E.symm.symm 0 → DifferentiableAt ℂ P ζ := fun ζ hζ => by
    set p := E.symm ζ with hp
    have hp0 : p ≠ 0 := fun h => hζ (by rw [Homeomorph.symm_symm, ← h, hp, E.apply_symm_apply])
    obtain ⟨L₂, hL₂⟩ := Str.comp (h := H) (s := f x) hL (Str.of_hol (Str.HP_open p)
        (fun w _ => (TnE.df w).differentiableAt.differentiableWithinAt) (fun a ha b hb e =>
        Str.HP_inj p ha hb (add_right_cancel e))) (mapsTo_univ _ _)
    have h1 := Str.hol_quot hE hL₂ (hc.mono fun z h _ => h)
    exact h1.differentiableAt ((E.isOpenMap _ (Str.HP_open p)).mem_nhds ⟨p, Str.mem_HP hp0,
        E.apply_symm_apply ζ⟩)
  obtain ⟨a, β, ha, hab⟩ := Str.quad_of_fold (P := P) (v := E.symm) (H.continuous.comp (hfc.comp
      E.symm.continuous)) hPd fun ζ ζ' => by
    rw [hP]
    simp only [H.injective.eq_iff, f, add_left_inj]
    exact sq_eq_sq_iff_eq_or_eq_neg
  have h1 : ∀ z, H (f x z) = a * (E z - E 0) ^ 2 + β := fun z => by
    have := hab (E z); simp only [hP, E.symm_apply_apply] at this; exact this
  have hβ : β = H x := by have := h1 0; rw [show f x 0 =
    x by simp [f], sub_self] at this; rw [this]; ring
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = a := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hs0 : s ≠ 0 := fun h => ha (by rw [← hs, h]; simp)
  let D : ℂ ≃ₜ ℂ := (E.trans (Homeomorph.subRight (E 0))).trans (Homeomorph.mulLeft₀ s hs0)
  have hD : ∀ z, D z = s * (E z - E 0) := fun z => rfl
  refine ⟨D, ?_, by rw [hD, sub_self, mul_zero], fun z => by rw [h1, hβ, hD, f, ← hs]; ring⟩
  have h2 := isQCGeometric_affine_comp (d := -(s * E 0)) (TnE.geo_le hE hbk' hk1) hs0
  rw [hkκ] at h2
  have h3 : (affineMap s (-(s * E 0)) ∘ E : ℂ → ℂ) = D :=
    by funext z; rw [Function.comp, affineMap_apply, hD]; ring
  rwa [h3] at h2

/-- the union of the closed sectors -/
def Zc (c : ℂ) (n : ℕ) (y y' : ℂ) (t t' : ℝ) : Set ℂ :=
  {x | ∃ i < n, ∃ z ∈ closure (Sec' (Rb c) n y y' t t'), (f c)^[i] z = x}

lemma zc_sub {c : ℂ} {n : ℕ} {y y' : ℂ} {t t' : ℝ} :
    Zc c n y y' t t' ⊆ closure (Uo c n y y' t t') :=
  by
  rintro _ ⟨i, hi, z, hz, rfl⟩
  exact map_mem_closure (f_cont c i) hz fun w hw => ⟨i, hi, w, hw, rfl⟩

section
variable {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
  {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ}

/-- **the sign of the lift** -/
theorem sign_eq (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁) {D E : ℂ → ℂ} (hD : Continuous D)
    (hE : Continuous E) (hE0 : ∀ z, z ≠ 0 → E z ≠ 0) {δ : ℝ} (hfar : ∀ θ u, δ < u → D (Rb c₁ θ u)
    = E (Rb c₁ θ u)) (k : ℕ)
    (hsq : ∀ z, (f c₁)^[k] z ∈ Zc c₁ n y₁ y₁' t t' → D z ^ 2 = E z ^ 2) : ∀ z, (f c₁)^[k]
        z ∈ Zc c₁ n y₁ y₁' t t' → D z = E z := by
  have hZU : Uo c₁ n y₁ y₁' t t' ⊆ Zc c₁ n y₁ y₁' t t' := by rintro _ ⟨i, hi, z, hz, rfl⟩; exact ⟨i,
    hi, z, subset_closure hz, rfl⟩
  have hk : Continuous (f c₁)^[k] := f_cont c₁ k
  have hko : IsOpenMap (f c₁)^[k] := Pseudo.isOpenMap_iter c₁ k
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X₁.A
  obtain ⟨m1, m2, -, -⟩ := Dyn.num X₁.A.C
  have h0f : (0 : ℂ) ∈ fill c₁ := zero_fill X₁.hc
  have key : ∀ z, (f c₁)^[k] z ∈ Uo c₁ n y₁ y₁' t t' → z ≠ 0 → D z = E z := fun z hz hz0 => by
    obtain ⟨i, hi, w, hw, e⟩ := hz
    set A := (f c₁)^[i] '' Sec' (Rb c₁) n y₁ y₁' t t' with hA
    have hAo : IsOpen A := X₁.piece_open i
    set W := connectedComponentIn ((f c₁)^[k] ⁻¹' A) z with hW
    have hzA : z ∈ (f c₁)^[k] ⁻¹' A := ⟨w, hw, e⟩
    have hWs : W ⊆ (f c₁)^[k] ⁻¹' A := connectedComponentIn_subset _ _
    have hWo : IsOpen W := (hAo.preimage hk).connectedComponentIn
    have h1 : A ⊆ (f c₁)^[k] '' W := by
      refine McL.onto_of_proper hk hko hWo ⟨z, mem_connectedComponentIn hzA⟩ hWs hAo
          (isPreconnected_connectedComponentIn.image _ (f_cont c₁ i).continuousOn)
          fun C hC hCc => ?_
      have e : W ∩ (f c₁)^[k] ⁻¹' C = closure W ∩ (f c₁)^[k] ⁻¹' C := Subset.antisymm
          (inter_subset_inter_left _ subset_closure) fun w hw => ⟨McL.comp_rel_closed hw.1 (hC
          hw.2), hw.2⟩
      rw [e]; exact ((proper_iter c₁ k).isCompact_preimage hCc).inter_left isClosed_closure
    -- a point of large potential
    set v := 2 ^ k * (max δ 0 + 1) with hv
    have hv0 : 0 < v := by positivity
    have h2 : (f c₁)^[i] (Rb c₁ (t + (t' - t) / 2 ^ (n + 1)) v) ∈ A := ⟨_, X₁.A.mem_sec' ⟨by
        linarith, by linarith⟩ hv0, rfl⟩
    obtain ⟨p, hp, hp'⟩ := h1 h2
    have hpf : p ∉ fill c₁ := fun h => by
      have h3 := X₁.A.X.mem_iter h k
      rw [hp', X₁.A.X.step_iter _ _ _ hv0] at h3
      exact X₁.A.X.esc _ _ (by positivity) h3
    obtain ⟨θ, u, hu, rfl⟩ := X₁.A.sur p hpf
    have h4 : δ < u := by
      rw [X₁.A.X.step_iter _ _ _ hu, X₁.A.X.step_iter _ _ _ hv0] at hp'
      have h5 := ((X₁.A.X.inj _ _ _ _ (by positivity) (by positivity)).1 hp').1
      have h6 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      have h7 : 2 ^ k * (max δ 0 + 1) ≤ 2 ^ k * u := by rw [h5, ← hv]; nlinarith
      have h8 := le_of_mul_le_mul_left h7 (by positivity)
      linarith [le_max_left δ 0]
    have hp0 : Rb c₁ θ u ≠ 0 := fun h => hpf (by rw [h]; exact h0f)
    have h9 := (Short.isPreconnected_sdiff_singleton hWo isPreconnected_connectedComponentIn (0 :
        ℂ))
    exact h9.eq_of_sq_eq hD.continuousOn hE.continuousOn (fun q hq => hsq q (hZU (by
        obtain ⟨a, ha, e⟩ := hWs hq.1; exact ⟨i, hi, a, ha, e⟩))) (fun {q}
        hq => hE0 q hq.2) ⟨hp, hp0⟩ (hfar θ u h4) ⟨mem_connectedComponentIn hzA, hz0⟩
  have hcl : IsClosed {z | D z = E z} := isClosed_eq hD hE
  intro z hz
  have h1 : z ∈ closure ((f c₁)^[k] ⁻¹' Uo c₁ n y₁ y₁' t t') := by
    rw [← hko.preimage_closure_eq_closure_preimage hk]; exact zc_sub hz
  have hVo : IsOpen ((f c₁)^[k] ⁻¹' Uo c₁ n y₁ y₁' t t') := X₁.uo_open.preimage hk
  have h2 : closure ((f c₁)^[k] ⁻¹' Uo c₁ n y₁ y₁' t t' ∩ {0}ᶜ) ⊆ {z | D z = E z} :=
      closure_minimal (fun q hq => key q hq.1 hq.2) hcl
  exact h2 (closure_minimal ((dense_compl_singleton (0 : ℂ)).open_subset_closure_inter hVo)
      isClosed_closure h1)

/-- **the sequence of lifts** -/
theorem exists_seq (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
    (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂)
    (horb : ∀ j, (f c₁)^[j] c₁ ∈ Zc c₁ n y₁ y₁' t t') {H₀ : ℂ ≃ₜ ℂ} {κ : ℝ}
    (hq : IsQCGeometric H₀ κ) (hconj : ∀ z ∈ Zc c₁ n y₁ y₁' t t', H₀ (f c₁ z) = f c₂ (H₀ z))
    (hv : H₀ c₁ = c₂) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ θ u, δ < u → H₀ (Rb c₁ θ u) = Rb c₂ θ u) :
    ∃ G : ℕ → ℂ ≃ₜ ℂ,
      G 0 = H₀ ∧
        ∀ k,
          IsQCGeometric (G k) κ ∧
            G k c₁ = c₂ ∧
              (∀ θ u, δ / 2 ^ k < u → G k (Rb c₁ θ u) = Rb c₂ θ u) ∧
                (∀ z, G k (f c₁ z) = f c₂ (G (k + 1) z)) ∧
                  ∀ z, (f c₁)^[k] z ∈ Zc c₁ n y₁ y₁' t t' → G (k + 1) z = G k z :=
  by
  -- the lift that is the Böttcher conjugacy at large potentials
  have lift :
    ∀ (k : ℕ) (H : ℂ ≃ₜ ℂ),
      IsQCGeometric H κ →
        H c₁ = c₂ →
          (∀ θ u, δ / 2 ^ k < u → H (Rb c₁ θ u) = Rb c₂ θ u) →
            ∃ D : ℂ ≃ₜ ℂ,
              IsQCGeometric D κ ∧
                D 0 = 0 ∧
                  (∀ θ u, δ / 2 ^ (k + 1) < u → D (Rb c₁ θ u) = Rb c₂ θ u) ∧
                    ∀ z, H (f c₁ z) = f c₂ (D z) :=
    fun k H h1 h2 h3 => by
    obtain ⟨D, d1, d2, d3⟩ := qc_lift c₁ h1
    rw [h2] at d3
    have h0 : ∀ θ u, 0 < u → Rb c₂ θ u ≠ 0 := fun θ u hu h =>
      X₂.A.X.esc _ _ hu (by rw [h]; exact zero_fill X₂.hc)
    set T : Set (ℝ × ℝ) := univ ×ˢ Ioi (δ / 2 ^ (k + 1)) with hT
    have hpos : ∀ q ∈ T, 0 < q.2 := fun q hq =>
      (div_pos hδ (pow_pos two_pos (k + 1))).trans hq.2
    have hsub : ∀ q ∈ T, q ∈ (univ ×ˢ Ioi 0 : Set (ℝ × ℝ)) := fun q hq =>
      ⟨mem_univ _, hpos q hq⟩
    have hsq :
      EqOn ((fun q : ℝ × ℝ => D (Rb c₁ q.1 q.2)) ^ 2) ((fun q => Rb c₂ q.1 q.2) ^ 2) T :=
      fun q hq => by
      have h4 := d3 (Rb c₁ q.1 q.2)
      have h5 := X₁.A.X.step_iter 1 q.1 q.2 (hpos q hq)
      have h6 := X₂.A.X.step_iter 1 q.1 q.2 (hpos q hq)
      simp only [Function.iterate_one, pow_one] at h5 h6
      have h7 : δ / 2 ^ k < 2 * q.2 :=
        by
        have : δ / 2 ^ (k + 1) < q.2 := hq.2
        rw [pow_succ, ← div_div, div_lt_iff₀ two_pos] at this; linarith
      rw [h5, h3 _ _ h7, ← h6, f, f] at h4
      simp only [Pi.pow_apply]
      linear_combination -h4
    rcases
      (isPreconnected_univ.prod isPreconnected_Ioi : IsPreconnected T).eq_or_eq_neg_of_sq_eq
        (D.continuous.comp_continuousOn (X₁.A.X.cont.mono hsub)) (X₂.A.X.cont.mono hsub) hsq
        (fun {q} hq => h0 _ _ (hpos q hq)) with
      h4 | h4
    · exact ⟨D, d1, d2, fun θ u hu => h4 (x := (θ, u)) ⟨mem_univ _, hu⟩, d3⟩
    · let D' : ℂ ≃ₜ ℂ := D.trans (Homeomorph.mulLeft₀ (-1) (by norm_num))
      have hD' : ∀ z, D' z = -D z := fun z => by change (-1 : ℂ) * D z = _; ring
      refine
        ⟨D', ?_, by rw [hD', d2, neg_zero], fun θ u hu => ?_, fun z => by
          rw [d3, hD', f, f, neg_sq]⟩
      · have h5 := isQCGeometric_affine_comp (c := -1) (d := 0) d1 (by norm_num)
        have h6 : (affineMap (-1) 0 ∘ D : ℂ → ℂ) = D' :=
          by funext z; rw [Function.comp, affineMap_apply, hD']; ring
        rwa [h6] at h5
      · have := h4 (x := (θ, u)) ⟨mem_univ _, hu⟩
        have h7 : D (Rb c₁ θ u) = -Rb c₂ θ u := this
        rw [hD', h7, neg_neg]
          -- one step
  let Gd : ℕ → (ℂ ≃ₜ ℂ) × (ℂ ≃ₜ ℂ) → Prop := fun k q =>
    (IsQCGeometric q.1 κ ∧
        q.1 c₁ = c₂ ∧ ∀ θ u, δ / 2 ^ k < u → q.1 (Rb c₁ θ u) = Rb c₂ θ u) ∧
      (IsQCGeometric q.2 κ ∧
          q.2 c₁ = c₂ ∧ ∀ θ u, δ / 2 ^ (k + 1) < u → q.2 (Rb c₁ θ u) = Rb c₂ θ u) ∧
        (∀ z, q.1 (f c₁ z) = f c₂ (q.2 z)) ∧
          ∀ z, (f c₁)^[k] z ∈ Zc c₁ n y₁ y₁' t t' → q.2 z = q.1 z
  have hstep : ∀ k q, ∃ q', Gd k q → Gd (k + 1) q' ∧ q'.1 = q.2 := fun k q =>
    by
    by_cases hG : Gd k q
    swap
    · exact ⟨q, fun h => absurd h hG⟩
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8⟩ := hG
    obtain ⟨D, d1, d2, d3, d4⟩ := lift (k + 1) q.2 a4 a5 a6
    have h20 : q.2 0 = 0 := by
      have h1 := a7 0
      rw [show f c₁ 0 = c₁ by simp [f], a2, f] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h1)
    have h1 : ∀ z, (f c₁)^[k + 1] z ∈ Zc c₁ n y₁ y₁' t t' → D z = q.2 z :=
      by
      refine
        sign_eq X₁ D.continuous q.2.continuous
          (fun z hz h => hz (q.2.injective (by rw [h, h20]))) (δ := δ) (fun θ u hu => ?_)
          (k + 1) fun z hz => ?_
      · have e1 : δ / 2 ^ (k + 1) ≤ δ := div_le_self hδ.le (one_le_pow₀ one_le_two)
        have e2 : δ / 2 ^ (k + 1 + 1) ≤ δ := div_le_self hδ.le (one_le_pow₀ one_le_two)
        rw [d3 θ u (e2.trans_lt hu), a6 θ u (e1.trans_lt hu)]
      · have h2 := d4 z
        rw [a8 (f c₁ z) (by rw [← Function.iterate_succ_apply]; exact hz), a7 z, f, f] at h2
        linear_combination -h2
    exact
      ⟨(q.2, D), fun _ =>
        ⟨⟨⟨a4, a5, a6⟩, ⟨d1, by rw [h1 c₁ (horb _)]; exact a5, d3⟩, d4, h1⟩, rfl⟩⟩
  choose g hg using hstep
  obtain ⟨D, d1, d2, d3, d4⟩ := lift 0 H₀ hq hv (by simpa using hfar)
  have h00 : ∀ z, z ≠ 0 → D z ≠ 0 := fun z hz h => hz (D.injective (by rw [h, d2]))
  have h1 : ∀ z, (f c₁)^[0] z ∈ Zc c₁ n y₁ y₁' t t' → H₀ z = D z :=
    by
    refine
      sign_eq X₁ H₀.continuous D.continuous h00 (δ := δ) (fun θ u hu => ?_) 0 fun z hz => ?_
    · rw [hfar θ u hu,
        d3 θ u (lt_of_le_of_lt (div_le_self hδ.le (one_le_pow₀ one_le_two)) hu)]
    · have h2 := d4 z
      rw [hconj z hz, f, f] at h2
      linear_combination h2
  let s : ℕ → (ℂ ≃ₜ ℂ) × (ℂ ≃ₜ ℂ) := fun k => Nat.rec (H₀, D) (fun k q => g k q) k
  have hs : ∀ k, Gd k (s k) := fun k => by
    induction k with
    |
      zero =>
      have e1 : Gd 0 (H₀, D) :=
        ⟨⟨hq, hv, by simpa using hfar⟩, ⟨d1, by rw [← h1 c₁ (horb 0)]; exact hv, d3⟩, d4,
          fun z hz => (h1 z hz).symm⟩
      exact e1
    | succ k ih => exact (hg k (s k) ih).1
  have hs' : ∀ k, (s (k + 1)).1 = (s k).2 := fun k => (hg k (s k) (hs k)).2
  refine ⟨fun k => (s k).1, rfl, fun k => ?_⟩
  obtain ⟨⟨a1, a2, a3⟩, -, a7, a8⟩ := hs k
  exact ⟨a1, a2, a3, by simp only [hs']; exact a7, by simp only [hs']; exact a8⟩

end
end MLC.Pb
