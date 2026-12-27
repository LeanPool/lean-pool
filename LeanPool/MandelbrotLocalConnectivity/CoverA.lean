/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulC
public import LeanPool.MandelbrotLocalConnectivity.Funnel

/-! ## 1. The annular cover at an end of a plane domain -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.ArmLoop MLC.Cusp

/--
PROVED (`Uz.planeUnif`; uniformization theorem, textbook; e.g. [Mil90, Theorem 1.1 and Section
2]): a plane domain whose complement has at least two points has a holomorphic universal covering
by the
disk. `Cusp.Univ` states the covering property as the lifting of holomorphic maps of the disk.
-/
def PlaneUnif : Prop :=
  ∀ Y : Set ℂ, IsOpen Y → IsConnected Y → Yᶜ.Nontrivial → ∃ P, Univ Y P

/-- removing a full continuum from a domain does not disconnect it -/
lemma conn_sdiff {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsClosed K) {O : Set ℂ}
    (hO : IsOpen O) (hc : IsPreconnected O) (hKO : K ⊆ O) : IsPreconnected (O \ K) :=
  by
  obtain ⟨ρ, hρ, hfar⟩ := X.far hO hKO
  have he : (1 : ℝ) < Real.exp ρ := Real.one_lt_exp_iff.2 hρ
  set A : Set ℂ := (fun ζ => φ (exp ζ)) '' vstrip ρ with hA
  have hAc : IsPreconnected A :=
    convex_vstrip.isPreconnected.image _
      (X.φ_diff.continuousOn.comp continuous_exp.continuousOn fun ζ hζ => one_lt_exp_of hζ)
  have hAO : A ⊆ O \ K := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨hfar _ (one_lt_exp_of hζ) (exp_lt_of hζ), X.φ_notMem _
        (one_lt_exp_of hζ)⟩
  have hnear : ∀ x ∈ K, ∀ᶠ u in 𝓝 x, u ∈ K ∪ A := fun x hx =>
    by
    filter_upwards [X.near hx (sub_pos.2 he)] with u hu
    by_cases h : u ∈ K
    · exact Or.inl h
    · right
      have h1 := X.Θ_norm u h
      have h2 : ‖Θ u‖ < Real.exp ρ := by linarith [hu h]
      have h0 : Θ u ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ⟨log (Θ u), ?_, by simp only []; rw [exp_log h0, X.φ_Θ u h]⟩
      change (log (Θ u)).re ∈ Ioo 0 ρ
      rw [log_re]; exact ⟨Real.log_pos h1, (Real.log_lt_iff_lt_exp (by linarith)).2 h2⟩
  have hopen : ∀ U : Set ℂ, IsOpen U → A ⊆ U → IsOpen (U ∪ K) := fun U hU hAU =>
    isOpen_iff_mem_nhds.2 fun x hx =>
      by
      rcases hx with hx | hx
      · exact mem_of_superset (hU.mem_nhds hx) subset_union_left
      · filter_upwards [hnear x hx] with u hu
        rcases hu with h | h
        · exact Or.inr h
        · exact Or.inl (hAU h)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hUV hd
  have hOK : IsOpen (O \ K) := hO.sdiff hK
  have key :
    ∀ U V : Set ℂ,
      IsOpen U →
        IsOpen V → O \ K ⊆ U ∪ V → O \ K ∩ (U ∩ V) = ∅ → A ⊆ U → O \ K ⊆ U ∨ O \ K ⊆ V :=
    by
    intro U V hU hV hUV hd hAU
    have h1 :=
      (isPreconnected_iff_subset_of_disjoint.1 hc) ((O \ K ∩ U) ∪ K) (O \ K ∩ V)
        (hopen _ (hOK.inter hU) (subset_inter hAO hAU)) (hOK.inter hV)
        (fun u hu => by
          by_cases h : u ∈ K
          · exact Or.inl (Or.inr h)
          · rcases hUV ⟨hu, h⟩ with h' | h'
            · exact Or.inl (Or.inl ⟨⟨hu, h⟩, h'⟩)
            · exact Or.inr ⟨⟨hu, h⟩, h'⟩)
        (by
          rw [eq_empty_iff_forall_notMem]
          rintro u ⟨-, h1 | h1, h2⟩
          · have : u ∈ O \ K ∩ (U ∩ V) := ⟨h1.1, h1.2, h2.2⟩
            rw [hd] at this; exact this
          · exact h2.1.2 h1)
    rcases h1 with h1 | h1
    · left; intro u hu
      rcases h1 hu.1 with h | h
      · exact h.2
      · exact absurd h hu.2
    · right; intro u hu; exact (h1 hu.1).2
  rcases
    (isPreconnected_iff_subset_of_disjoint.1 hAc) U V hU hV (hAO.trans hUV)
      (by rw [← subset_empty_iff, ← hd]; exact inter_subset_inter_left _ hAO) with
    h | h
  · exact key U V hU hV hUV hd h
  · exact (key V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V U]) h).symm

/-- `Annul.strip_of_collar` with the end of the lifted collar -/
theorem strip_left {K E : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsClosed K) {J : Set ℝ}
  (hJ : (∃ h > 0, J = Ioo 0 h) ∨ J = Ioi 0 ∨ J = Iio 0)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (hqY : ∀ s : ℂ, s.re ∈ J → q s ∉ K ∪ E)
    (hper : ∀ s : ℂ, s.re ∈ J → q (s + 2 * π * I) = q s) {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
    (hΨ : ∀ ζ ∈ vstrip ρ, q (Ψ ζ) = φ (exp ζ)) : (J ⊆ Ioi 0) ∧ ToLeft J ρ Ψ ∧ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (re ⁻¹' J) ∧ (∀ s ∈ re ⁻¹' J, exp (g s) = Θ (q s)) ∧
      ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I := by
  have hp := Real.two_pi_pos
  have hJo := H.J_open
  have hSo : IsOpen (re ⁻¹' J) := hJo.preimage continuous_re
  have hSc : Convex ℝ (re ⁻¹' J : Set ℂ) := H.J_conn.convex.linear_preimage Complex.reLm
  have hqK : ∀ s ∈ re ⁻¹' J, q s ∈ Kᶜ := fun s hs h => hqY s hs (Or.inl h)
  have hΘq : DifferentiableOn ℂ (fun s => Θ (q s)) (re ⁻¹' J) := (X.Θ_diff hK).comp hq hqK
  have hΘ0 : ∀ s ∈ re ⁻¹' J, Θ (q s) ≠ 0 := fun s hs h => by
    have := X.Θ_norm _ (hqK s hs); rw [h, norm_zero] at this; linarith
  have hΘΨ : ∀ ζ ∈ vstrip ρ, Θ (q (Ψ ζ)) = exp ζ := fun ζ hζ => by rw [hΨ ζ hζ, X.Θ_φ _
    (one_lt_exp_of hζ)]
  -- `Ψ` leaves the compact sets
  have hc : ∀ C ⊆ J, IsCompact C → ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re ∉ C := by
    intro C hC hCc
    rcases C.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨1, one_pos, by simp [h0]⟩
    have hR : IsCompact (C ×ℂ Icc 0 (2 * π)) := hCc.reProdIm isCompact_Icc
    obtain ⟨z, hz, hmin⟩ := hR.exists_isMinOn ⟨(x : ℂ), by simpa [mem_reProdIm, hp.le] using hx⟩
      (hΘq.continuousOn.mono (fun s (hs : s ∈ C ×ℂ Icc 0 (2 * π)) => hC hs.1)).norm
    have h1 := X.Θ_norm _ (hqK z (hC hz.1))
    refine ⟨Real.log ‖Θ (q z)‖, Real.log_pos h1, fun ζ hζ hη hmem => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift (Ψ ζ)
    have h2 : ‖Θ (q z)‖ ≤ ‖Θ (q (Ψ ζ + n * (2 * π * I)))‖ := hmin (a := Ψ ζ + n * (2 * π * I))
      ⟨by simpa using hmem, hn⟩
    rw [← H.eqv_int hζ, hΘΨ _ (add_int_mem hζ n), exp_add_int_I, Complex.norm_exp] at h2
    have h3 := Real.exp_lt_exp.2 hη
    rw [Real.exp_log (by linarith)] at h3; linarith
  -- the logarithm
  have hsc : IsSimplyConnected (re ⁻¹' J : Set ℂ) := by
    obtain ⟨ζ, hζ⟩ : (vstrip ρ).Nonempty := ⟨((ρ / 2 : ℝ) : ℂ), by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith⟩
    have : ContractibleSpace (re ⁻¹' J : Set ℂ) := hSc.contractibleSpace ⟨Ψ ζ, H.maps ζ hζ⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨g, hgc, hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hSo hΘq.continuousOn (by
    rintro ⟨s, hs, h⟩; exact hΘ0 s hs h)
  have hge : ∀ s ∈ re ⁻¹' J, exp (g s) = Θ (q s) := fun s hs => hge hs
  have hgd : DifferentiableOn ℂ g (re ⁻¹' J) := differentiableOn_of_lift (p := exp) hSo hΘq hgc hge
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hpos : ∀ s ∈ re ⁻¹' J, 0 < (g s).re := fun s hs => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hge s hs)]; exact X.Θ_norm _ (hqK s hs)
  have hgΨ : ∀ ζ ∈ vstrip ρ, (g (Ψ ζ)).re = ζ.re := fun ζ hζ => by
    rw [← Real.exp_eq_exp, re_of_exp (hge _ (H.maps ζ hζ)), hΘΨ ζ hζ, Complex.norm_exp]
  have hmemJ : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hw : ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I := by
    have h1 : ∀ ζ ∈ vstrip ρ, ∀ ζ' ∈ vstrip ρ, g (Ψ ζ) - ζ = g (Ψ ζ') - ζ' := fun ζ hζ ζ' hζ' =>
      const_of_exp_eq_one (f := fun ζ => g (Ψ ζ) - ζ) convex_vstrip.isPreconnected ((hgc.comp H.cont
        H.maps).sub continuousOn_id)
        (fun z hz => by rw [exp_sub, hge _ (H.maps z hz), hΘΨ z hz, div_self (exp_ne_zero _)])
          hζ hζ'
    have hζ : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith
    intro s hs
    have h2 := const_of_exp_eq_one (f := fun s => g (s + 2 * π * I) - g s) hSc.isPreconnected
      ((hgc.comp (by fun_prop) hmemJ).sub hgc) (fun z hz => by
        rw [exp_sub, hge _ (hmemJ z hz), hge z hz, hper z hz, div_self (hΘ0 z hz)]) hs (H.maps _ hζ)
    have h3 := h1 (((ρ / 2 : ℝ) : ℂ) + 2 * π * I) (by have := add_int_mem hζ 1; rwa [Int.cast_one,
      one_mul] at this) _ hζ
    rw [← H.eqv _ hζ] at h2
    have h4 : g (Ψ (((ρ / 2 : ℝ) : ℂ) + 2 * π * I)) - g (Ψ ((ρ / 2 : ℝ) : ℂ)) = 2 * π * I :=
      by linear_combination h3
    rw [h4] at h2; linear_combination h2
  -- positivity and smallness of the means
  have mpos : ∀ x ∈ J, 0 < ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re := fun x hx => by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y _ => hpos _ (by simpa using
      hx)) hp
    exact ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (hgc.comp (by fun_prop)
      fun u hu => by simpa using hx))
  have mle : ∀ x ∈ J, ∀ η, (∀ y : ℝ, (g (x + y * I)).re ≤ η) → ∫ y in (0 : ℝ)..2 * π,
    (g (x + y * I)).re ≤ 2 * π * η := fun x hx η h => by
    have h1 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume)
      hp.le
      (ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (hgc.comp (by fun_prop)
        fun u hu => by simpa using hx)))
      (intervalIntegrable_const (c := η)) fun y _ => h y
    simpa using h1
  have shift := fun x hx x' hx' => mean_shift H.J_conn hgd hw (x := x) (x' := x') hx hx'
  -- the right end is impossible
  have hleft : ToLeft J ρ Ψ := by
    refine (H.ends hc).resolve_right fun hr => ?_
    have Hr := H.refl
    have hl' : ToLeft (Neg.neg ⁻¹' J) ρ (fun ζ => -(starRingEnd ℂ) (Ψ ζ)) := fun x hx => by
      obtain ⟨η, h1, h2⟩ := hr (-x) hx
      exact ⟨η, h1, fun ζ hζ h3 => by have := h2 ζ hζ h3; simp; linarith⟩
    obtain ⟨x, hx⟩ : J.Nonempty := by
      rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
      · exact ⟨h / 2, by constructor <;> linarith⟩
      · exact ⟨1, one_pos (α := ℝ)⟩
      · exact ⟨-1, by simp⟩
    have hm := mpos x hx
    set m := ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re with hmdef
    obtain ⟨x₁, hx₁, hcov⟩ := Hr.cover hl' (η := min (m / (4 * π)) ρ) (lt_min (by positivity)
      H.ρ_pos)
    -- a point of `J` to the right of `x` and of `-x₁`
    obtain ⟨x', hx', h1, h2⟩ : ∃ x' ∈ J, x ≤ x' ∧ -x₁ < x' := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo _ (show max x (-x₁)
        ∈ J by rcases max_choice x (-x₁) with h | h <;> rw [h]; exacts [hx, hx₁])
      refine ⟨max x (-x₁) + ε / 2, hb (by rw [mem_ball, Real.dist_eq,
        add_sub_cancel_left, abs_of_pos (by positivity)]; linarith), ?_, ?_⟩
      · linarith [le_max_left x (-x₁)]
      · linarith [le_max_right x (-x₁)]
    have h3 := mle x' hx' (m / (4 * π)) fun y => by
      obtain ⟨ζ, hζ, he⟩ := hcov (-(starRingEnd ℂ) (x' + y * I)) (by simpa using hx')
        (by simp; linarith)
      have he' : Ψ ζ = x' + y * I := (starRingEnd ℂ).injective (neg_injective he)
      rw [← he', hgΨ ζ (vstrip_mono (min_le_right _ _) hζ)]
      exact (hζ.2.trans_le (min_le_left _ _)).le
    have h4 := shift x hx x' hx'
    have h5 : 2 * π * (m / (4 * π)) = m / 2 := by field_simp; ring
    rw [h5] at h3
    have h6 : 2 * π * x ≤ 2 * π * x' := by gcongr
    linarith
  have hJ0 : J ⊆ Ioi 0 := by
    rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
    · exact Ioo_subset_Ioi_self
    · exact subset_rfl
    · exfalso
      obtain ⟨x₁, hx₁, hcov⟩ := H.cover hleft H.ρ_pos
      set x' : ℝ := x₁ - 1 - ρ - |∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re| with hx'
      have ha := abs_nonneg (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have ha' := le_abs_self (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have h0 := H.ρ_pos
      have hx₁' : x₁ < 0 := hx₁
      have h1 : x' ∈ Iio (0 : ℝ) := by change x' < 0; linarith
      have h2 := shift x' h1 (-1) (by simp)
      have h3 := mpos x' h1
      have h4 : 2 * π * x' ≤ 1 * x' := mul_le_mul_of_nonpos_right (by linarith [Real.pi_gt_three])
        (le_of_lt h1)
      nlinarith [Real.pi_gt_three]
  exact ⟨hJ0, hleft, g, hgd, hge, hw⟩

/--
`P`, on the strip `0 < Im z < h`, is the annular cover of `Y` at the end `K`: it has period one,
continuous maps of convex sets lift, and the lower end of the strip modulo `1` is embedded
as a collar of `K`. -/
structure AC (K Y : Set ℂ) (P : ℂ → ℂ) (h : ℝ) : Prop where
  h_pos : 0 < h
  diff : DifferentiableOn ℂ P (Funnel.S h)
  maps : MapsTo P (Funnel.S h) Y
  deriv_ne : ∀ z ∈ Funnel.S h, deriv P z ≠ 0
  period : ∀ z ∈ Funnel.S h, P (z + 1) = P z
  surj : ∀ y ∈ Y, ∃ z ∈ Funnel.S h, P z = y
  lift :
    ∀ C : Set ℂ,
      Convex ℝ C →
        ∀ g : ℂ → ℂ,
          ContinuousOn g C →
            MapsTo g C Y →
              ∀ y₀ ∈ C,
                ∀ a ∈ Funnel.S h,
                  P a = g y₀ →
                    ∃ G : ℂ → ℂ,
                      ContinuousOn G C ∧
                        MapsTo G C (Funnel.S h) ∧ (∀ y ∈ C, P (G y) = g y) ∧ G y₀ = a
  low : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ Funnel.S h, z.im < ε → P z ∈ O
  inj :
    ∃ ε > 0,
      ∀ z ∈ Funnel.S h,
        ∀ w ∈ Funnel.S h, z.im < ε → w.im < ε → P z = P w → ∃ n : ℤ, w = z + n
  onto :
    ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ Funnel.S h, z.im < t ∧ P z = u

theorem exists_AC (hU : PlaneUnif) {K E : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsCompact K)
  (hKn : K.Nontrivial) (hE : IsClosed E) (hd : Disjoint K E)
    (hYc : IsConnected (K ∪ E)ᶜ) (hYb : Bornology.IsBounded (K ∪ E)ᶜ) : ∃ P h, AC K (K ∪ E)ᶜ P h :=
      by
  have hYo : IsOpen (K ∪ E)ᶜ := (hK.isClosed.union hE).isOpen_compl
  obtain ⟨P, hP⟩ := hU _ hYo hYc (by rw [compl_compl]; exact hKn.mono subset_union_left)
  obtain ⟨ρ, hρ, hfar⟩ := X.far hE.isOpen_compl (disjoint_left.1 hd : K ⊆ Eᶜ)
  obtain ⟨T, S, Φ, C⟩ := exists_core X hYo hYc.isPreconnected hP hρ fun ζ hζ => hfar _
    (one_lt_exp_of hζ) (exp_lt_of hζ)
  obtain ⟨J, hJ, χ, ξ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_strip C.aut (C.no_fix X)
  have hp := Real.pi_pos
  have hadd : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hξT : ∀ z ∈ ball (0 : ℂ) 1, ξ (T z) = ξ z + 2 * π * I := fun z hz => by
    have h1 := a7 _ (a4 hz)
    rw [a6 z hz] at h1
    rw [← h1, a5 _ (hadd _ (a4 hz))]
  have hSo : IsOpen (re ⁻¹' J : Set ℂ) := hJ.isOpen.preimage continuous_re
  have hd : ∀ ζ ∈ vstrip ρ, ∃ d, d ≠ 0 ∧ HasStrictDerivAt (fun ζ => φ (exp ζ)) d ζ := fun ζ hζ => by
    obtain ⟨d, h1, h2⟩ := X.strict (one_lt_exp_of hζ)
    exact ⟨d * exp ζ, mul_ne_zero h1 (exp_ne_zero _), h2.comp ζ (hasStrictDerivAt_exp ζ)⟩
  have hΦd : DifferentiableOn ℂ Φ (vstrip ρ) := differentiableOn_of_lift (p := P) (f :=
    fun ζ => φ (exp ζ)) isOpen_vstrip
    (fun ζ hζ => (hd ζ hζ).choose_spec.2.hasDerivAt.differentiableAt.differentiableWithinAt)
      C.cont C.lift
    fun ζ hζ => ⟨_, C.univ.deriv_ne _ (C.maps hζ), (C.univ.diff.analyticAt (isOpen_ball.mem_nhds
      (C.maps hζ))).hasStrictDerivAt⟩
  have hq : ∀ ζ ∈ vstrip ρ, P (χ (ξ (Φ ζ))) = φ (exp ζ) := fun ζ hζ => by rw [a6 _ (C.maps hζ),
    C.lift ζ hζ]
  have hqd : DifferentiableOn ℂ (fun s => P (χ s)) (re ⁻¹' J) := C.univ.diff.comp a1 a2
  have hΨd : DifferentiableOn ℂ (fun ζ => ξ (Φ ζ)) (vstrip ρ) := a3.comp hΦd C.maps
  have H : Eqv J ρ (fun ζ => ξ (Φ ζ)) := by
    refine ⟨C.ρ_pos, hJ.isOpen, hJ.ordConnected, hΨd.continuousOn, fun ζ hζ => a4 (C.maps hζ),
      fun ζ hζ N hN => ?_, fun ζ hζ => ?_⟩
    · have h1 := (hΨd.analyticAt (isOpen_vstrip.mem_nhds hζ)).hasStrictDerivAt
      have h2 : deriv (fun ζ => ξ (Φ ζ)) ζ ≠ 0 := fun h0 => by
        obtain ⟨d, k1, k2⟩ := hd ζ hζ
        have h3 := (hqd.differentiableAt (hSo.mem_nhds (a4 (C.maps hζ)))).hasDerivAt.comp ζ
          h1.hasDerivAt
        have h4 := (h3.congr_of_eventuallyEq (by
          filter_upwards [isOpen_vstrip.mem_nhds hζ] with y hy using (hq y hy).symm)).unique
            k2.hasDerivAt
        rw [h0, mul_zero] at h4; exact k1 h4.symm
      rw [← h1.map_nhds_eq h2]; exact image_mem_map hN
    · simp only [C.eqv ζ hζ, hξT _ (C.maps hζ)]
  obtain ⟨b1, b2, g, g1, g2, g3⟩ := strip_left X hK.isClosed hJ hqd (fun s hs => C.univ.maps (a2
    hs)) (fun s hs => by simp only [a7 s hs, C.deckT _ (a2 hs)]) H hq
  -- the strip has finite width
  obtain ⟨h, hh, rfl⟩ : ∃ h > 0, J = Ioo 0 h := by
    rcases hJ with h | rfl | rfl
    · exact h
    · exfalso
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ (K ∪ E)ᶜ, ‖Θ y‖ ≤ M := by
        obtain ⟨R, hR⟩ := hYb.subset_closedBall 0
        have hn : ∀ x ∈ K, {u | u ∉ K → ‖Θ u‖ < 1 + 1} ∈ 𝓝 x := fun x hx => X.near hx one_pos
        set O := interior {u | u ∉ K → ‖Θ u‖ < 1 + 1}
        have hKO : K ⊆ O := fun x hx => mem_interior_iff_mem_nhds.2 (hn x hx)
        have hc : IsCompact (closedBall (0 : ℂ) R ∩ Oᶜ) := (isCompact_closedBall _ _).inter_right
          isOpen_interior.isClosed_compl
        obtain ⟨M, hM⟩ := (hc.image_of_continuousOn (X.Θ_contOn.mono fun u hu h => hu.2 (hKO
          h))).isBounded.exists_norm_le
        refine ⟨max M 2, fun y hy => ?_⟩
        by_cases h : y ∈ O
        · have := interior_subset h (fun h => hy (Or.inl h)); exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (hM _ ⟨y, ⟨hR hy, h⟩, rfl⟩)
      have hgM : ∀ s : ℂ, 0 < s.re → (g s).re ≤ Real.log M := fun s hs => by
        have h1 := hM _ (C.univ.maps (a2 (show s ∈ re ⁻¹' Ioi 0 from hs)))
        have h2 := re_of_exp (g2 s hs)
        rw [← h2] at h1
        rwa [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)]
      set m := ∫ y in (0 : ℝ)..2 * π, (g (((1 : ℝ) : ℂ) + y * I)).re with hm
      set x : ℝ := 1 + |Real.log M - m / (2 * π)| + 1 with hx
      have hx0 : 0 < x := by positivity
      have h1 := mean_shift ordConnected_Ioi g1 g3 (x := x) (x' := 1) hx0 (one_pos : (0 : ℝ) < 1)
      have h2 : ∫ y in (0 : ℝ)..2 * π, (g ((x : ℂ) + y * I)).re ≤ 2 * π * Real.log M := by
        have h3 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ :=
          MeasureTheory.volume) (by positivity)
          (ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (g1.continuousOn.comp
            (by fun_prop) fun u hu => by simpa using hx0)))
          (intervalIntegrable_const (c := Real.log M)) fun y _ => hgM (x + y * I) (by simpa using
            hx0)
        simpa using h3
      have h4 := le_abs_self (Real.log M - m / (2 * π))
      have h5 : 2 * π * (m / (2 * π)) = m := by field_simp
      have h6 : 2 * π * (Real.log M - m / (2 * π) + 2) ≤ 2 * π * x := by gcongr; linarith
      nlinarith
    · have := b1 (show (-1 : ℝ) ∈ Iio 0 by simp)
      simp at this; linarith
  -- the change of coordinate `s = -2πi z`
  have hr : ∀ z : ℂ, (-(2 * π * I) * z).re = 2 * π * z.im := fun z => by simp
  have hs1 : ∀ z ∈ Funnel.S (h / (2 * π)), -(2 * π * I) * z ∈ re ⁻¹' Ioo 0 h := fun z hz => by
    rw [mem_preimage, hr]; have := hz.2; rw [lt_div_iff₀ (by positivity)] at this
    exact ⟨mul_pos (by positivity) hz.1, by linarith⟩
  have hi : ∀ s : ℂ, (I * s / (2 * π)).im = s.re / (2 * π) := fun s => by
    rw [show I * s / (2 * π) = I * s / ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]; simp
  have hs2 : ∀ s ∈ re ⁻¹' Ioo 0 h, I * s / (2 * π) ∈ Funnel.S (h / (2 * π)) := fun s hs => by
    refine ⟨?_, ?_⟩ <;> rw [hi]
    · exact div_pos hs.1 (by positivity)
    · exact div_lt_div_of_pos_right hs.2 (by positivity)
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have e1 : ∀ s : ℂ, -(2 * π * I) * (I * s / (2 * π)) = s := fun s => by
    field_simp; linear_combination (-s) * I_sq
  have e2 : ∀ z : ℂ, I * (-(2 * π * I) * z) / (2 * π) = z := fun z => by
    field_simp; linear_combination (-z) * I_sq
  have hcov := fun η hη => H.cover b2 (η := η) hη
  have hSS : ∀ z ∈ Funnel.S (h / (2 * π)), DifferentiableAt ℂ (fun s => P (χ s)) (-(2 * π * I) * z)
    := fun z hz => hqd.differentiableAt (hSo.mem_nhds (hs1 z hz))
  have hqd' : ∀ s ∈ re ⁻¹' Ioo 0 h, deriv (fun s => P (χ s)) s ≠ 0 := fun s hs h0 => by
    have h1 := (C.univ.diff.differentiableAt (isOpen_ball.mem_nhds (a2 hs))).hasDerivAt
    have h2 := (a1.differentiableAt (hSo.mem_nhds hs)).hasDerivAt
    have h3 := (a3.differentiableAt (isOpen_ball.mem_nhds (a2 hs))).hasDerivAt
    have h4 := (h1.comp s h2).deriv
    change deriv (fun s => P (χ s)) s = _ at h4
    rw [h0] at h4
    have h5 : deriv χ s = 0 := (mul_eq_zero.1 h4.symm).resolve_left (C.univ.deriv_ne _ (a2 hs))
    have h6 := (h3.comp s h2).congr_of_eventuallyEq (by
      filter_upwards [hSo.mem_nhds hs] with y hy using (a5 y hy).symm)
    rw [h5, mul_zero] at h6
    exact one_ne_zero ((hasDerivAt_id s).unique h6)
  refine ⟨fun z => P (χ (-(2 * π * I) * z)), h / (2 * π), by positivity, fun z hz => ?_,
    fun z hz => C.univ.maps (a2 (hs1 z hz)), fun z hz => ?_, fun z hz => ?_, fun y hy => ?_,
    fun D hD g hg hgm y₀ hy₀ a ha hPa => ?_, fun O hO hKO => ?_, ?_, fun t ht => ?_⟩
  · exact ((hSS z hz).comp z (by fun_prop)).differentiableWithinAt
  · have h1 := (hSS z hz).hasDerivAt.comp z ((hasDerivAt_id z).const_mul (-(2 * π * I)))
    have h2 := h1.deriv
    change deriv (fun z => P (χ (-(2 * π * I) * z))) z = _ at h2
    rw [h2]; exact mul_ne_zero (hqd' _ (hs1 z hz)) (by simp [hpc])
  · have h1 := a2 (hs1 (z + 1) ⟨by simpa using hz.1, by simpa using hz.2⟩)
    have h2 := a7 _ (hs1 (z + 1) ⟨by simpa using hz.1, by simpa using hz.2⟩)
    rw [show -(2 * π * I) * (z + 1) + 2 * π * I = -(2 * π * I) * z by ring] at h2
    rw [h2, C.deckT _ h1]
  · obtain ⟨x, hx, rfl⟩ := C.univ.surj hYo hYc.isPreconnected y hy
    exact ⟨_, hs2 _ (a4 hx), by rw [e1, a6 x hx]⟩
  · obtain ⟨G, k1, k2, k3, k4⟩ := C.univ.lift_convex hYo hD hg hgm hy₀ (mem_ball1.1 (a2 (hs1 a
    ha))) hPa
    refine ⟨fun y => I * ξ (G y) / (2 * π), ?_, fun y hy => hs2 _ (a4 (mem_ball1.2 (k2 y hy))),
      fun y hy => ?_, ?_⟩
    · exact (continuousOn_const.mul (a3.continuousOn.comp k1 fun y hy => mem_ball1.2 (k2 y
      hy))).div_const _
    · simp only []; rw [e1, a6 _ (mem_ball1.2 (k2 y hy)), k3 y hy]
    · simp only []; rw [k4, a5 _ (hs1 a ha), e2]
  · obtain ⟨ρ', hρ', hf⟩ := X.far hO hKO
    obtain ⟨x₁, hx₁, h1⟩ := hcov (min ρ' ρ) (lt_min hρ' hρ)
    refine ⟨x₁ / (2 * π), div_pos hx₁.1 (by positivity), fun z hz hzx => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hzx
    obtain ⟨ζ, hζ, he⟩ := h1 _ (hs1 z hz) (by rw [hr]; linarith)
    have h2 := vstrip_mono (min_le_right _ _) hζ
    rw [← he, hq ζ h2]
    exact hf _ (one_lt_exp_of h2) (exp_lt_of (vstrip_mono (min_le_left _ _) hζ))
  · obtain ⟨x₁, hx₁, h1⟩ := hcov ρ hρ
    refine ⟨x₁ / (2 * π), div_pos hx₁.1 (by positivity), fun z hz w hw hzx hwx he => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hzx hwx
    obtain ⟨ζ, hζ, e3⟩ := h1 _ (hs1 z hz) (by rw [hr]; linarith)
    obtain ⟨ζ', hζ', e4⟩ := h1 _ (hs1 w hw) (by rw [hr]; linarith)
    rw [← e3, ← e4, hq ζ hζ, hq ζ' hζ'] at he
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (X.inj (one_lt_exp_of hζ) (one_lt_exp_of hζ') he)
    have e5 : ζ' = ζ + (-n : ℤ) * (2 * π * I) := by rw [hn]; push_cast; ring
    have e6 := H.eqv_int hζ (-n)
    rw [← e5] at e6
    refine ⟨n, ?_⟩
    have e7 : -(2 * π * I) * w = -(2 * π * I) * z + (-n : ℤ) * (2 * π * I) :=
      by rw [← e3, ← e4]; exact e6
    refine mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hpc) I_ne_zero)) ?_
    rw [e7]; push_cast; ring
  · have hx : min (2 * π * t) (h / 2) ∈ Ioo 0 h := ⟨lt_min (by positivity) (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨η, hη, h1⟩ := b2 _ hx
    have hm : 0 < min η ρ := lt_min hη hρ
    set O := interior {u | u ∉ K → ‖Θ u‖ < Real.exp (min η ρ)} with hO
    have he : 0 < Real.exp (min η ρ) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hm)
    refine ⟨O, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2 ?_, fun u hu huK => ?_⟩
    · filter_upwards [X.near hx he] with u hu hK using by linarith [hu hK]
    · have h2 := X.Θ_norm u huK
      have h3 : ‖Θ u‖ < Real.exp (min η ρ) := interior_subset hu huK
      have h0 : Θ u ≠ 0 := norm_pos_iff.1 (by linarith)
      have h4 : log (Θ u) ∈ vstrip (min η ρ) := by
        change (log (Θ u)).re ∈ Ioo 0 _
        rw [log_re]; exact ⟨Real.log_pos h2, (Real.log_lt_iff_lt_exp (by linarith)).2 h3⟩
      have h5 := vstrip_mono (min_le_right _ _) h4
      have h6 := h1 _ h5 (vstrip_mono (min_le_left _ _) h4).2
      refine ⟨_, hs2 _ (H.maps _ h5), ?_, ?_⟩
      · rw [hi, div_lt_iff₀ (by positivity)]; linarith [min_le_left (2 * π * t) (h / 2)]
      · rw [e1, hq _ h5, exp_log h0, X.φ_Θ u huK]

end MLC.CoverFacts
