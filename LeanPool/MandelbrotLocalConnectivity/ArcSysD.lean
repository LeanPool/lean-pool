/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcSysC
public import LeanPool.MandelbrotLocalConnectivity.ArcSysB

/-! # Arcs and rays, part D

Part of the proof in `MLC/ArcSys.lean` (see the table there): the dichotomy for paths in the
universal covering (`Rays.dich`).
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open MLC.ArmLoop (lift_eq mem_ball1)
open MLC.KahnTreeB (Un pt pt_cont pt_shift shift_ex)

/-! ## 7. The first ray that has to be crossed -/

/--
`f` is a corner point next to the foot of a lifted ray, in the component of `e` over the collar
-/
def FootAt (D N : Set ℂ) (Ψ P : ℂ → ℂ) (Θ : Set ℝ) (κ : ℝ) (e f : ℂ) : Prop :=
  ∃ χ θ,
    ∃ σ : ℝ,
      St P Ψ χ ∧
        θ ∈ Θ ∧
          (σ = 1 ∨ σ = -1) ∧
            f = χ (pt κ (θ + σ * κ)) ∧ JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e f

/-- the half-strip on the side `σ` of a ray -/
def Hs (θ σ κ : ℝ) : Set ℂ := {ζ | ζ ∈ Hf ∧ 0 < σ * (ζ.im - θ) ∧ σ * (ζ.im - θ) ≤ κ}
/-- the corner box at the foot of a ray -/
def Bx (θ κ : ℝ) : Set ℂ := {ζ | ζ ∈ Hf ∧ ζ.re ≤ κ ∧ |ζ.im - θ| ≤ κ}

lemma Hs_convex (θ σ κ : ℝ) : Convex ℝ (Hs θ σ κ) :=
  by
  have h : Convex ℝ {ζ : ℂ | σ * θ < σ * ζ.im} :=
    convex_halfSpace_gt (f := fun ζ : ℂ => σ * ζ.im)
      ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ _
  have h' : Convex ℝ {ζ : ℂ | σ * ζ.im ≤ κ + σ * θ} :=
    convex_halfSpace_le (f := fun ζ : ℂ => σ * ζ.im)
      ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ _
  have e : Hs θ σ κ = Hf ∩ ({ζ : ℂ | σ * θ < σ * ζ.im} ∩ {ζ : ℂ | σ * ζ.im ≤ κ + σ * θ}) :=
    by
    ext ζ; simp only [Hs, mem_ofPred_eq, mem_inter_iff]
    exact
      and_congr_right fun _ =>
        and_congr ⟨fun h => by linarith, fun h => by linarith⟩
          ⟨fun h => by linarith, fun h => by linarith⟩
  rw [e]; exact Hf_convex.inter (h.inter h')

lemma Bx_convex (θ κ : ℝ) : Convex ℝ (Bx θ κ) :=
  by
  have e : Bx θ κ = Hf ∩ (reLm ⁻¹' Iic κ ∩ imLm ⁻¹' Icc (θ - κ) (θ + κ)) :=
    by
    ext ζ;
    simp only [Bx, mem_ofPred_eq, mem_inter_iff, mem_preimage, reLm_coe, imLm_coe, mem_Iic,
      mem_Icc, abs_le]
    exact
      and_congr_right fun _ =>
        and_congr_right fun _ =>
          ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
  rw [e];
  exact
    Hf_convex.inter
      (((convex_Iic κ).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _))

section
variable {T D N : Set ℂ} {Ψ P : ℂ → ℂ} {Θ : Set ℝ} {κ : ℝ} (Y : Rays T D N Ψ P Θ κ)
include Y

lemma Rays.hs_free {χ : ℂ → ℂ} (h : St P Ψ χ) {θ σ : ℝ} (hθ : θ ∈ Θ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ ζ ∈ Hs θ σ κ, χ ζ ∈ Free P Ψ Θ := fun ζ ⟨h1, h2, h3⟩ =>
  by
  rw [Y.st_free h h1]; intro h4
  have h5 :=
    Y.gap _ h4 _ hθ
      (by rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [Y.pos])
  rw [h5, sub_self, mul_zero] at h2; exact lt_irrefl _ h2

lemma Rays.bx_col {χ : ℂ → ℂ} (h : St P Ψ χ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ∀ ζ ∈ Bx θ κ, χ ζ ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D) := fun ζ ⟨h1, h2, h3⟩ =>
  ⟨h.maps h1, by rw [mem_preimage, h.lift _ h1]; exact Y.near θ hθ ζ.re ⟨h1, h2⟩ ζ.im h3⟩

lemma Rays.corner_bx {θ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : pt κ (θ + σ * κ) ∈ Bx θ κ := by
  refine ⟨Y.pos, le_rfl, ?_⟩
  change |θ + σ * κ - θ| ≤ κ
  rw [add_sub_cancel_left, abs_mul, abs_of_pos Y.pos]
  rcases hσ with rfl | rfl <;> simp

lemma Rays.corner_hs {θ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : pt κ (θ + σ * κ) ∈ Hs θ σ κ :=
  by
  have : σ * (θ + σ * κ - θ) = κ := by rcases hσ with rfl | rfl <;> ring
  exact
    ⟨Y.pos, by change 0 < σ * (θ + σ * κ - θ); rw [this]; exact Y.pos, by
      change σ * (θ + σ * κ - θ) ≤ κ; rw [this]⟩

lemma Rays.root_bx (θ : ℝ) : pt κ θ ∈ Bx θ κ :=
  ⟨Y.pos, le_rfl, by change |θ - θ| ≤ κ; simpa using Y.pos.le⟩

lemma Rays.foot_free {e f : ℂ} (h : FootAt D N Ψ P Θ κ e f) : f ∈ Free P Ψ Θ := by
  obtain ⟨χ, θ, σ, h1, h2, h3, rfl, -⟩ := h; exact Y.hs_free h1 h2 h3 _ (Y.corner_hs h3)

lemma Rays.free_mono {ℓ : Set ℂ} (h : IsLine P Ψ Θ ℓ) : Free P Ψ Θ ⊆ ball 0 1 \ ℓ :=
  fun _ hz => ⟨hz.1, fun h' => Y.line_sub_free h h' hz⟩

/-- **Either the two components over the collar can be joined without crossing the rays, or some
path between them crosses a ray exactly once, and this ray does not end in these components.** -/
theorem Rays.dich {e₀ e₁ : ℂ} (n : ℕ) : ∀ F : Set (Set ℂ), F.Finite → F.ncard = n → ∀ f₀ f₁,
    FootAt D N Ψ P Θ κ e₀ f₀ → FootAt D N Ψ P Θ κ e₁ f₁ →
    JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ ∀ ℓ, IsLine P Ψ Θ ℓ → ℓ ∉ F → z ∉ ℓ} f₀ f₁ →
    (∃ f₀ f₁, FootAt D N Ψ P Θ κ e₀ f₀ ∧ FootAt D N Ψ P Θ κ e₁ f₁ ∧ JoinedIn (Free P Ψ Θ) f₀ f₁) ∨
    ∃ f₀ f₁ χ θ, ∃ σ : ℝ, FootAt D N Ψ P Θ κ e₀ f₀ ∧ FootAt D N Ψ P Θ κ e₁ f₁ ∧ St P Ψ χ ∧ θ ∈ Θ ∧
        (σ = 1 ∨ σ = -1) ∧ JoinedIn (ball 0 1 \ line χ θ) f₀ (χ (pt κ (θ + σ * κ))) ∧
      JoinedIn (ball 0 1 \ line χ θ) (χ (pt κ (θ + -σ * κ))) f₁ ∧ ¬ JoinedIn (ball 0 1 ∩ P ⁻¹' (N
          \ D)) e₀ (χ (pt κ θ)) ∧ ¬ JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e₁ (χ (pt κ θ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF hn f₀ f₁ h₀ h₁ hj
  by_cases hΩ : JoinedIn (Free P Ψ Θ) f₀ f₁
  · exact Or.inl ⟨f₀, f₁, h₀, h₁, hΩ⟩
  set Ω : Set ℂ := {z | JoinedIn (Free P Ψ Θ) f₀ z} with hΩdef
  have fr₀ := Y.foot_free h₀
  have fr₁ := Y.foot_free h₁
  have Ωf : Ω ⊆ Free P Ψ Θ := fun z hz => hz.target_mem
  -- `Ω` is open, and closed in the complement of the rays
  have ball_in : ∀ z ∈ Free P Ψ Θ, ∃ ε > 0, ∀ w ∈ ball z ε, JoinedIn (Free P Ψ Θ) z w :=
      fun z hz => by
    obtain ⟨ε, h1, h2⟩ := Metric.isOpen_iff.1 Y.free_open z hz
    exact ⟨ε, h1, fun w hw => (((convex_ball z ε).isPathConnected ⟨z, mem_ball_self h1⟩).joinedIn
        _ (mem_ball_self h1) _ hw).mono h2⟩
  have Ωo : IsOpen Ω := Metric.isOpen_iff.2 fun z hz => by
    obtain ⟨ε, h1, h2⟩ := ball_in z (Ωf hz); exact ⟨ε, h1, fun w hw => JoinedIn.trans hz (h2 w hw)⟩
  have Ωc : ∀ z ∈ Free P Ψ Θ, z ∈ closure Ω → z ∈ Ω := fun z hz hz' => by
    obtain ⟨ε, h1, h2⟩ := ball_in z hz
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hz' _ isOpen_ball (mem_ball_self h1)
    exact JoinedIn.trans w2 (h2 w w1).symm
  obtain ⟨γ, hγ⟩ := hj
  have pc : Continuous γ.extend := γ.continuous_extend
  have pm : ∀ t, γ.extend t ∈ {z | z ∈ ball (0 : ℂ) 1 ∧ ∀ ℓ, IsLine P Ψ Θ ℓ → ℓ ∉ F → z ∉ ℓ} :=
      fun t => hγ _
  -- the last time in the closure of `Ω`
  obtain ⟨τ, ⟨τI, τc⟩, τm⟩ := (isCompact_Icc.inter_right (isClosed_closure.preimage pc)
      : IsCompact (Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' closure Ω)).exists_isGreatest
    ⟨0, i0, by rw [mem_preimage, γ.extend_zero]; exact subset_closure (JoinedIn.refl fr₀)⟩
  have after : ∀ t ∈ Ioc τ 1, γ.extend t ∉ closure Ω := fun t ht h => absurd (τm ⟨⟨τI.1.trans
      ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  have τ1 : τ < 1 := lt_of_le_of_ne τI.2 fun h => hΩ (Ωc _ fr₁ (by have := τc; rwa [mem_preimage,
      h, γ.extend_one] at this))
  have later : ∀ V : Set ℂ, IsOpen V → γ.extend τ ∈ V → ∃ t ∈ Ioc τ 1, γ.extend t ∈ V :=
      fun V hV h => by
    have h1 : ∀ᶠ t in 𝓝[>] τ, γ.extend t ∈ V := (pc.tendsto τ).mono_left nhdsWithin_le_nhds
        |>.eventually (hV.mem_nhds h)
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT τ1)).exists
    exact ⟨t, h3, h2⟩
  have τf : γ.extend τ ∉ Free P Ψ Θ := fun h => by
    obtain ⟨t, h1, h2⟩ := later _ Ωo (Ωc _ h τc); exact after t h1 (subset_closure h2)
  obtain ⟨χ, θ, x, c1, hθ, hx, hz⟩ := Y.exists_line (pm τ).1 τf
  have hL : IsLine P Ψ Θ (line χ θ) := ⟨χ, θ, c1, hθ, rfl⟩
  have LF : line χ θ ∈ F := by by_contra h; exact (pm τ).2 _ hL h ⟨x, hx, hz⟩
  have Vo := Y.near_open c1 θ
  have Vz : γ.extend τ ∈ χ '' {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < κ} := ⟨_, ⟨pt_Hf hx, by simpa using
      Y.pos⟩, hz⟩
  -- the side of `Ω`
  obtain ⟨σ, hσ, ζ₁, k1, k2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ζ ∈ Hs θ σ κ, χ ζ ∈ Ω := by
    obtain ⟨_, ⟨ζ, ⟨k1, k2⟩, rfl⟩, k3⟩ := mem_closure_iff.1 τc _ Vo Vz
    have k4 : ζ.im ≠ θ := fun h => (Y.st_free c1 k1).1 (Ωf k3) (h ▸ hθ)
    rw [abs_lt] at k2
    rcases lt_or_gt_of_ne k4 with h | h
    · exact ⟨-1, Or.inr rfl, ζ, ⟨k1, by linarith, by linarith⟩, k3⟩
    · exact ⟨1, Or.inl rfl, ζ, ⟨k1, by linarith, by linarith⟩, k3⟩
  have HΩ : ∀ ζ ∈ Hs θ σ κ, χ ζ ∈ Ω := fun ζ hζ => JoinedIn.trans k2 (c1.join (Hs_convex θ σ κ)
      (fun _ h => h.1) (Y.hs_free c1 hθ hσ) k1 hζ)
  have LΩ : line χ θ ⊆ closure Ω := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ContinuousAt (fun s : ℝ => χ (pt y (θ + σ * s))) 0 := by
      have h2 : ContinuousAt χ (pt y (θ + σ * 0)) := c1.cont.continuousAt (Hf_open.mem_nhds (pt_Hf
          hy))
      exact ContinuousAt.comp (f := fun s : ℝ => pt y (θ + σ * s)) h2 (pt_cont.comp (by fun_prop :
          Continuous fun s : ℝ => (y, θ + σ * s))).continuousAt
    have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [mul_zero, add_zero] at h3
    refine mem_closure_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT Y.pos] with s hs
    have : σ * (θ + σ * s - θ) = s := by rcases hσ with rfl | rfl <;> ring
    exact HΩ _ ⟨pt_Hf hy, by change 0 < σ * (θ + σ * s - θ); rw [this]; exact hs.1,
        by change σ * (θ + σ * s - θ) ≤ κ; rw [this]; exact hs.2⟩
  -- a later point on the other side
  obtain ⟨t', ht', ζ₂, ⟨q1, q2⟩, q3⟩ := later _ Vo Vz
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have q4 : ζ₂ ∈ Hs θ (-σ) κ := by
    have a1 : ζ₂.im ≠ θ := fun h => after t' ht' (q3 ▸ LΩ ⟨ζ₂.re, q1, by rw [← h]; rfl⟩)
    have a2 : ¬ 0 < σ * (ζ₂.im - θ) := fun h => after t' ht' (q3 ▸ subset_closure (HΩ _ ⟨q1, h, by
      rw [abs_lt] at q2; rcases hσ with rfl | rfl <;> linarith⟩))
    have a3 : σ * (ζ₂.im - θ) ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
        (sub_ne_zero.2 a1)
    have a4 : σ * (ζ₂.im - θ) < 0 := lt_of_le_of_ne (not_lt.1 a2) a3
    refine ⟨q1, by linarith, ?_⟩
    rw [abs_lt] at q2; rcases hσ with rfl | rfl <;> linarith
  have tail : ∀ t ∈ uIcc t' 1, γ.extend t ∉ line χ θ := fun t ht h => by
    rw [uIcc_of_le ht'.2] at ht; exact after t ⟨ht'.1.trans_le ht.1, ht.2⟩ (LΩ h)
  have seg := c1.join (Hs_convex θ (-σ) κ) (fun _ h => h.1) (Y.hs_free c1 hθ hσ')
      (Y.corner_hs hσ') q4
  rw [q3] at seg
  by_cases D1 : JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e₀ (χ (pt κ θ))
  · -- start on the other side of the ray
    refine ih (F \ {line χ θ}).ncard (hn ▸ ncard_sdiff_singleton_lt_of_mem LF hF)
        _ (hF.subset sdiff_subset) rfl (χ (pt κ (θ + -σ * κ))) f₁
      ⟨χ, θ, -σ, c1, hθ, hσ', rfl, D1.trans (c1.join (Bx_convex θ κ) (fun _ h => h.1)
          (Y.bx_col c1 hθ) (Y.root_bx θ) (Y.corner_bx hσ'))⟩ h₁ ?_
    have seg' : JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ ∀ ℓ, IsLine P Ψ Θ ℓ → ℓ ∉ F \ {line χ θ}
        → z ∉ ℓ} _ _ := seg.mono fun z hz => ⟨hz.1, fun ℓ hℓ _ h => Y.line_sub_free hℓ h hz⟩
    refine seg'.trans ?_
    have := joined_of (S := {z | z ∈ ball (0 : ℂ) 1 ∧ ∀ ℓ, IsLine P Ψ Θ ℓ → ℓ ∉ F \ {line χ θ}
        → z ∉ ℓ}) (f := γ.extend) (a := t') (b := 1) pc.continuousOn fun t ht => ⟨(pm t).1,
        fun ℓ hℓ hF' h => ?_⟩
    · rwa [γ.extend_one] at this
    · by_cases e : ℓ = line χ θ
      · exact tail t ht (e ▸ h)
      · exact (pm t).2 ℓ hℓ (fun h' => hF' ⟨h', e⟩) h
  by_cases D2 : JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e₁ (χ (pt κ θ))
  · exact Or.inl ⟨f₀, χ (pt κ (θ + σ * κ)), h₀, ⟨χ, θ, σ, c1, hθ, hσ, rfl, D2.trans (c1.join
      (Bx_convex θ κ) (fun _ h => h.1) (Y.bx_col c1 hθ) (Y.root_bx θ) (Y.corner_bx hσ))⟩,
      HΩ _ (Y.corner_hs hσ)⟩
  · refine Or.inr ⟨f₀, f₁, χ, θ, σ, h₀, h₁, c1, hθ, hσ, JoinedIn.mono (HΩ _ (Y.corner_hs hσ))
      (Y.free_mono hL), (seg.mono (Y.free_mono hL)).trans ?_, D1, D2⟩
    have := joined_of (S := ball 0 1 \ line χ θ) (f := γ.extend) (a := t') (b := 1)
        pc.continuousOn fun t ht => ⟨(pm t).1, tail t ht⟩
    rwa [γ.extend_one] at this

end
end MLC.ArcSys
