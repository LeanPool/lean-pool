/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbW
public import LeanPool.MandelbrotLocalConnectivity.PbV

/-! # Pullback estimates XII

A conjugacy outside `K` is close to the identity in the strip.

Proof: `notes-review/PullBack-proof.md`, 4.2 and 4.3. `Mt`: a map `F` of `SBar₁ ∖ K₁` to `SBar₂ ∖
K₂` that commutes with `f_c^n` on `SBar'`, and is the identity in Böttcher coordinates on the four
rays. **`close`**: if `F` is a quasisymmetric map of the plane on `L`,
then `F (Φ₁ s) = Φ₂ s₂` with `|s₂ - s| ≤ C Re s`. Nothing is said on how `F` was found, and the
multipliers at `y₁` and `y₂` may be different. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- a map of the closed sectors outside the little sets -/
structure Mt (c₁ c₂ : ℂ) (n : ℕ) (y₁ y₂ : ℂ) (t t' : ℝ) (y₁' y₂' : ℂ) (K₁ K₂ : Set ℂ)
    (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F (closure (Sec (Rb c₁) y₁ t t') \ K₁)
  maps : MapsTo F (closure (Sec (Rb c₁) y₁ t t') \ K₁) (closure (Sec (Rb c₂) y₂ t t') \ K₂)
  maps' :
    ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
      z ∉ K₁ → F z ∈ closure (Sec' (Rb c₂) n y₂ y₂' t t')
  mapsL : MapsTo F (Lc c₁ n y₁' t t') (Lc c₂ n y₂' t t')
  conj :
    ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), z ∉ K₁ → F ((f c₁)^[n] z) = (f c₂)^[n] (F z)
  ray :
    ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
      ∀ u, 0 < u → F (Rb c₁ θ u) = Rb c₂ θ u
  lim :
    ∀ O,
      IsOpen O →
        K₂ ⊆ O →
          ∃ O',
            IsOpen O' ∧
              K₁ ⊆ O' ∧ ∀ z ∈ O', z ∈ closure (Sec (Rb c₁) y₁ t t') → z ∉ K₁ → F z ∈ O

section
variable {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
  {Φ₁ Φ₂ b₁ b₂ F : ℂ → ℂ} (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
  (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂) (T : Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F)
  {k₁ k₂ : ℂ → ℤ} {δ₁ δ₂ B₁ B₂ : ℝ} (J₁ : Idx c₁ n y₁ t t' y₁' Φ₁ ε₁ k₁ δ₁ B₁)
  (J₂ : Idx c₂ n y₂ t t' y₂' Φ₂ ε₂ k₂ δ₂ B₂)
include X₁ X₂ T J₁ J₂

omit J₁ in
/-- **The displacement in the strip exists** -/
lemma exists_tau {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0,
      ∀ s ∈ St δ,
        Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t') →
          ∃ s₂ ∈ St η, Φ₂ s₂ = F (Φ₁ s) ∧ k₂ s₂ = k₁ s :=
  by
  obtain ⟨O, o1, o2, o3⟩ := X₂.Z.back (min η ε₂) (lt_min hη X₂.Z.pos)
  obtain ⟨O', p1, p2, p3⟩ := T.lim O o1 o2
  obtain ⟨δ, hδ, h1⟩ := X₁.Z.near O' p1 p2
  refine ⟨min δ ε₁, lt_min hδ X₁.Z.pos, fun s hs h => ?_⟩
  have hK := (X₁.Z.mem s (St_mono (min_le_right _ _) hs)).2
  have h2 := T.maps ⟨h, hK⟩
  obtain ⟨q1, q2, q3⟩ :=
    o3 _ ⟨p3 _ (h1 s (St_mono (min_le_left _ _) hs)) h hK, h2.2⟩
  have hb0 : b₂ (F (Φ₁ s)) ≠ 0 := norm_pos_iff.1 (one_pos.trans q2)
  have h3 : log (b₂ (F (Φ₁ s))) ∈ St (min η ε₂) := by
    constructor <;> rw [log_re]; exacts [Real.log_pos q2, q3]
  have h4 :=
    X₂.Z.Φb _ ⟨q1, h2.2⟩ _ (St_mono (min_le_right _ _) h3) (exp_log hb0)
  have h5 := J₂.shift _ (St_mono (min_le_right _ _) h3) (by rw [h4]; exact h2.1)
  refine
    ⟨log (b₂ (F (Φ₁ s))) +
        2 * π * I * ((k₁ s - k₂ (log (b₂ (F (Φ₁ s)))) : ℤ) : ℂ),
      st_int (St_mono (min_le_left _ _) h3) _, ?_, ?_⟩
  · rw [X₂.per (St_mono (min_le_right _ _) h3), h4]
  · rw [h5]; ring

omit X₁ T J₁ in
/-- the point with given `Φ₂` and given index is unique -/
lemma tau_uniq {s s' : ℂ} (hs : s ∈ St ε₂) (hs' : s' ∈ St ε₂) (h : Φ₂ s = Φ₂ s')
    (hS : Φ₂ s ∈ closure (Sec (Rb c₂) y₂ t t')) (hk : k₂ s = k₂ s') : s = s' :=
  by
  obtain ⟨m, rfl⟩ := X₂.ovr hs hs' h
  rw [J₂.shift s hs hS] at hk
  have : m = 0 := by omega
  rw [this]; simp

/-- **Doubling commutes with the displacement**: the digits are the same for both maps. -/
theorem tau_two :
    ∃ δ > 0,
      ∀ s ∈ St δ,
        Φ₁ s ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t') →
          ∀ s₂ ∈ St ε₂,
            Φ₂ s₂ = F (Φ₁ s) →
              k₂ s₂ = k₁ s →
                s₂ ∈ St δ₂ ∧ Φ₂ (2 * s₂) = F (Φ₁ (2 * s)) ∧ k₂ (2 * s₂) = k₁ (2 * s) :=
  by
  have hε₁ := X₁.Z.pos; have hε₂ := X₂.Z.pos
  have hδ₁ := J₁.δ0; have hδ₂ := J₂.δ0; have hδε₁ := J₁.δε; have hδε₂ := J₂.δε
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X₁.A
  obtain ⟨d, hd, h1⟩ := exists_tau X₁ X₂ T J₂ hδ₂
  set δ := min δ₁ d with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hd
  set D₁ := closure (Sec' (Rb c₁) n y₁ y₁' t t') with hD₁
  set D₂ := closure (Sec' (Rb c₂) n y₂ y₂' t t') with hD₂
  have tp : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hex :
    ∀ s,
      ∃ s₂,
        s ∈ St δ →
          Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t') →
            s₂ ∈ St δ₂ ∧ Φ₂ s₂ = F (Φ₁ s) ∧ k₂ s₂ = k₁ s :=
    fun s => by
    by_cases h : s ∈ St δ ∧ Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t')
    · obtain ⟨s₂, a1, a2⟩ := h1 s (St_mono (min_le_right _ _) h.1) h.2;
      exact ⟨s₂, fun _ _ => ⟨a1, a2⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose τ hτ using hex
  have hS : ∀ s ∈ St δ, s ∈ St δ₁ ∧ s ∈ St ε₁ ∧ 2 * s ∈ St ε₁ ∧ s ∈ St (ε₁ / 2) :=
    fun s hs => by
    have h2 := St_mono (min_le_left _ _) hs
    exact ⟨h2, St_mono (by linarith) h2, two_St (St_mono hδε₁ h2), St_mono hδε₁ h2⟩
  have hS2 : ∀ w ∈ St δ₂, w ∈ St ε₂ ∧ 2 * w ∈ St ε₂ ∧ w ∈ St (ε₂ / 2) := fun s h2 =>
    ⟨St_mono (by linarith) h2, two_St (St_mono hδε₂ h2), St_mono hδε₂ h2⟩
  have hD :
    ∀ s ∈ St δ,
      Φ₁ s ∈ D₁ →
        Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t') ∧ Φ₁ (2 * s) ∈ closure (Sec (Rb c₁) y₁ t t') :=
    fun s hs h => by rw [← X₁.Z.dyn s (hS s hs).2.2.2]; exact X₁.clos_two h
  have hDt :
    ∀ w ∈ St δ₂,
      Φ₂ w ∈ D₂ →
        Φ₂ w ∈ closure (Sec (Rb c₂) y₂ t t') ∧ Φ₂ (2 * w) ∈ closure (Sec (Rb c₂) y₂ t t') :=
    fun s hs h => by rw [← X₂.Z.dyn s (hS2 s hs).2.2]; exact X₂.clos_two h
  have hF : ∀ s ∈ St δ, Φ₁ s ∈ D₁ → F (Φ₁ s) ∈ D₂ := fun s hs h =>
    T.maps' _ h
      (X₁.Z.mem s (hS s hs).2.1).2
        -- the digits as functions
  set q₁ : ℂ → ℂ := fun s => (k₁ (2 * s) : ℂ) - 2 * k₁ s with hq₁
  set q₂ : ℂ → ℂ := fun s => (k₂ (2 * s) : ℂ) - 2 * k₂ s with hq₂
  set A : Set ℂ := St ε₁ ∩ Φ₁ ⁻¹' D₁ with hA
  have c1 : ContinuousOn q₁ (A ∩ St δ) :=
    (J₁.cont.comp (f := fun s => 2 * s) (by fun_prop) fun s (hs : s ∈ A ∩ St δ) =>
          ⟨(hS s hs.2).2.2.1, (hD s hs.2 hs.1.2).2⟩).sub
      (continuousOn_const.mul
        (J₁.cont.mono fun s (hs : s ∈ A ∩ St δ) => ⟨hs.1.1, (hD s hs.2 hs.1.2).1⟩))
  have c2 : ContinuousOn q₂ (St δ₂ ∩ Φ₂ ⁻¹' D₂) :=
    (J₂.cont.comp (f := fun s => 2 * s) (by fun_prop) fun s (hs : s ∈ St δ₂ ∩ Φ₂ ⁻¹' D₂) =>
          ⟨(hS2 s hs.1).2.1, (hDt s hs.1 hs.2).2⟩).sub
      (continuousOn_const.mul
        (J₂.cont.mono fun s (hs : s ∈ St δ₂ ∩ Φ₂ ⁻¹' D₂) =>
          ⟨(hS2 s hs.1).1, (hDt s hs.1 hs.2).1⟩))
  have per2 : ∀ w ∈ St δ₂, Φ₂ w ∈ D₂ → ∀ m : ℤ, q₂ (w + 2 * π * I * m) = q₂ w :=
    fun w hw h m => by
    simp only [hq₂]
    rw [show 2 * (w + 2 * π * I * m) = 2 * w + 2 * π * I * ((2 * m : ℤ) : ℂ) by push_cast; ring,
      J₂.shift _ (hS2 w hw).2.1 (hDt w hw h).2, J₂.shift _ (hS2 w hw).1 (hDt w hw h).1]
    push_cast;
    ring
      -- the second digit along the displacement
  have c3 : ContinuousOn (fun s => q₂ (τ s)) (A ∩ St δ) := fun s₀ hs₀ =>
    by
    obtain ⟨a1, a2, a3⟩ := hτ s₀ hs₀.2 (hD s₀ hs₀.2 hs₀.1.2).1
    have hin : MapsTo (fun s => F (Φ₁ s)) (A ∩ St δ) (N₂ \ K₂) := fun s hs =>
      by
      obtain ⟨g1, g2, -⟩ := hτ s hs.2 (hD s hs.2 hs.1.2).1
      change F (Φ₁ s) ∈ _
      rw [← g2]; exact X₂.Z.mem _ (hS2 _ g1).1
    have hbF : ContinuousOn (fun s => b₂ (F (Φ₁ s))) (A ∩ St δ) :=
      X₂.Z.bc.comp
        (T.cont.comp (X₁.Z.cont.mono fun s hs => hs.1.1) fun s (hs : s ∈ A ∩ St δ) =>
          ⟨(hD s hs.2 hs.1.2).1, (X₁.Z.mem s hs.1.1).2⟩)
        hin
    have hb : ∀ s ∈ A ∩ St δ, b₂ (F (Φ₁ s)) = exp (τ s) := fun s hs =>
      by
      obtain ⟨g1, g2, -⟩ := hτ s hs.2 (hD s hs.2 hs.1.2).1
      rw [← g2, X₂.Z.bΦ _ (hS2 _ g1).1]
    set σ : ℂ → ℂ := fun s => τ s₀ + log (b₂ (F (Φ₁ s)) / exp (τ s₀)) with hσ
    have e0 : b₂ (F (Φ₁ s₀)) / exp (τ s₀) = 1 := by rw [hb s₀ hs₀, div_self (exp_ne_zero _)]
    have hσ0 : σ s₀ = τ s₀ := by simp only [hσ]; rw [e0, log_one, add_zero]
    have hσc : ContinuousWithinAt σ (A ∩ St δ) s₀ :=
      continuousWithinAt_const.add
        (((hbF s₀ hs₀).div_const _).clog (by rw [e0]; exact one_mem_slitPlane))
    have hσe : ∀ s ∈ A ∩ St δ, ∃ m : ℤ, σ s = τ s + 2 * π * I * m := fun s hs =>
      by
      have h3 : exp (σ s) = exp (τ s) := by
        simp only [hσ]
        rw [exp_add,
          exp_log (div_ne_zero (by rw [hb s hs]; exact exp_ne_zero _) (exp_ne_zero _)),
          mul_div_cancel₀ _ (exp_ne_zero _), hb s hs]
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h3
      exact ⟨m, by rw [hm]; ring⟩
    have hmaps : MapsTo σ (A ∩ St δ) (St δ₂ ∩ Φ₂ ⁻¹' D₂) := fun s hs =>
      by
      obtain ⟨m, hm⟩ := hσe s hs
      obtain ⟨g1, g2, -⟩ := hτ s hs.2 (hD s hs.2 hs.1.2).1
      rw [hm]
      refine ⟨st_int g1 m, ?_⟩
      rw [mem_preimage, X₂.per (hS2 _ g1).1, g2]; exact hF s hs.2 hs.1.2
    have h4 : ContinuousWithinAt (fun s => q₂ (σ s)) (A ∩ St δ) s₀ :=
      (c2 (σ s₀) (hmaps hs₀)).comp hσc hmaps
    refine h4.congr (fun s hs => ?_) (by rw [hσ0])
    obtain ⟨m, hm⟩ := hσe s hs
    obtain ⟨g1, g2, -⟩ := hτ s hs.2 (hD s hs.2 hs.1.2).1
    rw [hm, per2 _ g1 (by rw [g2]; exact hF s hs.2 hs.1.2)]
      -- the difference of the digits
  have hint : ∀ s, ∃ m : ℤ, q₂ (τ s) - q₁ s = m := fun s =>
    ⟨k₂ (2 * τ s) - 2 * k₂ (τ s) - (k₁ (2 * s) - 2 * k₁ s), by
      simp only [hq₁, hq₂]
      push_cast
      ring⟩
  have tl : t ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨le_rfl, by linarith⟩
  have tl' : t + (t' - t) / 2 ^ n ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨by linarith, le_rfl⟩
  have tr : t' ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨by linarith, le_rfl⟩
  have tr' : t' - (t' - t) / 2 ^ n ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨le_rfl, by linarith⟩
  have onray :
    ∀ s ∈ A ∩ St δ,
      ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
        ∀ u, 0 < u → Φ₁ s = Rb c₁ θ u → q₂ (τ s) - q₁ s = 0 :=
    fun s hs θ hθ u hu e =>
    by
    obtain ⟨g1, g2, -⟩ := hτ s hs.2 (hD s hs.2 hs.1.2).1
    have e' : Φ₂ (τ s) = Rb c₂ θ u := by rw [g2, e, T.ray θ hθ u hu]
    have s1 := (hS s hs.2).1
    have L : θ ∈ Icc t (t + (t' - t) / 2 ^ n) → q₂ (τ s) - q₁ s = 0 := fun h => by
      simp only [hq₁, hq₂]; rw [J₁.left s s1 θ u hu e h, J₂.left _ g1 θ u hu e' h];
      push_cast; ring
    have R : θ ∈ Icc (t' - (t' - t) / 2 ^ n) t' → q₂ (τ s) - q₁ s = 0 := fun h => by
      simp only [hq₁, hq₂]; rw [J₁.right s s1 θ u hu e h, J₂.right _ g1 θ u hu e' h];
      push_cast; ring
    rcases hθ with rfl | rfl | rfl | rfl
    exacts [L tl, R tr, L tl', R tr']
  have key : ∀ s ∈ A ∩ St δ, 2 * π * I * (q₂ (τ s) - q₁ s) ∈ ({0} : Set ℂ) :=
    by
    obtain ⟨u₀, hu₀, h4⟩ := X₁.reach X₁.A.C.land X₁.hy hδ0
    obtain ⟨s₀, hs₀, e₀⟩ := h4 (u₀ / 2) (by positivity) (by linarith)
    refine
      clop (Str.St_convex δ).isPreconnected (Str.St_open δ)
        (fun s hs h => ⟨(hS s hs).2.1, ?_⟩) (continuousOn_const.mul (c3.sub c1))
        (fun s hs => ?_) (fun s hs h => ?_)
        ⟨s₀, hs₀, fun h => by
          rw [onray s₀ ⟨h, hs₀⟩ t (Or.inl rfl) (u₀ / 2) (by positivity) e₀, mul_zero]; rfl⟩
    · have h4 : ContinuousWithinAt Φ₁ A s :=
        (X₁.Z.cont s (hS s hs).2.1).mono inter_subset_left
      have h5 : Φ₁ s ∈ closure D₁ := h4.mem_closure h fun x (hx : x ∈ A) => hx.2
      rwa [hD₁, isClosed_closure.closure_eq] at h5
    · obtain ⟨m, hm⟩ := hint s
      rw [hm]; exact exp_int m
    · have h4 : Φ₁ s ∈ Sec' (Rb c₁) n y₁ y₁' t t' :=
        by
        refine (X₁.clos' hs.1.2).resolve_right fun h5 => h ?_
        obtain ⟨o1, o2⟩ := X₁.over_ne hs.1.1
        have zz :
          ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
            ∀ u, 0 < u → Rb c₁ θ u = Φ₁ s → 2 * π * I * (q₂ (τ s) - q₁ s) ∈ ({0} : Set ℂ) :=
          fun θ hθ u hu e => by rw [onray s hs θ hθ u hu e.symm, mul_zero]; rfl
        rcases h5 with ((h5 | ⟨u, hu, e⟩) | h5 | ⟨u, hu, e⟩) | (h5 | ⟨u, hu, e⟩) | h5 |
          ⟨u, hu, e⟩
        exacts [absurd h5 o1, zz _ (by simp) u hu e, absurd h5 o1, zz _ (by simp) u hu e,
          absurd h5 o2, zz _ (by simp) u hu e, absurd h5 o2, zz _ (by simp) u hu e]
      filter_upwards [(Str.St_open ε₁).mem_nhds hs.1.1,
        (X₁.Z.cont.continuousAt ((Str.St_open ε₁).mem_nhds hs.1.1)).preimage_mem_nhds
          (X₁.sec'_open.mem_nhds h4)] with
        x hx hx'
      exact ⟨hx, subset_closure hx'⟩
  refine ⟨δ, hδ0, fun s hs h s₂ hs₂ e hk => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hτ s hs (hD s hs h).1
  obtain rfl : s₂ = τ s :=
    tau_uniq X₂ J₂ hs₂ (hS2 _ g1).1 (by rw [e, g2])
      (by rw [e]; exact (T.maps ⟨(hD s hs h).1, (X₁.Z.mem s (hS s hs).2.1).2⟩).1)
      (by rw [hk, g3])
  refine ⟨g1, ?_, ?_⟩
  · rw [← X₂.Z.dyn _ (hS2 _ g1).2.2, g2, ← T.conj _ h (X₁.Z.mem s (hS s hs).2.1).2,
      X₁.Z.dyn s (hS s hs).2.2.2]
  · have h4 : 2 * π * I * (q₂ (τ s) - q₁ s) = 0 := key s ⟨⟨(hS s hs).2.1, h⟩, hs⟩
    have h5 := (mul_eq_zero.1 h4).resolve_left tp
    simp only [hq₁, hq₂] at h5
    rw [g3] at h5
    have h6 : (k₂ (2 * τ s) : ℂ) = k₁ (2 * s) := by linear_combination h5
    exact_mod_cast h6

/-- **`F` is close to the identity in the strip** -/
theorem close (r₁ : 1 < ‖deriv (f c₁)^[n] y₁‖) (r₂ : 1 < ‖deriv (f c₂)^[n] y₂‖) (d₁ : deriv (f
    c₁)^[n] y₁' ≠ 0) (d₂ : deriv (f c₂)^[n] y₂' ≠ 0) {M : ℂ → ℂ} {S : ℝ} (hS : 0 < S)
    (hM : BersR.WQ M S) (hMc : Continuous M)
    (hMF : EqOn F M (Lc c₁ n y₁' t t')) (hMr : ∀ u, 0 < u → M (Rb c₁ (t + (t' - t) / 2 ^ n) u) =
        Rb c₂ (t + (t' - t) / 2 ^ n) u) :
    ∃ C > 0, ∃ δ > 0, ∀ s ∈ St δ, Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t') → ∃ s₂ ∈ St ε₂, Φ₂ s₂ =
        F (Φ₁ s) ∧ k₂ s₂ = k₁ s ∧ ‖s₂ - s‖ ≤ C * s.re := by
  have hε₁ := X₁.Z.pos; have hε₂ := X₂.Z.pos
  have hδ₁ := J₁.δ0; have hδ₂ := J₂.δ0; have hδε₁ := J₁.δε; have hδε₂ := J₂.δε
  have hB₁ := J₁.B0; have hB₂ := J₂.B0
  obtain ⟨C₁, hC₁, e₁, he₁, heδ₁, L1⟩ := X₁.idx_L J₁ d₁
  obtain ⟨C₂, hC₂, e₂, he₂, heδ₂, L2⟩ := X₂.idx_L J₂ d₂
  obtain ⟨A, hA, e₃, he₃, V, hV, Z1⟩ := size_cmp X₁ X₂ r₁ r₂ d₁ d₂ hS hM hMc hMr (max C₁ C₂)
  obtain ⟨e₄, he₄, V1⟩ := X₁.L_near hV
  obtain ⟨e₅, he₅, T2⟩ := tau_two X₁ X₂ T J₁ J₂
  obtain ⟨e₆, he₆, T1⟩ := exists_tau X₁ X₂ T J₂ (η := min δ₂ (min e₂ e₃)) (by positivity)
  set δ := min (min (min δ₁ e₁) (min e₃ e₄)) (min e₅ e₆) with hδ
  have hδ0 : 0 < δ := by positivity
  have m1 : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : δ ≤ e₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : δ ≤ e₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : δ ≤ e₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m5 : δ ≤ e₅ := (min_le_right _ _).trans (min_le_left _ _)
  have m6 : δ ≤ e₆ := (min_le_right _ _).trans (min_le_right _ _)
  have hp := Real.pi_pos
  set D := (δ₁ + δ₂) + (4 * π + B₁ * δ₁ + B₂ * δ₂) with hD
  have hD0 : 0 < D := by positivity
  set C := max (D * (2 / δ)) (C₁ + C₂ * A) with hC
  have hC0 : 0 < C := lt_max_of_lt_left (by positivity)
  have key : ∀ j : ℕ, ∀ s ∈ St δ, δ / 2 ^ (j + 1) ≤ s.re → Φ₁ s ∈ closure (Sec (Rb c₁) y₁ t t')
      → ∃ s₂ ∈ St (min δ₂ (min e₂ e₃)), Φ₂ s₂ = F (Φ₁ s) ∧ k₂ s₂ = k₁ s ∧ ‖s₂ - s‖ ≤ C * s.re :=
      fun j => by
    induction j with
    | zero =>
      intro s hs h1 h2
      obtain ⟨s₂, a1, a2, a3⟩ := T1 s (St_mono m6 hs) h2
      refine ⟨s₂, a1, a2, a3, ?_⟩
      have a1' := St_mono (min_le_left _ _) a1
      have h3 := (T.maps ⟨h2, (X₁.Z.mem s (St_mono (by linarith) hs)).2⟩).1
      rw [← a2] at h3
      obtain ⟨w1, w2⟩ := J₁.wind s (St_mono m1 hs) h2
      obtain ⟨w3, w4⟩ := J₂.wind s₂ a1' h3
      rw [a3] at w3 w4
      have hs1 := hs.1; have hs2 := hs.2; have hs3 := a1'.1; have hs4 := a1'.2
      have i1 : B₁ * s.re ≤ B₁ * δ₁ := mul_le_mul_of_nonneg_left (by linarith) hB₁.le
      have i2 : B₂ * s₂.re ≤ B₂ * δ₂ := mul_le_mul_of_nonneg_left (by linarith) hB₂.le
      have h4 : ‖s₂ - s‖ ≤ D := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
        · rw [sub_re, abs_le]; constructor <;> linarith
        · rw [sub_im, abs_le]; constructor <;> linarith
      have h5 : 1 ≤ 2 / δ * s.re := by rw [zero_add, pow_one] at h1; rw
          [div_mul_eq_mul_div, le_div_iff₀ hδ0]; linarith
      calc ‖s₂ - s‖ ≤ D * 1 := by rw [mul_one]; exact h4
        _ ≤ D * (2 / δ * s.re) := mul_le_mul_of_nonneg_left h5 hD0.le
        _ = D * (2 / δ) * s.re := by ring
        _ ≤ C * s.re := mul_le_mul_of_nonneg_right (le_max_left _ _) hs1.le
    | succ j ih =>
      intro s hs h1 h2
      have hs1 := hs.1
      by_cases h3 : δ / 2 ^ (j + 1) ≤ s.re
      · exact ih s hs h3 h2
      push Not at h3
      obtain ⟨s₂, a1, a2, a3⟩ := T1 s (St_mono m6 hs) h2
      have a1' := St_mono (min_le_left _ _) a1
      refine ⟨s₂, a1, a2, a3, ?_⟩
      rcases clos_dec X₁.A h2 with h4 | h4
      · have h5 : 2 * s ∈ St δ := two_St (St_mono (by
          rw [div_le_div_iff_of_pos_left hδ0 (by positivity) (by positivity)]; exact (by
              simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ j + 1 by omega)))
              ⟨hs1, h3⟩)
        have e : (2 * s).re = 2 * s.re := by simp
        have h6 : Φ₁ (2 * s) ∈ closure (Sec (Rb c₁) y₁ t t') :=
            by rw [← X₁.Z.dyn s (St_mono (by linarith) hs)]; exact (X₁.clos_two h4).2
        obtain ⟨w, b1, b2, b3, b4⟩ := ih (2 * s) h5 (by
          rw [e]
          rw [div_le_iff₀ (by positivity)] at h1 ⊢
          rw [pow_succ _ (j + 1)] at h1
          linarith) h6
        obtain ⟨g1, g2, g3⟩ := T2 s (St_mono m5 hs) h4 s₂ (St_mono (by linarith) a1') a2 a3
        have hw := St_mono (min_le_left _ _) b1
        obtain rfl : w = 2 * s₂ := tau_uniq X₂ J₂ (St_mono (by linarith) hw) (two_St (St_mono hδε₂
            g1)) (by rw [b2, g2]) (by rw [b2]; exact (T.maps ⟨h6, (X₁.Z.mem _ (St_mono (by
            linarith) h5)).2⟩).1) (by rw [b3, g3])
        rw [← mul_sub, norm_mul, e] at b4
        simp at b4; linarith
      · have h5 := L1 s (St_mono m2 hs) h4
        have h6 : Φ₂ s₂ ∈ Lc c₂ n y₂' t t' := by rw [a2]; exact T.mapsL h4
        have h7 := L2 s₂ (St_mono ((min_le_right _ _).trans (min_le_left _ _)) a1) h6
        have e : ∀ s : ℂ, (2 * s).re = 2 * s.re := fun s => by simp
        have h8 := Z1 s (St_mono m3 hs) s₂ (St_mono ((min_le_right _ _).trans (min_le_right _ _))
            a1) _ _ (V1 s (St_mono m4 hs) h4) (by rw [a2, hMF h4])
          (h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [e]; linarith)))
              (h7.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by rw [e]; linarith
              [a1.1])))
        rw [a3] at h7
        have h9 := norm_sub_le (2 * s₂ - 2 * π * I * ((2 * k₁ s + 1 : ℤ) : ℂ)) (2 * s - 2 * π * I
            * ((2 * k₁ s + 1 : ℤ) : ℂ))
        rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul] at h9
        rw [e] at h5 h7
        have h10 : C₂ * s₂.re ≤ C₂ * (A * s.re) := mul_le_mul_of_nonneg_left h8 hC₂.le
        have h11 : (C₁ + C₂ * A) * s.re ≤ C * s.re := mul_le_mul_of_nonneg_right (le_max_right _
            _) hs1.le
        simp only [Complex.norm_ofNat] at h9
        linarith
  refine ⟨C, hC0, δ, hδ0, fun s hs h => ?_⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hs.1 hδ0) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨s₂, a1, a2⟩ := key j s hs (by
    rw [one_div, inv_pow, lt_div_iff₀ hδ0, ← div_eq_inv_mul] at hj
    refine le_trans ?_ hj.le
    rw [div_le_div_iff_of_pos_left hδ0 (by positivity) (by positivity)]; exact pow_le_pow_right₀
        one_le_two (by omega)) h
  exact ⟨s₂, St_mono ((min_le_left _ _).trans (by linarith)) a1, a2⟩

end
end MLC.Pb
