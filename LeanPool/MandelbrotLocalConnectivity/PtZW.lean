/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuX
public import LeanPool.MandelbrotLocalConnectivity.BuU

/-! # The rings at depth `0`

* `lnd_cvx`: images of two paths in a convex set with the same ends;
* `px_lift`: a path outside `K` lifts to the half-plane through the exterior coordinate `Px φ`;
* `zr_one`: the end of an access of the level `0`, in the disk of the bush, and the exterior ring
  of the bush through its start;
* `exists_zr`: **the rings `Tw.Zr`, and the class of the arm `e 0 κ`**: up the access, far out to
  the first access, then the path `ω₁` to the ring. The rings are those in the filled disks (`X ∪
  E '' S (hX / 2)`). The constant does not depend on `δ₀`, `ω₁`; only the integer `k` does.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Delay (Om)
open MLC.Nc (Chain)
open MLC.Btt (Rb)
open MLC.StarRot (Ld)

noncomputable section
namespace MLC.Bus

/-- images of two paths in a convex set with the same ends -/
lemma lnd_cvx {P V : Set ℂ} {T : ℂ → ℂ} (hV : Convex ℝ V) (hT : ContinuousOn T V)
    (hm : MapsTo T V P) {x x' : ℂ} {γ γ' : ℝ → ℂ} (h : Pth V x x' γ) (h' : Pth V x x' γ') :
    Lnd P (T ∘ γ) (T ∘ γ') :=
  by
  have k :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ r ∈ Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * γ r + (s : ℝ) * γ' r ∈ V :=
    fun s hs r hr =>
    by
    have := hV (h.2.1 hr) (h'.2.1 hr) (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa only [real_smul] using this
  have c1 : ContinuousOn (fun z : ℝ × ℝ => γ z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    h.1.comp continuousOn_snd fun z hz => hz.2
  have c2 : ContinuousOn (fun z : ℝ × ℝ => γ' z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    h'.1.comp continuousOn_snd fun z hz => hz.2
  have c3 : ContinuousOn (fun z : ℝ × ℝ => ((1 - z.1 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) := by
    fun_prop
  have c4 : ContinuousOn (fun z : ℝ × ℝ => ((z.1 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) := by
    fun_prop
  refine
    ⟨fun z => T (((1 - z.1 : ℝ) : ℂ) * γ z.2 + (z.1 : ℝ) * γ' z.2),
      hT.comp ((c3.mul c1).add (c4.mul c2)) fun z hz => k _ hz.1 _ hz.2, fun r _ => by simp,
      fun s _ => ?_, fun s hs r hr => hm (k s hs r (Ico_subset_Icc_self hr))⟩
  simp only [Function.comp_apply, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2]
  exact ⟨congrArg T (by push_cast; ring), congrArg T (by push_cast; ring)⟩

/-- **lifting through the exterior coordinate** -/
theorem px_lift {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Annul.Ext K φ Θ) {q : ℝ → ℂ}
    (hq : ContinuousOn q (Icc 0 1)) (hm : MapsTo q (Icc 0 1) Kᶜ) {z₀ : ℂ} (h0 : 0 < z₀.im)
    (e : Px φ z₀ = q 0) :
    ∃ ζ : ℝ → ℂ,
      ContinuousOn ζ (Icc 0 1) ∧
        ζ 0 = z₀ ∧ ∀ s ∈ Icc (0 : ℝ) 1, 0 < (ζ s).im ∧ Px φ (ζ s) = q s :=
  by
  obtain ⟨l, l1, l2⟩ :=
    exists_log_path (J := fun s => Θ (q s)) (q := 0) (X.Θ_contOn.comp hq hm) fun s hs h =>
      by have := X.Θ_norm _ (hm hs); rw [h, norm_zero] at this; linarith
  have ne : (-(2 * π * I) : ℂ) ≠ 0 := neg_ne_zero.2 tpi
  have ew : ∀ s ∈ Icc (0 : ℝ) 1, CoverFacts.ex (l s / (-(2 * π * I))) = Θ (q s) :=
    fun s hs => by rw [CoverFacts.ex, mul_div_cancel₀ _ ne, l2 s hs, sub_zero]
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, z₀ = l 0 / (-(2 * π * I)) + m :=
    CoverFacts.ex_eq.1 (by rw [ew 0 i0, ← e, Px, X.Θ_φ _ (ex_one.2 h0)])
  have em : ∀ s ∈ Icc (0 : ℝ) 1, CoverFacts.ex (l s / (-(2 * π * I)) + m) = Θ (q s) :=
    fun s hs => by rw [← ew s hs]; exact (CoverFacts.ex_eq.2 ⟨m, rfl⟩).symm
  refine
    ⟨fun s => l s / (-(2 * π * I)) + m, (l1.div_const _).add continuousOn_const, hm'.symm,
      fun s hs => ⟨?_, ?_⟩⟩
  · rw [← ex_one, em s hs]; exact X.Θ_norm _ (hm hs)
  · rw [Px, em s hs, X.φ_Θ _ (hm hs)]

namespace Tw
variable {K θ C : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ}

section
variable {φ Θ : ℕ → ℕ → ℂ → ℂ} (F : Fam K b c n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf)
  (A : Rz.Acc n t t' pr τ e x a) (X : ∀ N i, Annul.Ext (Bs c n N i) (φ N i) (Θ N i))
  (hθ : 0 < θ) (W : Tw K θ C c n y pr a φ)
  (low : D (Bs c n 0 1) (Px (φ 0 1)) θ ⊆ D (Bs c n 0 1) (W.PX 0 1) (1 / (4 * K)))
include F L A X hθ low

/-- the end of one access, and the ring through its start -/
theorem zr_one {κ : ℕ} (hκ : κ ∈ Icc 1 (n 1)) : ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (S θ)
    ∧ MapsTo B (S θ) (ball 0 1) ∧ (∀ z ∈ S θ, W.pj 0 κ (B z) = Px (φ 0 1) z) ∧ (∀ z ∈ S θ,
    W.u 0 1 (B z) ∈ W.X 0 1 ∪ W.E 0 1 '' S (W.hX 0 1 / 2)) ∧
    ∃ (u₁ : ℝ) (z₀ : ℂ) (g : ℝ → ℂ), 0 < u₁ ∧ z₀ ∈ S θ ∧ Px (φ 0 1) z₀ = Rb c (a 0 κ)
        u₁ ∧ Pth (ball 0 1) 0 (B z₀) g ∧ ∀ s ∈ Icc (0 : ℝ) 1, W.pj 0 κ (g s) = Re.rev (Rz.dn c
        (Rz.al c n y 0 κ) (a 0 κ) u₁) s := by
  have K0 := F.Kpos
  have C1 := F.chain 1 le_rfl
  have n0 : n 0 = 1 := (F.chain 1 le_rfl).zero
  have p1 : Rz.ptl (n 0) κ = 1 := by rw [n0, Rz.ptl, Nat.mod_one]
  have dy := (L.lv 1 le_rfl).dyn
  have ld : Ld (Rb c) (a 0 κ) (Rz.al c n y 0 κ) := Rz.ld_al F.chain L A (N := 0) hκ
  have cX := F.cont 0 1
  have CE := ext_coll (X 0 1) cX.cpt cX.conn (θ + 1)
  obtain ⟨q, _, h, P, h₀, P₀, v, a', ι, e', hq, B⟩ := W.nf 0 1 ⟨le_rfl, by rw [n0]⟩
  have hpj : ∀ z, W.pj 0 κ z = W.σ 0 1 (W.u 0 1 z) := fun z => by rw [pj, p1]
  have hal := W.pj_zero F 0 κ hκ.1
  rw [hpj] at hal
  have fil := B.fill
  have hh := fil.ac.h_pos
  have V := B.ecv
  have hX2 : 1 / (4 * K) ≤ W.hX 0 1 / 2 := by
    have h1 := B.wd.ringh
    have : 1 / (4 * K) ≤ 1 / K / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  set U := D (W.X 0 1) (W.E 0 1) (W.hX 0 1 / 2) with hU
  have UB : U ⊆ ball 0 1 := union_subset fil.sub (by rintro _ ⟨z, hz, rfl⟩; exact (fil.e_maps
      (S_mono (by linarith) hz)).1)
  have Uo : IsOpen U := (colE fil).nhd _ (by linarith) (by linarith)
  have hσ := fil.holo.mono UB
  have hi : InjOn (W.σ 0 1) U := B.inj
  have img : D (Bs c n 0 1) (Px (φ 0 1)) θ ⊆ W.σ 0 1 '' U := fun z hz => by
    rcases low hz with h2 | ⟨w, hw, h2⟩
    · obtain ⟨x, hx, h3⟩ : z ∈ W.σ 0 1 '' W.X 0 1 := by rw [fil.img]; exact h2
      exact ⟨x, .inl hx, h3⟩
    · exact ⟨W.E 0 1 w, .inr ⟨w, S_mono hX2 hw, rfl⟩, by rw [fil.e_lift _ (S_mono (by linarith)
        hw), h2]⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Function.invFunOn (W.σ 0 1) U := ⟨_, rfl⟩
  have sd : DifferentiableOn ℂ s (W.σ 0 1 '' U) := hs ▸ inv_holo hσ hi Uo
  have s1 : ∀ z ∈ D (Bs c n 0 1) (Px (φ 0 1)) θ, s z ∈ U ∧ W.σ 0 1 (s z) = z :=
      fun z hz => by rw [hs]; exact ⟨Function.invFunOn_mem (img hz), Function.invFunOn_eq (img hz)⟩
  have hD : ∀ z ∈ S θ, Px (φ 0 1) z ∈ D (Bs c n 0 1) (Px (φ 0 1)) θ := fun z hz => .inr ⟨z, hz, rfl⟩
  have hoff : ∀ z ∈ S θ, Px (φ 0 1) z ∉ Bs c n 0 1 := fun z hz => (X 0 1).φ_notMem _ (ex_one.2 hz.1)
  -- outside the bush the inverse is outside the holes
  have sΩ : ∀ z ∈ D (Bs c n 0 1) (Px (φ 0 1)) θ, z ∉ Bs c n 0 1 → s z ∈ ball (0 : ℂ) 1 \ ⋃ j,
      Ytr c (n 0) (n (0 + 1)) (n (0 + 2)) 1 (W.X 0 1) (W.σ 0 1) (q := q) j := fun z hz h1 => by
    obtain ⟨a1, a2⟩ := s1 z hz
    refine ⟨UB a1, fun h2 => h1 ?_⟩
    have h3 := iUnion_subset B.wd.holes h2
    have h4 : W.σ 0 1 (s z) ∈ Bs c n 0 1 := by have := mem_image_of_mem (W.σ 0 1) h3; rwa [fil.img]
      at this
    rwa [a2] at h4
  -- the end of the ray
  obtain ⟨α, hα⟩ : ∃ α, α = Rz.al c n y 0 κ := ⟨_, rfl⟩
  rw [← hα] at ld hal ⊢
  have u0X : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have αB : α ∈ Bs c n 0 1 := by
    rw [hα, Fam.congr (N := 0) (j := κ) (by rw [n0, Nat.mod_one, Nat.mod_one])]
    exact cu_mem C1 κ
  have sα : s α = W.u 0 1 0 := by
    obtain ⟨a1, a2⟩ := s1 α (.inl αB)
    refine hi a1 (.inl ?_) (a2.trans hal.symm)
    exact fil.pre.subset ⟨(V.univ.maps u0X).1, by rw [mem_preimage, hal]; exact fil.k_sub αB⟩
  have rc := Rz.rl_cont dy.toEx ld
  have Do : IsOpen (D (Bs c n 0 1) (Px (φ 0 1)) θ) := CE.nhd θ hθ (by linarith)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Do.preimage rc)
    0 (by rw [mem_preimage, Rz.rl_zero]; exact .inl αB)
  have u10 : 0 < ε / 2 := by linarith
  have rin : ∀ r ∈ Icc (0 : ℝ) 1, Rz.Rl c α (a 0 κ) (r * (ε / 2)) ∈ D (Bs c n 0 1) (Px (φ 0 1))
      θ := fun r hr => hε (by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (mul_nonneg hr.1 u10.le)]; nlinarith [hr.2])
  have rb_off : ∀ u, 0 < u → Rb c (a 0 κ) u ∉ Bs c n 0 1 := fun u hu h => dy.esc _ u hu (lit_fill
      C1 (F.lit 0 1 h))
  have rΩ : MapsTo (fun r : ℝ => s (Rz.Rl c α (a 0 κ) (r * (ε / 2)))) (Icc 0 1) (ball (0 : ℂ)
      1 \ ⋃ j, Ytr c (n 0) (n (0 + 1)) (n (0 + 2)) 1 (W.X 0 1) (W.σ 0 1) (q := q) j) :=
      fun r hr => by
    beta_reduce
    rcases hr.1.eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, Rz.rl_zero, sα]; exact V.univ.maps u0X
    · refine sΩ _ (rin r hr) ?_
      rw [Rz.rl_pos (mul_pos h1 u10)]; exact rb_off _ (mul_pos h1 u10)
  obtain ⟨w₁, g, g1, g2, g3⟩ := En.ex (cv_univ V.univ) V.opn (γ := fun r : ℝ => s (Rz.Rl c α (a 0
      κ) (r * (ε / 2)))) (x := 0)
    (sd.continuousOn.comp (f := fun r : ℝ => Rz.Rl c α (a 0 κ) (r * (ε / 2))) (rc.comp (by
        fun_prop)).continuousOn fun r hr => img (rin r hr)) rΩ u0X (by rw [zero_mul, Rz.rl_zero,
        sα])
  -- the start is in the ring
  obtain ⟨z₀, hz₀, ez₀⟩ : Rb c (a 0 κ) (ε / 2) ∈ Px (φ 0 1) '' S θ := by
    have h1 := rin 1 i1
    rw [one_mul, Rz.rl_pos u10] at h1
    exact h1.resolve_left (rb_off _ u10)
  have w1b : w₁ ∈ ball (0 : ℂ) 1 := g3 ▸ (g1.2 1 i1).1
  have uw : W.u 0 1 w₁ = s (Px (φ 0 1) z₀) := by
    rw [← g3, (g1.2 1 i1).2]; beta_reduce; rw [one_mul, Rz.rl_pos u10, ez₀]
  -- the ring
  have pd := px_diff (X 0 1) θ
  obtain ⟨G, f1, f2, f3, f4⟩ := V.univ.lift (fun x => s (Px (φ 0 1) (ds θ x))) ((sd.comp pd fun z
      hz => img (hD z hz)).comp (ds_diff θ) fun x hx => ds_mem hθ hx) (fun x hx => sΩ _ (hD _
      (ds_mem hθ hx)) (hoff _ (ds_mem hθ hx))) (cs θ z₀) (cs_mem hθ hz₀) w₁ w1b (by rw [ds_cs hθ
      hz₀, uw])
  refine ⟨fun z => G (cs θ z), f1.comp (cs_diff hθ) fun z hz => cs_mem hθ hz, fun z hz => f2
      (cs_mem hθ hz), fun z hz => ?_, fun z hz => ?_, ε / 2, z₀, g, u10, hz₀, ez₀, ⟨g1.1,
      fun r hr => (g1.2 r hr).1, g2, by rw [g3]; exact f4.symm⟩, fun r hr => ?_⟩
  · rw [hpj, f3 _ (cs_mem hθ hz), ds_cs hθ hz]; exact (s1 _ (hD z hz)).2
  · rw [f3 _ (cs_mem hθ hz), ds_cs hθ hz]; exact (s1 _ (hD z hz)).1
  · rw [hpj, (g1.2 r hr).2]
    refine (s1 _ (rin r hr)).2.trans ?_
    rw [Re.rev, Rz.dn, sub_sub_cancel]

/-- **the rings at depth `0` and the class of the arms** -/
theorem exists_zr : ∃ (B₀ : ℕ → ℂ → ℂ) (C₀ : ℝ), W.Zr B₀ C₀ ∧ (∀ κ ∈ Icc 1 (n 1), ∀ z ∈ S θ,
    W.u 0 (Rz.ptl (n 0) κ) (B₀ κ z) ∈ W.X 0 (Rz.ptl (n 0) κ) ∪ W.E 0 (Rz.ptl (n 0) κ)
    '' S (W.hX 0 (Rz.ptl (n 0) κ) / 2)) ∧
    ∀ δ₀ > 0, ∀ κ ∈ Icc 1 (n 1), ∀ z ∈ S θ, ∀ ω₁ : ℝ → ℂ, Pth (Bs c n 0 1)ᶜ (far c (Rz.stt a δ₀ 0
        1)) (Px (φ 0 1) z) ω₁ →
    ∃ k : ℤ, Lnd (Orb c)ᶜ (cat (Re.rev (Rz.rr c n y a δ₀ 0 κ)) (cat (fun v => far c (Rz.sgm
        (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁)) (W.up B₀ 0 κ (z + k)) := by
  have C1 := F.chain 1 le_rfl
  have n0 : n 0 = 1 := (F.chain 1 le_rfl).zero
  have p1 : ∀ κ, Rz.ptl (n 0) κ = 1 := fun κ => by rw [n0, Rz.ptl, Nat.mod_one]
  have dy := (L.lv 1 le_rfl).dyn
  choose! B₀ b1 b2 b3 bs u₁ z₀ g b4 b5 b6 b7 b8 using fun κ (hκ : κ ∈ Icc 1 (n 1))
      => zr_one F L A X hθ W low hκ
  obtain ⟨C₀, hC₀⟩ := ((finite_Icc 1 (n 1)).image fun κ => dd 0 (B₀ κ ((θ / 2 : ℝ) * I))).bddAbove
  refine ⟨B₀, C₀, ⟨fun κ hκ => ⟨b1 κ hκ, b2 κ hκ⟩, fun κ hκ z hz => by rw [p1]; exact b3 κ hκ z hz,
    fun κ hκ => hC₀ (mem_image_of_mem _ hκ)⟩, fun κ hκ z hz => by rw [p1]; exact bs κ hκ z hz,
    fun δ₀ hδ κ hκ z hz ω₁ hω => ?_⟩
  have ld : Ld (Rb c) (a 0 κ) (Rz.al c n y 0 κ) := Rz.ld_al F.chain L A (N := 0) hκ
  have αO := Rz.al_orb F.chain L A (N := 0) hκ
  have ro := Rz.ray_orb L
  have rB : ∀ θ u, 0 < u → Rb c θ u ∈ (Bs c n 0 1)ᶜ := fun θ u hu h => dy.esc _ u hu (lit_fill C1
      (F.lit 0 1 h))
  have OB : (Bs c n 0 1)ᶜ ⊆ (Orb c)ᶜ := compl_subset_compl.2 (by
    rintro _ ⟨m, -, rfl⟩
    rw [Fam.congr (N := 0) (j := m) (by rw [n0, Nat.mod_one, Nat.mod_one])]; exact F.orb 0 m)
  have T0 : 0 < (2 : ℝ) ^ (κ - 1) * δ₀ := by positivity
  have T1 : 0 < (2 : ℝ) ^ (1 - 1) * δ₀ := by positivity
  have hu := b4 κ hκ
  have hz₁ := b5 κ hκ; have e₁ := b6 κ hκ; have hg := b7 κ hκ; have eg := b8 κ hκ
  have B1 := b1 κ hκ; have B2 := b2 κ hκ; have B3 := b3 κ hκ
  have hup : ∀ z, W.up B₀ 0 κ z = W.pj 0 κ ∘ sg 0 (B₀ κ z) := fun _ => rfl
  simp only [hup]
  generalize u₁ κ = u at *
  generalize z₀ κ = z₁ at *
  generalize g κ = g₁ at *
  generalize B₀ κ = B at *
  obtain ⟨α, hα⟩ : ∃ α, α = Rz.al c n y 0 κ := ⟨_, rfl⟩
  have hr : Rz.rr c n y a δ₀ 0 κ = Rz.dn c α (a 0 κ) (2 ^ (κ - 1) * δ₀) := by rw [hα]; rfl
  rw [hr]
  rw [← hα] at ld αO eg
  have E := dy.toEx
  -- the pieces
  have r1 := Rz.dn_pth E ro ld αO T0
  have d1 := Rz.dn_pth E ro ld αO hu
  have v1 := Rz.hi_pth E rB (Rz.hi_sgm (x := (a 0 κ, u)) (y := (a 0 κ, 2 ^ (κ - 1) * δ₀)) hu T0)
      Rz.sgm0 Rz.sgm1
  have f1 := Rz.hi_pth E rB (Rz.hi_sgm (x := Rz.stt a δ₀ 0 κ) (y := Rz.stt a δ₀ 0 1) T0 T1)
      Rz.sgm0 Rz.sgm1
  have t1 := Rz.pth_cat f1 hω
  have q1 := Rz.pth_cat v1 t1
  -- up the access
  have c1 : Lnd (Orb c)ᶜ (Re.rev (Rz.dn c α (a 0 κ) (2 ^ (κ - 1) * δ₀))) (cat (Re.rev (Rz.dn c α
      (a 0 κ) u)) fun v => far c (Rz.sgm (a 0 κ, u) (a 0 κ, 2 ^ (κ - 1) * δ₀) v)) :=
    (Rz.p_canl d1 (Rz.pth_rev r1)).symm.trans (Rz.p_r (Rz.pth_rev d1) (Rz.pth_cat d1 (Rz.pth_rev
        r1)) (Rz.vert E ro ld αO hu T0))
  have c2 := (Rz.p_l (Rz.pth_rev r1) (Rz.pth_mono t1 OB) c1).trans (Rz.p_as (Rz.pth_rev d1)
      (Rz.pth_mono v1 OB) (Rz.pth_mono t1 OB))
  -- the lift to the half-plane
  obtain ⟨ζ, ζ1, ζ0, hζ⟩ := px_lift (X 0 1) q1.1 q1.2.1 hz₁.1 (e₁.trans q1.2.2.1.symm)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ζ 1 = z + k := by
    have h1 := (hζ 1 i1).2.trans q1.2.2.2
    have h2 := (X 0 1).inj (ex_one.2 (hζ 1 i1).1) (ex_one.2 hz.1) h1
    exact CoverFacts.ex_eq.1 h2.symm
  have hzk : z + k ∈ S θ := add_int_S hz k
  have cS : Convex ℝ (S θ) := convex_S θ
  have pS : Pth (S θ) z₁ (z + k) (sg z₁ (z + k)) := ⟨by unfold sg; fun_prop, fun r hr => by
    have := cS hz₁ hzk (sub_nonneg.2 hr.2) hr.1 (by ring)
    simpa only [sg, real_smul] using this, by simp [sg], by simp [sg]⟩
  have pH : Convex ℝ {z : ℂ | 0 < z.im} := (convex_Ioi (0 : ℝ)).is_linear_preimage imLm.isLinear
  have hT : ContinuousOn (Px (φ 0 1)) {z : ℂ | 0 < z.im} := fun w hw => by
    have := ((px_diff (X 0 1) (w.im + 1)).differentiableAt ((isOpen_S _).mem_nhds ⟨hw,
        by linarith⟩)).continuousAt
    exact this.continuousWithinAt
  have c3 : Lnd (Orb c)ᶜ (Px (φ 0 1) ∘ ζ) (Px (φ 0 1) ∘ sg z₁ (z + k)) :=
    lnd_cvx pH hT (fun w hw => OB ((X 0 1).φ_notMem _ (ex_one.2 hw))) ⟨ζ1, fun r hr => (hζ r
        hr).1, ζ0, hk⟩ ⟨pS.1, fun r hr => (pS.2.1 hr).1, pS.2.2⟩
  have c4 := c3.congr (fun r hr => (hζ r hr).2) (eqOn_refl _ _)
  -- in the disk of the bush
  have M := W.pj_maps F 0 (κ := κ)
  have pB : Pth (ball 0 1) (B z₁) (B (z + k)) (B ∘ sg z₁ (z + k)) := ⟨B1.continuousOn.comp pS.1
      pS.2.1, B2.comp pS.2.1, by simp [pS.2.2.1], by simp [pS.2.2.2]⟩
  have c5 := lnd_ball (P := (Orb c)ᶜ) M.1.continuousOn M.2 (Rz.pth_cat hg pB) (sg_pth (by simp)
      (mem_ball1.1 (B2 hzk)))
  refine ⟨k, (c2.trans (Rz.p_r (Rz.pth_rev d1) (Rz.pth_mono q1 OB) c4)).trans (c5.congr (fun r hr
      => ?_) (eqOn_refl _ _))⟩
  rw [comp_cat]
  simp only [PBw.cat]
  split_ifs with h
  · exact eg _ ⟨by linarith [hr.1], by linarith⟩
  · exact B3 _ (pS.2.1 ⟨by linarith, by linarith [hr.2]⟩)
end
end Tw

end MLC.Bus
