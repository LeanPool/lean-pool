/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtJ

/-! # One bush: which line is hit, and pairs of different disks

Complements to package B4 of `notes-review/PartB-blueprint.md`.

* `foll_of_pt`: `Foll G l l'` has to be checked at one point only; `foll_line`: two lifts `l'`,
  `l''` that follow the same `l` have the same middle line. This closes the cycle of lines in
  `cycL` (`PartB-blueprint-check-2.md`, G2);
* `pair_one`, `pair_two`: the lift `G` for a pair with two different disks, of degree 1 and 2
  (`PartB-referee.md`, M4). It does not expand. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-! ## 1. The line that is hit -/

section
variable {Ω : Set ℂ} {P p : ℂ → ℂ} {h : ℝ}

/-- `Foll` at one point is enough, if `p ∘ G ∘ m` has the period `d` -/
theorem foll_of_pt (hp : Univ Ω p) (hP : ∀ z ∈ S h, P (z + 1) = P z) {G m l : ℂ → ℂ}
    {h₁ : ℝ} {d : ℕ} (hG : Self G) (hm : Sb h₁ m) (hl : l ∈ Lfs p P h)
    (hper : ∀ z ∈ S h₁, p (G (m (z + d))) = p (G (m z)))
    (h0 : ∃ z ∈ S h₁, ∃ ζ ∈ S h, l ζ = G (m z) ∧ l (ζ + 1) = G (m (z + d))) :
    Foll G m l h₁ h d := by
  obtain ⟨z₀, hz₀, ζ₀, hζ₀, e0, e1⟩ := h0
  have hh₁ : 0 < h₁ := hz₀.1.trans hz₀.2
  have k1 : MapsTo (ds h₁) (ball 0 1) (S h₁) := fun u hu => ds_mem hh₁ hu
  have ad : MapsTo (fun z : ℂ => z + d) (S h₁) (S h₁) := fun z hz => by
    simpa using add_int_S hz (d : ℤ)
  have ad1 : ∀ z ∈ S h, z + 1 ∈ S h := fun z hz => by simpa using add_int_S hz 1
  have mm : MapsTo m (S h₁) (ball 0 1) := fun z hz => mem_ball1.2 (hm.lt hz)
  set τ := Function.invFunOn l (S h) with hτd
  have t1 : ∀ u ∈ ball (0 : ℂ) 1, τ u ∈ S h ∧ l (τ u) = u := fun u hu => by
    rw [← hl.1.2.2] at hu; exact ⟨Function.invFunOn_mem hu, Function.invFunOn_eq hu⟩
  have hτ : DifferentiableOn ℂ τ (ball 0 1) := by
    have := inv_holo hl.1.1 hl.1.2.1 (isOpen_S h); rwa [hl.1.2.2] at this
  have g1 : DifferentiableOn ℂ (fun u => G (m (ds h₁ u))) (ball 0 1) :=
    hG.1.comp (hm.1.comp (ds_diff h₁) k1) (mm.comp k1)
  have g2 : MapsTo (fun u => G (m (ds h₁ u))) (ball 0 1) (ball 0 1) :=
    hG.2.comp (mm.comp k1)
  have g3 : DifferentiableOn ℂ (fun u => G (m (ds h₁ u + d))) (ball 0 1) :=
    hG.1.comp (hm.1.comp ((ds_diff h₁).add_const _) (ad.comp k1)) (mm.comp (ad.comp k1))
  have key :=
    hp.lift_unique (F := fun u => l (τ (G (m (ds h₁ u))) + 1))
      (hl.1.1.comp ((hτ.comp g1 g2).add_const 1) fun u hu => ad1 _ (t1 _ (g2 hu)).1) g3
      (fun u hu => mem_ball1.2 (hl.1.lt (ad1 _ (t1 _ (g2 hu)).1)))
      (fun u hu => by
        have h1 := t1 _ (g2 hu)
        simp only at h1 ⊢
        rw [hl.2 _ (ad1 _ h1.1), hP _ h1.1, ← hl.2 _ h1.1, h1.2, hper _ (k1 hu)]) (cs_mem hh₁ hz₀)
            (by
        simp only [ds_cs hh₁ hz₀];
        rw [← e0, show τ (l ζ₀) = ζ₀ from hl.1.2.1.leftInvOn_invFunOn hζ₀, e1])
  intro z hz
  have h1 := t1 _ (hG.2 (mm hz))
  have h2 := key (cs_mem hh₁ hz)
  simp only [ds_cs hh₁ hz] at h2
  exact ⟨_, h1.1, h1.2, h2⟩

end

/-! ## 2. Pairs with two different disks -/

/-- the lift of a holomorphic map between two regions -/
lemma lift_self {S₁ : Set ℂ} {p₁ ι pr : ℂ → ℂ} (h₁ : Univ S₁ p₁) (b₁ : p₁ 0 = 0)
    (hpr : Self pr) (hι : DifferentiableOn ℂ ι (ball 0 1))
    (hm : ∀ u ∈ ball (0 : ℂ) 1, ι (pr u) ∈ S₁) (h0 : ι (pr 0) = 0) :
    ∃ G : ℂ → ℂ,
      Self G ∧
        G 0 = 0 ∧
          (∀ u, ‖u‖ < 1 → p₁ (G u) = ι (pr u)) ∧ ∀ u, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
  by
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    h₁.lift (fun u => ι (pr u)) (hι.comp hpr.1 hpr.2) hm 0 (mem_ball_self one_pos) 0
      (mem_ball_self one_pos) (by simp only [h0, b₁])
  have hG : Self G := ⟨g1, g2⟩
  exact
    ⟨G, hG, g4, fun u hu => g3 u (mem_ball1.2 hu), fun u hu => by
      simpa only [g4] using hG.dd (u := 0) (v := u) (by simp) hu⟩

/-- **pairs, degree 1**: `f : E → D₂` is an isomorphism, here the identity -/
theorem pair_one {S₁ S₂ : Set ℂ} {p₁ p₂ ι : ℂ → ℂ} (h₁ : Univ S₁ p₁) (h₂ : Univ S₂ p₂)
    (hS : S₂ ⊆ ball 0 1) (b₁ : p₁ 0 = 0) (b₂ : p₂ 0 = 0)
    (hι : DifferentiableOn ℂ ι (ball 0 1)) (hm : MapsTo ι S₂ S₁) (h0 : ι 0 = 0) :
    ∃ G : ℂ → ℂ,
      Self G ∧
        G 0 = 0 ∧
          (∀ u, ‖u‖ < 1 → p₁ (G u) = ι (p₂ u)) ∧ ∀ u, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
  lift_self h₁ b₁ ⟨h₂.diff, fun u hu => hS (h₂.maps hu)⟩ hι (fun _ hu => hm (h₂.maps hu))
    (by rw [b₂, h0])

/--
**pairs, degree 2**: `f : E → D₂` in the normal form `gg v`, with the critical value in a hole
-/
theorem pair_two {S₁ S₂ : Set ℂ} {p₁ p₂ ι : ℂ → ℂ} {v a : ℂ} (h₁ : Univ S₁ p₁)
    (h₂ : Univ S₂ p₂) (hS : S₂ ⊆ ball 0 1) (b₁ : p₁ 0 = 0) (b₂ : p₂ 0 = 0)
    (hι : DifferentiableOn ℂ ι (ball 0 1)) (hv : ‖v‖ < 1) (hvS : v ∉ S₂)
    (hm : ∀ x, ‖x‖ < 1 → gg v x ∈ S₂ → ι x ∈ S₁) (ha : a ^ 2 = -v) (h0 : ι a = 0) :
    ∃ G pr : ℂ → ℂ,
      Self G ∧
        G 0 = 0 ∧
          Self pr ∧
            pr 0 = a ∧
              (∀ u, ‖u‖ < 1 → gg v (pr u) = p₂ u ∧ p₁ (G u) = ι (pr u)) ∧
                ∀ u, ‖u‖ < 1 → dd 0 (G u) ≤ dd 0 u :=
  by
  have hv' := norm_neg_lt hv
  have p1 : ∀ u ∈ ball (0 : ℂ) 1, ‖p₂ u‖ < 1 := fun u hu => mem_ball1.1 (hS (h₂.maps hu))
  obtain ⟨s, s1, s2⟩ :=
    exists_root ((differentiableOn_mob hv').comp h₂.diff fun u hu => hS (h₂.maps hu))
      fun u hu h =>
      hvS
        (by
          have h : mob (-v) (p₂ u) = 0 := h
          have := congrArg (mob v) h; rw [mob_neg_mob hv (p1 u hu), mob_zero] at this;
          exact this ▸ h₂.maps hu)
  have s2 : ∀ u ∈ ball (0 : ℂ) 1, s u ^ 2 = mob (-v) (p₂ u) := s2
  have s3 : ∀ u ∈ ball (0 : ℂ) 1, ‖s u‖ < 1 := fun u hu =>
    by
    have := norm_mob_lt hv' (p1 u hu)
    rw [← s2 u hu, norm_pow] at this
    by_contra! h1; linarith [one_le_pow₀ (n := 2) h1]
  have b00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨pr, q1, q2, q3⟩ :
    ∃ pr : ℂ → ℂ, Self pr ∧ pr 0 = a ∧ ∀ u ∈ ball (0 : ℂ) 1, pr u ^ 2 = mob (-v) (p₂ u) :=
    by
    have h4 : s 0 ^ 2 = a ^ 2 := by rw [s2 0 b00, b₂, ha]; simp [mob]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact ⟨s, ⟨s1, fun u hu => mem_ball1.2 (s3 u hu)⟩, h5, s2⟩
    · exact
        ⟨fun u => -s u, ⟨s1.neg, fun u hu => by rw [mem_ball1, norm_neg]; exact s3 u hu⟩, by
          simp only [h5, neg_neg], fun u hu => by rw [neg_sq]; exact s2 u hu⟩
  have q4 : ∀ u ∈ ball (0 : ℂ) 1, gg v (pr u) = p₂ u := fun u hu => by
    rw [gg, q3 u hu, mob_neg_mob hv (p1 u hu)]
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    lift_self h₁ b₁ q1 hι
      (fun u hu => hm _ (mem_ball1.1 (q1.2 hu)) (by rw [q4 u hu]; exact h₂.maps hu))
      (by rw [q2, h0])
  exact ⟨G, pr, g1, g2, q1, q2, fun u hu => ⟨q4 u (mem_ball1.2 hu), g3 u hu⟩, g4⟩

end MLC.Pt
