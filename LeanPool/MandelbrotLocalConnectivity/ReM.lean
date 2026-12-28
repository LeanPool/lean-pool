/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReJ

/-! # The end of Part B, XIII: the comparison map respects the marks

Calculus in a covering: `En.fwd`, `En.bwd`; `acc_mid`, `acc_last`: the end of a path `ω̂·τ κ` and
the start of `ω κ` with the same end; `assoc`.
-/

public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd
open MLC.Btt (Rb)

variable {B B' X X' P : Set ℂ} {p p' F T : ℂ → ℂ} {γ γ' α β δ : ℝ → ℂ} {x y z x' y' : ℂ}

/-! ## 1. Homotopies -/

lemma lnd_u {u : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hP : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P)
    (hu : Continuous u) (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1) (hm' : ∀ t ∈ Ico (0 : ℝ) 1, u t < 1) :
    Lnd P γ (γ ∘ u) :=
  by
  have k :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) * t + s * u t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t ht => by
    have := hm t ht
    exact ⟨by nlinarith [hs.1, hs.2, ht.1, this.1], by nlinarith [hs.1, hs.2, ht.2, this.2]⟩
  refine
    ⟨fun q => γ ((1 - q.1) * q.2 + q.1 * u q.2),
      hγ.comp (by fun_prop) fun q hq => k _ hq.1 _ hq.2, fun t _ => by simp, fun s _ => by
      simp [h0, h1], fun s hs t ht => hP _ ⟨(k s hs t (Ico_subset_Icc_self ht)).1, ?_⟩⟩
  have := hm' t ht
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; simpa using ht.2
  · nlinarith [hs.2, ht.2, mul_pos h (sub_pos.2 this),
      mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 ht.2).le]

lemma lnd_refl (hγ : ContinuousOn γ (Icc 0 1)) (hP : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P) :
    Lnd P γ γ :=
  lnd_u (u := id) hγ hP continuous_id rfl rfl (fun _ h => h) fun _ h => h.2

/-- **associativity** -/
theorem assoc (h1 : ContinuousOn α (Icc 0 1)) (h2 : ContinuousOn β (Icc 0 1))
    (h3 : ContinuousOn γ (Icc 0 1)) (e1 : α 1 = β 0) (e2 : β 1 = γ 0)
    (m1 : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ P) (m2 : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ P)
    (m3 : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P) : Lnd P (cat (cat α β) γ) (cat α (cat β γ)) :=
  by
  set u : ℝ → ℝ := fun t => max (max (t / 2) (t - 1 / 4)) (2 * t - 1) with hu
  have hc : ContinuousOn (cat (cat α β) γ) (Icc 0 1) :=
    catOn (catOn h1 h2 e1) h3 (by rw [← e2]; norm_num [PBw.cat])
  have hm : ∀ t ∈ Ico (0 : ℝ) 1, cat (cat α β) γ t ∈ P := fun t ht =>
    by
    simp only [PBw.cat]
    split_ifs with a b
    · exact m1 _ ⟨by linarith [ht.1], by linarith⟩
    · exact m2 _ ⟨by linarith, by linarith⟩
    · exact m3 _ ⟨by linarith, by linarith [ht.2]⟩
  refine
    (lnd_u hc hm (u := u) (by fun_prop) (by norm_num [hu]) (by norm_num [hu])
          (fun t ht =>
            ⟨le_max_of_le_left (le_max_of_le_left (by linarith [ht.1])),
              max_le (max_le (by linarith [ht.2]) (by linarith [ht.2]))
                (by linarith [ht.2])⟩)
          fun t ht =>
          max_lt (max_lt (by linarith [ht.2]) (by linarith [ht.2]))
            (by linarith [ht.2])).congr
      (fun _ _ => rfl) fun t ht => ?_
  simp only [Function.comp_apply]
  rcases le_or_gt t (1 / 2) with a | a
  · have e : u t = t / 2 := by rw [hu]; simp only; rw [max_eq_left (by linarith : t - 1 / 4 ≤ t /
      2), max_eq_left (by linarith)]
    rw [e]; simp only [PBw.cat]
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left a]; congr 1; ring
  rcases le_or_gt t (3 / 4) with b | b
  · have e : u t = t - 1 / 4 := by
      rw [hu]; simp only
      rw [max_eq_right (by linarith : t / 2 ≤ t - 1 / 4), max_eq_left (by linarith)]
    rw [e]; simp only [PBw.cat]
    rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left (by linarith)];
    congr 1; ring
  · have e : u t = 2 * t - 1 := by
      rw [hu]
      simp only
      rw [max_eq_right]
      exact max_le (by linarith) (by linarith)
    rw [e]; simp only [PBw.cat]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

lemma cat0 : cat α β 0 = α 0 := by norm_num [PBw.cat]
lemma cat1 : cat α β 1 = β 1 := by norm_num [PBw.cat]
lemma cat_mem (h1 : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ P) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ P) :
    ∀ t ∈ Icc (0 : ℝ) 1, cat α β t ∈ P := fun t ht =>
  by
  simp only [PBw.cat]; split_ifs with a
  · exact h1 _ ⟨by linarith [ht.1], by linarith⟩
  · exact h2 _ ⟨by linarith, by linarith [ht.2]⟩
lemma cat_mem' (h1 : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ P) (h2 : ∀ t ∈ Ico (0 : ℝ) 1, β t ∈ P) :
    ∀ t ∈ Ico (0 : ℝ) 1, cat α β t ∈ P := fun t ht =>
  by
  simp only [PBw.cat]; split_ifs with a
  · exact h1 _ ⟨by linarith [ht.1], by linarith⟩
  · exact h2 _ ⟨by linarith, by linarith [ht.2]⟩
lemma map_cat : F ∘ cat α β = cat (F ∘ α) (F ∘ β) :=
  by funext t; simp only [Function.comp_apply, PBw.cat]; split_ifs <;> rfl

/-! ## 2. In a covering -/

section
variable (h : Cv B X p) (h' : Cv B' X' p') (hX : IsOpen X) (hX' : IsOpen X')
  (hT : Lft B B' p p' F T)
include h' hX' hT

lemma En.fwd (h1 : En B p γ x y) (h2 : En B' p' γ' (T x) y') (hL : Lnd X' (F ∘ γ) γ') :
    T y = y' :=
  (((h1.map hT).lnd h' hX' hL).uniq h' h2)
lemma En.bwd (h1 : En B p γ x y) (h2 : En B' p' γ' x' y') (e : T y = y')
    (hL : Lnd X' (F ∘ γ) γ') : T x = x' :=
  by
  have := (h1.map hT).lnd h' hX' hL
  rw [e] at this; exact this.uniq' h' h2
omit hX' in
lemma En.fwd' (h1 : En B p γ x y) (h2 : En B' p' γ' (T x) y')
    (hL : EqOn (F ∘ γ) γ' (Icc 0 1)) : T y = y' :=
  (((h1.map hT).congr hL).uniq h' h2)
omit hX' in
lemma En.bwd' (h1 : En B p γ x y) (h2 : En B' p' γ' x' y') (e : T y = y')
    (hL : EqOn (F ∘ γ) γ' (Icc 0 1)) : T x = x' :=
  by
  have := (h1.map hT).congr hL
  rw [e] at this; exact this.uniq' h' h2
end

section
variable (h : Cv B X p) (hX : IsOpen X)
include h hX

/-- from the start of `ê·ω₀·rg·τ` to the start of `ωκ`, if both end at `y` -/
lemma acc_mid {ê ω₀ rg τ ω₁ w g ωκ : ℝ → ℂ} (e1 : ê 1 = ω₀ 0) (e2 : ω₀ 1 = rg 0)
    (e3 : rg 1 = τ 0) (e4 : ω₁ 1 = rg 0) (e5 : g 1 = ω₁ 0) (hl : Lnd X (cat ω₀ (rev ω₁)) w)
    (hs : Lnd X ωκ (cat g (cat ω₁ (cat rg τ)))) (c : ContinuousOn ωκ (Icc 0 1))
    (m : MapsTo ωκ (Icc 0 1) X) (H : En B p (cat (cat ê (cat ω₀ rg)) τ) z y) :
    ∃ x a₁ a₂, En B p ωκ x y ∧ En B p ê z a₁ ∧ En B p w a₁ a₂ ∧ En B p g x a₂ :=
  by
  obtain ⟨s3, H1, H2⟩ := H.uncat (by rw [cat1, cat1, e3])
  obtain ⟨s1, H3, H4⟩ := H1.uncat (by rw [cat0, e1])
  obtain ⟨s2, H5, H6⟩ := H4.uncat e2
  have ey : p y = ωκ 1 := by rw [H2.mem.2.2.2, ← (Lnd.ends hs).2, cat1, cat1, cat1]
  obtain ⟨x, K⟩ := En.ex' h hX c m H2.mem.2.1 ey
  obtain ⟨a2, K1, K2⟩ := (K.lnd h hX hs).uncat (by rw [cat0, e5])
  obtain ⟨b, K3, K4⟩ := K2.uncat (by rw [cat0, e4])
  obtain ⟨d, K5, K6⟩ := K4.uncat e3
  obtain rfl := K6.uniq' h H2
  obtain rfl := K5.uniq' h H6
  exact ⟨x, s1, a2, K, H3, (H5.cat K3.rev).lnd h hX hl, K1⟩

lemma acc_last {ê ω₀ rg σ ω₁ w : ℝ → ℂ} (e1 : ê 1 = ω₀ 0) (e2 : ω₀ 1 = rg 0)
    (e3 : rg 1 = σ 0) (e4 : ω₁ 1 = rg 0) (hl : Lnd X (cat ω₀ (rev ω₁)) w)
    (c : ContinuousOn ω₁ (Icc 0 1)) (m : MapsTo ω₁ (Icc 0 1) X)
    (H : En B p (cat (cat ê (cat ω₀ rg)) σ) z y) :
    ∃ x a₁, En B p (cat ω₁ (cat rg σ)) x y ∧ En B p ê z a₁ ∧ En B p w a₁ x :=
  by
  obtain ⟨s3, H1, H2⟩ := H.uncat (by rw [cat1, cat1, e3])
  obtain ⟨s1, H3, H4⟩ := H1.uncat (by rw [cat0, e1])
  obtain ⟨s2, H5, H6⟩ := H4.uncat e2
  obtain ⟨x, K⟩ := En.ex' h hX c m H5.mem.2.1 (by rw [H5.mem.2.2.2, e2, e4])
  exact ⟨x, s1, K.cat (H6.cat H2), H3, (H5.cat K.rev).lnd h hX hl⟩

end
end MLC.Re
