/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZQ
public import LeanPool.MandelbrotLocalConnectivity.ReM

/-! # The paths `E` of `Re.Side`: one level

`notes-review/PartB-blueprint.md`, section 8. `EP` = a path that starts at potential `> 0`, moves
in angle and potential to a point of the open sector of the critical value, and stays in the
sector until it ends at `c`.
* **`EP.lnd`: all these paths from one point have one class**; `ep_maps`: also after `f^i`, in the
  plane less the first `n` points of the critical orbit;
* `exists_ep`: such a path exists. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.PBw (Lnd cat)
open MLC.Re (pt Pts Orb)

/-- the point with the angle `re z` and the potential `im z` -/
def Rc (c : ℂ) (z : ℂ) : ℂ := Rb c z.re z.im

variable {n : ℕ} {t t' : ℝ} {c y y' : ℂ} {K : Set ℂ}

lemma rc_cont (L : Lv c n t t' y y' K) : ContinuousOn (Rc c) {z | 0 < z.im} :=
  L.dyn.cont.comp (f := fun z : ℂ => (z.re, z.im)) (by fun_prop) fun _ hz => ⟨mem_univ _, hz⟩

/-- potential `> 0`, or in the open sector and not `c` -/
def Hs (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) : Set ℂ :=
  {z | 0 < Gr c z} ∪ (Sec' (Rb c) n y y' t t' \ { c })

/--
**the paths from far away into the open sector to `c`**. `A` = angle and potential of the first part
-/
def EP (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' z₀ : ℂ) (β : ℝ → ℂ) : Prop :=
  ContinuousOn β (Icc 0 1) ∧
    β 1 = c ∧
      ∃ (s₁ : ℝ) (A : ℝ → ℂ),
        0 ≤ s₁ ∧
          s₁ < 1 ∧
            ContinuousOn A (Icc 0 s₁) ∧
              A 0 = z₀ ∧
                (∀ s ∈ Icc 0 s₁, 0 < (A s).im ∧ β s = Rc c (A s)) ∧
                  (A s₁).re ∈ Ioo z₀.re (z₀.re + (t' - t) / 2 ^ n) ∧
                    (∀ s ∈ Icc s₁ 1, β s ∈ Sec' (Rb c) n y y' t t') ∧
                      ∀ s ∈ Ico s₁ 1, β s ≠ c

/-- the angles next to `t` are in the sector -/
lemma rc_sec (L : Lv c n t t' y y' K) {a : ℝ} (ha : ∃ k : ℤ, a = t + k) {z : ℂ}
    (h : z.re ∈ Ioo a (a + (t' - t) / 2 ^ n)) (hz : 0 < z.im) :
    Rc c z ∈ Sec' (Rb c) n y y' t t' :=
  by
  obtain ⟨k, rfl⟩ := ha
  have h1 :=
    L.near (i := 0) (x := z.re - (t + k)) (s := z.im) (by linarith [h.1])
      (by rw [pow_zero, one_mul]; linarith [h.2]) hz
  rw [Sp, Function.iterate_zero, image_id, pow_zero, one_mul] at h1
  rwa [Rc,
    (L.dyn.inj z.re (t + (z.re - (t + k))) z.im z.im hz hz).2 ⟨rfl, -k, by push_cast; ring⟩]

/-- a path in two parts -/
lemma lnd_cut {P : Set ℂ} {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (hP : ∀ s ∈ Ico (0 : ℝ) 1, β s ∈ P) {s₁ : ℝ} (h0 : 0 ≤ s₁) (h1 : s₁ < 1) :
    Lnd P β (cat (fun s => β (s₁ * s)) fun s => β (s₁ + (1 - s₁) * s)) :=
  by
  set ψ : ℝ → ℝ := fun s =>
    if s ≤ 1 / 2 then s₁ * (2 * s) else s₁ + (1 - s₁) * (2 * s - 1) with hψ
  have hc : Continuous ψ :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs =>
      by rw [show s = 1 / 2 from hs]; ring
  have p0 : ψ 0 = 0 := by simp [hψ]
  have p1 : ψ 1 = 1 := by simp only [hψ]; norm_num
  have hd : 0 < 1 - s₁ := by linarith
  have p2 : ∀ s ∈ Icc (0 : ℝ) 1, ψ s ∈ Icc (0 : ℝ) 1 ∧ (s < 1 → ψ s < 1) := fun s hs =>
    by
    simp only [hψ]
    split_ifs with h
    · have h2 : 2 * s ≤ 1 := by linarith
      have h3 : s₁ * (2 * s) ≤ s₁ := mul_le_of_le_one_right h0 h2
      exact ⟨⟨mul_nonneg h0 (by linarith [hs.1]), by linarith⟩, fun _ => by linarith⟩
    · push Not at h
      have h2 : 0 ≤ (1 - s₁) * (2 * s - 1) := mul_nonneg hd.le (by linarith)
      exact ⟨⟨by linarith, by nlinarith [hs.2]⟩, fun h3 => by nlinarith⟩
  have p3 :
    ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (1 - σ) * s + σ * ψ s ∈ Icc (0 : ℝ) 1 :=
    fun σ hσ s hs =>
    (convex_Icc (0 : ℝ) 1) hs (p2 s hs).1 (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel _ _)
  refine
    ⟨fun q => β ((1 - q.1) * q.2 + q.1 * ψ q.2),
      hβ.comp (by fun_prop) fun q hq => p3 _ hq.1 _ hq.2, fun s _ => ⟨by simp, ?_⟩,
      fun σ _ => ⟨by simp [p0], by simp [p1]⟩, fun σ hσ s hs =>
      hP _ ⟨(p3 σ hσ s (Ico_subset_Icc_self hs)).1, ?_⟩⟩
  · simp only [sub_self, zero_mul, one_mul, zero_add, PBw.cat, hψ]; split_ifs <;> rfl
  · have h2 := (p2 s (Ico_subset_Icc_self hs)).2 hs.2
    rcases hσ.1.eq_or_lt with h3 | h3
    · rw [← h3]; simpa using hs.2
    · nlinarith [hσ.2, hs.2]

/-- the half-plane of angles and potentials is convex -/
lemma lnd_coord (L : Lv c n t t' y y' K) {A A' : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 1))
    (hA' : ContinuousOn A' (Icc 0 1)) (p : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (A s).im)
    (p' : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (A' s).im) (e0 : A 0 = A' 0) (e1 : A 1 = A' 1) :
    Lnd {z | 0 < Gr c z} (Rc c ∘ A) (Rc c ∘ A') :=
  by
  have m :
    ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < (((1 - σ : ℝ) : ℂ) * A s + (σ : ℂ) * A' s).im :=
    fun σ hσ s hs => by
    rw [add_im, im_ofReal_mul, im_ofReal_mul]
    have h1 := p s hs; have h2 := p' s hs
    rcases hσ.1.eq_or_lt with h | h
    · rw [← h]; simpa using h1
    · have := mul_pos h h2; have := mul_nonneg (sub_nonneg.2 hσ.2) h1.le; linarith
  refine
    ⟨fun q => Rc c (((1 - q.1 : ℝ) : ℂ) * A q.2 + (q.1 : ℂ) * A' q.2),
      (rc_cont L).comp ?_ fun q hq => m _ hq.1 _ hq.2, fun s _ => ⟨by simp, by simp⟩,
      fun σ _ => ⟨?_, ?_⟩, fun σ hσ s hs => ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => A q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hA.comp continuousOn_snd fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × ℝ => A' q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hA'.comp continuousOn_snd fun q hq => hq.2
    exact
      ((by fun_prop : Continuous fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ)).continuousOn.mul
            h1).add
        ((by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ)).continuousOn.mul h2)
  · simp only [Function.comp]; rw [← e0, ← add_mul]; push_cast; rw [sub_add_cancel, one_mul]
  · simp only [Function.comp]; rw [← e1, ← add_mul]; push_cast; rw [sub_add_cancel, one_mul]
  · have h := m σ hσ s (Ico_subset_Icc_self hs)
    change 0 < Gr c (Rb c _ _); rw [L.dyn.gr _ _ h]; exact h

lemma lnd_mono {P P' : Set ℂ} {α β : ℝ → ℂ} (h : Lnd P α β) (hP : P ⊆ P') : Lnd P' α β := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h; exact ⟨k, h1, h2, h3, fun s hs u hu => hP (h4 s hs u hu)⟩

lemma EP.mem (L : Lv c n t t' y y' K) {z₀ : ℂ} {β : ℝ → ℂ} (h : EP c n t t' y y' z₀ β) :
    ∀ s ∈ Ico (0 : ℝ) 1, β s ∈ Hs c n t t' y y' := fun s hs =>
  by
  obtain ⟨-, -, s₁, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases le_total s s₁ with h | h
  · obtain ⟨p, e⟩ := h5 s ⟨hs.1, h⟩
    refine Or.inl ?_
    change 0 < Gr c _
    rw [e, Rc, L.dyn.gr _ _ p]; exact p
  · exact Or.inr ⟨h7 s ⟨h, hs.2.le⟩, h8 s ⟨h, hs.2⟩⟩

/-- the open sector -/
lemma sec_facts (L : Lv c n t t' y y' K) :
    IsOpen (Sec' (Rb c) n y y' t t') ∧
      IsSimplyConnected (Sec' (Rb c) n y y' t t') ∧ Sec' (Rb c) n y y' t t' ≠ univ :=
  by
  have h1 := L.strip_open 0
  have h2 := strip_sc L (i := 0) L.hn
  rw [Sp, Function.iterate_zero, image_id] at h1 h2
  exact ⟨h1, h2, fun h => Lv.y_not (L.sub (h ▸ mem_univ _))⟩

/-- the two parts of a path -/
lemma ep_parts {β : ℝ → ℂ} {s₁ : ℝ} {A : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (h1 : 0 ≤ s₁) (h2 : s₁ < 1) (h3 : ContinuousOn A (Icc 0 s₁))
    (h5 : ∀ s ∈ Icc 0 s₁, 0 < (A s).im ∧ β s = Rc c (A s)) :
    ContinuousOn (fun s => A (s₁ * s)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < (A (s₁ * s)).im) ∧
        EqOn (fun s => β (s₁ * s)) (Rc c ∘ fun s => A (s₁ * s)) (Icc 0 1) ∧
          ContinuousOn (fun s => β (s₁ + (1 - s₁) * s)) (Icc 0 1) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, s₁ + (1 - s₁) * s ∈ Icc s₁ 1) ∧
              ∀ s ∈ Ico (0 : ℝ) 1, s₁ + (1 - s₁) * s ∈ Ico s₁ 1 :=
  by
  have k : ∀ s ∈ Icc (0 : ℝ) 1, s₁ * s ∈ Icc 0 s₁ := fun s hs =>
    ⟨mul_nonneg h1 hs.1, mul_le_of_le_one_right h1 hs.2⟩
  have hd : 0 < 1 - s₁ := by linarith
  have k' : ∀ s ∈ Icc (0 : ℝ) 1, s₁ + (1 - s₁) * s ∈ Icc s₁ 1 := fun s hs =>
    ⟨by have := mul_nonneg hd.le hs.1; linarith, by nlinarith [hs.2]⟩
  exact
    ⟨h3.comp (by fun_prop) k, fun s hs => (h5 _ (k s hs)).1, fun s hs => (h5 _ (k s hs)).2,
      hβ.comp (by fun_prop) fun s hs => ⟨h1.trans (k' s hs).1, (k' s hs).2⟩, k', fun s hs =>
      ⟨(k' s (Ico_subset_Icc_self hs)).1, by nlinarith [hs.2]⟩⟩

lemma lnd_refl {γ : ℝ → ℂ} {P : Set ℂ} (h : ContinuousOn γ (Icc 0 1))
    (h' : ∀ s ∈ Ico (0 : ℝ) 1, γ s ∈ P) : Lnd P γ γ :=
  lnd_eq h (fun _ _ => rfl) h'

/-- **one class** -/
theorem EP.lnd (L : Lv c n t t' y y' K) {z₀ : ℂ} (ha : ∃ k : ℤ, z₀.re = t + k) {β β' : ℝ → ℂ}
    (h : EP c n t t' y y' z₀ β) (h' : EP c n t t' y y' z₀ β') : Lnd (Hs c n t t' y y') β β' := by
  have m := h.mem L; have m' := h'.mem L
  obtain ⟨hβ, b1, s₁, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨hβ', b1', s₁', A', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := h'
  have cut := lnd_cut hβ m h1 h2
  have cut' := lnd_cut hβ' m' h1' h2'
  obtain ⟨hop, hsc, hne⟩ := sec_facts L
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ep_parts hβ h1 h2 h3 h5
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := ep_parts hβ' h1' h2' h3' h5'
  -- the connection in the sector
  obtain ⟨p, hp⟩ : ∃ p, p = A s₁ := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = A' s₁' := ⟨_, rfl⟩
  rw [← hp] at h6; rw [← hp'] at h6'
  have pp : 0 < p.im := hp ▸ (h5 s₁ ⟨h1, le_rfl⟩).1
  have pp' : 0 < p'.im := hp' ▸ (h5' s₁' ⟨h1', le_rfl⟩).1
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℂ, η = fun s => ((1 - s : ℝ) : ℂ) * p + (s : ℂ) * p' := ⟨_, rfl⟩
  have η0 : η 0 = p := by simp [hη]
  have η1 : η 1 = p' := by simp [hη]
  have ηc : ContinuousOn η (Icc 0 1) := by rw [hη]; fun_prop
  have ηi : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (η s).im := fun s hs => by
    have := (convex_Ioi (0 : ℝ)) pp pp' (sub_nonneg.2 hs.2) hs.1 (by ring)
    simp only [hη, add_im, im_ofReal_mul]; exact this
  have ηr : ∀ s ∈ Icc (0 : ℝ) 1, Rc c (η s) ∈ Sec' (Rb c) n y y' t t' := fun s hs => by
    refine rc_sec L ha ?_ (ηi s hs)
    have := (convex_Ioo z₀.re (z₀.re + (t' - t) / 2 ^ n)) h6 h6' (sub_nonneg.2 hs.2) hs.1 (by ring)
    simp only [hη, add_re, re_ofReal_mul]; exact this
  have nc : ∀ {z : ℂ}, 0 < z.im → Rc c z ≠ c := fun {z} hz e => L.dyn.esc z.re z.im hz (by
    change Rc c z ∈ _; rw [e]; exact L.I.sub L.I.cmem)
  have ηcc : ContinuousOn (Rc c ∘ η) (Icc 0 1) := (rc_cont L).comp ηc ηi
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℂ, u = fun s => β (s₁ + (1 - s₁) * s) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u : ℝ → ℂ, u = fun s => β' (s₁' + (1 - s₁') * s) := ⟨_, rfl⟩
  rw [← hu] at c4 cut; rw [← hu'] at d4 cut'
  have q0 : u' 0 = Rc c p' := by simp only [hu', mul_zero, add_zero, hp']; exact (h5' _ ⟨h1',
      le_rfl⟩).2
  have q0' : u 0 = Rc c p := by simp only [hu, mul_zero, add_zero, hp]; exact (h5 _ ⟨h1, le_rfl⟩).2
  have q1 : u' 1 = c := by simp only [hu', mul_one, add_sub_cancel, b1']
  have q1' : u 1 = c := by simp only [hu, mul_one, add_sub_cancel, b1]
  have um : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Sec' (Rb c) n y y' t t' := fun s hs => hu ▸ h7 _ (c5 s hs)
  have um' : ∀ s ∈ Icc (0 : ℝ) 1, u' s ∈ Sec' (Rb c) n y y' t t' := fun s hs => hu' ▸ h7' _ (d5 s
      hs)
  have un : ∀ s ∈ Ico (0 : ℝ) 1, u s ∈ ({c}ᶜ : Set ℂ) := fun s hs => hu ▸ h8 _ (c6 s hs)
  have un' : ∀ s ∈ Ico (0 : ℝ) 1, u' s ∈ ({c}ᶜ : Set ℂ) := fun s hs => hu' ▸ h8' _ (d6 s hs)
  have ej : (Rc c ∘ η) 1 = u' 0 := by rw [q0, Function.comp, η1]
  have sP : Sec' (Rb c) n y y' t t' \ {c} ⊆ Hs c n t t' y y' := subset_union_right
  have gP : {z | 0 < Gr c z} ⊆ Hs c n t t' y y' := subset_union_left
  have key : Lnd (Sec' (Rb c) n y y' t t' \ {c}) u (cat (Rc c ∘ η) u') := by
    have := lnd_sc hop hsc hne c4 (Re.catOn ηcc d4 ej) um (Re.cat_mem ηr um')
        (fun s hs => by rw [q1']; exact un s hs)
      (fun s hs => by rw [q1']; exact Re.cat_mem' (P := {c}ᶜ) (fun s hs => nc (ηi s hs)) un' s hs)
          (by rw [Re.cat0, q0', Function.comp, η0]) (by rw [Re.cat1, q1, q1'])
    rwa [q1'] at this
  have gm : ∀ {A : ℝ → ℂ}, (∀ s ∈ Icc (0 : ℝ) 1, 0 < (A s).im)
      → ∀ s ∈ Icc (0 : ℝ) 1, (Rc c ∘ A) s ∈ Hs c n t t' y y' := fun {A}
      h s hs => gP (by change 0 < Gr c (Rb c _ _); rw [L.dyn.gr _ _ (h s hs)]; exact h s hs)
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℂ, B = fun s => A (s₁ * s) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B : ℝ → ℂ, B = fun s => A' (s₁' * s) := ⟨_, rfl⟩
  have B1 : B 1 = p := by simp only [hB, mul_one, hp]
  have B1' : B' 1 = p' := by simp only [hB', mul_one, hp']
  have B0 : B 0 = B' 0 := by simp only [hB, hB', mul_zero, h4, h4']
  rw [← hB] at c1 c3; rw [← hB'] at d1 d3
  have c2 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (B s).im := hB ▸ c2
  have d2 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (B' s).im := hB' ▸ d2
  have r1 : ContinuousOn (Rc c ∘ B) (Icc 0 1) := (rc_cont L).comp c1 c2
  have e1 : (Rc c ∘ B) 1 = (Rc c ∘ η) 0 := by rw [Function.comp, Function.comp, B1, η0]
  have mu' : ∀ s ∈ Ico (0 : ℝ) 1, u' s ∈ Hs c n t t' y y' := fun s hs => sP ⟨um' s
      (Ico_subset_Icc_self hs), un' s hs⟩
  have half : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 :=
      fun hs h => ⟨by linarith [hs.1], by linarith⟩
  -- the chain
  have s1 : Lnd (Hs c n t t' y y') β (cat (Rc c ∘ B) u) := cut.congr (fun _ _ => rfl) fun s hs => by
    simp only [PBw.cat]; split_ifs with hh
    · exact c3 (half hs hh)
    · rfl
  have s2 := (lnd_refl r1 fun s hs => gm c2 s (Ico_subset_Icc_self hs)).cat (lnd_mono key sP)
      (by rw [e1, q0', Function.comp, η0]) (gm c2 1 Re.i1)
  have s3 := Re.assoc r1 ηcc d4 e1 ej (gm c2) (gm ηi) mu'
  have hom := lnd_coord L (A := cat B η) (A' := B') (Re.catOn c1 ηc (by rw [B1, η0]))
      d1 (Re.cat_mem (P := {z | 0 < z.im}) c2 ηi) d2 (by rw [Re.cat0, B0]) (by rw [Re.cat1, η1,
      B1'])
  rw [Re.map_cat] at hom
  have s4 := (lnd_mono hom gP).cat (lnd_refl d4 mu') (by rw [Re.cat1]; exact ej)
      (by rw [Re.cat1]; exact gm ηi 1 Re.i1)
  have s5 : Lnd (Hs c n t t' y y') β' (cat (Rc c ∘ B') u') := cut'.congr (fun _ _ => rfl)
      fun s hs => by
    simp only [PBw.cat]; split_ifs with hh
    · exact d3 (half hs hh)
    · rfl
  exact (((s1.trans s2).trans s3.symm).trans s4).trans s5.symm

/-- **after `f^i` the paths avoid the first `n` points of the critical orbit** -/
theorem ep_maps (L : Lv c n t t' y y' K) (hcs : c ∈ Sec' (Rb c) n y y' t t') {i : ℕ}
    (hi : i < n) : MapsTo (f c)^[i] (Hs c n t t' y y') (Pts c n)ᶜ :=
  by
  have X := L.dyn
  have g0 : ∀ i, Gr c ((f c)^[i] c) = 0 := fun i => X.gK _ (X.mem_iter (L.I.sub L.I.cmem) i)
  rintro z hz ⟨κ, hκ, e⟩
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by have := hκ.1; omega⟩
  have e : pt c (k + 1) = (f c)^[i] z := e
  rw [pt_succ] at e
  rcases hz with hz | ⟨hz, hzc⟩
  · obtain ⟨θ, u, hu, rfl⟩ :=
      L.A.sur z fun h => by
        have hz : 0 < Gr c z := hz
        rw [X.gK _ h] at hz
        exact lt_irrefl _ hz
    have h1 := g0 k
    rw [e, X.step_iter _ _ _ hu, X.gr _ _ (by positivity)] at h1
    have : 0 < 2 ^ i * u := by positivity
    linarith
  · have hk : k < n := hκ.2
    by_cases hki : k = i
    · subst hki
      obtain ⟨Φ, b, ε, N, Z⟩ := L.X
      exact hzc ((Z.inj_i hk).mono subset_closure hcs hz e).symm
    · exact
        disjoint_left.1 (L.strip_disj hki hk hi) (mem_image_of_mem _ hcs)
          (e ▸ mem_image_of_mem _ hz)

/--
**such a path exists**, with a first part at the potential `δ` from the angle `a` to `a + w/2` in
the time `[0, 1/2]`
-/
theorem exists_ep (L : Lv c n t t' y y' K) (hcs : c ∈ Sec' (Rb c) n y y' t t') {a δ : ℝ}
    (ha : ∃ k : ℤ, a = t + k) (hδ : 0 < δ) :
    ∃ β,
      EP c n t t' y y' (a + δ * I) β ∧
        (∀ s ∈ Icc (0 : ℝ) (1 / 2), β s = Rb c (a + 2 * s * ((t' - t) / 2 ^ n / 2)) δ) ∧
          ∀ s ∈ Icc (1 / 2 : ℝ) 1, β s ∈ Sec' (Rb c) n y y' t t' :=
  by
  obtain ⟨hop, hsc, hne⟩ := sec_facts L
  have w0 : 0 < (t' - t) / 2 ^ n := by have := L.δ_pos 0; rwa [pow_zero, one_mul] at this
  obtain ⟨w, hw⟩ : ∃ w, w = (t' - t) / 2 ^ n := ⟨_, rfl⟩
  rw [← hw] at w0 ⊢
  obtain ⟨φ, χ, f1, f2, f3, f4, f5, f6, f7⟩ :=
    Sd.riemannMapping _ hop hsc.isPathConnected.isConnected.isPreconnected hne
      (fun K hK hKc x hx hb => TwoRiemann.no_holes hop hsc hK hKc hx hb) c hcs
  obtain ⟨A, hA⟩ :
    ∃ A : ℝ → ℂ, A = fun s => ((a + 2 * s * (w / 2) : ℝ) : ℂ) + (δ : ℂ) * I := ⟨_, rfl⟩
  have Are : ∀ s, (A s).re = a + 2 * s * (w / 2) := fun s => by simp [hA]
  have Aim : ∀ s, (A s).im = δ := fun s => by simp [hA]
  have Ac : Continuous A := by rw [hA]; fun_prop
  have hm : (A (1 / 2)).re ∈ Ioo a (a + w) := by rw [Are]; constructor <;> linarith
  have hP : Rc c (A (1 / 2)) ∈ Sec' (Rb c) n y y' t t' :=
    rc_sec L ha (hw ▸ hm) (by rw [Aim]; exact hδ)
  have hPc : Rc c (A (1 / 2)) ≠ c := fun e =>
    L.dyn.esc (A (1 / 2)).re (A (1 / 2)).im (by rw [Aim]; exact hδ)
      (by change Rc c _ ∈ _; rw [e]; exact L.I.sub L.I.cmem)
  obtain ⟨u, hu⟩ : ∃ u, u = χ (Rc c (A (1 / 2))) := ⟨_, rfl⟩
  have u1 : ‖u‖ < 1 := hu ▸ mem_ball_zero_iff.1 (f4 hP)
  have u0 : u ≠ 0 := fun e => hPc (by rw [← f6 _ hP, ← hu, e, f7])
  have mu : ∀ s ∈ Icc (0 : ℝ) 1, u * ((1 - s : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun s hs =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
    nlinarith [norm_nonneg u, hs.1, hs.2]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, γ = fun s => φ (u * ((1 - s : ℝ) : ℂ)) := ⟨_, rfl⟩
  have γc : ContinuousOn γ (Icc 0 1) := by rw [hγ]; exact f1.continuousOn.comp (by fun_prop) mu
  have γ0 : γ 0 = Rc c (A (1 / 2)) := by
    simp only [hγ, sub_zero, ofReal_one, mul_one]
    rw [hu]; exact f6 _ hP
  have γ1 : γ 1 = c := by simp only [hγ, sub_self, ofReal_zero, mul_zero]; exact f7
  have γm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Sec' (Rb c) n y y' t t' := fun s hs => by
    rw [hγ]
    exact f2 (mu s hs)
  have γn : ∀ s ∈ Ico (0 : ℝ) 1, γ s ≠ c := fun s hs e =>
    by
    have h1 : χ (φ (u * ((1 - s : ℝ) : ℂ))) = χ c := by rw [← e, hγ]
    rw [f5 _ (mu s (Ico_subset_Icc_self hs)), ← f7, f5 0 (mem_ball_self one_pos)] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact u0 h2
    · have : 1 - s = 0 := by exact_mod_cast h2
      linarith [hs.2]
  have Rcc : ContinuousOn (Rc c ∘ fun s => A (s / 2)) (Icc 0 1) :=
    (rc_cont L).comp (by fun_prop) fun s _ => by change 0 < (A _).im; rw [Aim]; exact hδ
  have lo : ∀ s ∈ Icc (0 : ℝ) (1 / 2), cat (Rc c ∘ fun s => A (s / 2)) γ s = Rc c (A s) :=
    fun s hs => by
      simp only [PBw.cat, hs.2, ite_true, Function.comp]
      rw [mul_div_cancel_left₀ _ two_ne_zero]
  have up : ∀ s ∈ Icc (1 / 2 : ℝ) 1, cat (Rc c ∘ fun s => A (s / 2)) γ s = γ (2 * s - 1) :=
    fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, lo _ (by constructor <;> norm_num),
        show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, γ0]
    · simp only [PBw.cat, not_le.2 h, ite_false]
  have mm : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have re0 : ((a : ℂ) + δ * I).re = a := by simp
  refine
    ⟨cat (Rc c ∘ fun s => A (s / 2)) γ,
      ⟨Re.catOn Rcc γc (by rw [γ0, Function.comp]), by rw [Re.cat1]; exact γ1, 1 / 2, A, by
        norm_num, by norm_num, Ac.continuousOn, by simp [hA], fun s hs =>
        ⟨by rw [Aim]; exact hδ, lo s hs⟩, by rw [re0, ← hw]; exact hm, fun s hs => ?_,
        fun s hs => ?_⟩,
      fun s hs => ?_, fun s hs => ?_⟩
  · rw [up s hs]; exact γm _ (mm s hs)
  · rw [up s (Ico_subset_Icc_self hs)]; exact γn _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [lo s hs, Rc, Are, Aim]
  · rw [up s hs]; exact γm _ (mm s hs)

end MLC.Pt
