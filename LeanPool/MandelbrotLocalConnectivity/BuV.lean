/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuS
public import LeanPool.MandelbrotLocalConnectivity.RzD

/-! # True arcs, XII

The map between the universal covers of nested bushes for one access.

* `bush_same`: two normal forms of one bush have the same covering map to the plane, up to a map
  of the disk that fixes `0`;
* `lnd_ball`, `lnd_split`: calculus for images of paths in the disk;
* `Mk.map`: **the universal covering of the bush maps holomorphically to that of the bush `Y` in
  it, over the same points of the plane; `0` goes to a bounded distance of `0`**, and the lifts of
  the two halves of the arc fit together. The map depends on the access;
* `arc_class`: a path from `0` to `x` upstairs = the arc `d`, and then a path from `0` to the
  image of `x`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.Delay (Om)
open MLC.Rg (Bsh)
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-! ## 1. Two normal forms of one bush -/

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q] {K₁ K₂ : ℝ} {i : ℕ} {X₁ X₂ : Set ℂ}
  {σ₁ E₁ σ₂ E₂ : ℂ → ℂ} {hX₁ hX₂ : ℝ} {PX₁ PX₂ : ℂ → ℂ} {h₁ h₂ : ZMod q → ℝ}
  {P₁ P₂ : ZMod q → ℂ → ℂ} {g₁ g₂ : ℝ} {R₁ R₂ u₁ u₂ : ℂ → ℂ} {v₁ v₂ a₁ a₂ α : ℂ}
  {ι₁ e₁ ι₂ e₂ : ℂ → ℂ}
include C

theorem bush_same
    (B₁ :
      Bush K₁ c (n N) (n (N + 1)) (n (N + 2)) i α q X₁ σ₁ E₁ hX₁ PX₁ h₁ P₁ g₁ R₁ u₁ v₁ a₁ ι₁
        e₁)
    (B₂ :
      Bush K₂ c (n N) (n (N + 1)) (n (N + 2)) i α q X₂ σ₂ E₂ hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂ a₂ ι₂
        e₂) :
    ∃ G : ℂ → ℂ, Self G ∧ G 0 = 0 ∧ ∀ x, ‖x‖ < 1 → σ₁ (u₁ (G x)) = σ₂ (u₂ x) :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  have pl :
    Pl₁ c (Om c 0) (Lit c (n (N + 1))) (Bsh c (n N) (n (N + 1)) i)
      (Bsh c (n N) (n (N + 1)) i) 0 :=
    ⟨Om_bdd c 0, fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, by simp,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨ι, T, -⟩ :=
    pair_single pl B₁.fill B₂.fill B₁.wd.zero (by rw [B₁.cusp, B₂.cusp]; rfl)
  have cm : ∀ x, ‖x‖ < 1 → σ₁ (ι x) = σ₂ x := T.comm
  obtain ⟨G, g1, g2, g3, -⟩ :=
    pair_one B₁.wd.bd.univ B₂.wd.bd.univ sdiff_subset B₁.wd.base B₂.wd.base T.self.1
      (fun x hx =>
        ⟨T.self.2 hx.1, fun h =>
          hx.2
            (by
              obtain ⟨j, hj⟩ := mem_iUnion.1 h
              have hx1 := mem_ball1.1 hx.1
              exact
                mem_iUnion.2
                  ⟨j, (T.mem x hx1).1 hj.1, by rw [mem_preimage, ← cm x hx1]; exact hj.2⟩)⟩)
      T.zero
  exact
    ⟨G, g1, g2, fun x hx => by
      rw [g3 x hx, cm _ (mem_ball1.1 (B₂.wd.bd.univ.maps (mem_ball1.2 hx)).1)]⟩
end

/-! ## 2. Paths -/

variable {P : Set ℂ} {T T' : ℂ → ℂ}

/-- images of two paths in the disk with the same ends -/
lemma lnd_ball (hT : ContinuousOn T (ball 0 1)) (hm : MapsTo T (ball 0 1) P) {x x' : ℂ}
    {γ γ' : ℝ → ℂ} (h : Pth (ball 0 1) x x' γ) (h' : Pth (ball 0 1) x x' γ') :
    Lnd P (T ∘ γ) (T ∘ γ') :=
  by
  have k :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ r ∈ Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * γ r + (s : ℝ) * γ' r ∈ ball (0 : ℂ) 1 :=
    fun s hs r hr =>
    by
    have :=
      (convex_ball (0 : ℂ) 1) (h.2.1 hr) (h'.2.1 hr) (sub_nonneg.2 hs.2) hs.1 (by ring)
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

lemma pth_map (hT : ContinuousOn T (ball 0 1)) (hm : MapsTo T (ball 0 1) P) {x x' : ℂ}
    {γ : ℝ → ℂ} (h : Pth (ball 0 1) x x' γ) : Pth P (T x) (T x') (T ∘ γ) :=
  ⟨hT.comp h.1 h.2.1, hm.comp h.2.1, by simp [h.2.2.1], by simp [h.2.2.2]⟩

/-- the segment in the disk -/
lemma seg_pth {x x' : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hx' : x' ∈ ball (0 : ℂ) 1) :
    Pth (ball 0 1) x x' fun s => ((1 - s : ℝ) : ℂ) * x + (s : ℝ) * x' :=
  ⟨by fun_prop, fun s hs =>
    by
    have := (convex_ball (0 : ℂ) 1) hx hx' (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa only [real_smul] using this, by simp, by simp⟩

/-- a part of a path -/
def prt (d : ℝ → ℂ) (a b s : ℝ) : ℂ := d (a + s * (b - a))

lemma prt_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    a + s * (b - a) ∈ Icc a b :=
  ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

lemma prt_pth {d : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hd : ContinuousOn d (Icc a b))
    (hm : MapsTo d (Icc a b) P) : Pth P (d a) (d b) (prt d a b) :=
  ⟨hd.comp (f := fun s : ℝ => a + s * (b - a)) (by fun_prop) fun s hs => prt_mem hab hs,
    fun s hs => hm (prt_mem hab hs), by simp [prt], by simp [prt]⟩

/-- a path is the first part and then the second part -/
lemma lnd_split {d : ℝ → ℂ} {a b : ℂ} (h : Pth P a b d) {s₁ : ℝ} (hs : s₁ ∈ Icc (0 : ℝ) 1) :
    Lnd P d (cat (prt d 0 s₁) (prt d s₁ 1)) :=
  by
  set v : ℝ → ℝ := fun s =>
    if s ≤ 1 / 2 then 2 * s * s₁ else s₁ + (2 * s - 1) * (1 - s₁) with hv
  have cv : Continuous v :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs =>
      by
      have : s = 1 / 2 := hs
      rw [this]; ring
  have :=
    Rz.lnd_par (P := P) (γ := d) (v := id) (v' := v) h.2.1 h.1 continuousOn_id
      cv.continuousOn (fun _ h => h) (fun s hs' => ?_) (by simp [hv]) (by norm_num [hv])
  · refine this.congr (fun _ _ => rfl) fun s _ => ?_
    simp only [Function.comp, hv, PBw.cat, prt]
    split_ifs <;> first | rfl | (congr 1; ring)
  · simp only [hv]
    split_ifs with h1
    · exact ⟨by have := hs'.1; have := hs.1; positivity, by nlinarith [hs.1, hs.2, hs'.1]⟩
    · push Not at h1;
      exact ⟨by nlinarith [hs.1, hs.2, hs'.2], by nlinarith [hs.1, hs.2, hs'.2]⟩

/--
**the class of an arc.** `T`, `T'` = the coverings on both sides, `d` = the arc; its first part
lifts to `g₀` from `0`, its second part to `g₁`, that ends at `0`; the map `G` fits
-/
theorem arc_class (hT : ContinuousOn T (ball 0 1)) (hm : MapsTo T (ball 0 1) P)
    (hT' : ContinuousOn T' (ball 0 1)) (hm' : MapsTo T' (ball 0 1) P) {d : ℝ → ℂ} {α α' : ℂ}
    (hd : Pth P α α' d) {s₁ : ℝ} (hs : s₁ ∈ Icc (0 : ℝ) 1) {g₀ g₁ : ℝ → ℂ}
    (h0 : ContinuousOn g₀ (Icc 0 s₁)) (h0m : MapsTo g₀ (Icc 0 s₁) (ball 0 1))
    (h00 : g₀ 0 = 0) (h0T : ∀ s ∈ Icc 0 s₁, T (g₀ s) = d s)
    (h1 : ContinuousOn g₁ (Icc s₁ 1)) (h1m : MapsTo g₁ (Icc s₁ 1) (ball 0 1))
    (h11 : g₁ 1 = 0) (h1T : ∀ s ∈ Icc s₁ 1, T' (g₁ s) = d s) {G : ℂ → ℂ} (hG : Self G)
    (hGT : ∀ x, ‖x‖ < 1 → T' (G x) = T x) (he : G (g₀ s₁) = g₁ s₁) {x : ℂ} {γ γ' : ℝ → ℂ}
    (hγ : Pth (ball 0 1) 0 x γ) (hγ' : Pth (ball 0 1) 0 (G x) γ') :
    Lnd P (T ∘ γ) (cat d (T' ∘ γ')) :=
  by
  have hx : x ∈ ball (0 : ℂ) 1 := hγ.2.2.2 ▸ hγ.2.1 i1
  have i00 : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, hs.1⟩
  have i0s : s₁ ∈ Icc 0 s₁ := ⟨hs.1, le_rfl⟩
  have i1s : s₁ ∈ Icc s₁ 1 := ⟨le_rfl, hs.2⟩
  have i11 : (1 : ℝ) ∈ Icc s₁ 1 := ⟨hs.2, le_rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ sg, Pth (ball 0 1) (g₀ s₁) x sg := ⟨_, seg_pth (h0m i0s) hx⟩
  have hsg' : Pth (ball 0 1) (g₁ s₁) (G x) (G ∘ sg) :=
    ⟨hG.1.continuousOn.comp hsg.1 hsg.2.1, hG.2.comp hsg.2.1, by simp [hsg.2.2.1, he], by
      simp [hsg.2.2.2]⟩
  have p0 : Pth (ball 0 1) (g₀ 0) (g₀ s₁) (prt g₀ 0 s₁) := prt_pth hs.1 h0 h0m
  have p1 : Pth (ball 0 1) (g₁ s₁) (g₁ 1) (prt g₁ s₁ 1) := prt_pth hs.2 h1 h1m
  rw [h00] at p0; rw [h11] at p1
  have a1 := lnd_ball hT hm hγ (Rz.pth_cat p0 hsg)
  have a2 := lnd_ball hT' hm' hγ' (Rz.pth_cat (Rz.pth_rev p1) hsg')
  rw [comp_cat] at a1 a2
  have e0 : EqOn (T ∘ prt g₀ 0 s₁) (prt d 0 s₁) (Icc 0 1) := fun s hs' =>
    h0T _ (prt_mem hs.1 hs')
  have e1 : EqOn (T' ∘ rev (prt g₁ s₁ 1)) (rev (prt d s₁ 1)) (Icc 0 1) := fun s hs' =>
    h1T _ (prt_mem hs.2 ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
  have e2 : EqOn (T' ∘ (G ∘ sg)) (T ∘ sg) (Icc 0 1) := fun s hs' =>
    hGT _ (mem_ball1.1 (hsg.2.1 hs'))
  have ce :
    ∀ {α α' β β' : ℝ → ℂ},
      EqOn α α' (Icc 0 1) → EqOn β β' (Icc 0 1) → EqOn (cat α β) (cat α' β') (Icc 0 1) :=
    fun {α α' β β'} h h' s hs' => by
    unfold PBw.cat; split_ifs with k
    · exact h ⟨by linarith [hs'.1], by linarith⟩
    · push Not at k; exact h' ⟨by linarith, by linarith [hs'.2]⟩
  replace a1 := a1.congr (fun _ _ => rfl) (ce e0 fun _ _ => rfl)
  replace a2 :=
    a2.congr (fun _ _ => rfl)
      (ce e1 e2)
        -- in the plane
  have ds : d s₁ = T (g₀ s₁) := (h0T _ i0s).symm
  have q0 : Pth P α (d s₁) (prt d 0 s₁) := by
    have :=
      prt_pth hs.1 (hd.1.mono (Icc_subset_Icc_right hs.2))
        (hd.2.1.mono_left (Icc_subset_Icc_right hs.2));
    rwa [hd.2.2.1] at this
  have q1 : Pth P (d s₁) α' (prt d s₁ 1) := by
    have :=
      prt_pth hs.2 (hd.1.mono (Icc_subset_Icc_left hs.1))
        (hd.2.1.mono_left (Icc_subset_Icc_left hs.1));
    rwa [hd.2.2.2] at this
  have q2 : Pth P (d s₁) (T x) (T ∘ sg) := by rw [ds]; exact pth_map hT hm hsg
  have q3 : Pth P α' (T' (G x)) (T' ∘ γ') :=
    by
    have := pth_map hT' hm' hγ'
    rwa [← h11, h1T 1 i11, hd.2.2.2] at this
  have b1 :
    Lnd P (cat d (T' ∘ γ'))
      (cat (cat (prt d 0 s₁) (prt d s₁ 1)) (cat (rev (prt d s₁ 1)) (T ∘ sg))) :=
    Rz.p_cat hd q3 (lnd_split hd hs) a2
  have b2 := Rz.p_as q0 q1 (Rz.pth_cat (Rz.pth_rev q1) q2)
  have b3 := Rz.p_r q0 (Rz.pth_cat q1 (Rz.pth_cat (Rz.pth_rev q1) q2)) (Rz.p_canr q1 q2)
  exact a1.trans (b1.trans (b2.trans b3)).symm

/-! ## 3. The map of an access -/

end MLC.Bus
