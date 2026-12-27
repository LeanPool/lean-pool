/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcE
public import LeanPool.MandelbrotLocalConnectivity.NcD

/-! # C.2: periodic lifts of vertical arcs do not cross, II: the theorem

`notes-review/AL-blueprint-B.md`, package T5. `stepNC`: if every class of `A` is realized by a
curve whose pieces off `f⁻¹(C)` lie over classes of `A` (or are trivial), and the vertical arc `v`
does not cross `A`, then a periodic lift of `v` does not cross `A`.

*Proof.* Replace each piece by the lift, with the same half at the start, of a curve of its class
that avoids `v`. It ends in the same petal and has the same word (`word_of_lift`, `isl_of_half`).
Join at the non-periodic petals (`join`). There may be infinitely many pieces; so `Reach t` is
proved for all hits `t` of `f⁻¹(C)`, by continuous induction.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- the part of `γ` between two consecutive hits of `f⁻¹(C)`, mapped by `f` -/
def Pc (c : ℂ) (K : Pt p q → Set ℂ) (γ : ℝ → ℂ) (s t : ℝ) : Prop :=
  0 ≤ s ∧
    s < t ∧
      t ≤ 1 ∧
        (∃ i, f c (γ s) ∈ K i) ∧
          (∃ i, f c (γ t) ∈ K i) ∧ ∀ u ∈ Ioo s t, ∀ i, f c (γ u) ∉ K i
/-- **`σ ∈ 𝓡(A)`**, for an actual curve: every piece has a class in `A` or is trivial -/
def Rz (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (A : Set (Cl p q)) (σ : Cl p q) : Prop :=
  ∃ γ,
    InC r K a θ γ σ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j, f c (γ t) ≠ a j) ∧
        ∀ s t,
          Pc c K γ s t →
            ∃ τ, (τ ∈ A ∨ τ.Triv) ∧ InC r K a θ (fun u => f c (γ (s + u * (t - s)))) τ

omit [NeZero p] [NeZero q] in
lemma InC.congr {γ γ' : ℝ → ℂ} {σ : Cl p q} (h : InC r K a θ γ σ)
    (e : EqOn γ' γ (Icc 0 1)) : InC r K a θ γ' σ :=
  by
  obtain ⟨h1, W, h2, h3, h4⟩ := h
  refine ⟨⟨h1.cont.congr e, ?_, ?_, ?_, ?_⟩, W, h2.congr e fun _ _ => rfl, h3, h4⟩
  · rw [e ⟨le_rfl, zero_le_one⟩]
    exact h1.start
  · rw [e ⟨zero_le_one, le_rfl⟩]
    exact h1.stop
  · intro t ht
    rw [e ht]
    exact h1.cusp t ht
  · intro t ht
    rw [e (Ioo_subset_Icc_self ht)]
    exact h1.off t ht

/-- a curve has one word -/
lemma Wd.unique {γ : ℝ → ℂ} {w : FL p q} (h : Wd r θ γ w) {W : ℝ → FL p q}
    (hW : Rdr r θ γ (Icc 0 1) W) : W 1 = W 0 * w :=
  by
  obtain ⟨W', h1, h2, h3⟩ := h
  obtain ⟨g, hg⟩ := readerU isPreconnected_Icc h1 hW
  rw [hg 1 ⟨zero_le_one, le_rfl⟩, hg 0 ⟨le_rfl, zero_le_one⟩, h2, h3, mul_one]

namespace NestP
variable (N : NestP c r p q K a θ)
include N

lemma fill_pre {z : ℂ} {m : Pt p q} (h : f c z ∈ K m) : z ∈ fill c := by
  rw [show m = m - 1 + 1 by ring] at h
  rcases N.pre_iff.1 h with h3 | h3
  · exact N.sub _ h3
  · simpa using N.fill_neg (N.sub _ h3)

lemma off0 {z : ℂ} (h : ∀ i, f c z ∉ K i) : z ∉ K 0 := fun h' => h (0 + 1) (N.pre_iff.2 (Or.inl h'))

variable {st : ℂ → Bool} {sg sk : Pt p q → Bool} (H : Half r K θ st sg sk)
include H

/-- the word of a lift of a curve of the class `τ`, and the half where it ends -/
lemma word_of_lift {g : ℝ → ℂ} {τ : Cl p q} (hg : ContinuousOn g (Icc 0 1))
    (h : InC r K a θ (fun t => f c (g t)) τ) {b : Bool}
    (hb : ∀ᶠ t in 𝓝[>] 0, st (g t) = b) :
    Wd r θ g (run sg τ.w b).1 ∧ ∀ᶠ t in 𝓝[<] 1, st (g t) = (run sg τ.w b).2 :=
  by
  obtain ⟨h1, W, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ :=
    N.liftW H hg (fun t ht => N.off0 (h1.off t ht)) (N.fill_pre h1.start)
      (N.fill_pre h1.stop) h2 h3 hb
  rw [h4] at h6
  exact ⟨⟨_, h5, by rw [h3, run_one], by rw [h4]⟩, h6⟩

/-- a curve of the class `τ` has a lift that starts in a given half -/
lemma lift_class {η : ℝ → ℂ} {τ : Cl p q} (h : InC r K a θ η τ) (b : Bool) :
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f c (g t) = η t) ∧ ∀ᶠ t in 𝓝[>] 0, st (g t) = b :=
  by
  obtain ⟨-, -, -, hc⟩ := N.slit
  obtain ⟨g, g1, g2⟩ :=
    lift_f (c := c) ordConnected_Icc h.1.cont fun x hx y hy t ht e =>
      h.1.off t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩ 1 (e ▸ hc)
  have h0 := g2 0 ⟨le_rfl, zero_le_one⟩
  have off : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ K 0 := fun t ht =>
    N.off0 fun i => by rw [g2 t (Ioo_subset_Icc_self ht)]; exact h.1.off t ht i
  obtain ⟨b', hb'⟩ :=
    N.arrive H g1 off (N.fill_pre (m := τ.k) (by rw [h0]; exact h.1.start))
      (by rw [h0]; exact h.1.cusp 0 ⟨le_rfl, zero_le_one⟩)
  by_cases e : b' = b
  · exact ⟨g, g1, g2, e ▸ hb'⟩
  · refine ⟨fun t => -g t, g1.neg, fun t ht => by rw [fz]; exact g2 t ht, ?_⟩
    filter_upwards [hb', Ioo_mem_nhdsGT one_pos] with t h1 h2
    rw [H.neg _ (off t h2), h1]; revert e; cases b' <;> cases b <;> simp

omit H in
/-- points near a hit of `f⁻¹(C)` that are also hits -/
lemma isl_near {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ y in 𝓝[Icc 0 1] x, (∃ i, f c (γ y) ∈ K i) → Isl K (γ y) (γ x) :=
  by
  have h1 : ∀ i, ∀ᶠ y in 𝓝[Icc 0 1] x, γ y ∈ K i → γ x ∈ K i := fun i =>
    by
    by_cases h : γ x ∈ K i
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(hγ x hx).eventually
          ((N.cpt i).isClosed.isOpen_compl.mem_nhds h)] with
        y h2 h3 using absurd h3 h2
  have h2 : ∀ i, ∀ᶠ y in 𝓝[Icc 0 1] x, -γ y ∈ K i → -γ x ∈ K i := fun i =>
    by
    by_cases h : -γ x ∈ K i
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(hγ x hx).neg.eventually
          ((N.cpt i).isClosed.isOpen_compl.mem_nhds h)] with
        y h2 h3 using absurd h3 h2
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with y h3 h4 ⟨m, hm⟩
  rw [show m = m - 1 + 1 by ring] at hm
  rcases N.pre_iff.1 hm with h5 | h5
  · exact ⟨_, Or.inl ⟨h5, h3 _ h5⟩⟩
  · by_cases h6 : m - 1 = 0
    · rw [h6] at h5
      exact ⟨0, Or.inl ⟨by simpa using N.sym _ h5, by simpa using N.sym _ (h4 _ h5)⟩⟩
    · exact ⟨_, Or.inr ⟨h6, h5, h4 _ h5⟩⟩
end NestP

/--
the statement of the continuous induction: up to the hit `t` the curve can be replaced by one that
avoids `g`
-/
def Reach (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (k : Pt p q) (g γ : ℝ → ℂ) (W : ℝ → FL p q) (t : ℝ) : Prop :=
  ∃ β : ℝ → ℂ,
    ContinuousOn β (Icc 0 1) ∧
      β 0 ∈ K k ∧
        (∀ u ∈ Icc (0 : ℝ) 1, (∀ j, β u ≠ a j) ∧ ∀ s, 0 ≤ s → β u ≠ g s) ∧
          (∀ u ∈ Ioo (0 : ℝ) 1, ∀ j, β u ∉ K j) ∧
            Wd r θ β (W t) ∧ (∀ j, f c (β 1) ≠ a j) ∧ Isl K (β 1) (γ t)

/-- **C.2: periodic lifts of `v` do not cross `A`.** -/
theorem stepNC (N : NestP c r p q K a θ) {A : Set (Cl p q)} (hT : ∀ σ ∈ A, ¬ σ.Triv)
    (hA : ∀ σ ∈ A, Rz c r K a θ A σ) {k : Pt p q} {x x' : ℝ} {v g : ℝ → ℂ} (hv : Vrt r K a Z (k +
    1) x v) (hg : Vrt r K a Z k x' g)
    (e : ∀ t, 0 ≤ t → f c (g t) = v (2 * t)) (hNC : ∀ σ ∈ A, NC r K a θ v σ) : ∀ σ ∈ A,
        NC r K a θ g σ := by
  intro σ hσ
  obtain ⟨st, sg, sk, H⟩ := N.halfE
  obtain ⟨γ, ⟨C, W, w1, w2, w3⟩, hcu, hpc⟩ := hA σ hσ
  have fc : Continuous (f c) := by unfold f; fun_prop
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the hits
  set T : Set ℝ := {t ∈ Icc 0 1 | ∃ i, f c (γ t) ∈ K i} with hTdef
  have hTc : IsClosed T := by
    have : T = Icc 0 1 ∩ (fun t => f c (γ t)) ⁻¹' ⋃ i, K i := by ext t; simp [hTdef]
    rw [this]
    exact (fc.comp_continuousOn C.cont).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_iUnion_of_finite fun i => (N.cpt i).isClosed)
  have mK : ∀ {z i}, z ∈ K i → f c z ∈ K (i + 1) := fun h => N.pre_iff.2 (Or.inl h)
  have T0 : (0 : ℝ) ∈ T := ⟨i0, _, mK C.start⟩
  have T1 : (1 : ℝ) ∈ T := ⟨i1, _, mK C.stop⟩
  -- a hit in the petal of `γ 0` is the end
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t → Isl K (γ t) (γ 0) → t = 1 := fun t ht h0 h => by
    by_contra h1
    exact C.off t ⟨h0, lt_of_le_of_ne ht.2 h1⟩ _ (N.isl_K (hcu 0 i0) h C.start)
  -- near a hit
  have hnear : ∀ x ∈ T, ∀ᶠ y in 𝓝[Icc 0 1] x, y ∈ T → W y = W x ∧ Isl K (γ y) (γ x) :=
      fun x hx => by
    obtain ⟨m, hm⟩ := hx.2
    filter_upwards [(rdr_iff N.ex).1 w1 x hx.1, N.isl_near C.cont hx.1] with y h1 h2 h3
    exact ⟨h1.2 fun l hl => N.off_fill hl (N.fill_pre hm), h2 h3.2⟩
  have move : ∀ x ∈ T, ∀ y ∈ T, W y = W x → Isl K (γ y) (γ x) → Reach c r K a θ σ.k g γ W x →
      Reach c r K a θ σ.k g γ W y := fun x hx y hy h1 h2 ⟨β, b1, b2, b3, b4, b5, b6, b7⟩ =>
    ⟨β, b1, b2, b3, b4, h1 ▸ b5, b6, N.isl_trans (hcu x hx.1) b7 h2.symm⟩
  -- one piece
  have piece : ∀ s t, Pc c K γ s t → (0 < s → Reach c r K a θ σ.k g γ W s) → Reach c r K a θ σ.k g
      γ W t := fun s t hst hs => by
    obtain ⟨τ, hτ, hτ'⟩ := hpc s t hst
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hst
    have Ts : s ∈ T := ⟨⟨s0, by linarith⟩, s3⟩
    have Tt : t ∈ T := ⟨⟨by linarith, s2⟩, s4⟩
    set ρ : ℝ → ℂ := fun u => γ (s + u * (t - s))
    have hφ : MapsTo (fun u : ℝ => s + u * (t - s)) (Icc 0 1) (Icc 0 1) := fun u hu => ⟨by
        nlinarith [hu.1], by nlinarith [hu.2]⟩
    have r1 : ContinuousOn ρ (Icc 0 1) := C.cont.comp (by fun_prop) hφ
    have r0 : ρ 0 = γ s := by simp [ρ]
    have r2 : ρ 1 = γ t := by simp [ρ]
    have hρ : InC r K a θ (fun u => f c (ρ u)) τ := hτ'
    obtain ⟨b, hb⟩ := N.arrive H r1 (fun u hu => N.off0 (hρ.1.off u hu)) (N.fill_pre hρ.1.start)
        (hρ.1.cusp 0 i0)
    obtain ⟨r3, r4⟩ := N.word_of_lift H r1 hρ hb
    have r5 : W t = W s * (run sg τ.w b).1 := by
      have := r3.unique (w1.comp (φ := fun u : ℝ => s + u * (t - s)) (by fun_prop) hφ)
      simpa using this
    have tl : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc 0 1) → Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := fun h => by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos)]; exact ((h 0 i0).mono Ioo_subset_Icc_self)
    have tr : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc 0 1) → Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := fun h => by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (one_pos)]; exact ((h 1 i1).mono Ioo_subset_Icc_self)
    rcases hτ with hτ | hτ
    · -- a class of `A`: lift a curve that avoids `v`
      obtain ⟨η, h1, h2⟩ := hNC τ hτ
      obtain ⟨ζ, z1, z2, z3⟩ := N.lift_class H h1 b
      have hζ : InC r K a θ (fun u => f c (ζ u)) τ := h1.congr z2
      obtain ⟨z4, z5⟩ := N.word_of_lift H z1 hζ z3
      have z6 : Isl K (ζ 0) (γ s) := by
        rw [← r0]; exact N.isl_of_half H hζ.1.start hρ.1.start (hζ.1.cusp 0 i0) (hρ.1.cusp 0 i0)
            (tl z1) (tl r1) z3 hb
      have z7 : Isl K (ζ 1) (γ t) := by
        rw [← r2]; exact N.isl_of_half H hζ.1.stop hρ.1.stop (hζ.1.cusp 1 i1) (hρ.1.cusp 1 i1)
            (tr z1) (tr r1) z5 r4
      have z8 : ∀ u ∈ Icc (0 : ℝ) 1, (∀ j, ζ u ≠ a j) ∧ ∀ s, 0 ≤ s → ζ u ≠ g s := fun u hu =>
        ⟨fun j hj => hζ.1.cusp u hu (j + 1) (by simp only [hj, N.cyc]), fun s hs h => h2 u hu (2 *
            s) (by positivity) (by rw [← z2 u hu, h, e s hs])⟩
      have z9 : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j, ζ u ∉ K j := fun u hu j hj => hζ.1.off u hu _ (mK hj)
      rcases eq_or_lt_of_le s0 with h0 | h0
      · subst h0
        exact ⟨ζ, z1, N.isl_K (hcu 0 i0) z6 C.start, z8, z9, by rw [r5, w2, one_mul]; exact z4,
            hζ.1.cusp 1 i1, z7⟩
      · obtain ⟨β, b1, b2, b3, b4, b5, b6, b7⟩ := hs h0
        have soff : ∀ j, γ s ∉ K j := C.off s ⟨h0, by linarith⟩
        obtain ⟨i, hi⟩ := b7
        obtain ⟨hi0, hi1, hi2⟩ := hi.resolve_left fun h => soff _ h.2
        obtain ⟨i', hi'⟩ := z6
        obtain ⟨-, hi3, hi4⟩ := hi'.resolve_left fun h => soff _ h.2
        obtain rfl := N.uniq (fun m => by rw [fz]; exact hcu s Ts.1 m) hi2 hi4
        obtain ⟨δ, d1, d2, d3, d4, d5⟩ := N.join hv hg e hi0 hi1 hi3 b6 (hζ.1.cusp 0 i0)
        have o1 : ∀ j, β 1 ∉ K j := fun j hj => N.no_opp b6 hi0 hj hi1
        have o2 : ∀ j, ζ 0 ∉ K j := fun j hj => N.no_opp (hζ.1.cusp 0 i0) hi0 hj hi3
        have q1 : δ 1 = ζ 0 := d3
        have q2 : β 1 = cat δ ζ 0 := by rw [cat_zero, d2]
        have d6 : ∀ u ∈ Icc (0 : ℝ) 1, (∀ j, δ u ≠ a j) ∧ ∀ s, 0 ≤ s → δ u ≠ g s :=
            fun u hu => ⟨fun j hj => by
          obtain ⟨l, hl⟩ := ZMod.castHom_surjective (dvd_mul_left p q) j
          have hl : fl l = j := hl
          exact (d4 u hu).1 l (by rw [hj, ← hl]; exact N.mem l), (d4 u hu).2⟩
        refine ⟨cat β (cat δ ζ), cat_cont q2 b1 (cat_cont q1 d1 z1), by rw [cat_zero]; exact b2, ?_,
          ?_, ?_, by rw [cat_one, cat_one]; exact hζ.1.cusp 1 i1, by rw [cat_one, cat_one]; exact
          z7⟩
        · exact cat_all (P := fun z => (∀ j, z ≠ a j) ∧ ∀ s, 0 ≤ s → z ≠ g s) b3 (cat_all (P :=
            fun z => (∀ j, z ≠ a j) ∧ ∀ s, 0 ≤ s → z ≠ g s) d6 z8)
        · exact cat_int (P := fun z => ∀ j, z ∉ K j) b4 o1 (cat_int (P := fun z => ∀ j, z ∉ K j)
            (fun u hu => (d4 u (Ioo_subset_Icc_self hu)).1) (by rw [q1]; exact o2) z9)
        · rw [r5]
          have := b5.cat N.ex (d5.cat N.ex z4 q1) q2
          rwa [one_mul] at this
    · -- a trivial piece: nothing to do
      have t1 : W t = W s := by rw [r5, hτ.2, run_one, mul_one]
      have t2 : Isl K (γ t) (γ s) := by
        rw [hτ.2, run_one] at r4
        rw [← r0, ← r2]
        exact N.isl_of_half H (m := τ.k) (by rw [hτ.1]; exact hρ.1.stop) hρ.1.start (hρ.1.cusp 1
            i1) (hρ.1.cusp 0 i0) (tr r1) (tl r1) r4 hb
      rcases eq_or_lt_of_le s0 with h0 | h0
      · subst h0
        obtain rfl := hback t Tt.1 s1 t2
        exact absurd ⟨(N.uniq (hcu 1 i1) C.stop (N.isl_K (hcu 0 i0) t2 C.start)).symm,
            by rw [← w3, t1, w2]⟩ (hT σ hσ)
      · exact move s Ts t Tt t1 t2 (hs h0)
  -- the induction
  have main : Icc (0 : ℝ) 1 ⊆ {x | ∀ t ∈ T, 0 < t → t ≤ x → Reach c r K a θ σ.k g γ W t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (fun t _ h1 h2 => absurd h1 (not_lt.2 h2)) ?_
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hx1 : x ∈ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset (closure_mono inter_subset_right
          hx)
      have h1 : ∀ t ∈ T, 0 < t → t < x → Reach c r K a θ σ.k g γ W t := fun t ht h0 hlt => by
        obtain ⟨y, h2, h3⟩ := _root_.mem_closure_iff.1 hx _ isOpen_Ioi hlt
        exact h3.1 t ht h0 (mem_Ioi.1 h2).le
      refine ⟨fun t ht h0 hle => ?_, hx1⟩
      rcases eq_or_lt_of_le hle with h2 | h2
      swap
      · exact h1 t ht h0 h2
      subst h2
      obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hnear t ht)
      by_cases h4 : ∃ y ∈ T, t - ε < y ∧ y < t ∧ 0 < y
      · obtain ⟨y, hy, h5, h6, h7⟩ := h4
        obtain ⟨h8, h9⟩ := h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
            hy.1⟩ hy
        exact move y hy t ht h8.symm h9.symm (h1 y hy h7 h6)
      · push Not at h4
        -- the last hit before `t`
        have hc : IsCompact (T ∩ Icc 0 (max 0 (t - ε))) := isCompact_Icc.inter_left hTc
        have hm := hc.sSup_mem ⟨0, T0, ⟨le_rfl, le_max_left _ _⟩⟩
        set s := sSup (T ∩ Icc 0 (max 0 (t - ε)))
        have hst : s < t := lt_of_le_of_lt hm.2.2 (max_lt h0 (by linarith))
        refine piece s t ⟨hm.2.1, hst, hx1.2, hm.1.2, ht.2, fun u hu i hi => ?_⟩ fun h5 => h1 s
            hm.1 h5 hst
        have hu0 : 0 < u := lt_of_le_of_lt hm.2.1 hu.1
        have hu1 : u ∈ T := ⟨⟨hu0.le, hu.2.le.trans hx1.2⟩, i, hi⟩
        rcases lt_or_ge (t - ε) u with h6 | h6
        · exact absurd (h4 u hu1 h6 hu.2) (not_le.2 hu0)
        · exact absurd (le_csSup hc.bddAbove ⟨hu1, ⟨hu0.le, h6.trans (le_max_right _ _)⟩⟩)
            (not_le.2 hu.1)
    · rintro x ⟨hx, hx0, hx1⟩ y hy
      have hy : x < y := hy
      obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ t ∈ T, x < t → t < x + ε → t ≠ 1 → Reach c r K a θ σ.k g γ W
          t := by
        by_cases hxT : x ∈ T
        · obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hnear x hxT)
          refine ⟨ε, hε, fun t ht h4 h5 h6 => ?_⟩
          obtain ⟨h7, h8⟩ := h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
              ht.1⟩ ht
          rcases eq_or_lt_of_le hx0 with h9 | h9
          · subst h9; exact absurd (hback t ht.1 h4 h8) h6
          · exact move x hxT t ht h7 h8 (hx x hxT h9 le_rfl)
        · obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hTc.isOpen_compl x hxT
          exact ⟨ε, hε, fun t ht h4 h5 _ => absurd ht (h3 (by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))⟩
      have hm : x < min (min y (x + ε / 2)) ((x + 1) / 2) := lt_min (lt_min hy (by linarith))
          (by linarith)
      refine ⟨min (min y (x + ε / 2)) ((x + 1) / 2), fun t ht h0 h2 => ?_, hm, (min_le_left _
          _).trans (min_le_left _ _)⟩
      rcases le_or_gt t x with h3 | h3
      · exact hx t ht h0 h3
      · have h4 := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h5 := h2.trans (min_le_right _ _)
        exact h1 t ht h3 (by linarith) (by intro h; linarith)
  obtain ⟨β, b1, b2, b3, b4, b5, b6, b7⟩ := main i1 1 T1 one_pos le_rfl
  exact ⟨β, ⟨⟨b1, b2, N.isl_K (hcu 1 i1) b7 C.stop, fun t ht => (b3 t ht).1, b4⟩, w3 ▸ b5⟩,
      fun t ht => (b3 t ht).2⟩
end
end
end MLC.Nc
