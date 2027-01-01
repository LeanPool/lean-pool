/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-!
# Joining open paths through disks

Tools for the fields `cut` and `whole` of `AmpFinal.Align` ([Jas26a, first half of the proof of
Lemma 4.1]).
* `EHtp Ω E E' H`: a homotopy of open paths in `Ω` that start at `E` and end at `E'`, uniformly.
* `St a m b`: the path `a` on `(0,1/3]`, `m` on `[1/3,2/3]`, `b` backwards on `[2/3,1)`.
* `stage`, `join_hom`: two paths that are joined through an open disk `W` may be replaced by
  homotopic ones, and the joint is arbitrary inside `W`.
-/

@[expose] public section

noncomputable section
open Set Filter Topology unitInterval

namespace MLC.AlignCut
open AlignM (i0 i1 io)

/-- a homotopy of open paths in `Ω` from `E` to `E'`, uniform at the ends -/
structure EHtp (Ω E E' : Set ℂ) (H : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ Ω
  src :
    ∀ O,
      IsOpen O →
        E ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → H (s, t) ∈ O
  tgt :
    ∀ O,
      IsOpen O →
        E' ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → H (s, t) ∈ O

/-- homotopic as open paths in `Ω` from `E` to `E'` -/
def EHom (Ω E E' : Set ℂ) (γ δ : ℝ → ℂ) : Prop :=
  ∃ H, EHtp Ω E E' H ∧ (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = δ t

variable {Ω E E' E₁ E₂ W : Set ℂ} {γ δ ε : ℝ → ℂ}

/-- the holes play no role here: `EHtp` is `OHtp` for the hole `∅`, with other ends -/
lemma EHom.trans (h : EHom Ω E E' γ δ) (h' : EHom Ω E E' δ ε) : EHom Ω E E' γ ε :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', h2', h3'⟩ := h'
  have m1 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith [h.1], by linarith⟩
  have m2 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 :=
    fun h h' => ⟨by linarith, by linarith [h.2]⟩
  refine
    ⟨fun q => if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else H' (2 * q.1 - 1, q.2),
      ⟨?_, fun s hs t ht => ?_, fun O hO hE => ?_, fun O hO hE => ?_⟩, fun t ht => ?_,
      fun t ht => ?_⟩
  · refine AlignM.glue_on (k := fun q : ℝ × ℝ => q.1) (by fun_prop) (c := 1 / 2) ?_ ?_ ?_
    · exact h1.cont.comp (by fun_prop) fun q hq => ⟨m1 hq.1.1 hq.2, hq.1.2⟩
    · exact h1'.cont.comp (by fun_prop) fun q hq => ⟨m2 hq.1.1 hq.2, hq.1.2⟩
    · intro q hq e
      have e' : q.1 = 1 / 2 := e
      rw [e']; norm_num; rw [h3 _ hq.2, h2' _ hq.2]
  · simp only; split_ifs with h
    · exact h1.mem _ (m1 hs h) _ ht
    · exact h1'.mem _ (m2 hs (not_le.1 h).le) _ ht
  · obtain ⟨d, d1, d2⟩ := h1.src O hO hE; obtain ⟨d', d1', d2'⟩ := h1'.src O hO hE
    refine ⟨min d d', lt_min d1 d1', fun s hs t ht hd => ?_⟩
    simp only; split_ifs with h
    · exact d2 _ (m1 hs h) _ ht (hd.trans_le (min_le_left _ _))
    · exact d2' _ (m2 hs (not_le.1 h).le) _ ht (hd.trans_le (min_le_right _ _))
  · obtain ⟨d, d1, d2⟩ := h1.tgt O hO hE; obtain ⟨d', d1', d2'⟩ := h1'.tgt O hO hE
    refine ⟨min d d', lt_min d1 d1', fun s hs t ht hd => ?_⟩
    simp only; split_ifs with h
    · exact d2 _ (m1 hs h) _ ht (hd.trans_le (min_le_left _ _))
    · exact d2' _ (m2 hs (not_le.1 h).le) _ ht (hd.trans_le (min_le_right _ _))
  · simp only; rw [ite_eq_left (by norm_num), mul_zero, h2 t ht]
  · simp only;
    rw [ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h3' t ht]

lemma EHom.congr {γ' δ' : ℝ → ℂ} (h : EHom Ω E E' γ δ) (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = γ' t)
    (e' : ∀ t ∈ Ioo (0 : ℝ) 1, δ t = δ' t) : EHom Ω E E' γ' δ' :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨H, h1, fun t ht => (h2 t ht).trans (e t ht), fun t ht => (h3 t ht).trans (e' t ht)⟩

lemma flipI {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

lemma EHom.symm (h : EHom Ω E E' γ δ) : EHom Ω E E' δ γ :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  refine
    ⟨fun q => H (1 - q.1, q.2),
      ⟨h1.cont.comp (by fun_prop) fun q hq => ⟨flipI hq.1, hq.2⟩, fun s hs =>
        h1.mem _ (flipI hs), fun O hO hE => ?_, fun O hO hE => ?_⟩,
      fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨d, d1, d2⟩ := h1.src O hO hE; exact ⟨d, d1, fun s hs => d2 _ (flipI hs)⟩
  · obtain ⟨d, d1, d2⟩ := h1.tgt O hO hE; exact ⟨d, d1, fun s hs => d2 _ (flipI hs)⟩
  · simp only [sub_zero]; exact h3 t ht
  · simp only [sub_self]; exact h2 t ht

lemma EHom.flip (h : EHom Ω E E' γ δ) : EHom Ω E' E (AlignM.flip γ) (AlignM.flip δ) :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  refine
    ⟨fun q => H (q.1, 1 - q.2),
      ⟨h1.cont.comp (by fun_prop) fun q hq => ⟨hq.1, io hq.2⟩, fun s hs t ht =>
        h1.mem _ hs _ (io ht), fun O hO hE => ?_, fun O hO hE => ?_⟩,
      fun t ht => h2 _ (io ht), fun t ht => h3 _ (io ht)⟩
  · obtain ⟨d, d1, d2⟩ := h1.tgt O hO hE;
    exact ⟨d, d1, fun s hs t ht hd => d2 _ hs _ (io ht) (by linarith)⟩
  · obtain ⟨d, d1, d2⟩ := h1.src O hO hE;
    exact ⟨d, d1, fun s hs t ht hd => d2 _ hs _ (io ht) (by linarith)⟩

lemma EHom.mono {Ω' : Set ℂ} (h : EHom Ω E E' γ δ) (hΩ : Ω ⊆ Ω') (h1 : E ⊆ E₁)
    (h2 : E' ⊆ E₂) : EHom Ω' E₁ E₂ γ δ :=
  by
  obtain ⟨H, a, b⟩ := h
  exact
    ⟨H,
      ⟨a.cont, fun s hs t ht => hΩ (a.mem s hs t ht), fun O hO hE =>
        a.src O hO (h1.trans hE), fun O hO hE => a.tgt O hO (h2.trans hE)⟩,
      b⟩

lemma EHom.refl_left (h : EHom Ω E E' γ δ) : EHom Ω E E' γ γ := h.trans h.symm

/-! ## Filling in a disk -/

/-- a map from a closed set of the plane to an open disk extends -/
lemma fill_cell {X : Type*} [TopologicalSpace X] [NormalSpace X] (hW : Surf.Cell W)
    {C : Set X} (hC : IsClosed C) {b : X → ℂ} (hb : ContinuousOn b C) (hm : MapsTo b C W) :
    ∃ B : X → ℂ, Continuous B ∧ (∀ x, B x ∈ W) ∧ EqOn B b C :=
  by
  obtain ⟨β, h1, rfl⟩ := hW
  have h2 : ∀ x : C, ∃ y, β y = b x := fun x => hm x.property
  choose g hg using h2
  have hgc : Continuous g :=
    by
    rw [h1.toIsEmbedding.toIsInducing.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 hb).congr fun x => (hg x).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hC (⟨g, hgc⟩ : C(C, ℂ))
  refine
    ⟨fun x => β (G x), h1.continuous.comp G.continuous, fun x => mem_range_self _,
      fun x hx => ?_⟩
  have : G x = g ⟨x, hx⟩ := DFunLike.congr_fun hG ⟨x, hx⟩
  simp only; rw [this, hg]

/-- the path `a`, then `m`, then `b` backwards -/
def St (a m b : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then a t else if t ≤ 2 / 3 then m t else b (1 - t)

/-- a homotopy of the first third of a path, which starts at `E` and ends in the disk `W` -/
structure LH (Ω E W : Set ℂ) (A : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn A (Icc 0 1 ×ˢ Ioc 0 (1 / 3))
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A (s, t) ∈ Ω
  src :
    ∀ O,
      IsOpen O →
        E ⊆ O →
          ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 3), t < δ → A (s, t) ∈ O
  joint : ∀ s ∈ Icc (0 : ℝ) 1, A (s, 1 / 3) ∈ W

/-- a joint in `W` from `p` to `q` -/
structure Mid (W : Set ℂ) (p q : ℂ) (m : ℝ → ℂ) : Prop where
  cont : ContinuousOn m (Icc (1 / 3) (2 / 3))
  mem : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m t ∈ W
  left : m (1 / 3) = p
  right : m (2 / 3) = q

lemma exists_mid (hW : Surf.Cell W) {p q : ℂ} (hp : p ∈ W) (hq : q ∈ W) :
    ∃ m, Mid W p q m :=
  by
  obtain ⟨B, h1, h2, h3⟩ :=
    fill_cell (X := ℝ) hW (C := {1 / 3, 2 / 3}) (Set.toFinite _).isClosed (b := fun t =>
      if t = 1 / 3 then p else q) ((Set.toFinite _).continuousOn _)
      (by rintro t (rfl | rfl) <;> norm_num [hp, hq])
  refine ⟨B, h1.continuousOn, fun t _ => h2 t, ?_, ?_⟩
  · rw [h3 (by simp)]; simp
  · rw [h3 (by simp)]; norm_num

/-- **Replacing the two outer thirds by homotopies, and the joint by any other one** -/
theorem stage (hW : Surf.Cell W) (hWΩ : W ⊆ Ω) {A B : ℝ × ℝ → ℂ} (hA : LH Ω E₁ W A)
    (hB : LH Ω E₂ W B) {m m' : ℝ → ℂ} (h0 : Mid W (A (0, 1 / 3)) (B (0, 1 / 3)) m)
    (h1 : Mid W (A (1, 1 / 3)) (B (1, 1 / 3)) m') :
    EHom Ω E₁ E₂ (St (fun t => A (0, t)) m fun t => B (0, t))
      (St (fun t => A (1, t)) m' fun t => B (1, t)) :=
  by
  -- the boundary of the middle square
  let b : ℝ × ℝ → ℂ := fun q =>
    if q.2 ≤ 1 / 3 then A (q.1, 1 / 3)
    else if 2 / 3 ≤ q.2 then B (q.1, 1 / 3) else if q.1 ≤ 0 then m q.2 else m' q.2
  have third : (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
  set C : Set (ℝ × ℝ) :=
    (Icc 0 1 ×ˢ {1 / 3}) ∪
      ((Icc 0 1 ×ˢ {2 / 3}) ∪
        (({0} ×ˢ Icc (1 / 3) (2 / 3)) ∪ ({ 1 } ×ˢ Icc (1 / 3) (2 / 3)))) with
    hC
  have c1 : IsClosed (Icc (0 : ℝ) 1 ×ˢ ({1 / 3} : Set ℝ)) :=
    isClosed_Icc.prod isClosed_singleton
  have c2 : IsClosed (Icc (0 : ℝ) 1 ×ˢ ({2 / 3} : Set ℝ)) :=
    isClosed_Icc.prod isClosed_singleton
  have c3 : IsClosed (({0} : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3)) :=
    isClosed_singleton.prod isClosed_Icc
  have c4 : IsClosed (({ 1 } : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3)) :=
    isClosed_singleton.prod isClosed_Icc
  have b1 : EqOn b (fun q => A (q.1, 1 / 3)) (Icc 0 1 ×ˢ {1 / 3}) :=
    by
    rintro ⟨s, t⟩ ⟨-, ht⟩; obtain rfl : t = 1 / 3 := ht
    simp [b]
  have b2 : EqOn b (fun q => B (q.1, 1 / 3)) (Icc 0 1 ×ˢ {2 / 3}) :=
    by
    rintro ⟨s, t⟩ ⟨-, ht⟩; obtain rfl : t = 2 / 3 := ht
    simp only [b]; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]
  have b3 : EqOn b (fun q => m q.2) ({0} ×ˢ Icc (1 / 3) (2 / 3)) :=
    by
    rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs
    simp only [b]; split_ifs with h h' h''
    · rw [show t = 1 / 3 from le_antisymm h ht.1, h0.left]
    · rw [show t = 2 / 3 from le_antisymm ht.2 h', h0.right]
    · rfl
    · exact absurd le_rfl h''
  have b4 : EqOn b (fun q => m' q.2) ({ 1 } ×ˢ Icc (1 / 3) (2 / 3)) :=
    by
    rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 1 := hs
    simp only [b]; split_ifs with h h' h''
    · rw [show t = 1 / 3 from le_antisymm h ht.1, h1.left]
    · rw [show t = 2 / 3 from le_antisymm ht.2 h', h1.right]
    · norm_num at h''
    · rfl
  have k1 : ContinuousOn b (Icc 0 1 ×ˢ {1 / 3}) :=
    (hA.cont.comp (g := A) (f := fun q : ℝ × ℝ => (q.1, 1 / 3)) (by fun_prop)
          fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ ({1 / 3} : Set ℝ)) => ⟨hq.1, third⟩).congr
      b1
  have k2 : ContinuousOn b (Icc 0 1 ×ˢ {2 / 3}) :=
    (hB.cont.comp (g := B) (f := fun q : ℝ × ℝ => (q.1, 1 / 3)) (by fun_prop)
          fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ ({2 / 3} : Set ℝ)) => ⟨hq.1, third⟩).congr
      b2
  have k3 : ContinuousOn b ({0} ×ˢ Icc (1 / 3) (2 / 3)) :=
    (h0.cont.comp continuousOn_snd
          fun q (hq : q ∈ ({0} : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3)) => hq.2).congr
      b3
  have k4 : ContinuousOn b ({ 1 } ×ˢ Icc (1 / 3) (2 / 3)) :=
    (h1.cont.comp continuousOn_snd
          fun q (hq : q ∈ ({ 1 } : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3)) => hq.2).congr
      b4
  obtain ⟨G, g1, g2, g3⟩ :=
    fill_cell hW (C := C) (c1.union (c2.union (c3.union c4))) (b := b)
      (k1.union_of_isClosed
        (k2.union_of_isClosed (k3.union_of_isClosed k4 c3 c4) c2 (c3.union c4)) c1
        (c2.union (c3.union c4)))
      (by
        rintro q (hq | hq | hq | hq)
        · rw [b1 hq]; exact hA.joint _ hq.1
        · rw [b2 hq]; exact hB.joint _ hq.1
        · rw [b3 hq]; exact h0.mem _ hq.2
        · rw [b4 hq]; exact h1.mem _ hq.2)
  have gl : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 1 / 3) = A (s, 1 / 3) := fun s hs =>
    by
    have h : (s, (1 / 3 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ ({1 / 3} : Set ℝ) := ⟨hs, rfl⟩
    rw [g3 (Or.inl h), b1 h]
  have gr : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 2 / 3) = B (s, 1 / 3) := fun s hs =>
    by
    have h : (s, (2 / 3 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ ({2 / 3} : Set ℝ) := ⟨hs, rfl⟩
    rw [g3 (Or.inr (Or.inl h)), b2 h]
  have g0 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), G (0, t) = m t := fun t ht =>
    by
    have h : ((0 : ℝ), t) ∈ ({0} : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3) := ⟨rfl, ht⟩
    rw [g3 (Or.inr (Or.inr (Or.inl h))), b3 h]
  have g1' : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), G (1, t) = m' t := fun t ht =>
    by
    have h : ((1 : ℝ), t) ∈ ({ 1 } : Set ℝ) ×ˢ Icc (1 / 3 : ℝ) (2 / 3) := ⟨rfl, ht⟩
    rw [g3 (Or.inr (Or.inr (Or.inr h))), b4 h]
  have r1 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ≤ 1 / 3 → t ∈ Ioc (0 : ℝ) (1 / 3) :=
    fun h h' => ⟨h.1, h'⟩
  have r2 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 2 / 3 ≤ t → 1 - t ∈ Ioc (0 : ℝ) (1 / 3) :=
    fun h h' => ⟨by linarith [h.2], by linarith⟩
  refine
    ⟨fun q => if q.2 ≤ 1 / 3 then A q else if q.2 ≤ 2 / 3 then G q else B (q.1, 1 - q.2),
      ⟨?_, fun s hs t ht => ?_, fun O hO hE => ?_, fun O hO hE => ?_⟩, fun t ht => ?_,
      fun t ht => ?_⟩
  · refine AlignM.glue_on (k := fun q : ℝ × ℝ => q.2) (by fun_prop) (c := 1 / 3) ?_ ?_ ?_
    · exact hA.cont.mono fun q hq => ⟨hq.1.1, r1 hq.1.2 hq.2⟩
    · refine
        AlignM.glue_on (k := fun q : ℝ × ℝ => q.2) (by fun_prop) (c := 2 / 3)
          g1.continuousOn ?_ ?_
      · exact hB.cont.comp (by fun_prop) fun q hq => ⟨hq.1.1.1, r2 hq.1.1.2 hq.2⟩
      · rintro ⟨s, t⟩ hq (rfl : t = 2 / 3)
        rw [gr s hq.1.1]; norm_num
    · rintro ⟨s, t⟩ hq (rfl : t = 1 / 3)
      rw [ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3), gl s hq.1]
  · simp only; split_ifs with h h'
    · exact hA.mem s hs t (r1 ht h)
    · exact hWΩ (g2 _)
    · exact hB.mem s hs _ (r2 ht (not_le.1 h').le)
  · obtain ⟨d, d1, d2⟩ := hA.src O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => ?_⟩
    have h : t ≤ 1 / 3 := (hd.trans_le (min_le_right _ _)).le
    simp only; rw [ite_eq_left h]; exact d2 s hs t (r1 ht h) (hd.trans_le (min_le_left _ _))
  · obtain ⟨d, d1, d2⟩ := hB.src O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => ?_⟩
    have h : 1 - t < 1 / 3 := hd.trans_le (min_le_right _ _)
    simp only; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact d2 s hs _ (r2 ht (by linarith)) (hd.trans_le (min_le_left _ _))
  · simp only [St]; split_ifs with h h'
    · rfl
    · exact g0 t ⟨(not_le.1 h).le, h'⟩
    · rfl
  · simp only [St]; split_ifs with h h'
    · rfl
    · exact g1' t ⟨(not_le.1 h).le, h'⟩
    · rfl

/-! ## Joining two paths -/

/--
`a` is the part of `γ` up to a time after which `γ` stays in `W`, with any parametrization of the
times
-/
def Cut (W : Set ℂ) (γ a : ℝ → ℂ) : Prop :=
  ∃ φ : ℝ → ℝ,
    ContinuousOn φ (Icc 0 (1 / 3)) ∧
      φ 0 = 0 ∧
        (∀ t ∈ Ioc (0 : ℝ) (1 / 3), φ t ∈ Ioo (0 : ℝ) 1 ∧ a t = γ (φ t)) ∧
          ∀ t ∈ Ico (φ (1 / 3)) 1, γ t ∈ W

lemma cvx {C : Set ℝ} (hC : Convex ℝ C) {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ C)
    (hy : y ∈ C) : (1 - s) * x + s * y ∈ C :=
  hC hx hy (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- change of the time at which `γ` is cut -/
lemma lh_cut (h : EHom Ω E E' γ γ) {φ ψ : ℝ → ℝ} (h1 : ContinuousOn φ (Icc 0 (1 / 3)))
    (h2 : ContinuousOn ψ (Icc 0 (1 / 3))) (h3 : φ 0 = 0) (h4 : ψ 0 = 0)
    (h5 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), φ t ∈ Ioo (0 : ℝ) 1)
    (h6 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ψ t ∈ Ioo (0 : ℝ) 1)
    (h7 : ∀ t ∈ Ico (min (φ (1 / 3)) (ψ (1 / 3))) 1, γ t ∈ W) :
    LH Ω E W fun q => γ ((1 - q.1) * φ q.2 + q.1 * ψ q.2) :=
  by
  obtain ⟨H, k1, k2, -⟩ := h
  have hγc : ContinuousOn γ (Ioo 0 1) :=
    (k1.cont.comp (g := H) (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht =>
          ⟨i0, ht⟩).congr
      fun t ht => (k2 t ht).symm
  have hm :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, (1 - s) * x + s * y ∈ Ioo (0 : ℝ) 1 :=
    fun s hs x hx y hy => cvx (convex_Ioo 0 1) hs hx hy
  have third : (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
  refine ⟨?_, fun s hs t ht => ?_, fun O hO hE => ?_, fun s hs => ?_⟩
  · refine hγc.comp ?_ fun q hq => hm _ hq.1 _ (h5 _ hq.2) _ (h6 _ hq.2)
    have g1 : ContinuousOn (fun q : ℝ × ℝ => φ q.2) (Icc 0 1 ×ˢ Ioc 0 (1 / 3)) :=
      h1.comp continuousOn_snd fun q hq => Ioc_subset_Icc_self hq.2
    have g2 : ContinuousOn (fun q : ℝ × ℝ => ψ q.2) (Icc 0 1 ×ˢ Ioc 0 (1 / 3)) :=
      h2.comp continuousOn_snd fun q hq => Ioc_subset_Icc_self hq.2
    exact ((continuousOn_const.sub continuousOn_fst).mul g1).add (continuousOn_fst.mul g2)
  · have := hm s hs _ (h5 t ht) _ (h6 t ht)
    simp only; rw [← k2 _ this]; exact k1.mem 0 i0 _ this
  · obtain ⟨d, d1, d2⟩ := k1.src O hO hE
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := ⟨le_rfl, by norm_num⟩
    obtain ⟨r1, r1p, r1'⟩ := Metric.continuousWithinAt_iff.1 (h1 0 z) d d1
    obtain ⟨r2, r2p, r2'⟩ := Metric.continuousWithinAt_iff.1 (h2 0 z) d d1
    refine ⟨min r1 r2, lt_min r1p r2p, fun s hs t ht hd => ?_⟩
    have a1 :=
      r1' (Ioc_subset_Icc_self ht) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact hd.trans_le (min_le_left _ _))
    have a2 :=
      r2' (Ioc_subset_Icc_self ht)
        (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact hd.trans_le (min_le_right _ _))
    rw [h3, Real.dist_eq, sub_zero] at a1
    rw [h4, Real.dist_eq, sub_zero] at a2
    have hx := hm s hs _ (h5 t ht) _ (h6 t ht)
    simp only; rw [← k2 _ hx]
    refine d2 0 i0 _ hx ?_
    have b1 := (abs_lt.1 a1).2; have b2 := (abs_lt.1 a2).2
    exact cvx (convex_Iio d) hs (show φ t ∈ Iio d from b1) (show ψ t ∈ Iio d from b2)
  · refine h7 _ ⟨?_, (hm s hs _ (h5 _ third) _ (h6 _ third)).2⟩
    have b1 := min_le_left (φ (1 / 3)) (ψ (1 / 3));
    have b2 := min_le_right (φ (1 / 3)) (ψ (1 / 3))
    exact
      cvx (convex_Ici _) hs (show φ (1 / 3) ∈ Ici _ from b1)
        (show ψ (1 / 3) ∈ Ici _ from b2)

/--
**Joining homotopic paths through a disk.** If `γ₁ ≃ δ₁` end at `E ⊆ W` and `γ₂ ≃ δ₂` start there,
the paths joined through `W` are homotopic, whatever the joints in `W`.
-/
theorem join_hom (hW : Surf.Cell W) (hWΩ : W ⊆ Ω) (hE : E ⊆ W)
    {γ₁ γ₂ δ₁ δ₂ a b a' b' m m' : ℝ → ℂ} (h₁ : EHom Ω E₁ E γ₁ δ₁) (h₂ : EHom Ω E E₂ γ₂ δ₂)
    (ha : Cut W γ₁ a) (hb : Cut W (AlignM.flip γ₂) b) (ha' : Cut W δ₁ a')
    (hb' : Cut W (AlignM.flip δ₂) b') (hm : Mid W (a (1 / 3)) (b (1 / 3)) m)
    (hm' : Mid W (a' (1 / 3)) (b' (1 / 3)) m') : EHom Ω E₁ E₂ (St a m b) (St a' m' b') := by
  -- the two sides in three steps
  have key :
    ∀ {E₁ : Set ℂ} {γ δ a a' : ℝ → ℂ},
      EHom Ω E₁ E γ δ →
        Cut W γ a →
          Cut W δ a' →
            ∃ A₁ A₂ A₃,
              LH Ω E₁ W A₁ ∧
                LH Ω E₁ W A₂ ∧
                  LH Ω E₁ W A₃ ∧
                    (∀ t ∈ Ioc (0 : ℝ) (1 / 3), A₁ (0, t) = a t) ∧
                      (∀ t ∈ Ioc (0 : ℝ) (1 / 3), A₁ (1, t) = A₂ (0, t)) ∧
                        (∀ t ∈ Ioc (0 : ℝ) (1 / 3), A₂ (1, t) = A₃ (0, t)) ∧
                          ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A₃ (1, t) = a' t :=
    by
    intro E₁ γ δ a a' h ⟨φ, f1, f2, f3, f4⟩ ⟨φ', f1', f2', f3', f4'⟩
    have hγ := h.refl_left
    have hδ := h.symm.refl_left
    obtain ⟨H, k1, k2, k3⟩ := h
    obtain ⟨d, d1, d2⟩ := k1.tgt W hW.isOpen hE
    set η := min (d / 2) (1 / 2) with hη
    have η0 : 0 < η := lt_min (by linarith) (by norm_num)
    have η1 : η ≤ 1 / 2 := min_le_right _ _
    have η2 : η < d := (min_le_left _ _).trans_lt (by linarith)
    set ψ : ℝ → ℝ := fun t => 3 * (1 - η) * t with hψ
    have p1 : ContinuousOn ψ (Icc 0 (1 / 3)) := by fun_prop
    have p2 : ψ 0 = 0 := by simp [hψ]
    have p3 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ψ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      by
      have h1 : 0 < 1 - η := by linarith
      constructor
      · simp only [hψ]; have := ht.1; positivity
      · simp only [hψ]; nlinarith [ht.2]
    have p4 : ψ (1 / 3) = 1 - η := by simp only [hψ]; ring
    have W1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (1 - η) 1, H (s, t) ∈ W := fun s hs t ht =>
      d2 s hs t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
    have q1 : ∀ t ∈ Ico (min (φ (1 / 3)) (ψ (1 / 3))) 1, γ t ∈ W := fun t ht =>
      by
      rcases min_le_iff.1 ht.1 with h | h
      · exact f4 t ⟨h, ht.2⟩
      · rw [p4] at h; rw [← k2 t ⟨by linarith, ht.2⟩]; exact W1 0 i0 t ⟨h, ht.2⟩
    have q2 : ∀ t ∈ Ico (min (ψ (1 / 3)) (φ' (1 / 3))) 1, δ t ∈ W := fun t ht =>
      by
      rcases min_le_iff.1 ht.1 with h | h
      · rw [p4] at h; rw [← k3 t ⟨by linarith, ht.2⟩]; exact W1 1 i1 t ⟨h, ht.2⟩
      · exact f4' t ⟨h, ht.2⟩
    refine
      ⟨_, fun q => H (q.1, ψ q.2), _, lh_cut hγ f1 p1 f2 p2 (fun t ht => (f3 t ht).1) p3 q1,
        ⟨?_, fun s hs t ht => k1.mem s hs _ (p3 t ht), fun O hO hE => ?_, fun s hs => ?_⟩,
        lh_cut hδ p1 f1' p2 f2' p3 (fun t ht => (f3' t ht).1) q2, fun t ht => ?_,
        fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact k1.cont.comp (by fun_prop) fun q hq => ⟨hq.1, p3 _ hq.2⟩
    · obtain ⟨e, e1, e2⟩ := k1.src O hO hE
      refine ⟨e / 3, by linarith, fun s hs t ht hd => e2 s hs _ (p3 t ht) ?_⟩
      simp only [hψ]; nlinarith [ht.1]
    · simp only; rw [p4]; exact W1 s hs _ ⟨le_rfl, by linarith⟩
    · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact (f3 t ht).2.symm
    · simp only [sub_self, zero_mul, zero_add, one_mul]; exact (k2 _ (p3 t ht)).symm
    · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact k3 _ (p3 t ht)
    · simp only [sub_self, zero_mul, zero_add, one_mul]; exact (f3' t ht).2.symm
  obtain ⟨A₁, A₂, A₃, x1, x2, x3, x4, x5, x6, x7⟩ := key h₁ ha ha'
  obtain ⟨B₁, B₂, B₃, y1, y2, y3, y4, y5, y6, y7⟩ := key h₂.flip hb hb'
  have third : (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
  obtain ⟨m₁, n1⟩ := exists_mid hW (x2.joint 0 i0) (y2.joint 0 i0)
  obtain ⟨m₂, n2⟩ := exists_mid hW (x3.joint 0 i0) (y3.joint 0 i0)
  have st :
    ∀ {a a' b b' m : ℝ → ℂ},
      (∀ t ∈ Ioc (0 : ℝ) (1 / 3), a t = a' t) →
        (∀ t ∈ Ioc (0 : ℝ) (1 / 3), b t = b' t) →
          ∀ t ∈ Ioo (0 : ℝ) 1, St a m b t = St a' m b' t :=
    by
    intro a a' b b' m e e' t ht
    simp only [St]; split_ifs with h h'
    · exact e t ⟨ht.1, h⟩
    · rfl
    · exact e' _ ⟨by linarith [ht.2], by linarith [not_le.1 h']⟩
  have s1 :=
    (stage hW hWΩ x1 y1 (m := m) (m' := m₁) (by rw [x4 _ third, y4 _ third]; exact hm)
          (by rw [x5 _ third, y5 _ third]; exact n1)).congr
      (st x4 y4) (st x5 y5)
  have s2 :=
    (stage hW hWΩ x2 y2 (m := m₁) (m' := m₂) n1
          (by rw [x6 _ third, y6 _ third]; exact n2)).congr
      (fun _ _ => rfl) (st x6 y6)
  have s3 :=
    (stage hW hWΩ x3 y3 (m := m₂) (m' := m') n2
          (by rw [x7 _ third, y7 _ third]; exact hm')).congr
      (fun _ _ => rfl) (st x7 y7)
  exact (s1.trans s2).trans s3

/-! ## Change of the parameter, and paths that start in the disk -/

lemma EHom.cont (h : EHom Ω E E' γ δ) : ContinuousOn γ (Ioo 0 1) :=
  by
  obtain ⟨H, k1, k2, -⟩ := h
  exact
    (k1.cont.comp (g := H) (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht =>
          ⟨i0, ht⟩).congr
      fun t ht => (k2 t ht).symm

lemma EHom.mem (h : EHom Ω E E' γ δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ∈ Ω := by
  obtain ⟨H, k1, k2, -⟩ := h; rw [← k2 t ht]; exact k1.mem 0 i0 t ht

lemma EHom.src (h : EHom Ω E E' γ δ) {O : Set ℂ} (hO : IsOpen O) (hE : E ⊆ O) :
    ∃ d > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < d → γ t ∈ O :=
  by
  obtain ⟨H, k1, k2, -⟩ := h
  obtain ⟨d, d1, d2⟩ := k1.src O hO hE;
  exact ⟨d, d1, fun t ht hd => k2 t ht ▸ d2 0 i0 t ht hd⟩

lemma EHom.tgt (h : EHom Ω E E' γ δ) {O : Set ℂ} (hO : IsOpen O) (hE : E' ⊆ O) :
    ∃ d > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < d → γ t ∈ O :=
  by
  obtain ⟨H, k1, k2, -⟩ := h
  obtain ⟨d, d1, d2⟩ := k1.tgt O hO hE;
  exact ⟨d, d1, fun t ht hd => k2 t ht ▸ d2 0 i0 t ht hd⟩

/-- a path with its ends -/
lemma EHom.of (hc : ContinuousOn γ (Ioo 0 1)) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Ω)
    (h1 : ∀ O, IsOpen O → E ⊆ O → ∃ d > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < d → γ t ∈ O)
    (h2 : ∀ O, IsOpen O → E' ⊆ O → ∃ d > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < d → γ t ∈ O) :
    EHom Ω E E' γ γ :=
  ⟨fun q => γ q.2,
    ⟨hc.comp continuousOn_snd fun q hq => hq.2, fun _ _ => hm, fun O hO hE => by
      obtain ⟨d, d1, d2⟩ := h1 O hO hE; exact ⟨d, d1, fun _ _ => d2⟩, fun O hO hE => by
      obtain ⟨d, d1, d2⟩ := h2 O hO hE; exact ⟨d, d1, fun _ _ => d2⟩⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- the image under a map that is only defined on `Ω` and respects the ends -/
lemma EHom.map {Ω' E₁' E₂' : Set ℂ} {q : ℂ → ℂ} (h : EHom Ω E₁ E₂ γ δ)
    (hq : ContinuousOn q Ω) (hm : MapsTo q Ω Ω')
    (h1 : ∀ O, IsOpen O → E₁' ⊆ O → ∃ O', IsOpen O' ∧ E₁ ⊆ O' ∧ ∀ z ∈ O' ∩ Ω, q z ∈ O)
    (h2 : ∀ O, IsOpen O → E₂' ⊆ O → ∃ O', IsOpen O' ∧ E₂ ⊆ O' ∧ ∀ z ∈ O' ∩ Ω, q z ∈ O) :
    EHom Ω' E₁' E₂' (fun t => q (γ t)) fun t => q (δ t) :=
  by
  obtain ⟨H, k1, k2, k3⟩ := h
  refine
    ⟨fun x => q (H x),
      ⟨hq.comp k1.cont fun x hx => k1.mem _ hx.1 _ hx.2, fun s hs t ht =>
        hm (k1.mem s hs t ht), fun O hO hE => ?_, fun O hO hE => ?_⟩,
      fun t ht => congrArg q (k2 t ht), fun t ht => congrArg q (k3 t ht)⟩
  · obtain ⟨O', a1, a2, a3⟩ := h1 O hO hE
    obtain ⟨d, d1, d2⟩ := k1.src O' a1 a2;
    exact ⟨d, d1, fun s hs t ht hd => a3 _ ⟨d2 s hs t ht hd, k1.mem s hs t ht⟩⟩
  · obtain ⟨O', a1, a2, a3⟩ := h2 O hO hE
    obtain ⟨d, d1, d2⟩ := k1.tgt O' a1 a2;
    exact ⟨d, d1, fun s hs t ht hd => a3 _ ⟨d2 s hs t ht hd, k1.mem s hs t ht⟩⟩

lemma EHom.reparam (h : EHom Ω E E' γ γ) {φ : ℝ → ℝ} (h1 : ContinuousOn φ (Ioo 0 1))
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1)
    (h3 : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ 3 * t ∧ 1 - φ t ≤ 3 * (1 - t)) :
    EHom Ω E E' γ fun t => γ (φ t) :=
  by
  have hm :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (1 - s) * t + s * φ t ∈ Ioo (0 : ℝ) 1 :=
    fun s hs t ht => cvx (convex_Ioo 0 1) hs ht (h2 t ht)
  refine
    ⟨fun q => γ ((1 - q.1) * q.2 + q.1 * φ q.2),
      ⟨?_, fun s hs t ht => h.mem (hm s hs t ht), fun O hO hE => ?_, fun O hO hE => ?_⟩,
      fun t ht => by simp, fun t ht => by simp⟩
  · refine h.cont.comp ?_ fun q hq => hm _ hq.1 _ hq.2
    have g1 : ContinuousOn (fun q : ℝ × ℝ => φ q.2) (Icc 0 1 ×ˢ Ioo 0 1) :=
      h1.comp continuousOn_snd fun q hq => hq.2
    exact
      ((continuousOn_const.sub continuousOn_fst).mul continuousOn_snd).add
        (continuousOn_fst.mul g1)
  · obtain ⟨d, d1, d2⟩ := h.src hO hE
    refine ⟨d / 3, by linarith, fun s hs t ht hd => d2 _ (hm s hs t ht) ?_⟩
    exact
      cvx (convex_Iio d) hs (show t ∈ Iio d by have := ht.1; simp only [mem_Iio]; linarith)
        (show φ t ∈ Iio d by have := (h3 t ht).1; simp only [mem_Iio]; linarith)
  · obtain ⟨d, d1, d2⟩ := h.tgt hO hE
    refine ⟨d / 3, by linarith, fun s hs t ht hd => d2 _ (hm s hs t ht) ?_⟩
    have :=
      cvx (convex_Ioi (1 - d)) hs
        (show t ∈ Ioi (1 - d) by have := ht.2; simp only [mem_Ioi]; linarith)
        (show φ t ∈ Ioi (1 - d) by have := (h3 t ht).2; simp only [mem_Ioi]; linarith)
    simp only [mem_Ioi] at this; linarith

/-- a map into an open disk, read in a chart -/
lemma lift_cell {X : Type*} [TopologicalSpace X] (hW : Surf.Cell W) :
    ∃ β : ℂ → ℂ,
      Continuous β ∧
        (∀ y, β y ∈ W) ∧
          ∀ (C : Set X) (b : X → ℂ),
            ContinuousOn b C →
              MapsTo b C W → ∃ g : X → ℂ, ContinuousOn g C ∧ ∀ x ∈ C, β (g x) = b x :=
  by
  classical
  obtain ⟨β, h1, rfl⟩ := hW
  refine ⟨β, h1.continuous, fun y => mem_range_self y, fun C b hb hm => ?_⟩
  have h2 : ∀ x, ∃ y, x ∈ C → β y = b x := fun x =>
    by
    by_cases hx : x ∈ C
    · obtain ⟨y, hy⟩ := hm hx; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using h2
  refine ⟨g, ?_, hg⟩
  rw [h1.toIsEmbedding.toIsInducing.continuousOn_iff]
  exact hb.congr fun x hx => hg x hx

/-- two paths in the disk `W`, on `(0, 1/3]`, without conditions at `0` -/
lemma lh_cell (hW : Surf.Cell W) (hWΩ : W ⊆ Ω) {c c' : ℝ → ℂ}
    (h1 : ContinuousOn c (Ioc 0 (1 / 3))) (h2 : ContinuousOn c' (Ioc 0 (1 / 3)))
    (h3 : MapsTo c (Ioc 0 (1 / 3)) W) (h4 : MapsTo c' (Ioc 0 (1 / 3)) W) :
    ∃ A,
      LH Ω W W A ∧
        (∀ t ∈ Ioc (0 : ℝ) (1 / 3), A (0, t) = c t) ∧
          ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A (1, t) = c' t :=
  by
  obtain ⟨β, b1, b2, b3⟩ := lift_cell (X := ℝ) hW
  obtain ⟨g, g1, g2⟩ := b3 _ c h1 h3
  obtain ⟨g', g1', g2'⟩ := b3 _ c' h2 h4
  refine
    ⟨fun q => β (AlignM.seg2 q.1 (g q.2) (g' q.2)),
      ⟨?_, fun _ _ _ _ => hWΩ (b2 _), fun O hO hE =>
        ⟨1, one_pos, fun _ _ _ _ _ => hE (b2 _)⟩, fun _ _ => b2 _⟩,
      fun t ht => ?_, fun t ht => ?_⟩
  · exact
      b1.comp_continuousOn
        (AlignM.seg2_cont continuousOn_fst (g1.comp continuousOn_snd fun q hq => hq.2)
          (g1'.comp continuousOn_snd fun q hq => hq.2))
  · simp only [AlignM.seg2]; rw [← g2 t ht]; congr 1; simp
  · simp only [AlignM.seg2]; rw [← g2' t ht]; congr 1; simp

lemma third : (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := by constructor <;> norm_num

lemma St_congr {a a' b b' m : ℝ → ℂ} (e : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), a t = a' t)
    (e' : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), b t = b' t) :
    ∀ t ∈ Ioo (0 : ℝ) 1, St a m b t = St a' m b' t :=
  by
  intro t ht
  simp only [St]; split_ifs with h h'
  · exact e t ⟨ht.1, h⟩
  · rfl
  · exact e' _ ⟨by linarith [ht.2], by linarith [not_le.1 h']⟩

/-- **A path that starts in the disk may start anywhere in it.** -/
theorem restart (hW : Surf.Cell W) (hWΩ : W ⊆ Ω) {c m b : ℝ → ℂ} (h : EHom Ω W E₂ γ γ)
    (hc : ContinuousOn c (Ioc 0 (1 / 3))) (hcW : MapsTo c (Ioc 0 (1 / 3)) W)
    (hb : Cut W (AlignM.flip γ) b) (hm : Mid W (c (1 / 3)) (b (1 / 3)) m) :
    EHom Ω W E₂ (St c m b) γ :=
  by
  obtain ⟨d, d1, d2⟩ := h.src hW.isOpen subset_rfl
  set η := min (d / 2) (1 / 2) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : η ≤ 1 / 2 := min_le_right _ _
  have η2 : η < d := (min_le_left _ _).trans_lt (by linarith)
  have hγW : ∀ t ∈ Ioc 0 η, γ t ∈ W := fun t ht =>
    d2 t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
  obtain ⟨φ, f1, f2, f3, f4⟩ := hb
  set ψ : ℝ → ℝ := fun t => 3 * (1 - η) * t with hψ
  have h0 : 0 < 1 - η := by linarith
  have p3 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ψ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    by
    constructor
    · simp only [hψ]; have := ht.1; positivity
    · simp only [hψ]; nlinarith [ht.2]
  have p4 : ψ (1 / 3) = 1 - η := by simp only [hψ]; ring
  let Φ : ℝ → ℝ := fun u => if u ≤ 2 / 3 then 3 / 2 * η * u else 1 - ψ (1 - u)
  have e1 : ∀ {u : ℝ}, u ≤ 2 / 3 → Φ u = 3 / 2 * η * u := fun h => ite_eq_left h
  have e2 : ∀ {u : ℝ}, 2 / 3 < u → Φ u = 1 - ψ (1 - u) := fun h => ite_eq_right (not_le.2 h)
  have Φc : Continuous Φ :=
    by
    refine
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun u hu => ?_
    have hu : u = 2 / 3 := hu
    rw [hu]; simp only [hψ]; ring
  have b1 : ∀ u ∈ Ioc (0 : ℝ) (2 / 3), Φ u ∈ Ioc 0 η := fun u hu => by
    rw [e1 hu.2]
    exact ⟨by have := hu.1; positivity, by nlinarith [hu.2]⟩
  have b2 :
    ∀ u ∈ Ioo (0 : ℝ) 1, Φ u ∈ Ioo (0 : ℝ) 1 ∧ Φ u ≤ 3 * u ∧ 1 - Φ u ≤ 3 * (1 - u) :=
    fun u hu => by
    rcases le_or_gt u (2 / 3) with h' | h'
    · have := b1 u ⟨hu.1, h'⟩
      refine ⟨⟨this.1, by linarith [this.2]⟩, ?_, by linarith [this.1]⟩
      rw [e1 h']; nlinarith [hu.1]
    · have h3 := p3 (1 - u) ⟨by linarith [hu.2], by linarith⟩
      rw [e2 h']; refine ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, by linarith [h3.1], ?_⟩
      simp only [hψ]; nlinarith [hu.2]
  have s1 := h.reparam Φc.continuousOn (fun u hu => (b2 u hu).1) fun u hu => (b2 u hu).2
  have cγ : ContinuousOn (fun u => γ (Φ u)) (Ioc 0 (2 / 3)) :=
    h.cont.comp Φc.continuousOn fun u hu => (b2 u ⟨hu.1, by linarith [hu.2]⟩).1
  obtain ⟨A, a1, a2, a3⟩ :=
    lh_cell (Ω := Ω) hW hWΩ (cγ.mono fun u hu => ⟨hu.1, by linarith [hu.2]⟩) hc
      (fun u hu => hγW _ (b1 u ⟨hu.1, by linarith [hu.2]⟩)) hcW
  have B :=
    lh_cut (W := W) h.flip (φ := ψ) (ψ := φ) (by fun_prop) f1 (by simp [hψ]) f2 p3
      (fun t ht => (f3 t ht).1) fun t ht =>
      by
      rcases min_le_iff.1 ht.1 with h' | h'
      · rw [p4] at h'; exact hγW _ ⟨by linarith [ht.2], by linarith⟩
      · exact f4 t ⟨h', ht.2⟩
  have s2 :=
    stage hW hWΩ a1 B (m := fun u => γ (Φ u)) (m' := m)
      ⟨cγ.mono fun u hu => ⟨by linarith [hu.1], hu.2⟩, fun u hu =>
        hγW _ (b1 u ⟨by linarith [hu.1], hu.2⟩), (a2 _ third).symm, by
        simp only [sub_zero, one_mul, zero_mul, add_zero, AlignM.flip]; rw [p4, e1 le_rfl];
        congr 1; ring⟩
      (by rw [a3 _ third]; simp only [sub_self, zero_mul, zero_add, one_mul]; rw [← (f3 _
          third).2]; exact hm)
  refine (s1.trans (s2.congr (fun u hu => ?_) (St_congr a3 fun t ht => ?_))).symm
  · simp only [St]; split_ifs with h1 h2
    · exact a2 u ⟨hu.1, h1⟩
    · rfl
    · simp only [sub_zero, one_mul, zero_mul, add_zero, AlignM.flip]; rw [e2 (not_le.1 h2)]
  · simp only [sub_self, zero_mul, zero_add, one_mul]; exact (f3 t ht).2.symm

/-- the first part of a path up to a time close to the end, linearly -/
lemma exists_cut (hW : IsOpen W) (h : EHom Ω E₁ E₂ γ δ) (hE : E₂ ⊆ W) : ∃ a, Cut W γ a :=
  by
  obtain ⟨d, d1, d2⟩ := h.tgt hW hE
  set η := min (d / 2) (1 / 2) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : η ≤ 1 / 2 := min_le_right _ _
  have η2 : η < d := (min_le_left _ _).trans_lt (by linarith)
  have h0 : 0 < 1 - η := by linarith
  refine
    ⟨fun t => γ (3 * (1 - η) * t), fun t => 3 * (1 - η) * t, by fun_prop, by simp,
      fun t ht => ⟨⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩, rfl⟩, fun t ht => ?_⟩
  have h1 : 1 - η ≤ t := by have := ht.1; linarith
  exact d2 t ⟨by linarith, ht.2⟩ (by linarith)

lemma Cut.end_mem {a : ℝ → ℂ} (h : Cut W γ a) : a (1 / 3) ∈ W := by
  obtain ⟨φ, f1, f2, f3, f4⟩ := h
  rw [(f3 _ third).2]; exact f4 _ ⟨le_rfl, (f3 _ third).1.2⟩

/--
**The concatenation of `AmpFinal`** is homotopic to the paths joined at any times and with any
joint in the disk.
-/
theorem glue_hom (hW : Surf.Cell W) (hWΩ : W ⊆ Ω) {x e y : C(I, ℂ)} (h1 : x 1 = e 0)
    (h2 : e 1 = y 0) (he : ∀ t, e t ∈ W) (hx : ∀ t, t ≠ 0 → x t ∈ Ω) (hx0 : x 0 ∈ E₁)
    (hy : ∀ t, t ≠ 1 → y t ∈ Ω) (hy1 : y 1 ∈ E₂) {γ₁ γ₂ a b m : ℝ → ℂ}
    (g1 : EHom Ω E₁ W (AlignM.op x) γ₁) (g2 : EHom Ω W E₂ (AlignM.op y) γ₂)
    (ha : Cut W γ₁ a) (hb : Cut W (AlignM.flip γ₂) b)
    (hm : Mid W (a (1 / 3)) (b (1 / 3)) m) :
    EHom Ω E₁ E₂ (AlignM.op (AmpFinal.glue x e y h1 h2)) (St a m b) := by
  -- shortening a path that lands in `W`
  have key :
    ∀ {E₁ : Set ℂ} {x : C(I, ℂ)},
      (∀ t, t ≠ 0 → x t ∈ Ω) →
        x 0 ∈ E₁ →
          x 1 ∈ W →
            ∃ A a,
              LH Ω E₁ W A ∧
                Cut W (AlignM.op x) a ∧
                  (∀ t, A (0, t) = AlignM.op x (3 * t)) ∧ ∀ t, A (1, t) = a t :=
    by
    intro E₁ x hx h0 h1
    have hc := AlignM.op_cont x
    obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hW.isOpen.preimage hc) 1 (by simpa using h1)
    set η := min (d / 2) (1 / 2) with hη
    have η0 : 0 < η := lt_min (by linarith) (by norm_num)
    have η1 : η ≤ 1 / 2 := min_le_right _ _
    have η2 : η < d := (min_le_left _ _).trans_lt (by linarith)
    have hWx : ∀ t ∈ Icc (1 - η) 1, AlignM.op x t ∈ W := fun t ht =>
      d2 (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])
    have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - η ≤ 1 - s * η ∧ 1 - s * η ≤ 1 := fun s hs =>
      ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    refine
      ⟨fun q => AlignM.op x (3 * (1 - q.1 * η) * q.2), fun t =>
        AlignM.op x (3 * (1 - η) * t),
        ⟨(hc.comp (by fun_prop)).continuousOn, fun s h' t ht => ?_, fun O hO hE => ?_,
          fun s h' => ?_⟩,
        ⟨fun t => 3 * (1 - η) * t, by fun_prop, by simp, fun t ht =>
          ⟨⟨mul_pos (mul_pos three_pos (by linarith)) ht.1, by nlinarith [ht.2]⟩, rfl⟩,
          fun t ht => hWx t ⟨by have := ht.1; linarith, ht.2.le⟩⟩,
        fun t => ?_, fun t => ?_⟩
    · have h3 := hs s h'
      have h4 : 0 < 3 * (1 - s * η) * t := mul_pos (mul_pos three_pos (by linarith)) ht.1
      simp only; rw [AlignM.op_of ⟨h4.le, by nlinarith [ht.2]⟩]
      exact hx _ fun h => h4.ne' (congrArg Subtype.val h)
    · obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 (hE (by simpa using h0))
      refine ⟨d / 3, by linarith, fun s h' t ht hd => d2 ?_⟩
      have h3 := hs s h'
      have h4 : 0 < 3 * (1 - s * η) * t := mul_pos (mul_pos three_pos (by linarith)) ht.1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h4]; nlinarith [ht.1]
    · have h3 := hs s h'
      exact hWx _ ⟨by linarith, by linarith⟩
    · simp
    · simp
  obtain ⟨A, a', a1, a2, a3, a4⟩ := key hx hx0 (h1 ▸ he 0)
  obtain ⟨B, b', b1, b2, b3, b4⟩ :=
    key (E₁ := E₂) (x := AmpFinal.revp y)
      (fun t ht =>
        hy _ fun h => ht (by have := congrArg unitInterval.symm h; simpa using this))
      (by simpa using hy1) (by have := he 1; rw [h2] at this; simpa using this)
  have b2' : Cut W (AlignM.flip (AlignM.op y)) b' :=
    by
    obtain ⟨φ, f1, f2, f3, f4⟩ := b2
    refine
      ⟨φ, f1, f2, fun t ht =>
        ⟨(f3 t ht).1,
          (f3 t ht).2.trans (AlignM.op_revp y ⟨(f3 t ht).1.1.le, (f3 t ht).1.2.le⟩)⟩,
        fun t ht => ?_⟩
    have h0 := (f3 _ third).1.1
    rw [← AlignM.op_revp y ⟨by linarith [ht.1], ht.2.le⟩]; exact f4 t ht
  obtain ⟨m', hm'⟩ := exists_mid hW a2.end_mem b2.end_mem
  have ev :
    ∀ {t : ℝ}, AlignM.op (AmpFinal.revp y) t = AlignM.op y (1 - t) ∨ t ∉ Icc (0 : ℝ) 1 :=
    fun {t} => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact Or.inl (AlignM.op_revp y ht)
    · exact Or.inr ht
  have s1 :=
    stage hW hWΩ a1 b1 (m := fun t => AlignM.op e (3 * t - 1)) (m' := m')
      ⟨((AlignM.op_cont e).comp (by fun_prop)).continuousOn, fun t _ => he _,
        by rw [a3]; norm_num [h1], by rw [b3]; norm_num [h2]⟩
      (by rw [a4, b4]; exact hm')
  refine
    (s1.congr (fun t ht => ?_) (St_congr (fun t _ => a4 t) fun t _ => b4 t)).trans
      (join_hom hW hWΩ subset_rfl g1 g2 a2 b2' ha hb hm' hm)
  rw [AlignM.op_of ⟨ht.1.le, ht.2.le⟩]
  change _ = AmpFinal.g3 x e y (3 * t - 1)
  simp only [St, AmpFinal.g3]
  by_cases h : t ≤ 1 / 3
  · rw [ite_eq_left h, ite_eq_left (by linarith), a3, show 3 * t - 1 + 1 = 3 * t by ring];
    rfl
  · by_cases h' : t ≤ 2 / 3
    · rw [ite_eq_right h, ite_eq_left h', ite_eq_right (by linarith),
        ite_eq_left (by linarith)];
      rfl
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right (by linarith),
        ite_eq_right (by linarith), b3,
        ev.resolve_right (not_not.2 ⟨by linarith [ht.2], by linarith⟩),
        show 1 - 3 * (1 - t) = 3 * t - 1 - 1 by ring];
      rfl

end MLC.AlignCut
