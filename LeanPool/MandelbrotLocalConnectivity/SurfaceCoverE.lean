/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverD

/-! ## 11. Translations -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Walks (vis met hit Trace mem_met met_mono card_met_zero card_met_succ_le hit_le hit_pos
  card_hit hit_new hit_lt_hit)

variable {X : Type} [TopologicalSpace X] [T2Space X] {Isl : Type} {A : Arch X Isl} {Λ : Type}

/-- A symmetry of a surface with islands. -/
structure Sym (A : Arch X Isl) (σ : X ≃ₜ X) (τ : Isl ≃ Isl) : Prop where
  isle : ∀ I x, σ x ∈ A.isle (τ I) ↔ x ∈ A.isle I
  intr : ∀ I x, σ x ∈ A.intr (τ I) ↔ x ∈ A.intr I
  W : ∀ x, σ x ∈ A.W ↔ x ∈ A.W

namespace Sym
variable {σ : X ≃ₜ X} {τ : Isl ≃ Isl} (Y : Sym A σ τ)
include Y

omit [T2Space X] in
lemma image_S (T : Set Isl) : σ '' A.S T = A.S (τ '' T) := by
  ext x; obtain ⟨x, rfl⟩ := σ.surjective x
  rw [σ.injective.mem_set_image, A.mem_S, A.mem_S, Y.W]
  refine and_congr_right fun _ => ⟨fun h I hI => ?_, fun h I hI => ?_⟩
  · obtain ⟨I, rfl⟩ := τ.surjective I
    rw [Y.intr]; exact h I fun h' => hI ⟨I, h', rfl⟩
  · rw [← Y.intr]; exact h _ fun ⟨J, hJ, e⟩ => hI (τ.injective e ▸ hJ)

omit [T2Space X] in
lemma rct {T : Set Isl} {bas rof : Set X} {a b : unitInterval → X}
    {Φ : unitInterval × unitInterval → X} (P : Rct (A.S T) bas rof a b Φ) :
    Rct (A.S (τ '' T)) (σ '' bas) (σ '' rof) (σ ∘ a) (σ ∘ b) (σ ∘ Φ)
    where
  cont := σ.continuous.comp P.cont
  inj := σ.injective.comp P.inj
  sub z := Y.image_S T ▸ ⟨_, P.sub z, rfl⟩
  left y := congrArg σ (P.left y)
  right y := congrArg σ (P.right y)
  base := by rw [← P.base, image_image]; rfl
  roof := by rw [← P.roof, image_image]; rfl
  opn := by rw [image_comp]; exact σ.isOpenMap _ P.opn
  rel := by
    obtain ⟨O, hO, h⟩ := P.rel
    exact
      ⟨σ '' O, σ.isOpenMap _ hO, by rw [image_comp, h, image_inter σ.injective, Y.image_S]⟩

omit [T2Space X] in
lemma isle_image {B : Set X} {I : Isl} (h : B ⊆ A.isle I) : σ '' B ⊆ A.isle (τ I) := by
  rintro _ ⟨x, hx, rfl⟩; exact (Y.isle I x).2 (h hx)

omit [T2Space X] in
lemma big {k : ℕ} {R : Isl} {I : ℕ → Isl} {bas : Set X} {rof : ℕ → Set X}
    {a b : ℕ → unitInterval → X} {Φ : ℕ → unitInterval × unitInterval → X}
    (B : Big A k R I bas rof a b Φ) :
    Big A k (τ R) (fun j => τ (I j)) (σ '' bas) (fun j => σ '' rof j) (fun j => σ ∘ a j)
      (fun j => σ ∘ b j) (fun j => σ ∘ Φ j)
    where
  rct j h1
    h2 := by
    have := Y.rct (B.rct j h1 h2)
    convert this using 2
    ext J; constructor
    · rintro ⟨i, h3, h4, rfl⟩; exact ⟨_, ⟨i, h3, h4, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, h3, h4, rfl⟩, rfl⟩; exact ⟨i, h3, h4, rfl⟩
  bas_sub := Y.isle_image B.bas_sub
  rof_sub j h1 h2 := Y.isle_image (B.rof_sub j h1 h2)
  ne j h1 h2 h := B.ne j h1 h2 (τ.injective h)
  inj i j h1 h2 h3 h := B.inj i j h1 h2 h3 (τ.injective h)

omit [T2Space X] in
lemma wk {v : ℕ → Option Isl} {M : ℕ} {γ : ℝ → X} {c d : ℕ → ℝ} (w : Wk A v M γ c d) :
    Wk A (fun n => (v n).map τ) M (σ ∘ γ) c d
    where
  pos := w.pos
  lt := w.lt
  le := w.le
  mem_c n
    hn := by obtain ⟨J, h1, h2⟩ := w.mem_c n hn; exact ⟨τ J, by simp [h1], (Y.isle _ _).2 h2⟩
  mem_d n
    hn := by
      obtain ⟨J, h1, h2⟩ := w.mem_d n hn
      exact ⟨τ J, by simp [h1], (Y.isle _ _).2 h2⟩
  free n hn y hy J
    h := by obtain ⟨J, rfl⟩ := τ.surjective J; exact w.free n hn y hy J ((Y.isle _ _).1 h)
  pass n hn y hy J
    h := by
    obtain ⟨J, rfl⟩ := τ.surjective J
    have := w.pass n hn y hy J ((Y.isle _ _).1 h)
    simp [this]
  cont := σ.continuous.comp_continuousOn w.cont
  mem_W y hy := (Y.W _).2 (w.mem_W y hy)
  noret y hy J h
    h0 := by
    obtain ⟨J, rfl⟩ := τ.surjective J
    obtain ⟨J', h1, h2⟩ := Option.map_eq_some_iff.1 h0
    exact w.noret y hy J ((Y.isle _ _).1 h) (τ.injective h2 ▸ h1)

end Sym

/-! ## 12. A path one of whose segments lies in the little rectangle of a bundle -/

/-- The two rectangles of a bundle at its `k`-th hit. -/
structure Bdl (A : Arch X Isl) (k : ℕ) (R : Isl) (I : ℕ → Isl) (bas : Set X)
    (rof : ℕ → Set X) (a b : ℕ → unitInterval → X) (Φ : ℕ → unitInterval × unitInterval → X)
    (R' : Isl) (bas' : Set X) (a' b' : unitInterval → X)
    (Ψ : unitInterval × unitInterval → X) : Prop where
  big : Big A k R I bas rof a b Φ
  lit : Rct (A.S ∅) bas' (rof k) a' b' Ψ
  bas'_sub : bas' ⊆ A.isle R'
  ne : R' ≠ I k
  a0 : a' 0 ∈ A.isle R'
  a1 : a' 1 ∈ A.isle (I k)
  sids : sid a' b' ⊆ sid (a k) (b k)

omit [T2Space X] in
lemma Sym.bdl {σ : X ≃ₜ X} {τ : Isl ≃ Isl} (Y : Sym A σ τ) {k : ℕ} {R : Isl} {I : ℕ → Isl}
    {bas : Set X} {rof : ℕ → Set X} {a b : ℕ → unitInterval → X}
    {Φ : ℕ → unitInterval × unitInterval → X} {R' : Isl} {bas' : Set X}
    {a' b' : unitInterval → X} {Ψ : unitInterval × unitInterval → X}
    (B : Bdl A k R I bas rof a b Φ R' bas' a' b' Ψ) :
    Bdl A k (τ R) (fun j => τ (I j)) (σ '' bas) (fun j => σ '' rof j) (fun j => σ ∘ a j)
      (fun j => σ ∘ b j) (fun j => σ ∘ Φ j) (τ R') (σ '' bas') (σ ∘ a') (σ ∘ b') (σ ∘ Ψ)
    where
  big := Y.big B.big
  lit := by have := Y.rct B.lit; rwa [image_empty] at this
  bas'_sub := Y.isle_image B.bas'_sub
  ne h := B.ne (τ.injective h)
  a0 := (Y.isle _ _).2 B.a0
  a1 := (Y.isle _ _).2 B.a1
  sids :=
    by
    have h : ∀ e f : unitInterval → X, sid (σ ∘ e) (σ ∘ f) = σ '' sid e f := fun e f => by
      rw [sid, sid, image_union, range_comp, range_comp]
    rw [h, h]; exact image_mono B.sids

/--
**Half of the proof of Lemma 3.9**: a path whose last segment lies in the little rectangle, and
which is disjoint from the sides of the bundle.
-/
theorem Bdl.half {k : ℕ} {R : Isl} {I : ℕ → Isl} {bas : Set X} {rof : ℕ → Set X}
    {a b : ℕ → unitInterval → X} {Φ : ℕ → unitInterval × unitInterval → X} {R' : Isl}
    {bas' : Set X} {a' b' : unitInterval → X} {Ψ : unitInterval × unitInterval → X}
    (B : Bdl A k R I bas rof a b Φ R' bas' a' b' Ψ) (hk : 1 ≤ k) {v : ℕ → Option Isl}
    {γ : ℝ → X} {c d : ℕ → ℝ} (w : Wk A v (hit v k) γ c d) (hh : ∃ n, k + 1 ≤ #(met v n))
    (hs : ∀ j, 1 ≤ j → j ≤ k → ∀ y ∈ Icc (c 0) (d (hit v k - 1)), γ y ∉ sid (a j) (b j))
    (hin : range (cut γ (c (hit v k - 1)) (d (hit v k - 1))) ⊆ Hf Ψ) :
    (Hom (A.S ∅) (A.isle R') (A.isle (I k)) (cut γ (c (hit v k - 1)) (d (hit v k - 1))) a' ∨
        Hom (A.S ∅) (A.isle R') (A.isle (I k))
          (cut γ (c (hit v k - 1)) (d (hit v k - 1)) ∘ unitInterval.symm) a') ∧
      (v (hit v k) = some (I k) → Trace v (some R) (fun j => some (I j)) k) :=
  by
  set M := hit v k
  set δ := cut γ (c (M - 1)) (d (M - 1))
  have hM : M - 1 < M := by have := w.pos; omega
  have hlt := w.lt _ hM
  have hδ : Continuous δ := cut_cont hlt.le (w.cont.mono (w.sub_last hM))
  have hrs := B.big.rof_sub k hk le_rfl
  obtain ⟨J, h1, h2⟩ := w.mem_c _ hM
  obtain ⟨J', h3, h4⟩ := w.at_d w.pos le_rfl
  have hJ : J ≠ J' := fun e => hit_ne hk hh hM (by rw [h1, e]; exact h3.symm)
  have h5 : ∀ s, δ s ∈ Hf Ψ := fun s => hin ⟨s, rfl⟩
  have key : ∀ {s J}, δ s ∈ A.isle J → (δ s ∈ bas' ∧ J = R') ∨ (δ s ∈ rof k ∧ J = I k) :=
    fun {s J} hJ => by
    rcases B.lit.hf_cases (h5 s) with h | h | h
    · exact .inl ⟨h, A.disj _ _ _ hJ (B.bas'_sub h)⟩
    · exact .inr ⟨h, A.disj _ _ _ hJ (hrs h)⟩
    · exact absurd (A.op_isle B.lit h hJ) (by simp)
  have e0 : δ 0 ∈ A.isle J := by simpa [δ] using h2
  have e1 : δ 1 ∈ A.isle J' := by simpa [δ] using h4
  constructor
  · rcases key e0 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases key e1 with ⟨k3, k4⟩ | ⟨k3, k4⟩
    · exact absurd (k2.trans k4.symm) hJ
    · exact
        .inl (B.lit.hom hδ (fun y => Rct.hf_range (h5 y)) k1 k3 B.bas'_sub hrs B.a0 B.a1)
    · exact
        .inr
          (B.lit.hom (hδ.comp (by fun_prop)) (fun y => Rct.hf_range (h5 _))
            (by simpa using k3) (by simpa using k1) B.bas'_sub hrs B.a0 B.a1)
    · exact absurd (k2.trans k4.symm) hJ
  · intro hI
    rw [h3] at hI
    have h6 := Option.some.inj hI
    refine B.big.trace hk w hs ?_ (fun n hn => ?_) rfl
    · rcases key e1 with ⟨-, k4⟩ | ⟨k3, -⟩
      · exact absurd (k4.symm.trans h6) B.ne
      · simpa [δ] using k3
    · rw [← h6, ← h3]; exact hit_ne hk hh hn

namespace Sys
variable {Z : Sys A Λ} {B : Rim A} [SecondCountableTopology X]

/-- starting points on one circle -/
def Same (Z : Sys A Λ) (B : Rim A) (g g' : Λ) : Prop :=
  ∃ I,
    ∃ κ : B.Cir I,
      ∃ s ∈ Ico (0 : ℝ) 1,
        ∃ s' ∈ Ico (0 : ℝ) 1, Z.st g = (B.ring I κ).c s ∧ Z.st g' = (B.ring I κ).c s'

omit [T2Space X] [SecondCountableTopology X] in
lemma PRel.same {j : ℕ} {g g' : Λ} (h : Z.PRel B j g g') : Z.Same B g g' := by
  obtain ⟨-, -, -, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨⟨u, hu, eu⟩, -⟩, ⟨v, hv, ev⟩, -⟩ := Hom.ends H
  rw [pre_zero] at eu ev
  exact ⟨R, κ, u, Ioo_subset_Ico_self hu, v, Ioo_subset_Ico_self hv, eu.symm, ev.symm⟩

omit [T2Space X] [SecondCountableTopology X] in
/-- a path that starts between `g` and `g'` starts on the base -/
lemma PRel.bas_mem {j : ℕ} {g g' f : Λ} (h : Z.PRel B j g g') (hs : Z.Same B g f)
    (h1 : Z.coord B g < Z.coord B f) (h2 : Z.coord B f < Z.coord B g') :
    Z.st f ∈ Z.bas B g g' :=
  by
  obtain ⟨-, -, -, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨⟨u, hu, eu⟩, -⟩, ⟨v, hv, ev⟩, -⟩ := Hom.ends H
  rw [pre_zero] at eu ev
  obtain ⟨I', κ₁, s, hs, s', hs', e1, e2⟩ := hs
  rw [Z.bas_eq B hu hv eu.symm ev.symm]
  rw [Z.coord_eq B (Ioo_subset_Ico_self hu) eu.symm, Z.coord_eq B hs' e2] at h1
  rw [Z.coord_eq B hs' e2, Z.coord_eq B (Ioo_subset_Ico_self hv) ev.symm] at h2
  obtain rfl : R = I' := A.disj _ _ _ (B.sub R κ u) (by rw [eu, e1]; exact B.sub _ _ _)
  obtain rfl := B.uniq _ κ κ₁ _ _ (eu.trans e1)
  rw [e2, uIoo_of_lt (h1.trans h2)]
  exact ⟨s', ⟨h1, h2⟩, rfl⟩

omit [SecondCountableTopology X] in
/--
**A path between two paths of a bundle runs in the big and in the little rectangle.**
-/
theorem between {j : ℕ} (hj : 1 ≤ j) {g g' f : Λ} (h : Z.PRel B j g g')
    (hf : Z.Hits f j) (h0 : Z.v f (Z.M f j) = Z.v g (Z.M g j))
    (hs : Z.Same B g f) (h1 : Z.coord B g < Z.coord B f)
    (h2 : Z.coord B f < Z.coord B g') {Φ : unitInterval × unitInterval → X}
    (P :
      Rct (A.S (Z.bef g j)) (Z.bas B g g') (Z.rof B j g g') (Z.pre g j)
        (Z.pre g' j) Φ) :
    (∀ y ∈ Icc (Z.c f 0) (Z.d f (Z.M f j - 1)), Z.γ f y ∈ Hf Φ) ∧
      Z.st f ∈ Z.bas B g g' ∧ Z.en f j ∈ Z.rof B j g g' :=
  by
  have hst := h.bas_mem hs h1 h2
  have hgf : g ≠ f := by rintro rfl; exact lt_irrefl _ h1
  have hgf' : g' ≠ f := by rintro rfl; exact lt_irrefl _ h2
  have k1 := h.1; have k2 := h.2.1
  obtain ⟨-, -, -, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
  rw [pre_zero] at e1 e3; rw [pre_one] at e2 e4
  obtain ⟨-, v0, vM, hRI⟩ := k1.arc_pre hj e1 e2
  obtain ⟨u, hu, eu⟩ := e1; obtain ⟨v, hv, ev⟩ := e3;
  obtain ⟨u', hu', eu'⟩ := e2; obtain ⟨v', hv', ev'⟩ := e4
  have w := hf.wk hj
  have hbs : Z.bas B g g' ⊆ A.isle R := by
    rw [Z.bas_eq B hu hv eu.symm ev.symm]; rintro _ ⟨s, -, rfl⟩;
    exact B.sub _ _ _
  have hrs : Z.rof B j g g' ⊆ A.isle I := by
    rw [Z.rof_eq B hu' hv' eu'.symm ev'.symm];
    rintro _ ⟨s, -, rfl⟩; exact B.sub _ _ _
  have hIT : I ∉ Z.bef g j := by
    rintro ⟨i, h4, h5, h6⟩
    exact hit_ne hj k1.ex (hit_lt_hit h5 k1.ex) (h6.trans vM.symm)
  have hen : Z.γ f (Z.d f (Z.M f j - 1)) ∈ A.isle I :=
    by
    obtain ⟨J, h3, h4⟩ := w.at_d w.pos le_rfl
    rw [h0, vM] at h3; exact Option.some.inj h3 ▸ h4
  have :=
    inside P hbs hrs hIT hRI w (fun y hy => ?_) hst hen
      (fun n hn => by rw [← vM, ← h0]; exact hit_ne hj hf.ex hn)
  · refine ⟨fun y hy => ?_, hst, this.2⟩
    rcases hy.1.eq_or_lt with h5 | h5
    · rw [← h5]; exact P.bas_hf hst
    rcases hy.2.eq_or_lt with h6 | h6
    · rw [h6]; exact P.rof_hf this.2
    · exact Rct.op_hf (this.1 y ⟨h5, h6⟩)
  · rintro (h | h)
    · obtain ⟨y', hy', e⟩ := cut_range (k1.wk hj).c0_lt.le h
      exact ne_pt hgf hj hj k1 hf hy' hy e
    · obtain ⟨y', hy', e⟩ := cut_range (k2.wk hj).c0_lt.le h
      exact ne_pt hgf' hj hj k2 hf hy' hy e

omit [SecondCountableTopology X] in
/-- a terminal segment that ends on the roof of the little rectangle runs in it -/
theorem term_in {j : ℕ} (hj : 1 ≤ j) {g g' f : Λ} (k1 : Z.Hits g j) (k2 : Z.Hits g' j)
    (hf : Z.Hits f j) (hgf : g ≠ f) (hgf' : g' ≠ f) {bas' rof : Set X}
    {a b : unitInterval → X} {Ψ : unitInterval × unitInterval → X}
    (P : Rct (A.S ∅) bas' rof a b Ψ)
    (hab : (a = Z.term g j ∧ b = Z.term g' j) ∨ (a = Z.term g' j ∧ b = Z.term g j))
    (hen : Z.en f j ∈ rof) (hfS : ∀ s, Z.term f j s ∈ A.S ∅) : range (Z.term f j) ⊆ Hf Ψ :=
  by
  have w := hf.wk hj
  obtain ⟨hlt, hsub⟩ := hf.last hj
  refine
    P.stay' (isPreconnected_range (cut_cont hlt.le (w.cont.mono hsub)))
      (by rintro _ ⟨s, rfl⟩; exact hfS s) ?_
      ⟨_, ⟨1, rfl⟩, P.rof_hf (by rw [Z.term_one]; exact hen)⟩
  have h1 : ∀ {ℓ}, ℓ ≠ f → Z.Hits ℓ j → ∀ x ∈ range (Z.term f j), x ∉ range (Z.term ℓ j) :=
    fun {ℓ} hℓ h x hx hx' =>
    disjoint_left.1 (range_disj hℓ hj hj h hf (h.last hj).1.le hlt.le (h.last hj).2 hsub)
      hx' hx
  rintro x hx (h | h)
  · rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h1 hgf k1 x hx h, h1 hgf' k2 x hx h]
  · rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [h1 hgf' k2 x hx h, h1 hgf k1 x hx h]

omit [T2Space X] [SecondCountableTopology X] in
/-- the terminal segment runs in `Σ°` -/
lemma Hits.term_S {f : Λ} {j : ℕ} (hj : 1 ≤ j) (hf : Z.Hits f j) (s : unitInterval) :
    Z.term f j s ∈ A.S ∅ := by
  have w := hf.wk hj
  obtain ⟨hlt, hsub⟩ := hf.last hj
  have hc : Continuous (Z.term f j) := cut_cont hlt.le (w.cont.mono hsub)
  have h1 : ∀ s ∈ Ioo (0 : unitInterval) 1, ∀ J, Z.term f j s ∉ A.isle J := fun s hs J =>
    w.free_last (cut_mem' hlt hs) J
  refine A.mem_S.2 ⟨w.mem_W _ (hsub (cut_mem hlt.le s)), fun J _ hJ => ?_⟩
  have h2 : s ∈ closure (Ioo (0 : unitInterval) 1) := by
    rw [closure_Ioo (by exact zero_ne_one)]; exact ⟨s.property.1, s.property.2⟩
  obtain ⟨s', h3, h4⟩ := mem_closure_iff.1 h2 _ ((A.io J).preimage hc) hJ
  exact h1 s' h4 J (A.sub J h3)

/--
the bundle of `g₁`, `g₂` has its two rectangles, and a path between them runs in the little one
-/
theorem exists_bdl (hF : RectFact) (hX : Uz.PlaneCov X) {k : ℕ} (hk : 1 ≤ k) {f g₁ g₂ : Λ}
    (hP : ∀ j, 1 ≤ j → j ≤ k → Z.PRel B j g₁ g₂) (hL : Z.LRel B k g₁ g₂) (hf : Z.Hits f k)
    (hfv : Z.v f (Z.M f k) = Z.v g₁ (Z.M g₁ k)) (hs : Z.Same B g₁ f)
    (h1 : Z.coord B g₁ < Z.coord B f) (h2 : Z.coord B f < Z.coord B g₂) :
    ∃ R I Φ R' bas' a' b' Ψ,
      Bdl A k R I (Z.bas B g₁ g₂) (fun j => Z.rof B j g₁ g₂) (Z.pre g₁) (Z.pre g₂) Φ R' bas'
          a' b' Ψ ∧
        Z.v g₁ 0 = some R ∧
          (∀ j, 1 ≤ j → j ≤ k → Z.v g₁ (Z.M g₁ j) = some (I j)) ∧
            (a' = Z.term g₁ k ∨ a' = Z.term g₂ k) ∧
              (b' = Z.term g₁ k ∨ b' = Z.term g₂ k) ∧ range (Z.term f k) ⊆ Hf Ψ :=
  by
  have h12 : Z.coord B g₁ < Z.coord B g₂ := h1.trans h2
  have hne : g₁ ≠ g₂ := by rintro rfl; exact lt_irrefl _ h12
  have hgf : g₁ ≠ f := by rintro rfl; exact lt_irrefl _ h1
  have hgf' : g₂ ≠ f := by rintro rfl; exact lt_irrefl _ h2
  have hH := (hP k hk le_rfl).1
  have hH' := (hP k hk le_rfl).2.1
  obtain ⟨R, hR⟩ : ∃ R, Z.v g₁ 0 = some R := by
    obtain ⟨J, h, -⟩ := (hH.wk hk).mem_c 0 (hH.wk hk).pos; exact ⟨J, h⟩
  have hI : ∀ j, ∃ I, 1 ≤ j → j ≤ k → Z.v g₁ (Z.M g₁ j) = some I := fun j =>
    by
    by_cases h : 1 ≤ j ∧ j ≤ k
    · have w := (hH.mono h.2).wk h.1
      obtain ⟨J, h3, -⟩ := w.at_d w.pos le_rfl; exact ⟨J, fun _ _ => h3⟩
    · exact ⟨R, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose I hI using hI
  have hbef : ∀ j ≤ k, Z.bef g₁ j = {J | ∃ i, 1 ≤ i ∧ i < j ∧ J = I i} := fun j hj =>
    by
    ext J; constructor
    · rintro ⟨i, h3, h4, h5⟩;
      exact ⟨i, h3, h4, Option.some.inj (h5.symm.trans (hI i h3 (by omega)))⟩
    · rintro ⟨i, h3, h4, rfl⟩; exact ⟨i, h3, h4, hI i h3 (by omega)⟩
  have hΦ :
    ∀ j,
      ∃ Φ,
        1 ≤ j →
          j ≤ k →
            Rct (A.S (Z.bef g₁ j)) (Z.bas B g₁ g₂) (Z.rof B j g₁ g₂) (Z.pre g₁ j)
              (Z.pre g₂ j) Φ :=
    fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ k
    · obtain ⟨Φ, h3⟩ := (hP j h.1 h.2).rct hF hX h.1 h12; exact ⟨Φ, fun _ _ => h3⟩
    · exact ⟨fun _ => Z.st f, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Φ hΦ using hΦ
  have hsubs :
    ∀ j, 1 ≤ j → j ≤ k → Z.bas B g₁ g₂ ⊆ A.isle R ∧ Z.rof B j g₁ g₂ ⊆ A.isle (I j) :=
    fun j hj hjk => by
    obtain ⟨k1, -, -, R', I', κ, κ', H⟩ := hP j hj hjk
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
    rw [pre_zero] at e1 e3; rw [pre_one] at e2 e4
    obtain ⟨-, v0, vM, -⟩ := k1.arc_pre hj e1 e2
    obtain rfl := Option.some.inj (v0.symm.trans hR)
    obtain e := Option.some.inj (vM.symm.trans (hI j hj hjk))
    obtain ⟨u, hu, eu⟩ := e1; obtain ⟨v, hv, ev⟩ := e3; obtain ⟨u', hu', eu'⟩ := e2;
    obtain ⟨v', hv', ev'⟩ := e4
    rw [Z.bas_eq B hu hv eu.symm ev.symm, Z.rof_eq B hu' hv' eu'.symm ev'.symm, ← e]
    constructor <;> rintro _ ⟨s, -, rfl⟩ <;> exact B.sub _ _ _
  obtain ⟨R', I', bas', a', b', Ψ, P, k2, k3, k4, k5, k6, k7, -⟩ := hL.rct hF hX hk hne
  obtain rfl := Option.some.inj (k7.symm.trans (hI k hk le_rfl))
  obtain ⟨-, -, hen⟩ := between hk (hP k hk le_rfl) hf hfv hs h1 h2 (hΦ k hk le_rfl)
  refine
    ⟨R, I, Φ, R', bas', a', b', Ψ,
      ⟨⟨fun j hj hjk => hbef j hjk ▸ hΦ j hj hjk, (hsubs k hk le_rfl).1, fun j hj hjk =>
          (hsubs j hj hjk).2, ?_, ?_⟩,
        P, k2, k4, k6.1, k6.2, ?_⟩,
      hR, hI, k5.imp And.left And.left, k5.symm.imp And.right And.right,
      term_in hk hH hH' hf hgf hgf' P k5 hen (hf.term_S hk)⟩
  · intro j hj hjk e
    exact
      hit_ne hj (hH.mono hjk).ex (hit_pos hj (hH.mono hjk).ex)
        (hR.trans (e ▸ (hI j hj hjk).symm))
  · intro i j hi hij hjk e
    exact
      hit_ne (by omega) (hH.mono hjk).ex (hit_lt_hit hij (hH.mono hjk).ex)
        ((hI i hi (by omega)).trans (e ▸ (hI j (by omega) hjk).symm))
  · have h3 : ∀ {ℓ}, Z.Hits ℓ k → range (Z.term ℓ k) ⊆ range (Z.pre ℓ k) := fun {ℓ} h =>
      by
      have h4 := (h.last hk)
      change range (cut _ _ _) ⊆ range (cut _ _ _)
      rw [range_cut h4.1, range_cut (h.wk hk).c0_lt]; exact image_mono h4.2
    rcases k5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact union_subset_union (h3 hH) (h3 hH')
    · rw [sid, sid, union_comm]; exact union_subset_union (h3 hH) (h3 hH')

/-- the relations of a bundle -/
def Fl (Z : Sys A Λ) (B : Rim A) (k : ℕ) (f g₁ g₂ : Λ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ k → Z.PRel B j g₁ g₂) ∧
    Z.LRel B k g₁ f ∧
      Z.LRel B k g₂ f ∧
        Z.Same B g₁ f ∧ Z.coord B g₁ < Z.coord B f ∧ Z.coord B f < Z.coord B g₂

omit [T2Space X] [SecondCountableTopology X] in
lemma LRel.hom {j : ℕ} {g g' : Λ} (h : Z.LRel B j g g') :
    ∃ J J', Hom (A.S ∅) (A.isle J) (A.isle J') (Z.term g j) (Z.term g' j) :=
  by
  obtain ⟨-, -, R, I, κ, κ', H⟩ := h
  exact ⟨R, I, H.mono subset_rfl (fun x hx => (B.o_S hx).2) fun x hx => (B.o_S hx).2⟩

omit [T2Space X] [SecondCountableTopology X] in
lemma LRel.v_eq {j : ℕ} (hj : 1 ≤ j) {g g' : Λ} (h : Z.LRel B j g g') :
    Z.v g (Z.M g j) = Z.v g' (Z.M g' j) :=
  by
  obtain ⟨h1, h2, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
  rw [term_one] at e2 e4
  have hv : ∀ {ℓ}, Z.Hits ℓ j → Z.en ℓ j ∈ (B.ring I κ').o → Z.v ℓ (Z.M ℓ j) = some I :=
    fun {ℓ} h hh =>
    by
    obtain ⟨J, h2, h3⟩ := (h.wk hj).at_d (h.wk hj).pos le_rfl
    rw [h2, A.disj _ _ _ h3 (B.o_S hh).2]
  rw [hv h1 e2, hv h2 e4]

end Sys

/-- a homotopy class with sliding ends in islands, as a relation -/
def Seq (A : Arch X Isl) (a b : unitInterval → X) : Prop :=
  ∃ J J', Hom (A.S ∅) (A.isle J) (A.isle J') a b

omit [T2Space X] in
lemma Seq.of {a b : unitInterval → X} {J J' : Isl}
    (h : Hom (A.S ∅) (A.isle J) (A.isle J') a b) : Seq A a b :=
  ⟨J, J', h⟩

omit [T2Space X] in
lemma Seq.symm {a b : unitInterval → X} : Seq A a b → Seq A b a := fun ⟨J, J', h⟩ => ⟨J, J', h.symm⟩

omit [T2Space X] in
lemma Seq.trans {a b e : unitInterval → X} : Seq A a b → Seq A b e → Seq A a e := by
  rintro ⟨J, J', h⟩ ⟨J₁, J₁', h'⟩
  have h1 := Sys.Hom.ends h; have h2 := Sys.Hom.ends h'
  obtain rfl := A.disj _ _ _ h1.2.1 h2.1.1
  obtain rfl := A.disj _ _ _ h1.2.2 h2.1.2
  exact ⟨J, J', h.trans h'⟩

omit [T2Space X] in
lemma Seq.flip {a b : unitInterval → X} :
    Seq A a b → Seq A (a ∘ unitInterval.symm) (b ∘ unitInterval.symm) := fun ⟨J, J', h⟩ =>
  ⟨J', J, h.flip⟩

omit [T2Space X] in
lemma Sym.seq {σ : X ≃ₜ X} {τ : Isl ≃ Isl} (Y : Sym A σ τ) {a b : unitInterval → X} :
    Seq A a b → Seq A (σ ∘ a) (σ ∘ b) := fun ⟨J, J', h⟩ =>
  ⟨τ J, τ J',
    h.map σ.continuous
      (fun x hx => by
        have := Y.image_S ∅; rw [image_empty] at this
        exact this ▸ ⟨x, hx, rfl⟩)
      (fun x hx => (Y.isle _ _).2 hx) fun x hx => (Y.isle _ _).2 hx⟩

namespace Sys
variable {Z : Sys A Λ} {B : Rim A} [SecondCountableTopology X]

/-- **The topology in the proof of [Jas26a, Lemma 3.9]**, for two flanked paths `f`, `f'` and a
symmetry `σ`. -/
theorem crossing (hF : RectFact) (hX : Uz.PlaneCov X) {σ : X ≃ₜ X} {τ : Isl ≃ Isl} (Y : Sym A σ τ)
    {k : ℕ} (hk : 1 ≤ k) {f g₁ g₂ f' g₁' g₂' : Λ}
    (h : Z.Fl B k f g₁ g₂) (h' : Z.Fl B k f' g₁' g₂')
    (hd : ∀ g ∈ ({g₁, g₂} : Set Λ), ∀ g' ∈ ({g₁', g₂'} : Set Λ), ∀ y ∈ Z.dom g, ∀ y' ∈ Z.dom g',
        Z.γ g y ≠ σ (Z.γ g' y'))
    (hm : ∃ y ∈ Ioo (Z.c f (Z.M f k - 1)) (Z.d f (Z.M f k - 1)), ∃ y' ∈ Ioo (Z.c f' (Z.M f' k -
        1)) (Z.d f' (Z.M f' k - 1)), Z.γ f y = σ (Z.γ f' y')) :
    (Seq A (Z.term f k) (σ ∘ Z.term f' k) ∨ Seq A (Z.term f k) ((σ ∘ Z.term f' k)
        ∘ unitInterval.symm)) ∧
    (Z.v f (Z.M f k) = (Z.v f' (Z.M f' k)).map τ →
      (∃ g' ∈ ({g₁', g₂'} : Set Λ), Trace (fun n => (Z.v g' n).map τ) (Z.v g₁ 0) (fun j => Z.v g₁
          (Z.M g₁ j)) k) ∨
      ∃ g ∈ ({g₁, g₂} : Set Λ), Trace (Z.v g) ((Z.v g₁' 0).map τ) (fun j => (Z.v g₁' (Z.M g₁'
          j)).map τ) k) := by
  classical
  obtain ⟨hP, hL, hL', hs, h1, h2⟩ := h
  obtain ⟨iP, iL, iL', is, i1, i2⟩ := h'
  obtain ⟨R, I, Φ, R₁, bas₁, a₁, b₁, Ψ, D, k1, k2, k3, -, k4⟩ := exists_bdl hF hX hk hP (hL.trans
      hL'.symm) hL.2.1 (hL.v_eq hk).symm hs h1 h2
  obtain ⟨R', I', Φ', R₁', bas₁', a₁', b₁', Ψ', D', k1', k2', k3', hb, k4'⟩ := exists_bdl hF hX hk
      iP (iL.trans iL'.symm) iL.2.1 (iL.v_eq hk).symm is i1 i2
  have E := Y.bdl D'
  -- the sides of the two bundles are disjoint
  have hside : ∀ g ∈ ({g₁, g₂} : Set Λ), ∀ g' ∈ ({g₁', g₂'} : Set Λ), ∀ j j', 1 ≤ j → 1 ≤ j' →
      Z.Hits g j → Z.Hits g' j' →
      ∀ y ∈ Icc (Z.c g 0) (Z.d g (Z.M g j - 1)), ∀ y' ∈ Icc (Z.c g' 0) (Z.d g' (Z.M g' j' - 1)),
          Z.γ g y ≠ σ (Z.γ g' y') :=
    fun g hg g' hg' j j' hj hj' e e' y hy y' hy' => hd g hg g' hg' y (Z.sub g j hj e hy)
        y' (Z.sub g' j' hj' e' hy')
  have hH : ∀ g ∈ ({g₁, g₂} : Set Λ), Z.Hits g k := by rintro g (rfl | rfl); exacts [hL.1, hL'.1]
  have hH' : ∀ g ∈ ({g₁', g₂'} : Set Λ), Z.Hits g k := by rintro g (rfl | rfl); exacts [iL.1, iL'.1]
  have hsid : ∀ {j x}, 1 ≤ j → j ≤ k → x ∈ sid (Z.pre g₁ j) (Z.pre g₂ j) → ∃ g ∈ ({g₁, g₂}
      : Set Λ), ∃ y ∈ Icc (Z.c g 0) (Z.d g (Z.M g j - 1)), Z.γ g y = x := by
    rintro j x hj hjk (e | e)
    · exact ⟨g₁, .inl rfl, cut_range ((hL.1.mono hjk).wk hj).c0_lt.le e⟩
    · exact ⟨g₂, .inr rfl, cut_range ((hL'.1.mono hjk).wk hj).c0_lt.le e⟩
  have hsid' : ∀ {j x}, 1 ≤ j → j ≤ k → x ∈ sid (σ ∘ Z.pre g₁' j) (σ ∘ Z.pre g₂' j)
      → ∃ g ∈ ({g₁', g₂'} : Set Λ), ∃ y ∈ Icc (Z.c g 0) (Z.d g (Z.M g j - 1)), σ (Z.γ g y) = x := by
    rintro j x hj hjk (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · obtain ⟨y, hy, e⟩ := cut_range ((iL.1.mono hjk).wk hj).c0_lt.le ⟨s, rfl⟩; exact ⟨g₁',
        .inl rfl, y, hy, congrArg σ e⟩
    · obtain ⟨y, hy, e⟩ := cut_range ((iL'.1.mono hjk).wk hj).c0_lt.le ⟨s, rfl⟩; exact ⟨g₂',
        .inr rfl, y, hy, congrArg σ e⟩
  -- the little rectangles overlap
  have hopen : ∀ {f₀ : Λ} {Ψ₀ : unitInterval × unitInterval → X} {R₀ I₀ : Isl} {b₀ r₀ : Set X}
      {a b : unitInterval → X}, Z.Hits f₀ k → Rct (A.S ∅) b₀ r₀ a b Ψ₀ → b₀ ⊆ A.isle R₀ → r₀ ⊆
      A.isle I₀ →
      range (Z.term f₀ k) ⊆ Hf Ψ₀ → ∀ y ∈ Ioo (Z.c f₀ (Z.M f₀ k - 1)) (Z.d f₀ (Z.M f₀ k - 1)),
          Z.γ f₀ y ∈ Op Ψ₀ := by
    intro f₀ Ψ₀ R₀ I₀ b₀ r₀ a b e P e1 e2 e3 y hy
    have w := e.wk hk
    have h3 : Z.γ f₀ y ∈ Hf Ψ₀ := e3 (by rw [term, range_cut (e.last hk).1]; exact ⟨y,
        Ioo_subset_Icc_self hy, rfl⟩)
    rcases P.hf_cases h3 with h | h | h
    · exact absurd (e1 h) (w.free_last hy _)
    · exact absurd (e2 h) (w.free_last hy _)
    · exact h
  have hover : (Op Ψ ∩ Op (σ ∘ Ψ')).Nonempty := by
    obtain ⟨y, hy, y', hy', e⟩ := hm
    refine ⟨_, hopen hL.2.1 D.lit D.bas'_sub (D.big.rof_sub k hk le_rfl) k4 y hy, ?_⟩
    rw [e, Op, image_comp]
    exact ⟨_, hopen iL.2.1 D'.lit D'.bas'_sub (D'.big.rof_sub k hk le_rfl) k4' y' hy', rfl⟩
  have hdis : ∀ x ∈ sid a₁ b₁, x ∉ sid (σ ∘ a₁') (σ ∘ b₁') := fun x hx hx' => by
    obtain ⟨g, hg, y, hy, rfl⟩ := hsid hk le_rfl (D.sids hx)
    obtain ⟨g', hg', y', hy', e⟩ := hsid' hk le_rfl (E.sids hx')
    exact hside g hg g' hg' k k hk hk (hH g hg) (hH' g' hg') y hy y' hy' e.symm
  -- segments of one bundle are homotopic
  have q1 : ∀ g ∈ ({g₁, g₂} : Set Λ), Seq A (Z.term g k) (Z.term f k) :=
      by rintro g (rfl | rfl); exacts [hL.hom, hL'.hom]
  have q2 : ∀ g ∈ ({g₁', g₂'} : Set Λ), Seq A (Z.term g k) (Z.term f' k) :=
      by rintro g (rfl | rfl); exacts [iL.hom, iL'.hom]
  have qa : Seq A a₁ (Z.term f k) := by
    rcases k3 with rfl | rfl
    exacts [q1 _ (.inl rfl), q1 _ (.inr rfl)]
  have qa' : Seq A a₁' (Z.term f' k) := by
    rcases k3' with rfl | rfl
    exacts [q2 _ (.inl rfl), q2 _ (.inr rfl)]
  have v1 : ∀ g ∈ ({g₁, g₂} : Set Λ), Z.v g (Z.M g k) = Z.v f (Z.M f k) :=
      by rintro g (rfl | rfl); exacts [hL.v_eq hk, hL'.v_eq hk]
  have v2 : ∀ g ∈ ({g₁', g₂'} : Set Λ), Z.v g (Z.M g k) = Z.v f' (Z.M f' k) :=
      by rintro g (rfl | rfl); exacts [iL.v_eq hk, iL'.v_eq hk]
  have flipflip : ∀ a : unitInterval → X, (a ∘ unitInterval.symm) ∘ unitInterval.symm = a :=
      fun a => by funext s; simp
  -- the two cases
  have case1 : ∀ g' ∈ ({g₁', g₂'} : Set Λ), range (σ ∘ Z.term g' k) ⊆ Hf Ψ → _ :=
      fun g' hg' hin => by
    have w := Y.wk ((hH' g' hg').wk hk)
    have e : hit (fun n => (Z.v g' n).map τ) k = Z.M g' k := hit_map τ.injective k
    have := D.half (v := fun n => (Z.v g' n).map τ) (γ := σ ∘ Z.γ g') (c := Z.c g') (d := Z.d g')
        hk (by rw [e]; exact w)
      (by obtain ⟨n, hn⟩ := (hH' g' hg').ex; exact ⟨n, by rwa [met_map,
          Finset.card_image_of_injective _ τ.injective]⟩)
      (fun j hj hjk y hy hy' => by
        rw [e] at hy
        obtain ⟨g, hg, y₁, hy₁, e₁⟩ := hsid hj hjk hy'
        exact hside g hg g' hg' j k hj hk ((hH g hg).mono hjk) (hH' g' hg') y₁ hy₁ y hy e₁)
            (by rw [e]; exact hin)
    rw [e] at this
    exact this
  have case2 : ∀ g ∈ ({g₁, g₂} : Set Λ), range (Z.term g k) ⊆ Hf (σ ∘ Ψ') → _ := fun g hg hin =>
    E.half (v := Z.v g) (γ := Z.γ g) (c := Z.c g) (d := Z.d g) hk ((hH g hg).wk hk) (hH g hg).ex
      (fun j hj hjk y hy hy' => by
        obtain ⟨g', hg', y₁, hy₁, e₁⟩ := hsid' hj hjk hy'
        exact hside g hg g' hg' k j hk hj (hH g hg) ((hH' g' hg').mono hjk) y hy y₁ hy₁ e₁.symm) hin
  have fin1 : ∀ g' ∈ ({g₁', g₂'} : Set Λ), range (σ ∘ Z.term g' k) ⊆ Hf Ψ → (Seq A (Z.term f k)
      (σ ∘ Z.term f' k) ∨ Seq A (Z.term f k) ((σ ∘ Z.term f' k) ∘ unitInterval.symm)) ∧
      (Z.v f (Z.M f k) = (Z.v f' (Z.M f' k)).map τ → ∃ g' ∈ ({g₁', g₂'} : Set Λ),
          Trace (fun n => (Z.v g' n).map τ) (Z.v g₁ 0) (fun j => Z.v g₁ (Z.M g₁ j)) k) :=
          fun g' hg' hin => by
    obtain ⟨c1, c2⟩ := case1 g' hg' hin
    constructor
    · rcases c1 with c1 | c1
      · exact .inl (qa.symm.trans ((Seq.of c1).symm.trans (Y.seq (q2 g' hg'))))
      · exact .inr (qa.symm.trans ((Seq.of c1).symm.trans (Y.seq (q2 g' hg')).flip))
    · intro hv
      refine ⟨g', hg', k1 ▸ trace_congr (fun j hj hjk => (k2 j hj hjk).symm) (c2 ?_)⟩
      show (Z.v g' (Z.M g' k)).map τ = _
      rw [v2 g' hg', ← hv, ← v1 g₁ (.inl rfl), k2 k hk le_rfl]
  have fin2 : ∀ g ∈ ({g₁, g₂} : Set Λ), range (Z.term g k) ⊆ Hf (σ ∘ Ψ') → (Seq A (Z.term f k)
      (σ ∘ Z.term f' k) ∨ Seq A (Z.term f k) ((σ ∘ Z.term f' k) ∘ unitInterval.symm)) ∧
      (Z.v f (Z.M f k) = (Z.v f' (Z.M f' k)).map τ → ∃ g ∈ ({g₁, g₂} : Set Λ), Trace (Z.v g)
          ((Z.v g₁' 0).map τ) (fun j => (Z.v g₁' (Z.M g₁' j)).map τ) k) := fun g hg hin => by
    obtain ⟨c1, c2⟩ := case2 g hg hin
    constructor
    · rcases c1 with c1 | c1
      · exact .inl ((q1 g hg).symm.trans ((Seq.of c1).trans (Y.seq qa')))
      · refine .inr ((q1 g hg).symm.trans ?_)
        have c3 := ((Seq.of c1).trans (Y.seq qa')).flip
        rwa [flipflip] at c3
    · intro hv
      refine ⟨g, hg, ?_⟩
      rw [k1']
      refine trace_congr (I := fun j => some (τ (I' j))) (fun j hj hjk => by
          rw [k2' j hj hjk]; rfl) (c2 ?_)
      change Z.v g (Z.M g k) = _
      rw [v1 g hg, hv, ← v2 g₁' (.inl rfl), k2' k hk le_rfl]; rfl
  rcases cross D.lit (by have := E.lit; exact this) hdis hover with (e | e) | e
  · rcases k3' with rfl | rfl
    · exact (fin1 g₁' (.inl rfl) e).imp id fun h hv => .inl (h hv)
    · exact (fin1 g₂' (.inr rfl) e).imp id fun h hv => .inl (h hv)
  · rcases hb with rfl | rfl
    · exact (fin1 g₁' (.inl rfl) e).imp id fun h hv => .inl (h hv)
    · exact (fin1 g₂' (.inr rfl) e).imp id fun h hv => .inl (h hv)
  · rcases k3 with rfl | rfl
    · exact (fin2 g₁ (.inl rfl) e).imp id fun h hv => .inr (h hv)
    · exact (fin2 g₂ (.inr rfl) e).imp id fun h hv => .inr (h hv)

end Sys
end MLC.SCov
