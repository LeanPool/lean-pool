/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Homotopy.Basic
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverA
public import LeanPool.MandelbrotLocalConnectivity.Walks

/-! ## 3. Tracing a path through the big rectangles -/

@[expose] public section

open Set Filter Topology Function

noncomputable section
namespace MLC.SCov
open Walks (vis met hit Trace)

variable {X : Type} [TopologicalSpace X] [T2Space X] {Isl : Type} {A : Arch X Isl}

namespace Wk
variable {v : ℕ → Option Isl} {M : ℕ} {γ : ℝ → X} {c d : ℕ → ℝ} (w : Wk A v M γ c d)
include w

omit [T2Space X] in
lemma free_last {y : ℝ} (hy : y ∈ Ioo (c (M - 1)) (d (M - 1))) (J : Isl) : γ y ∉ A.isle J :=
  w.free _ (by have := w.pos; omega) y hy J

omit [T2Space X] in
lemma left_last : ∀ᶠ y in 𝓝[<] (d (M - 1)), y ∈ Ioo (c (M - 1)) (d (M - 1)) :=
  Ioo_mem_nhdsLT (w.lt _ (by have := w.pos; omega))

omit [T2Space X] in
lemma last_sub : Ioo (c (M - 1)) (d (M - 1)) ⊆ Ioo (c 0) (d (M - 1)) := fun _ hy =>
  ⟨(w.c_last (n := M - 1) (by have := w.pos; omega)).1.trans_lt hy.1, hy.2⟩

omit [T2Space X] in
lemma tendsto_last : Tendsto γ (𝓝[<] (d (M - 1))) (𝓝 (γ (d (M - 1)))) := by
  have := (w.cont _ ⟨w.c0_lt.le, le_rfl⟩).mono (s := Ioo (c 0) (d (M - 1))) Ioo_subset_Icc_self
  rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT w.c0_lt] at this

omit [T2Space X] in
lemma tendsto_right {T : ℝ} (hT : T ∈ Ico (c 0) (d (M - 1))) :
    Tendsto γ (𝓝[>] T) (𝓝 (γ T)) :=
  by
  have :=
    (w.cont T ⟨hT.1, hT.2.le⟩).mono (s := Ioo T (d (M - 1))) fun y hy =>
      ⟨hT.1.trans hy.1.le, hy.2.le⟩
  rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hT.2] at this

omit [T2Space X] in
lemma conn {s : Set ℝ} (hs : IsPreconnected s) (h : s ⊆ Icc (c 0) (d (M - 1))) :
    IsPreconnected (γ '' s) :=
  hs.image _ (w.cont.mono h)

omit [T2Space X] in
/-- the path reaches the vertex `v M` only at its end -/
lemma not_last {I : Isl} (h : ∀ n < M, v n ≠ some I) {y : ℝ}
    (hy : y ∈ Ico (c 0) (d (M - 1))) : γ y ∉ A.isle I := fun hI =>
  by
  obtain ⟨n, h1, h2, -, h4, -⟩ := w.visit ⟨hy.1, hy.2.le⟩ hI
  have h5 : n = M := by by_contra h6; exact h n (by omega) h2
  subst h5
  exact absurd (h4 w.pos) (not_le.2 hy.2)

end Wk

/--
**A path that starts on the base** and does not meet the sides runs through the rectangle to its
roof.
-/
theorem inside {T : Set Isl} {bas rof : Set X} {a b : unitInterval → X}
    {Φ : unitInterval × unitInterval → X} (P : Rct (A.S T) bas rof a b Φ) {R I : Isl}
    (hb : bas ⊆ A.isle R) (hr : rof ⊆ A.isle I) (hI : I ∉ T) (hRI : R ≠ I)
    {v : ℕ → Option Isl} {M : ℕ} {γ : ℝ → X} {c d : ℕ → ℝ} (w : Wk A v M γ c d)
    (hs : ∀ y ∈ Icc (c 0) (d (M - 1)), γ y ∉ sid a b) (h0 : γ (c 0) ∈ bas)
    (h1 : γ (d (M - 1)) ∈ A.isle I) (hf : ∀ n < M, v n ≠ some I) :
    (∀ y ∈ Ioo (c 0) (d (M - 1)), γ y ∈ Op Φ) ∧ γ (d (M - 1)) ∈ rof :=
  by
  have hv0 : v 0 = some R :=
    by
    obtain ⟨J, h2, h3⟩ := w.mem_c 0 w.pos
    rw [h2, A.disj _ _ _ h3 (hb h0)]
  have hR : ∀ y ∈ Ioo (c 0) (d (M - 1)), γ y ∉ A.isle R := fun y hy h =>
    w.noret y hy R h hv0
  have hlt := w.c0_lt
  have hC : ∀ y ∈ Ioo (c 0) (d (M - 1)), γ y ∈ Op Φ :=
    by
    have h2 : γ '' Ioo (c 0) (d (M - 1)) ⊆ Op Φ :=
      by
      refine P.stay (w.conn isPreconnected_Ioo Ioo_subset_Icc_self) ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact
          ⟨hs y (Ioo_subset_Icc_self hy), fun h => hR y hy (hb h), fun h =>
            w.not_last hf ⟨hy.1.le, hy.2⟩ (hr h)⟩
      · have h3 := w.after ⟨le_rfl, hlt⟩ (hb h0) hR
        have h4 :=
          P.enter (γ := γ) (D := Ioi (c 0)) (w.tendsto_right ⟨le_rfl, hlt⟩) (P.bas_hf h0)
            (h3.mono fun y hy => A.free_S (w.mem_W y (Ioo_subset_Icc_self hy.1)) hy.2)
        obtain ⟨y, h5, h6⟩ := (h3.and h4).exists
        refine ⟨γ y, ⟨y, h5.1, rfl⟩, ?_⟩
        rcases P.hf_cases h6 with h | h | h
        · exact absurd (hb h) (h5.2 R)
        · exact absurd (hr h) (h5.2 I)
        · exact h
    exact fun y hy => h2 ⟨y, hy, rfl⟩
  refine ⟨hC, ?_⟩
  have h2 : γ (d (M - 1)) ∈ range Φ :=
    P.closed.mem_of_tendsto w.tendsto_last
      (by
        filter_upwards [w.left_last] with y hy using
          Rct.hf_range (Rct.op_hf (hC y (w.last_sub hy))))
  rcases P.mem_cases h2 with h | h
  · exact absurd h (hs _ ⟨hlt.le, le_rfl⟩)
  · rcases P.hf_cases h with h | h | h
    · exact absurd (A.disj _ _ _ (hb h) h1) hRI
    · exact h
    · exact absurd (A.op_isle P h h1) hI

/--
**The big rectangles of a bundle** between two paths from `R` with first hits `I 1, …, I k`. They
share the base `bas`.
-/
structure Big (A : Arch X Isl) (k : ℕ) (R : Isl) (I : ℕ → Isl) (bas : Set X)
    (rof : ℕ → Set X) (a b : ℕ → unitInterval → X)
    (Φ : ℕ → unitInterval × unitInterval → X) : Prop where
  rct :
    ∀ j,
      1 ≤ j →
        j ≤ k → Rct (A.S {J | ∃ i, 1 ≤ i ∧ i < j ∧ J = I i}) bas (rof j) (a j) (b j) (Φ j)
  bas_sub : bas ⊆ A.isle R
  rof_sub : ∀ j, 1 ≤ j → j ≤ k → rof j ⊆ A.isle (I j)
  ne : ∀ j, 1 ≤ j → j ≤ k → I j ≠ R
  inj : ∀ i j, 1 ≤ i → i < j → j ≤ k → I i ≠ I j

/-- **The tracing argument of [Jas26a, Lemma 3.9]**: a path that ends on the roof of the `k`-th
rectangle, disjoint from the sides, stays in this rectangle when traced backwards, or it
passes through the base, and from there it meets all of `I 1, …, I k`. -/
theorem Big.trace {k : ℕ} {R : Isl} {I : ℕ → Isl} {bas : Set X} {rof : ℕ → Set X}
    {a b : ℕ → unitInterval → X} {Φ : ℕ → unitInterval × unitInterval → X}
    (B : Big A k R I bas rof a b Φ) (hk : 1 ≤ k) {v : ℕ → Option Isl} {M : ℕ} {γ : ℝ → X}
        {c d : ℕ → ℝ} (w : Wk A v M γ c d)
    (hs : ∀ j, 1 ≤ j → j ≤ k → ∀ y ∈ Icc (c 0) (d (M - 1)), γ y ∉ sid (a j) (b j))
        (h1 : γ (d (M - 1)) ∈ rof k) (hf : ∀ n < M, v n ≠ some (I k)) (hM : hit v k = M) :
    Trace v (some R) (fun j => some (I j)) k := by
  classical
  have hlt := w.c0_lt
  have P := B.rct k hk le_rfl
  have hend : γ (d (M - 1)) ∈ A.isle (I k) := B.rof_sub k hk le_rfl h1
  have hIk : I k ∉ {J | ∃ i, 1 ≤ i ∧ i < k ∧ J = I i} :=
    by rintro ⟨i, h2, h3, h4⟩; exact B.inj i k h2 h3 le_rfl h4.symm
  -- just before its end the path is in the rectangle
  have hbef : ∀ᶠ y in 𝓝[<] (d (M - 1)), γ y ∈ Op (Φ k) := by
    have h4 := P.enter (γ := γ) (D := Iio (d (M - 1))) w.tendsto_last (P.rof_hf h1)
      (w.left_last.mono fun y hy => A.free_S (w.mem_W y (Ioo_subset_Icc_self (w.last_sub hy)))
          (w.free_last hy))
    filter_upwards [h4, w.left_last] with y h6 h5
    rcases P.hf_cases h6 with h | h | h
    · exact absurd (B.bas_sub h) (w.free_last h5 _)
    · exact absurd (B.rof_sub k hk le_rfl h) (w.free_last h5 _)
    · exact h
  -- as long as it does not meet `R` it stays there
  have hstay : ∀ s : Set ℝ, IsPreconnected s → s ⊆ Ico (c 0) (d (M - 1)) → s ∈ 𝓝[<] (d (M - 1))
      → (∀ y ∈ s, γ y ∉ A.isle R) → ∀ y ∈ s, γ y ∈ Op (Φ k) := by
    intro s hs1 hs2 hs3 hs4 y hy
    refine P.stay (w.conn hs1 (hs2.trans Ico_subset_Icc_self)) ?_ ?_ ⟨y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hs k hk le_rfl y (Ico_subset_Icc_self (hs2 hy)), fun h => hs4 y hy (B.bas_sub h),
          fun h => w.not_last hf (hs2 hy) (B.rof_sub k hk le_rfl h)⟩
    · obtain ⟨y, h2, h3⟩ := ((Filter.eventually_mem_set.2 hs3).and hbef).exists
      exact ⟨γ y, ⟨y, h2, rfl⟩, h3⟩
  by_cases hR : ∃ y ∈ Icc (c 0) (d (M - 1)), γ y ∈ A.isle R
  · right
    -- the last time in `R`
    have hcl : IsCompact (Icc (c 0) (d (M - 1)) ∩ γ ⁻¹' A.isle R) :=
      isCompact_Icc.of_isClosed_subset (w.cont.preimage_isClosed_of_isClosed isClosed_Icc
          (A.closed R)) inter_subset_left
    obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := hcl.exists_isGreatest hR
    have hT2 : γ T ∈ A.isle R := hT2
    have hTlt : T < d (M - 1) := lt_of_le_of_ne hT1.2 fun h => B.ne k hk le_rfl (A.disj _ _ _ hend
        (h ▸ hT2))
    have hTm : T ∈ Ico (c 0) (d (M - 1)) := ⟨hT1.1, hTlt⟩
    have hT4 : ∀ y ∈ Ioo T (d (M - 1)), γ y ∉ A.isle R := fun y hy h => absurd (hT3 ⟨⟨hT1.1.trans
        hy.1.le, hy.2.le⟩, h⟩) (not_le.2 hy.1)
    have hop := hstay _ isPreconnected_Ioo (fun y hy => ⟨hT1.1.trans hy.1.le, hy.2⟩)
        (Ioo_mem_nhdsLT hTlt) hT4
    have haft := w.after hTm hT2 hT4
    have hTb : γ T ∈ bas := by
      have h2 : γ T ∈ range (Φ k) := P.closed.mem_of_tendsto (w.tendsto_right hTm)
          (haft.mono fun y hy => Rct.hf_range (Rct.op_hf (hop y hy.1)))
      rcases P.mem_cases h2 with h | h
      · exact absurd h (hs k hk le_rfl T hT1)
      · rcases P.hf_cases h with h | h | h
        · exact h
        · exact absurd (A.disj _ _ _ (B.rof_sub k hk le_rfl h) hT2) (B.ne k hk le_rfl)
        · obtain ⟨i, h3, h4, h5⟩ := A.op_isle P h hT2
          exact absurd h5.symm (B.ne i h3 h4.le)
    have hmeet : ∀ j, 1 ≤ j → j ≤ k → ∃ y ∈ Ioc T (d (M - 1)), γ y ∈ A.isle (I j) := by
      intro j hj hjk
      rcases hjk.lt_or_eq with hjk' | rfl
      swap
      · exact ⟨_, ⟨hTlt, le_rfl⟩, hend⟩
      by_contra! hcon
      have Pj := B.rct j hj hjk
      have h2 : γ '' Ioo T (d (M - 1)) ⊆ Op (Φ j) := by
        refine Pj.stay (w.conn isPreconnected_Ioo fun y hy => ⟨hT1.1.trans hy.1.le, hy.2.le⟩) ?_ ?_
        · rintro _ ⟨y, hy, rfl⟩
          exact ⟨hs j hj hjk y ⟨hT1.1.trans hy.1.le, hy.2.le⟩, fun h => hT4 y hy (B.bas_sub h),
              fun h => hcon y ⟨hy.1, hy.2.le⟩ (B.rof_sub j hj hjk h)⟩
        · have h4 := Pj.enter (γ := γ) (D := Ioi T) (w.tendsto_right hTm) (Pj.bas_hf hTb)
            (haft.mono fun y hy => A.free_S (w.mem_W y ⟨hT1.1.trans hy.1.1.le, hy.1.2.le⟩) hy.2)
          obtain ⟨y, h5, h6⟩ := (haft.and h4).exists
          refine ⟨γ y, ⟨y, h5.1, rfl⟩, ?_⟩
          rcases Pj.hf_cases h6 with h | h | h
          · exact absurd (B.bas_sub h) (h5.2 R)
          · exact absurd (B.rof_sub j hj hjk h) (h5.2 _)
          · exact h
      have h3 : γ (d (M - 1)) ∈ range (Φ j) := Pj.closed.mem_of_tendsto w.tendsto_last (by
        filter_upwards [Ioo_mem_nhdsLT hTlt] with y hy using Rct.hf_range (Rct.op_hf (h2 ⟨y, hy,
            rfl⟩)))
      rcases Pj.mem_cases h3 with h | h
      · exact hs j hj hjk _ ⟨hlt.le, le_rfl⟩ h
      · rcases Pj.hf_cases h with h | h | h
        · exact B.ne k hk le_rfl (A.disj _ _ _ hend (B.bas_sub h))
        · exact B.inj j k hj hjk' le_rfl (A.disj _ _ _ (B.rof_sub j hj hjk h) hend)
        · obtain ⟨i, h5, h6, h7⟩ := A.op_isle Pj h hend
          exact B.inj i k h5 (h6.trans hjk') le_rfl h7.symm
    obtain ⟨n₀, h2, h3, -, h5, -⟩ := w.visit hT1 hT2
    refine ⟨n₀, hM ▸ h2, h3, fun j hj hjk => ?_⟩
    obtain ⟨y, hy, h6⟩ := hmeet j hj hjk
    obtain ⟨n, h7, h8, -, -, h11⟩ := w.visit ⟨hT1.1.trans hy.1.le, hy.2⟩ h6
    refine ⟨n, w.visit_lt hy.1.le h2 ?_ h5 h11, hM ▸ h7, h8⟩
    rw [h3, h8]; exact fun h => B.ne j hj hjk (Option.some.inj h).symm
  · left
    push Not at hR
    have hop := hstay _ isPreconnected_Ico subset_rfl (Ico_mem_nhdsLT hlt) fun y hy => hR y
        (Ico_subset_Icc_self hy)
    intro n hn
    rw [hM] at hn
    rcases hn.lt_or_eq with h | rfl
    · obtain ⟨J, h2, h3⟩ := w.mem_c n h
      obtain ⟨i, h4, h5, h6⟩ := A.op_isle P (hop (c n) ⟨(w.c_last h).1, (w.lt n h).trans_le
          (w.c_last h).2⟩) h3
      exact ⟨i, h4, h5.le, by rw [h2, h6]⟩
    · obtain ⟨J, h2, h3⟩ := w.at_d w.pos le_rfl
      exact ⟨k, hk, le_rfl, by rw [h2, A.disj _ _ _ h3 hend]⟩

/-! ## 4. Homotopies with sliding ends -/

/-- `a` and `b` are homotopic in `S` with starting points in `B` and end points in `B'` -/
def Hom (S B B' : Set X) (a b : unitInterval → X) : Prop :=
  ∃ a' b' : C(unitInterval, X),
    ⇑a' = a ∧ ⇑b' = b ∧ a'.HomotopicWith b' fun f => (∀ y, f y ∈ S) ∧ f 0 ∈ B ∧ f 1 ∈ B'

namespace Hom
omit [T2Space X]
variable {S B B' : Set X} {a b e : unitInterval → X}

lemma refl (ha : Continuous a) (h1 : ∀ y, a y ∈ S) (h2 : a 0 ∈ B) (h3 : a 1 ∈ B') :
    Hom S B B' a a :=
  ⟨⟨a, ha⟩, ⟨a, ha⟩, rfl, rfl, .refl _ ⟨h1, h2, h3⟩⟩

lemma symm : Hom S B B' a b → Hom S B B' b a := fun ⟨a', b', h1, h2, h3⟩ =>
  ⟨b', a', h2, h1, h3.symm⟩

lemma trans : Hom S B B' a b → Hom S B B' b e → Hom S B B' a e := by
  rintro ⟨a', b', h1, h2, h3⟩ ⟨b'', e', h4, h5, h6⟩
  obtain rfl : b' = b'' := DFunLike.coe_injective (h2.trans h4.symm)
  exact ⟨a', e', h1, h5, h3.trans h6⟩

lemma mono {S' C C' : Set X} (h : Hom S B B' a b) (h1 : S ⊆ S') (h2 : B ⊆ C)
    (h3 : B' ⊆ C') : Hom S' C C' a b :=
  by
  obtain ⟨a', b', h4, h5, ⟨H⟩⟩ := h
  exact
    ⟨a', b', h4, h5,
      ⟨⟨H.toHomotopy, fun t =>
          ⟨fun y => h1 ((H.prop t).1 y), h2 (H.prop t).2.1, h3 (H.prop t).2.2⟩⟩⟩⟩

lemma of_map {H : unitInterval × unitInterval → X} (hH : Continuous H) (h1 : ∀ z, H z ∈ S)
    (h2 : ∀ s, H (s, 0) ∈ B) (h3 : ∀ s, H (s, 1) ∈ B') :
    Hom S B B' (fun y => H (0, y)) (fun y => H (1, y)) :=
  ⟨⟨_, hH.comp (by fun_prop)⟩, ⟨_, hH.comp (by fun_prop)⟩, rfl, rfl,
    ⟨⟨⟨⟨H, hH⟩, fun _ => rfl, fun _ => rfl⟩, fun t => ⟨fun y => h1 _, h2 t, h3 t⟩⟩⟩⟩

lemma exists_map (h : Hom S B B' a b) :
    ∃ H : unitInterval × unitInterval → X,
      Continuous H ∧
        (∀ z, H z ∈ S) ∧
          (∀ s, H (s, 0) ∈ B) ∧
            (∀ s, H (s, 1) ∈ B') ∧ (∀ y, H (0, y) = a y) ∧ ∀ y, H (1, y) = b y :=
  by
  obtain ⟨a', b', rfl, rfl, ⟨H⟩⟩ := h
  exact
    ⟨H.toHomotopy, H.toHomotopy.continuous, fun z => (H.prop z.1).1 z.2, fun s =>
      (H.prop s).2.1, fun s => (H.prop s).2.2, fun y => H.apply_zero y, fun y =>
      H.apply_one y⟩

lemma flip (h : Hom S B B' a b) :
    Hom S B' B (a ∘ unitInterval.symm) (b ∘ unitInterval.symm) :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := h.exists_map
  have :=
    of_map (S := S) (B := B') (B' := B) (H := fun z => H (z.1, unitInterval.symm z.2))
      (h1.comp (by fun_prop)) (fun z => h2 _) (fun s => by simpa using h4 s)
      (fun s => by simpa using h3 s)
  simpa only [h5, h6, comp_def] using this

lemma map {Y : Type} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {S' C C' : Set Y}
    (h1 : MapsTo f S S') (h2 : MapsTo f B C) (h3 : MapsTo f B' C') (h : Hom S B B' a b) :
    Hom S' C C' (f ∘ a) (f ∘ b) :=
  by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h.exists_map
  have :=
    of_map (S := S') (B := C) (B' := C') (H := f ∘ H) (hf.comp k1) (fun z => h1 (k2 z))
      (fun s => h2 (k3 s)) (fun s => h3 (k4 s))
  simpa only [comp_def, k5, k6] using this

end Hom

/--
**Paths in a rectangle from the base to the roof are homotopic to the left side**, with ends in
the closed base and roof.
-/
theorem Rct.hom {S bas rof : Set X} {a b : unitInterval → X}
    {Φ : unitInterval × unitInterval → X} (P : Rct S bas rof a b Φ) {δ : unitInterval → X}
    (hδ : Continuous δ) (h : ∀ y, δ y ∈ range Φ) (h0 : δ 0 ∈ bas) (h1 : δ 1 ∈ rof)
    {B B' : Set X} (hB : bas ⊆ B) (hB' : rof ⊆ B') (ha0 : a 0 ∈ B) (ha1 : a 1 ∈ B') :
    Hom S B B' δ a :=
  by
  have hemb : IsClosedEmbedding Φ := P.cont.isClosedEmbedding P.inj
  choose ψ hψ using h
  have hψc : Continuous ψ :=
    hemb.isEmbedding.continuous_iff.2 (by rwa [show Φ ∘ ψ = δ from funext hψ])
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have hpr' : ∀ x : unitInterval, pr (x : ℝ) = x := fun x => projIcc_val _ x
  let L : unitInterval × unitInterval → unitInterval × unitInterval := fun z =>
    (pr ((1 - z.1) * (ψ z.2).1), pr ((1 - z.1) * (ψ z.2).2 + z.1 * z.2))
  have hL : Continuous L :=
    by
    have h2 : Continuous fun z : unitInterval × unitInterval => ψ z.2 :=
      hψc.comp continuous_snd
    exact (hpr.comp (by fun_prop)).prodMk (hpr.comp (by fun_prop))
  have e0 : ∀ y, Φ (L (0, y)) = δ y := fun y => by simp [L, hpr', hψ]
  have e1 : ∀ y, Φ (L (1, y)) = a y := fun y =>
    by
    rw [← P.left]; simp only [L]
    have : pr (0 : ℝ) = 0 := hpr' 0
    simp [hpr', this]
  have hbot : (ψ 0).2 = 0 := by
    rw [← P.base] at h0; obtain ⟨s, -, h2⟩ := h0
    rw [← hψ] at h2; rw [← P.inj h2]
  have htop : (ψ 1).2 = 1 := by
    rw [← P.roof] at h1; obtain ⟨s, -, h2⟩ := h1
    rw [← hψ] at h2; rw [← P.inj h2]
  have hz : pr (0 : ℝ) = 0 := hpr' 0
  have ho : pr (1 : ℝ) = 1 := hpr' 1
  have key :
    ∀ (y : unitInterval) (C C' : Set X),
      (fun s => Φ (s, y)) '' Ioo 0 1 = C →
        C ⊆ C' → Φ (0, y) ∈ C' → ∀ s : unitInterval, s < 1 → Φ (s, y) ∈ C' :=
    by
    intro y C C' h2 h3 h4 s hs
    rcases unit_cases s with rfl | rfl | h5
    · exact h4
    · exact absurd hs (lt_irrefl _)
    · exact h3 (h2 ▸ ⟨s, h5, rfl⟩)
  have hψlt :
    ∀ y (C : Set X),
      (fun s => Φ (s, y)) '' Ioo 0 1 = C → ∀ x, (ψ x).2 = y → δ x ∈ C → (ψ x).1 < 1 :=
    by
    rintro y C h2 x hx h3
    rw [← h2] at h3; obtain ⟨s, hs, h4⟩ := h3
    rw [← hψ] at h4; rw [← P.inj h4]; exact hs.2
  have hsm : ∀ (s x : unitInterval), x < 1 → pr ((1 - s) * (x : ℝ)) < 1 := fun s x hx =>
    by
    have hx' : (x : ℝ) < 1 := hx
    have h2 : (1 - (s : ℝ)) * x ≤ x := by have := s.property.1; have := x.property.1; nlinarith
    rw [← hpr' x] at hx ⊢
    exact (monotone_projIcc _ (by simpa [hpr'] using h2)).trans_lt hx
  have :=
    Hom.of_map (S := S) (B := B) (B' := B') (H := Φ ∘ L) (P.cont.comp hL) (fun z => P.sub _)
      (fun s => ?_) (fun s => ?_)
  · simpa only [comp_apply, e0, e1] using this
  · have h2 : L (s, 0) = (pr ((1 - s) * (ψ 0).1), 0) := by simp [L, hbot, hz]
    rw [comp_apply, h2]
    exact
      key 0 _ _ P.base hB (by rw [P.left]; exact ha0) _
        (hsm _ _ (hψlt 0 _ P.base 0 hbot h0))
  · have h2 : L (s, 1) = (pr ((1 - s) * (ψ 1).1), 1) := by simp [L, htop, ho]
    rw [comp_apply, h2]
    exact
      key 1 _ _ P.roof hB' (by rw [P.left]; exact ha1) _
        (hsm _ _ (hψlt 1 _ P.roof 1 htop h1))

/-! ## 5. Overlapping little rectangles -/

omit [T2Space X] in
lemma Rct.side_closure {S bas rof : Set X} {a b : unitInterval → X}
    {Φ : unitInterval × unitInterval → X} (P : Rct S bas rof a b Φ) :
    range a ⊆ closure (Op Φ) := by
  rintro _ ⟨y, rfl⟩
  rw [← P.left]
  have h1 : ∀ x : unitInterval, x ∈ closure (Ioo (0 : unitInterval) 1) := fun x => by
    rw [closure_Ioo (by exact zero_ne_one)]; exact ⟨x.property.1, x.property.2⟩
  have h2 :
    ((0 : unitInterval), y) ∈
      closure (Ioo (0 : unitInterval) 1 ×ˢ Ioo (0 : unitInterval) 1) :=
    by rw [closure_prod_eq]; exact ⟨h1 _, h1 _⟩
  exact image_closure_subset_closure_image P.cont ⟨_, h2, rfl⟩

/--
**If two little rectangles overlap and their vertical sides are disjoint, a vertical side of one
lies in the other** ([KL09b, proof of Proposition 2.12]).
-/
theorem cross {S bas rof bas' rof' : Set X} {a b a' b' : unitInterval → X}
    {Φ Φ' : unitInterval × unitInterval → X} (P : Rct S bas rof a b Φ)
    (P' : Rct S bas' rof' a' b' Φ') (hd : ∀ x ∈ sid a b, x ∉ sid a' b')
    (ho : (Op Φ ∩ Op Φ').Nonempty) :
    (range a' ⊆ Hf Φ ∨ range b' ⊆ Hf Φ) ∨ range a ⊆ Hf Φ' :=
  by
  classical
  have hc : ∀ {δ : unitInterval → X}, Continuous δ → IsPreconnected (range δ) := fun h =>
    isPreconnected_range h
  have ca : Continuous a' :=
    (funext P'.left : (fun y => Φ' (0, y)) = a') ▸ P'.cont.comp (by fun_prop)
  have cb : Continuous b' :=
    (funext P'.right : (fun y => Φ' (1, y)) = b') ▸ P'.cont.comp (by fun_prop)
  by_cases h : (Op Φ ∩ sid a' b').Nonempty
  · obtain ⟨x, hx, hx' | hx'⟩ := h
    · refine
        .inl
          (.inl
            (P.stay' (hc ca) ?_ (fun z hz hz' => hd z hz' (.inl hz))
              ⟨x, hx', Rct.op_hf hx⟩))
      rintro _ ⟨y, rfl⟩; rw [← P'.left]; exact P'.sub _
    · refine
        .inl
          (.inr
            (P.stay' (hc cb) ?_ (fun z hz hz' => hd z hz' (.inr hz))
              ⟨x, hx', Rct.op_hf hx⟩))
      rintro _ ⟨y, rfl⟩; rw [← P'.right]; exact P'.sub _
  · right
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : IsPreconnected (Op Φ) :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ P.cont.continuousOn
    have h2 :=
      P'.stay' h1 (by rintro _ ⟨z, -, rfl⟩; exact P.sub z)
        (fun x hx hx' => (h ▸ (⟨hx, hx'⟩ : x ∈ Op Φ ∩ sid a' b') : x ∈ (∅ : Set X)))
        (ho.mono (inter_subset_inter_right _ Rct.op_hf))
    intro x hx
    have h3 : x ∈ range Φ' :=
      P'.closed.closure_subset_iff.2 (h2.trans Rct.hf_range) (P.side_closure hx)
    rcases P'.mem_cases h3 with h4 | h4
    · exact absurd h4 (hd x (.inl hx))
    · exact h4

end MLC.SCov
