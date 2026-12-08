/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegLang

/-!
# Soundness of the register-language compiler

Every big-step derivation of the register language with the capacity of
the current input is realized by an execution of the compiled head
program, with every head outside the register file unmoved
(Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

local notation "V" => headRegValue
local notation "H" => headRegHeads

section Sound

variable {k d m : ℕ}

/-- The head positions realize the numerical state `a` and a zero scratch. -/
def RInv (L : UniformRegLayout k d (m + 2)) {n : ℕ} (p : HeadPos k n)
    (a : Fin m → ℕ) : Prop :=
  (∀ i, V (L.reg (rI i)) p = a i) ∧ V (L.reg (rZ m)) p = 0

/-- Total realization of a state transformer by a program. -/
def RSound (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (P : HeadProg k Unit) (a b : Fin m → ℕ) : Prop :=
  ∀ p : HeadPos k w.length, RInv L p a →
    ∃ q, HeadExec w P p () q ∧ HeadFrame L.heads p q ∧ RInv L q b

theorem value_of_frame {n : ℕ} {S : HeadReg k d} {U : Set (Fin k)}
    {p q : HeadPos k n} (hf : HeadFrame U p q) (hS : ∀ t, S t ∉ U) :
    V S q = V S p := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro t _
  rw [hf _ (hS t)]

theorem frame_mono {n : ℕ} {U W : Set (Fin k)} (h : U ⊆ W)
    {p q : HeadPos k n} (hf : HeadFrame U p q) : HeadFrame W p q :=
  fun i hi => hf i (fun hu => hi (h hu))

theorem triple_heads_sub {M : ℕ} (L : UniformRegLayout k d M) {i j l : Fin M}
    (h1 : i ≠ j) (h2 : i ≠ l) (h3 : j ≠ l) :
    (L.triple i j l h1 h2 h3).heads ⊆ L.heads := by
  intro x hx
  rcases hx with hx | hx | hx
  · exact ⟨i, hx⟩
  · exact ⟨j, hx⟩
  · exact ⟨l, hx⟩

theorem reg_heads_sub {M : ℕ} (L : UniformRegLayout k d M) (j : Fin M) :
    H (L.reg j) ⊆ L.heads := fun _ hx => ⟨j, hx⟩

theorem value_triple_other {M n : ℕ} (L : UniformRegLayout k d M)
    {i j l g : Fin M} (h1 : i ≠ j) (h2 : i ≠ l) (h3 : j ≠ l)
    (hgi : g ≠ i) (hgj : g ≠ j) (hgl : g ≠ l)
    {p q : HeadPos k n} (hf : HeadFrame (L.triple i j l h1 h2 h3).heads p q) :
    V (L.reg g) q = V (L.reg g) p := by
  refine value_of_frame hf (fun t ht => ?_)
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · exact L.apart g i hgi t s hs.symm
  · exact L.apart g j hgj t s hs.symm
  · exact L.apart g l hgl t s hs.symm

theorem rInv_write (L : UniformRegLayout k d (m + 2)) {a : Fin m → ℕ}
    {i : Fin m} {v n : ℕ} {p q : HeadPos k n} (hp : RInv L p a)
    (hz : V (L.reg (rZ m)) q = 0) (hi : V (L.reg (rI i)) q = v)
    (ho : ∀ g, g ≠ i → V (L.reg (rI g)) q = V (L.reg (rI g)) p) :
    RInv L q (uniformRegWrite a i v) := by
  refine ⟨fun g => ?_, hz⟩
  by_cases hg : g = i
  · subst hg
    simpa [uniformRegWrite] using hi
  · simp only [uniformRegWrite, ite_eq_right hg]
    rw [ho g hg]
    exact hp.1 g

theorem rInv_frame_reg (L : UniformRegLayout k d (m + 2)) {a : Fin m → ℕ}
    {j : Fin (m + 2)} {n : ℕ} {p q : HeadPos k n} (hp : RInv L p a)
    (hj : ∀ g : Fin m, rI g ≠ j) (hjz : rZ m ≠ j)
    (hf : HeadFrame (H (L.reg j)) p q) : RInv L q a := by
  refine ⟨fun g => ?_, ?_⟩
  · rw [transfer_other_value (L.apart j (rI g) (hj g).symm) hf]
    exact hp.1 g
  · rw [transfer_other_value (L.apart j (rZ m) hjz.symm) hf]
    exact hp.2

theorem tri_other (L : UniformRegLayout k d (m + 2)) {i j : Fin m} (h : i ≠ j)
    {n : ℕ} {p q : HeadPos k n} (hf : HeadFrame (rTri L i j h).heads p q)
    {g : Fin m} (hgi : g ≠ i) (hgj : g ≠ j) :
    V (L.reg (rI g)) q = V (L.reg (rI g)) p :=
  value_triple_other L _ _ _
    (fun e => hgi (Fin.ext (by simpa [rI] using congrArg Fin.val e)))
    (fun e => hgj (Fin.ext (by simpa [rI] using congrArg Fin.val e)))
    (rI_ne_rZ g) hf

theorem triT_other (L : UniformRegLayout k d (m + 2)) {i : Fin m}
    {n : ℕ} {p q : HeadPos k n} (hf : HeadFrame (rTriT L i).heads p q)
    {g : Fin m} (hgi : g ≠ i) :
    V (L.reg (rI g)) q = V (L.reg (rI g)) p :=
  value_triple_other L _ _ _
    (fun e => hgi (Fin.ext (by simpa [rI] using congrArg Fin.val e)))
    (rI_ne_rT g) (rI_ne_rZ g) hf

theorem headCap_pos (n d : ℕ) : 0 < headCap n d := by
  unfold headCap
  exact pow_pos (by omega) d

theorem sound_clear (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (i : Fin m) (a : Fin m → ℕ) :
    RSound L w (uniformClear (L.reg (rI i))) a (uniformRegWrite a i 0) := by
  intro p hp
  obtain ⟨q, hf, hq⟩ :=
    uniformRegValue_exists (L.reg (rI i)) p 0 (headCap_pos _ _)
  refine ⟨q, (uniformClear_iff _ w p q).mpr ⟨hf, hq⟩,
    frame_mono (reg_heads_sub L _) hf, ?_⟩
  refine rInv_write L hp ?_ hq ?_
  · rw [transfer_other_value (L.apart _ (rZ m) (rI_ne_rZ i)) hf]
    exact hp.2
  · intro g hg
    exact transfer_other_value (L.apart _ _ (rI_ne hg.symm)) hf

theorem sound_inc (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (i : Fin m) (a : Fin m → ℕ) (h : a i + 1 < headCap w.length d) :
    RSound L w (uniformShift true (L.reg (rI i))) a
      (uniformRegWrite a i (a i + 1)) := by
  intro p hp
  obtain ⟨q, hf, hq⟩ := uniformRegValue_exists (L.reg (rI i)) p (a i + 1) h
  have hx := hp.1 i
  refine ⟨q, (uniformShift_iff true _ w p q).mpr ⟨hf, ?_⟩,
    frame_mono (reg_heads_sub L _) hf, ?_⟩
  · simp only [uniformDelta, ↓reduceIte]
    omega
  refine rInv_write L hp ?_ hq ?_
  · rw [transfer_other_value (L.apart _ (rZ m) (rI_ne_rZ i)) hf]
    exact hp.2
  · intro g hg
    exact transfer_other_value (L.apart _ _ (rI_ne hg.symm)) hf

theorem sound_dec (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (i : Fin m) (a : Fin m → ℕ) (h : 0 < a i) :
    RSound L w (uniformShift false (L.reg (rI i))) a
      (uniformRegWrite a i (a i - 1)) := by
  intro p hp
  have hx := hp.1 i
  have hb := headRegValue_bound (L.reg (rI i)) p
  obtain ⟨q, hf, hq⟩ := uniformRegValue_exists (L.reg (rI i)) p (a i - 1)
    (by omega)
  refine ⟨q, (uniformShift_iff false _ w p q).mpr ⟨hf, ?_⟩,
    frame_mono (reg_heads_sub L _) hf, ?_⟩
  · simp [uniformDelta]
    omega
  refine rInv_write L hp ?_ hq ?_
  · rw [transfer_other_value (L.apart _ (rZ m) (rI_ne_rZ i)) hf]
    exact hp.2
  · intro g hg
    exact transfer_other_value (L.apart _ _ (rI_ne hg.symm)) hf

theorem sound_copy (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    {i j : Fin m} (h : i ≠ j) (a : Fin m → ℕ) :
    RSound L w (uniformCopy (rTri L j i h.symm)) a
      (uniformRegWrite a i (a j)) := by
  intro p hp
  have hx := hp.1 j
  have hb := headRegValue_bound (L.reg (rI j)) p
  obtain ⟨q, hf, hqx, hqy, hqz⟩ :=
    uniformTriple_exists (rTri L j i h.symm) p (a j) (a j) 0 (by omega)
      (by omega) (headCap_pos _ _)
  have hqx' : V (L.reg (rI j)) q = a j := hqx
  have hqy' : V (L.reg (rI i)) q = a j := hqy
  refine ⟨q, (uniformCopy_iff _ w p q hp.2).mpr ⟨hf, ?_, ?_, hqz⟩,
    frame_mono (triple_heads_sub L _ _ _) hf, ?_⟩
  · exact hqx'.trans hx.symm
  · exact hqy'.trans hx.symm
  refine rInv_write L hp hqz hqy' ?_
  intro g hg
  by_cases hgj : g = j
  · subst hgj
    exact hqx'.trans hx.symm
  · exact tri_other L h.symm hf hgj hg

theorem sound_add (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    {i j : Fin m} (h : i ≠ j) (a : Fin m → ℕ)
    (hlt : a i + a j < headCap w.length d) :
    RSound L w (uniformAdd (rTri L i j h)) a
      (uniformRegWrite a i (a i + a j)) := by
  intro p hp
  have hx := hp.1 i
  have hy := hp.1 j
  obtain ⟨q, hf, hqx, hqy, hqz⟩ :=
    uniformTriple_exists (rTri L i j h) p (a i + a j) (a j) 0 hlt
      (by omega) (headCap_pos _ _)
  have hqx' : V (L.reg (rI i)) q = a i + a j := hqx
  have hqy' : V (L.reg (rI j)) q = a j := hqy
  refine ⟨q, (uniformAdd_iff _ w p q hp.2).mpr ⟨?_, hf, ?_, ?_, hqz⟩,
    frame_mono (triple_heads_sub L _ _ _) hf, ?_⟩
  · change V (L.reg (rI i)) p + V (L.reg (rI j)) p < _
    omega
  · change V (L.reg (rI i)) q = V (L.reg (rI i)) p + V (L.reg (rI j)) p
    omega
  · change V (L.reg (rI j)) q = V (L.reg (rI j)) p
    omega
  refine rInv_write L hp hqz hqx' ?_
  intro g hg
  by_cases hgj : g = j
  · subst hgj
    exact hqy'.trans hy.symm
  · exact tri_other L h hf hg hgj

theorem sound_sub (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    {i j : Fin m} (h : i ≠ j) (a : Fin m → ℕ) (hle : a j ≤ a i) :
    RSound L w (uniformSub (rTri L i j h)) a
      (uniformRegWrite a i (a i - a j)) := by
  intro p hp
  have hx := hp.1 i
  have hy := hp.1 j
  have hbx := headRegValue_bound (L.reg (rI i)) p
  obtain ⟨q, hf, hqx, hqy, hqz⟩ :=
    uniformTriple_exists (rTri L i j h) p (a i - a j) (a j) 0 (by omega)
      (by omega) (headCap_pos _ _)
  have hqx' : V (L.reg (rI i)) q = a i - a j := hqx
  have hqy' : V (L.reg (rI j)) q = a j := hqy
  refine ⟨q, (uniformSub_iff _ w p q hp.2).mpr ⟨?_, hf, ?_, ?_, hqz⟩,
    frame_mono (triple_heads_sub L _ _ _) hf, ?_⟩
  · change V (L.reg (rI j)) p ≤ V (L.reg (rI i)) p
    omega
  · change V (L.reg (rI i)) q = V (L.reg (rI i)) p - V (L.reg (rI j)) p
    omega
  · change V (L.reg (rI j)) q = V (L.reg (rI j)) p
    omega
  refine rInv_write L hp hqz hqx' ?_
  intro g hg
  by_cases hgj : g = j
  · subst hgj
    exact hqy'.trans hy.symm
  · exact tri_other L h hf hg hgj

end Sound

end Agafonov.Holzer
