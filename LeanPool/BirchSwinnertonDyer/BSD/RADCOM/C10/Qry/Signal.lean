/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import Mathlib.Analysis.Quaternion

/-!
# Waves exposed as signals

In query semantics the individual's wave may depend on both limiting
indices. This is needed when comparing pressure for different translations
and wave window choices. The mixed quaternion always refers to the wave
**from** the individual **to** an anchor. We spread the latter; the
mixed quaternion in a signal is the **unexpanded** one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter
open scoped Quaternion Topology

open scoped Classical in
/-- Lexicographic limiting indices: spread size then wave. -/
abbrev NW := ℕ × ℕ

namespace NW

open scoped Classical in
/-- Spread size. -/
def n (x : NW) : ℕ := x.1 + 1

open scoped Classical in
/-- Wave window width. -/
def w (x : NW) : ℝ := x.2 + 2

open scoped Classical in
lemma n_pos (x : NW) : 0 < n x := Nat.succ_pos _

open scoped Classical in
lemma one_lt_w (x : NW) : 1 < w x := by
  unfold w
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg _))

open scoped Classical in
/-- A chosen ultrafilter on `ℕ` refining `atTop`. -/
def f : Ultrafilter ℕ := Ultrafilter.of atTop

open scoped Classical in
lemma f_le : (f : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

open scoped Classical in
instance : FreeUl f := FreeUl.of_nat f_le

open scoped Classical in
/-- The iterated (Fubini) ultrafilter of `f` with itself. -/
def ul : Ultrafilter NW := fubiniUl f (fun _ => f)

open scoped Classical in
instance : FreeUl ul := by unfold ul; infer_instance

end NW

open scoped Classical in
/-- A query pulse. Window left endpoint `NW.w + offset` if active. -/
@[ext] structure Pulse where
  /-- The quaternion amplitude of the pulse. -/
  q : ℍ
  /-- The offset of the window's left endpoint from `NW.w`. -/
  offset : ℝ
  zero_offset : q = 0 → offset = 0

namespace Pulse

open scoped Classical in
instance : Zero Pulse := ⟨⟨0, 0, fun _ => rfl⟩⟩

open scoped Classical in
@[simp] lemma q_zero : q 0 = 0 := rfl
open scoped Classical in
@[simp] lemma offset_zero : offset 0 = 0 := rfl

open scoped Classical in
lemma q_eq_zero {p : Pulse} : p.q = 0 ↔ p = 0 :=
  ⟨fun h => Pulse.ext h (p.zero_offset h), fun h => h ▸ rfl⟩

open scoped Classical in
/-- The pulse with quaternion `q` and the given offset, replaced by zero when `q = 0`. -/
def make (q : ℍ) (offset : ℝ) : Pulse :=
  ⟨q, if q = 0 then 0 else offset, fun h => ite_eq_left h⟩

open scoped Classical in
@[simp] lemma q_make (q : ℍ) (s : ℝ) : (make q s).q = q := rfl
open scoped Classical in
lemma offset_make {q : ℍ} (h : q ≠ 0) (s : ℝ) : (make q s).offset = s := ite_eq_right h
open scoped Classical in
@[simp] lemma make_zero (s : ℝ) : make 0 s = 0 := q_eq_zero.mp rfl

end Pulse

open scoped Classical in
/-- Bounded query signal; allows windows moving farther right. -/
@[ext] structure Signal where
  /-- The pulse at each `NW` index. -/
  val : NW → Pulse
  norm_bdd : ∃ C : ℝ, ∀ x, ‖(val x).q‖ ≤ C
  offset_bdd : ∃ C : ℝ, ∀ x, C ≤ (val x).offset

namespace Signal

open scoped Classical in
/-- The constant signal with value `p`. -/
def const (p : Pulse) : Signal := ⟨fun _ => p, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩⟩

open scoped Classical in
instance : Zero Signal := ⟨const 0⟩

open scoped Classical in
@[simp] lemma val_zero (x) : val 0 x = 0 := rfl
open scoped Classical in
@[simp] lemma val_const (p : Pulse) (x) : (const p).val x = p := rfl
open scoped Classical in
@[simp] lemma const_zero : const 0 = 0 := rfl

open scoped Classical in
/-- The constant signal of the pulse with quaternion `q` and offset zero. -/
def std (q : ℍ) : Signal := const ⟨q, 0, fun _ => rfl⟩
open scoped Classical in
@[simp] lemma std_zero : std 0 = 0 := rfl

open scoped Classical in
/-- Limiting mixed quaternion. -/
def q (s : Signal) : ℍ := limUnder NW.ul fun x => (s.val x).q

open scoped Classical in
lemma tendsto_q (s : Signal) : Tendsto (fun x => (s.val x).q) NW.ul (𝓝 s.q) := by
  obtain ⟨C, hC⟩ := s.norm_bdd
  let g := fun x => (s.val x).q
  have mem : Metric.closedBall (0 : ℍ) C ∈ (NW.ul.map g) := by
    change g ⁻¹' _ ∈ (NW.ul : Filter _)
    apply Filter.mem_of_superset Filter.univ_mem
    intro x _
    change g x ∈ Metric.closedBall 0 C
    exact Metric.mem_closedBall.mpr (by simpa [g] using hC x)
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (NW.ul.map g)
      (le_principal_iff.mpr mem)
  have h : Tendsto g NW.ul (𝓝 r) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact hr
  have hq : s.q = r := h.limUnder_eq
  rw [hq]
  exact h

open scoped Classical in
@[simp] lemma q_const (p : Pulse) : (const p).q = p.q :=
  tendsto_nhds_unique (tendsto_q (const p)) tendsto_const_nhds

open scoped Classical in
@[simp] lemma q_zero : q 0 = 0 := q_const _
open scoped Classical in
@[simp] lemma q_std (u : ℍ) : (std u).q = u := q_const _

end Signal

end OAI.NumberTheory.BSD.RADCOM.C10
