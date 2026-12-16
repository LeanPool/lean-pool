/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkSmooth
public import LeanPool.EffectiveBGT.WalkOrbit

/-! A finite permutation window for the regular action of an arbitrary group. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {r : ℕ}

open Classical in
/-- A finite walk window with coordinates located in the group and a distinguished centre. -/
structure Window (P : Law G) (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ)
    extends Moves P ι where
  pos : 0 < r
  unit : 1 ∈ P.dom
  inv : ∀ s ∈ P.dom, s⁻¹ ∈ P.dom
  /-- The group element represented by each coordinate of the window. -/
  loc : ι → G
  inj : Function.Injective loc
  /-- The distinguished coordinate located at the identity. -/
  center : ι
  center_eq : loc center = 1
  exact_move : ∀ x ∈ P.dom ^ (8 * r), ∀ i, loc i ∈ P.dom ^ (8 * r) → loc (act x i) = x * loc i

open Classical in
theorem window_exists (unit : 1 ∈ P.dom) (inv : ∀ s ∈ P.dom, s⁻¹ ∈ P.dom)
    (pos : 0 < r) : Nonempty (Window P ↥(P.dom ^ (16 * r)) r) := by
  let W := ↥(P.dom ^ (16 * r))
  let p := fun i : W => i.val ∈ P.dom ^ (8 * r)
  have ex (x : G) : ∃ σ : Equiv.Perm W,
      x ∈ P.dom ^ (8 * r) → ∀ i : W, p i → (σ i).val = x * i.val := by
    by_cases h : x ∈ P.dom ^ (8 * r)
    · let f : Subtype p → W := fun i =>
        ⟨x * i.val.val, mem_power_le unit h (show i.val.val ∈ P.dom ^ (8 * r) from i.property) (by
            omega)⟩
      have inj : Function.Injective f := by
        intro i j he
        exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))
      let e := Equiv.ofInjective f inj
      refine ⟨e.extendSubtype, fun _ i hi => ?_⟩
      rw [e.extendSubtype_apply_of_mem i hi]
      rfl
    exact ⟨Equiv.refl _, fun hx => (h hx).elim⟩
  choose act ha using ex
  exact ⟨⟨⟨act⟩, pos, unit, inv, Subtype.val, Subtype.val_injective, ⟨1, one_mem_pow unit⟩, rfl,
      ha⟩⟩

namespace Window
variable (W : Window P ι r)

open Classical in
/-- The condition that the vector is supported over group elements reachable in at most `n` steps.
-/
def Supported (n : ℕ) (f : ι → ℝ) : Prop :=
  ∀ i, f i ≠ 0 → W.loc i ∈ P.dom ^ n

open Classical in
theorem larger {n m : ℕ} {f : ι → ℝ} (h : W.Supported n f) (hn : n ≤ m) :
    W.Supported m f := fun _ hi => pow_subset_pow_right W.unit hn (h _ hi)

open Classical in
include W in
theorem letter {x : G} (hx : x ∈ P.dom) {j : ℕ} (hj : 0 < j) : x ∈ P.dom ^ j :=
  in_power W.unit hx hj

open Classical in
theorem on_center {f : ι → ℝ} (supp : W.Supported r f) : W.move 1 f = f := by
  have fix (i : ι) (hi : f i ≠ 0) : W.act 1 i = i := W.inj (by
    rw [W.exact_move _ (one_mem_pow W.unit) _ (W.larger supp (by omega) _ hi), one_mul])
  funext i
  rw [Moves.move, Local.Paths.shift_apply]
  by_cases h : f i = 0
  · rw [h]
    by_contra bad
    exact bad (by rw [← fix _ bad, Equiv.apply_symm_apply, h])
  rw [((W.act 1).symm_apply_eq).mpr (fix _ h).symm]

open Classical in
theorem compose {f : ι → ℝ} (supp : W.Supported r f) {x y : G}
    (hx : x ∈ P.dom ^ (4 * r)) (hy : y ∈ P.dom ^ (4 * r)) :
    W.move (x * y) f = W.move x (W.move y f) := by
  have agree (i : ι) (hi : f i ≠ 0) : W.act (x * y) i = W.act x (W.act y i) := by
    have e := supp i hi
    have s : W.loc i ∈ P.dom ^ (8 * r) := W.larger supp (by omega) i hi
    have yt := W.exact_move y (pow_subset_pow_right W.unit (by omega : 4 * r ≤ 8 * r) hy) i s
    apply W.inj
    rw [W.exact_move (x * y) (mem_power_le W.unit hx hy (by omega)) i s,
      W.exact_move x (pow_subset_pow_right W.unit (by omega : 4 * r ≤ 8 * r) hx) (W.act y i)
        (yt.symm ▸ mem_power_le W.unit hy e (by omega : 4 * r + r ≤ 8 * r)), yt, mul_assoc]
  funext j
  simp only [Moves.move, Local.Paths.shift_apply]
  by_cases a : f ((W.act (x * y)).symm j) = 0
  · rw [a]
    by_contra bad
    have e := agree _ (Ne.symm bad)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
    rw [← e, Equiv.symm_apply_apply] at a
    exact bad a.symm
  have e := agree _ a
  rw [Equiv.apply_symm_apply] at e
  have z := ((W.act x).symm_apply_eq.mpr e)
  rw [(W.act y).symm_apply_eq.mpr z]

open Classical in
theorem inverse {f : ι → ℝ} (supp : W.Supported r f) (s : G) (hs : s ∈ P.dom) :
    W.move s (W.move s⁻¹ f) = f := by
  have p := W.pos
  rw [← W.compose supp (W.letter hs (by omega)) (W.letter (W.inv _ hs) (by omega)),
    mul_inv_cancel, W.on_center supp]

open Classical in
theorem lazy_support {n : ℕ} (hn : n ≤ r) {f : ι → ℝ} (h : W.Supported n f) :
    W.Supported (n + 1) (W.lazy f) := by
  intro i hi
  by_contra out
  have z : f i = 0 := by
    by_contra a
    exact out (W.larger h (by omega) i a)
  have z' : W.drift f i = 0 := by
    change P.avg (fun s => W.jump f s i) = 0
    rw [← P.const 0]
    apply P.congr
    intro s hs
    simp only [Moves.jump, Pi.sub_apply, z, sub_zero, Moves.move, Local.Paths.shift_apply]
    by_contra a
    have b := h _ a
    have p := W.pos
    have e := W.exact_move s (W.letter hs (by omega)) _ (W.larger h (by omega) _ a)
    rw [Equiv.apply_symm_apply] at e
    apply out
    rw [e, pow_succ']
    exact mul_mem_mul hs b
  simp [Moves.lazy, z, z'] at hi

open Classical in
/-- The vector concentrated at the centre coordinate. -/
def seed (i : ι) : ℝ := if i = W.center then 1 else 0

open Classical in
/-- The vectors formed by iterating lazy averaging from the seed. -/
def iterate : ℕ → ι → ℝ
  | 0 => W.seed
  | n + 1 => W.lazy (iterate n)

open Classical in
theorem iter_spec (n : ℕ) (hn : n ≤ r) :
    W.Supported n (W.iterate n) ∧ (∑ i, W.iterate n i) = 1 := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      have e : i = W.center := by simpa [iterate, seed] using hi
      simp [e, W.center_eq]
    simp [iterate, seed]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [iterate, W.lazy_mass]
    exact ⟨W.lazy_support (by omega) a, b⟩

open Classical in
theorem iter_drop (sym : P.Symm) (n : ℕ) (hn : n ≤ r) :
    W.en (W.iterate (n + 1)) + len (W.drift (W.iterate n)) ^ 2 ≤ W.en (W.iterate n) :=
  W.en_lazy sym _ (W.inverse (W.larger (W.iter_spec n hn).1 hn))

end Window
end BGT.Walks
