/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchTransfer
public import LeanPool.EffectiveBGT.StepCost

/-! A logarithmic bound for every subgroup of the actual
nilpotent quotient modulo its centre. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Local Local.Paths Gap.Small
open scoped Pointwise

open Classical in
/-- The radius after paying the bit cost of the adjoint-rank argument. -/
def target (E u : ℕ) := (1 / ((2 ^ bits E u : ℕ) : ℝ)) * radius (2 * E)

open Classical in
theorem target_pos (E u) : 0 < target E u := by
  have := radius_pos (2 * E)
  unfold target
  positivity

open Classical in
theorem target_small (E u) : target E u ≤ 1 / 1000 :=
  (mul_le_of_le_one_left (radius_pos _).le Patch.one_le).trans (radius_small _)

open Classical in
theorem target_cost {i u : ℕ} (E) (h : i ≤ 7 * u + 1) : i * target E u ≤ (200 : ℝ) := by
  have l : (i : ℝ) ≤ ((2 ^ bits E u : ℕ) : ℝ) :=
    by exact_mod_cast (show i ≤ 2 ^ bits E u from by have := Patch.bits_room E u; omega)
  apply (mul_le_mul_of_nonneg_right l (target_pos _ _).le).trans
  unfold target
  rw [← mul_assoc, mul_one_div, div_self (by positivity), one_mul]
  exact (radius_small _).trans (by norm_num)

end BGT.Layers

namespace BGT.Root.Rich
open Layers Finset Local Local.Paths Gap.Small
open scoped Pointwise
variable {G : Type} [Group G] {K : Local.Budget} {A X : Finset G}
  [Fintype (Window (Global.total G) A)] {E u k : ℕ} {h : (Global.total G).Covered K A}

open Classical in
theorem adjoint (Z : Rich h E) (cube : (X : Set G) ⊆ (Global.total G).power A 3)
    (cov : (Global.total G).pair A A ⊆ (Global.total G).pair X A)
    (card : X.card ≤ k) (lim : k ≤ 2 ^ u) :
    let V := Layers.span (innerSet Z.profile Z.reg (target E u))
    let I := (kernelBall Z.profile Z.reg).subgroupOf V
    ∃ (_ : I.Normal) (r : ℕ), 2 ^ r ≤ 2 * k ^ 7 ∧ Subgroup.upperCentralSeries (V ⧸ I) (r + 1) = ⊤ ∧
      RankLE (⊤ : Subgroup ((V ⧸ I) ⧸ Subgroup.center (V ⧸ I))) r := by
  let R := Z.reg
  let d := Layers.depth (2 * E)
  let a := Layers.radius (2 * E)
  obtain ⟨H, gr, P, top, tf, extend⟩ := Layers.build_full Z.profile R Z.pack
  let U := (R.inner_finite Z.profile (1 * a)).toFinset
  have un : U.Nonempty := ⟨1, (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mpr
    (R.unit Z.profile (by have := Layers.radius_pos (2 * E); unfold a; positivity))⟩
  have s : (U : Set G) ⊆ R.inner (1 * a) := fun _ hx =>
    (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mp hx
  have v := Z.volume (a := a) (j := d) (P := U) le_rfl
    (fun _ hx => (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mpr
      (R.mono (by linarith [show 0 < a from Layers.radius_pos _]) hx))
  have setup := P.ready top (Layers.trials E u)
  have w : P.Within h := ⟨Z.inside⟩
  obtain ⟨b, bd, rk, cls⟩ := w.rank_bound setup (P.separated tf) cube cov card (Nat.succ_pos _)
    le_rfl s un (Layers.trial_cost v lim) lim (Patch.bits_room E u)
  obtain ⟨ψ, back⟩ := extend (fun x => x) ⟨rfl, fun _ _ _ =>
    (Global.total G).total_eq (show (Global.total G).mul _ _ (_ * _) from rfl)⟩
  obtain ⟨hn, t⟩ := P.transfer ψ back rk cls
  exact ⟨hn, b, bd, t⟩

end BGT.Root.Rich
