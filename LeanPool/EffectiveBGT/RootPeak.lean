/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootEnvelope

/-! The maximum is taken only over the positions reached while the
reference vector remains close to its initial value. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v w : ι → ℝ} {a b τ θ p : ℝ}
  {H T : Finset (Perm ι)}

/-- The recursively reachable permutations under the constrained active and base steps. -/
inductive Reach (v : ι → ℝ) (H T : Finset (Perm ι)) : Perm ι → Prop
  | start : Reach v H T 1
  | next {g s} : Reach v H T g → (s ∈ H ∨ s ∈ T) →
      len (jump v (g * s)) ≤ 1 / 3 → Reach v H T (g * s)

theorem Reach.mono {K L : Finset (Perm ι)} (h : H ⊆ K) (t : T ⊆ L) {g}
    (r : Reach v H T g) : Reach v K L g := by
  induction r with
  | start => exact .start
  | next _ p b ih => exact .next ih (p.imp (fun e => h e) (fun e => t e)) b

/-- A finite bounded net covering displacements of reachable permutations. -/
structure Net (v : ι → ℝ) (H T : Finset (Perm ι)) (κ d : ℝ) where
  /-- The finite set of vectors used as net centres. -/
  pts : Finset (ι → ℝ)
  unit : ∀ w ∈ pts, len w ≤ 1
  size : log pts.card ≤ d
  cover : ∀ g, Reach v H T g → ∃ w ∈ pts, len (shift g *ᵥ v - w) ≤ κ

namespace Net
variable {κ d : ℝ} (N : Net v H T κ d)

theorem ne : N.pts.Nonempty := by
  obtain ⟨w, hw, _⟩ := N.cover 1 .start
  exact ⟨_, hw⟩

/-- Restrict the covering guarantee to smaller active and base alphabets. -/
def restrict {K L : Finset (Perm ι)} (h : K ⊆ H) (t : L ⊆ T) : Net v K L κ d :=
  ⟨N.pts, N.unit, N.size, fun g r => N.cover g (r.mono h t)⟩

end Net

namespace System
variable (M : System v a b τ) {κ d : ℝ} (N : Net v M.R.dom M.S.dom κ d)
  (θ l : ℝ) {g : Perm ι} {z : ι → ℝ}

/-- The variational difference between the primal test and the envelope. -/
def diff : Test ι := fun h y => M.primal l h y - M.envelope θ N.pts h y

/-- A reachable permutation and unit-ball vector that maximize the variational difference. -/
structure Peak (g : Perm ι) (z : ι → ℝ) : Prop where
  path : Reach v M.R.dom M.S.dom g
  best : ∀ h, Reach v M.R.dom M.S.dom h → ∀ y, len y ≤ 1 → M.diff N θ l h y ≤ M.diff N θ l g z

theorem diff_cont (g : Perm ι) : Continuous (M.diff N θ l g) := by
  have dot : Continuous (fun x => x ⬝ᵥ shift g *ᵥ M.f) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
  exact ((dot.sub (continuous_const.mul ((len_cont continuous_id).pow 2))).sub
    continuous_const).sub (M.envelope_cont g θ N.ne)

theorem peak_exists : ∃ g z, M.Peak N θ l g z := by
  classical
  let B := Set.Icc (-1 : ι → ℝ) 1
  have nz : B.Nonempty := ⟨0, fun _ => by exact neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩
  have e (h : Perm ι) := (isCompact_Icc (a := (-1 : ι → ℝ)) (b := 1)).exists_isMaxOn
    nz (M.diff_cont N θ l h).continuousOn
  choose f _ hf using e
  let D := univ.filter (Reach v M.R.dom M.S.dom)
  have dn : D.Nonempty := ⟨1, mem_filter.mpr ⟨mem_univ _,.start⟩⟩
  obtain ⟨g, hg, best⟩ := exists_max_image D (fun h => M.diff N θ l h (f h)) dn
  refine ⟨g, f g, (mem_filter.mp hg).2,?_⟩
  intro h hh y hy
  have yp (i : ι) := abs_le.mp ((coord_le y i).trans hy)
  exact (hf h (show y ∈ B from ⟨fun i => (yp i).1, fun i => (yp i).2⟩)).trans
    (best h (mem_filter.mpr ⟨mem_univ _, hh⟩))

variable {M N θ l}

theorem Peak.lower (best : M.Peak N θ l g z) (hp : 0 < θ) (tp : 0 ≤ τ)
    (bd : mass M.Q ≤ 1) :
    len z ^ 2 / 8 + l * len (jump M.f g) ^ 2 - κ * len z - (θ⁻¹ * d + 8 * θ * τ) ≤
      z ⬝ᵥ shift g *ᵥ (M.f - v) := by
  obtain ⟨w, hw, q⟩ := N.cover g best.path
  have dot := (abs_le.mp ((dot_le (shift g *ᵥ v - w) z).trans
    (mul_le_mul_of_nonneg_right q (len_nn _)))).2
  rw [sub_dotProduct, dotProduct_comm (shift g *ᵥ v) z] at dot
  have one := best.best 1 .start 0 (by simp)
  simp only [diff, primal, zero_dotProduct, jump_id, len_zero] at one
  rw [mulVec_sub, dotProduct_sub]
  linarith only [dot, one, M.envelope_lower g z tp hp bd hw (N.unit w hw),
    M.envelope_start N.ne N.unit tp hp bd,
    mul_le_mul_of_nonneg_left N.size (inv_pos.mpr hp).le]

theorem Peak.at_most (best : M.Peak N θ l g z) (sm : len z ≤ 1 / 10)
    (q : len (jump M.f g) ≤ 1 / 10) (close : len (M.f - v) ≤ 1 / 20)
    (r : ∀ s ∈ M.R.dom, len (jump M.f s) ≤ 1 / 10)
    (s : ∀ t ∈ M.S.dom, len (jump M.f t) ≤ 1 / 10) :
    M.lap g z (M.primal l) ≤ M.lap g z (M.envelope θ N.pts) := by
  have extend (x) (hx : x ∈ M.R.dom ∨ x ∈ M.S.dom) : Reach v M.R.dom M.S.dom (g * x) := by
    have b : len (jump M.f x) ≤ 1 / 10 := hx.elim (r x) (s x)
    exact .next best.path hx (by
      linarith only [change_vector M.f v (g * x), jump_triangle M.f g x, q, close, b])
  apply M.lap_le
  · intro x hx
    have step := (M.step_len g x).le.trans (r _ hx)
    have A := best.best _ (extend _ (.inl hx)) (z + M.step g x)
      ((len_add _ _).trans (by linarith only [sm, step]))
    have B := best.best _ best.path (z - M.step g x)
      ((len_sub _ _).trans (by linarith only [sm, step]))
    unfold diff at A B
    linarith only [A, B]
  intro y hy
  have A := best.best _ (extend _ (.inr hy)) z (by linarith)
  unfold diff at A
  linarith only [A]

end System
end BGT.Root
