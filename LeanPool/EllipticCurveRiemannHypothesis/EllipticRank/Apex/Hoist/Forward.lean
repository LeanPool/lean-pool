/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAPI
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Config.Basic

/-! # Forward worlds and long walls -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology

variable {S : Scene} {p : Nat.Primes} {α : Type}

namespace Hoist

open scoped Classical in
/-- Long uniform walls. -/
def Long (N : Word S (Cp p) α → ℝ) (t : ℝ) :=
  ∀ (F : Frame S) (U) (u : IsCell U), ∀ a : ℝ, a < 0 → (∀ q ∈ U, q.fst ≤ a) →
  ∀ f, (∀ i, ‖f i‖ ≤ 1) →
    N ((Word.leaf f).cut F U u) ≤ Real.exp (t*a)

open scoped Classical in
/-- Limiting forwardness: ghost evaluation has to vanish after
projection strictly negative. -/
lemma easy {ι : Type} {l : Filter ι} [l.NeBot] {t : ι → ℝ}
    {N : ι → Word S (Cp p) α → ℝ} {w : World S p α}
    (up : Tendsto t l atTop)
    (lim : Tendsto N l (𝓝 w.N))
    (long : ∀ᶠ i in l, Long (N i) (t i)) :
    w.Forward := by
  rintro F U u ⟨a,ha,low⟩ f
  refine (w.proj_eq_zero_iff F u f).mpr (fun j => ?_)
  have pos := Model.scale_pos p j
  have neg := mul_neg_of_pos_of_neg pos ha
  refine le_antisymm (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp lim _)
    (Real.tendsto_exp_atBot.comp (up.atTop_mul_const_of_neg neg)) ?_) (norm_nonneg _)
  refine long.mono (fun i h => h F _ _ _ neg ?_ _ (fun _ => W.norm_ghost_le ..))
  rintro _ ⟨q,hq,rfl⟩
  exact mul_le_mul_of_nonneg_left (low q hq).le pos.le

variable {K β : Type} [Field K] [NumberField K] [Finite β] [Nonempty β]
variable {H : Config.Costs S K} {v : FinEmb K p}

open scoped Classical in
lemma long_wall (R : Arena H v)
    {c : Config S K β} {ts} (ok : Valid c ts)
    {z : β → α} (held : c.Holds (S.core 0) z)
    {t} (pos : 0 ≤ t) (wall : c.Holds (S.core (-t)) z) :
    Long (R.N c ts 0 ∘ Word.map z) t := by
  intro F U u a _ low f unit
  rw [← neg_neg (t*a)]
  refine R.wall ok 0 F (-t • F.H) _ (held.comp f) ?_ (fun _ => unit _) u _ ?_
  · simp only [Frame.site, Frame.H, Scene.smul_up, Scene.Apt.site_xy_zero, Scene.shift_core,
        add_zero]
    exact wall.comp f
  · intro q hq
    rw [real_inner_smul_left,F.inner_H,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (low q hq) pos

end Hoist
end OAI.NumberTheory.EllipticRank.Apex
