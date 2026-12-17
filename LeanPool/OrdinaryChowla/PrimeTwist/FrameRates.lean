/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.SceneGeometry
public import LeanPool.OrdinaryChowla.Subdirect.Projection
public import LeanPool.OrdinaryChowla.Terminal.Linked
public import LeanPool.OrdinaryChowla.StepDrop.Progression

/-!
# Rates for the two-step projection and the common form

A single increase in the logarithmic complexity exponent covers both
choices of side in the directed cut.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k l s d : ℕ}
  {G : Geometry s d} {x p q : ℝ}

theorem frame_increase {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e p) (hp : 0 ≤ p) (hpq : p ≤ q) : F.Bounds e q := by
  have h (n : ℕ) : (p + 2) ^ n ≤ (q + 2) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  exact ⟨fun i j => (hF.basis i j).trans (h _), fun i j => (hF.inverse i j).trans (h _),
    fun i j => (hF.horizontal i j).trans (h _), fun i => (hF.scalar i).trans (h _),
    hF.denominator.trans (exp_le_exp.mpr (h _)),
    fun i j => (hF.bracket i j).trans (exp_le_exp.mpr (h _))⟩

theorem nonabelian_step (h : ∃ x y : G.L, ⁅x, y⁆ ≠ 0) : 2 ≤ s := by
  by_contra! hs
  obtain ⟨x, y, hxy⟩ := h
  have hh : ⁅x, y⁆ ∈ Chowla.Subdirect.layer G.L s :=
    LieModule.antitone_lowerCentralSeries ℚ G.L G.L (show s ≤ 1 by omega)
      (Chowla.Subdirect.mem_comm x y)
  rw [Chowla.Subdirect.layer, G.model.filtration.lowerCentralSeries_eq_bot] at hh
  exact hxy hh

theorem links_increase {D : Scene} {z : ι → ℕ} {T : ι → Nil G} {E : Chowla.Lift.Edges ι}
    (h : Links D G z T E l) (hw : 0 < width D.h D.Q)
    (hp : 0 ≤ log (rate D.x l)) (hl : log (rate D.x l) ≤ log (rate D.x k)) :
    Links D G z T E k := by
  have hpow : (log (rate D.x l) + 2) ^ 8 ≤ (log (rate D.x k) + 2) ^ 8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  intro i j p q he
  obtain ⟨b, h₁, h₂, h₃, h₄, S, g, hg, hi, hj, φ, hφ, ha, hb⟩ := h he
  exact ⟨b, h₁, h₂, h₃, h₄, S, g, hg.mono _ hw hl, hi, hj, φ, hφ,
    fun i j => (ha i j).trans hpow, fun i j => (hb i j).trans hpow⟩

/-- Rate index allowing for the losses in the obstruction argument. -/
def obstructionIndex (k : ℕ) := (k + 2) * 109

/-- Scale comparisons required for transferring the chart data to an obstruction. -/
structure FrameRates (x : ℝ) (l k : ℕ) : Prop where
  nonneg : 0 ≤ log (rate x l)
  compare : log (rate x l) ≤ log (rate x (k + 1))
  height : (log (rate x l) + 2) ^ 101 ≤ log (rate x k)
  inverse : log (rate x k) ≤ log (rate x (k + 1))
  form : (log (rate x (k + 1)) + 2) ^ 109 ≤ log (rate x (obstructionIndex k))
  cut : 2 * rate x (k + 1) ≤ rate x (obstructionIndex k)

theorem eventually_frame_rates (l k : ℕ) (hk : (l + 1) * 101 ≤ k) :
    ∀ᶠ x : ℝ in atTop, FrameRates x l k := by
  filter_upwards [rate_comp l 101, rate_comp (k + 1) 109,
    tendsto_log_R.eventually_ge_atTop 2, R_tendsto.eventually_ge_atTop 1,
    (rate_atTop (k + 1) (Nat.succ_pos _)).eventually_ge_atTop 2]
    with x hl hf hx hR ht
  have hx₁ : 1 ≤ log (R x) := by linarith
  have hn (u : ℕ) := log_nonneg (rate_ge_one hR u)
  have hm {u v : ℕ} (huv : u ≤ v) := log_le_log (rate_pos x u) (rate_mono hx₁ huv)
  refine ⟨hn _, hm (by omega), ?_, hm (Nat.le_succ _), ?_, ?_⟩
  · refine le_trans ?_ (hl.trans (hm hk))
    exact pow_le_pow_left₀ (by linarith [hn l]) (by norm_num) _
  · refine le_trans ?_ hf
    exact pow_le_pow_left₀ (by linarith [hn (k + 1)]) (by norm_num) _
  · have hs := rate_nat_pow (A := 2) (by simpa using hx) (by linarith) (k + 1)
    exact (show 2 * rate x (k + 1) ≤ rate x (k + 1) ^ 2 by nlinarith).trans
      (hs.trans (rate_mono hx₁ (by unfold obstructionIndex; omega)))

theorem FrameRates.bracket (h : FrameRates x l k)
    {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e (log (rate x l))) : F.bracket.Bounded (rate x k) := by
  intro i j
  exact (hF.bracket i j).trans ((exp_le_exp.mpr h.height).trans_eq (exp_log (rate_pos ..)))

theorem FrameRates.bound (h : FrameRates x l k) : rate x (k + 1) ≤ rate x (obstructionIndex k) :=
  (le_mul_of_one_le_left (rate_pos ..).le (by norm_num : (1 : ℝ) ≤ 2)).trans h.cut

theorem cut_choice (S : Finset ι) (σ : ι → Bool) :
    ∃ o : Bool, ∃ V : Finset ι, V ⊆ S ∧ S.card ≤ 2 * V.card ∧ ∀ i ∈ V, σ i = o := by
  let U := S.filter fun i => σ i = true
  let W := S.filter fun i => ¬σ i = true
  have hc : U.card + W.card = S.card := card_filter_add_card_filter_not _
  rcases le_total W.card U.card with h|h
  · exact ⟨true, U, filter_subset .., by omega, fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨false, W, filter_subset .., by omega, ?_⟩
  intro i hi
  have h := (mem_filter.mp hi).2
  cases hi' : σ i
  · rfl
  exact (h hi').elim

end Chowla.PrimeTwist.Spectrum
