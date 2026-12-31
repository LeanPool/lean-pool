/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierConcreteGrouped
public import LeanPool.BeurlingHelson.FourierStandardizedStateProducts

/-! # Grouped step for terminal states -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTerminalGrouped
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierConcreteGates FourierMaskList
open FourierActualScan FourierActualChains FourierConcreteGrouped FourierStandardizedTerminal
open FourierStandardizedStateProducts FourierDiagonalProducts FourierHitCover FourierTerminalCover
open FourierSmoothGate FourierSmoothSelfCharge FourierListTermination FourierListCompression
    FourierAdaptiveCompression
open scoped BigOperators

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The chain context built from a good standardized state, with smoothing scale `m8delta M`. -/
def terminalContext (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L) : ChainContext L where
  θ := θ
  base := base
  δ := m8delta M
  γ := γ
  θm := hθm
  θbound := hθ
  basem := hbm
  wmem := fun i=>(hL.masks.each _ (List.get_mem _ _)).cont.measurable
  basebound := hb
  wbound := fun i=>(hL.masks.each _ (List.get_mem _ _)).bounds
  δpos := by
    unfold m8delta
    have hM0 : 0<M:=by linarith
    positivity
  γbound := hγ

theorem terminalContext_good (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ F : ℝ) (R h : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20)
    (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (hε : 0 ≤ ε) (hF : 0 ≤ F) (hclip : F + (h : ℝ) * (((levelCap M : ℝ) + 1) * ε) ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hBase0 : base 0 = 1)
    (hBase : StdRawWitness ν (lam / M) F (fun x => (base x : ℂ))) :
    SmallWitnessContext ν (terminalContext ν θ base M lam ε γ R L hM hγ hθm hθ hbm hb hL)
      h M lam F (((levelCap M:ℝ)+1)*ε) := by
  refine ⟨hM,hν,hlam,hlam1,hF,by positivity,hclip,rfl,?_,hL.masks,hunit,hBase0,hBase,?_⟩
  · unfold m8delta
    have hM0 : 0<M:=by linarith
    have hpow : (1:ℝ)≤M^3 := one_le_pow₀ hM
    rw [←mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0<10^12*M^4)).2
    -- rewrite with positive M and M³, used to avoid any floating calculation
    have hM4 : M≤M^4 := by nlinarith [mul_le_mul_of_nonneg_right hpow hM0.le]
    nlinarith
  · exact fun i=>std_state_row_raw ν M lam ε γ (by linarith) hlam hε base R L hL i

theorem terminalContext_rank (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R h0 : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20) (hγ0 : 0 < γ) (hr : M / γ ≤ h0)
    (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L) :
    ∀ A,(kept ν (terminalContext ν θ base M lam ε γ R L hM hγ hθm hθ hbm hb hL) A).card≤h0 := by
  intro A
  have hmass : actualMass ν base L ∅≤M := by
    unfold actualMass
    rw [rawMask_empty]
    have hh := integral_mono (unitIntegrable ν base hbm hb) (integrable_const (1:ℝ))
        (fun x=>(hb x).2)
    simp only [integral_const,smul_eq_mul,mul_one] at hh
    exact hh.trans hν
  have hdrop (i:Fin L.length) : γ≤actualDrop ν base L ∅ i := by
    unfold actualDrop
    rw [rawMask_empty]
    exact (hL.masks.each _ (List.get_mem _ i)).drop
  have hh := accepted_mass_rank ν base L γ M A hγ0 hbm
      (fun i=>(hL.masks.each _ (List.get_mem _ i)).cont.measurable)
    hb (fun i=>(hL.masks.each _ (List.get_mem _ i)).bounds) hmass hdrop
  change (accepted ν base L γ A).card≤h0
  exact_mod_cast hh.trans hr

omit [IsFiniteMeasure ν] in
/-- Replacing the terminal list length by its standardized bound in the grouped count. -/
theorem terminalContext_count_bound (base : ℝ → ℝ) (M lam ε γ : ℝ) (R h0 : ℕ)
    (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L) (B : ℝ)
    (hB : (((h0 + 1) * (levelCap M * R + 1) ^ h0 : ℕ) : ℝ) ≤ B) :
    (((h0 + 1) * (L.length + 1) ^ h0 : ℕ) : ℝ) ≤ B := by
  have hLen := std_state_length_bound ν base M lam ε γ R L hL
  apply le_trans _ hB
  exact_mod_cast Nat.mul_le_mul_left (h0 + 1)
    (Nat.pow_le_pow_left (by omega : L.length + 1 ≤ levelCap M * R + 1) h0)

/-- A terminal list obtained by the actual standardized construction feeds
the exact grouped step; rank and all raw/gate budgets are reconstructed,
not supplied independently. -/
theorem terminal_grouped_step (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ F : ℝ) (R h0 : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20) (hγ0 : 0 < γ) (hr : M / γ ≤ h0)
    (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (hε : 0 ≤ ε) (hF : 0 ≤ F)
        (hclip : F + ((4 * h0 + 2 : ℕ) : ℝ) * (((levelCap M : ℝ) + 1) * ε) ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hBase0 : base 0 = 1)
    (hBase : StdRawWitness ν (lam / M) F (fun x => (base x : ℂ)))
    (p : Finset (Fin L.length) → ℝ → ℝ) (hp : ∀ V, UniformContinuous (p V))
    (harg : ∀ V, V.card ≤ 4 * h0 + 2 → ∀ x, phaseExp (p V x) = maskedFourier ν θ
      (fun y => (rawMask base L V y : ℂ)) x /
      (‖maskedFourier ν θ (fun y => (rawMask base L V y : ℂ)) x‖ : ℂ))
    (C b₀ B : ℝ) (hC : 0 ≤ C) (hb₀ : 0 ≤ b₀)
    (hB : (((h0 + 1) * (levelCap M * R + 1) ^ h0 : ℕ) : ℝ) ≤ B)
    (hdef : ∀ A, accepted ν base L γ A ≠ ∅ → ∀ t, phaseDefect (p (accepted ν base L γ A)) t ≤ C)
    (N : ℕ) (hNo : ¬SeparatedIn (concreteHit ν θ base L (4*h0+2) M) (phaseDefect (p ∅)) b₀ N) :
    ∀ t,phaseDefect (p ∅) t≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+
      (4*(h0:ℝ)+3)*(4*Real.pi*M*(1-Real.log (smoothEps (m8delta M))))+1)) := by
  let ctx := terminalContext ν θ base M lam ε γ R L hM hγ hθm hθ hbm hb hL
  have hc := terminalContext_good ν θ base M lam ε γ F R (4*h0+2) L hM hγ hν hlam hlam1 hε hF hclip
    hθm hθ hbm hb hL hunit hBase0 hBase
  have hRank := terminalContext_rank ν θ base M lam ε γ R h0 L hM hγ hγ0 hr hν hθm hθ hbm hb hL
  have hB' := terminalContext_count_bound ν base M lam ε γ R h0 L hL B hB
  exact concrete_grouped_step ν ctx h0 M lam F (((levelCap M:ℝ)+1)*ε) hc hRank p hp harg C b₀ B hC
      hb₀ hB' hdef N hNo

end FourierTerminalGrouped

end
end FourierBank
