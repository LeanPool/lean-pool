/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalClocks
public import LeanPool.WeightedClockIdentifiability.PhysicalInjection

/-! Full normalized physical coordinates from identified Green and actually
computed partial transfer entries. Observation/completion and simultaneous
chart genericity are separate prerequisites. -/

@[expose] public section

namespace CXS6106n.NormalizedInverse
open Matrix PhysicalClocks CXS61 PhysicalInjection PhysicalRankOne
noncomputable section
variable {H E ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι]

/-- The killed matrix uses only off-diagonal hidden rates. -/
theorem killed_congr_offdiag (r : H → ℝ) (k k' : Matrix H H ℝ)
    (hk : ∀ i j, i ≠ j → k' i j = k i j) :
    PrincipalInverse.killedMatrix r k' = PrincipalInverse.killedMatrix r k := by
  ext i j
  unfold PrincipalInverse.killedMatrix
  split_ifs with hij
  · subst j
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    exact hk i l (Finset.mem_erase.mp hl).1.symm
  · rw [hk j i (Ne.symm hij)]

omit [Fintype H] in
/-- Oriented physical current rows also ignore the rate diagonal. -/
theorem currentRows_congr_offdiag (src dst : E → H)
    (hd : ∀ e, src e ≠ dst e) (k k' : Matrix H H ℝ)
    (hk : ∀ i j, i ≠ j → k' i j = k i j) :
    currentRows src dst k' = currentRows src dst k := by
  ext e i
  simp only [currentRows, Matrix.of_apply, hk _ _ (hd e), hk _ _ (hd e).symm]

/-- A composed inverse component, valid against arbitrary positive normalized
competitors. Only the true model needs nonzero star diagonals and a driven
cycle. The premises are common physical Green and partial physical transfer
entries, not an observation table; no generic nonemptiness is claimed. -/
theorem partial_transfers_identify_normalized_physical_model
    (G : SimpleGraph H) (root : H) (hconn : ∀ i j, G.Reachable i j)
    (src dst : E → H) (hcover : IsOrientedEdgeCover G src dst)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (r r' a a' : H → ℝ) (k k' : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
    (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (hk' : ∀ i j, G.Adj i j → 0 < k' i j)
    (hzero : ∀ i j, i ≠ j → ¬G.Adj i j → k i j = 0)
    (hzero' : ∀ i j, i ≠ j → ¬G.Adj i j → k' i j = 0)
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (hG : PhysicalAffinity.green r k = PhysicalAffinity.green r' k')
    (hn : r root = 1) (hn' : r' root = 1)
    (hd : ∀ i, delta r a k i i ≠ 0)
    (hdiag : ∀ i, delta r a k i i = delta r' a' k' i i)
    (hedge : ∀ i j, G.Adj i j → delta r a k i j = delta r' a' k' i j)
    (anchor : E → H)
    (hsignal : ∀ e,
      hiddenSignal (PrincipalInverse.killedMatrix r k) a r src dst k
        (hiddenIncidence src dst) (anchor e) e =
      hiddenSignal (PrincipalInverse.killedMatrix r' k') a' r' src dst k'
        (hiddenIncidence src dst) (anchor e) e)
    (θ θ' : ℝ)
    (hbase : θ * PhysicalStationarity.stationaryLaw r k a (Sum.inl ()) =
      θ' * PhysicalStationarity.stationaryLaw r' k' a' (Sum.inl ())) :
    r' = r ∧ (∀ i j, i ≠ j → k' i j = k i j) ∧ a' = a ∧
    PhysicalStationarity.physicalGenerator r' k' a' =
      PhysicalStationarity.physicalGenerator r k a ∧ θ' = θ := by
  have hkn : ∀ i j, i ≠ j → 0 ≤ k i j := by
    intro i j hij
    by_cases hg : G.Adj i j
    · exact (hk i j hg).le
    · rw [hzero i j hij hg]
  have hkn' : ∀ i j, i ≠ j → 0 ≤ k' i j := by
    intro i j hij
    by_cases hg : G.Adj i j
    · exact (hk' i j hg).le
    · rw [hzero' i j hij hg]
  obtain ⟨hrr,hkk⟩ := measured_star_signals_fix_normalized_hidden_dynamics G root hconn
    r r' a a' k k' hr hr' hkn hkn' ha ha' hG hn hn' hd hdiag hedge
  have hS := killed_congr_offdiag r k k' hkk
  have hC := currentRows_congr_offdiag src dst
    (fun e => G.ne_of_adj (hcover.1 e)) k k' hkk
  have hsignal' : ∀ e,
      hiddenSignal (PrincipalInverse.killedMatrix r k) a r src dst k
        (hiddenIncidence src dst) (anchor e) e =
      hiddenSignal (PrincipalInverse.killedMatrix r k) a' r src dst k
        (hiddenIncidence src dst) (anchor e) e := by
    intro e
    have he := hsignal e
    rw [hrr,hS] at he
    simpa only [hiddenSignal,hC] using he
  have haa : a = a' := positive_injections_eq_of_row_anchored_hidden_signals G k src dst
    hcover hconn hk hzero v σ hcycle hdrive r a a' hr ha ha' anchor hsignal'
  have hgen : PhysicalStationarity.physicalGenerator r' k' a' =
      PhysicalStationarity.physicalGenerator r k a := by
    rw [hrr,←haa]
    simp only [PhysicalStationarity.physicalGenerator,hS]
  have hm : PhysicalStationarity.stationaryLaw r' k' a' (Sum.inl ()) =
      PhysicalStationarity.stationaryLaw r k a (Sum.inl ()) := by
    rw [hrr,←haa]
    simp only [PhysicalStationarity.stationaryLaw,PhysicalStationarity.occupationDenominator,
      PhysicalStationarity.hiddenOccupation,hS]
  have hmass : PhysicalStationarity.stationaryLaw r k a (Sum.inl ()) ≠ 0 := by
    exact inv_ne_zero (ne_of_gt (PhysicalStationarity.occupationDenominator_pos r k a
      hr hkn (fun i => (ha i).le)))
  rw [hm] at hbase
  exact ⟨hrr,hkk,haa.symm,hgen,(mul_right_cancel₀ hmass hbase).symm⟩

end
end CXS6106n.NormalizedInverse
