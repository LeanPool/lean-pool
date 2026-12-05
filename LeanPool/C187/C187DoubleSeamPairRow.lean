/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalPairTermContraction

/-! # Double seam pair row -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace C187.PassB

noncomputable section

variable {n m : ℕ}
local notation "N" => (n + 1)
local notation "M" => (m + 1)
local notation "X" => Configuration N M
local notation "I" => Fin (N + M)

/-- At a double longitudinal seam, the exact total physical pair insertion equals
the planar contraction of the two summed population marginals. -/
theorem physicalMehler_allPair_doubleSeam {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (x : X) {p q : Fin N} {u v : Fin M} (hpq : p ≠ q) (huv : u ≠ v)
    (hN : ((configurationPopulationEquiv N M x).1 p).1 =
      ((configurationPopulationEquiv N M x).1 q).1)
    (hM : ((configurationPopulationEquiv N M x).2 u).1 =
      ((configurationPopulationEquiv N M x).2 v).1) :
    let a := (configurationPopulationEquiv N M x).1
    let b := (configurationPopulationEquiv N M x).2
    let F (r : KatoPlane × KatoPlane) := w (r.1 - r.2) *
      ((∑ i, populationMehlerMarginal ωx ωy t a i r.1) *
        (∑ j, populationMehlerMarginal ωx ωy t b j r.2))
    Integrable F ∧ (∫ y : X, configurationHarmonicMehler ωx ωy t x y *
      (configurationPairWeight w y * zeroCouplingWavefunction ωx ωy y)) = ∫ r, F r := by
  classical
  intro a b F
  let L := (labeledPairs (N + M)).filter fun s => s.2.val < N
  let R := (labeledPairs (N + M)).filter fun s => N ≤ s.1.val
  let K (i j : I) := physicalMehlerPairTerm ωx ωy t w x i j
  let G (s : Fin N × Fin M) (r : KatoPlane × KatoPlane) := w (r.1 - r.2) *
    (populationMehlerMarginal ωx ωy t a s.1 r.1 *
      populationMehlerMarginal ωx ωy t b s.2 r.2)
  have hG (s : Fin N × Fin M) := physicalMehlerPairTerm_cross hx hy ht hw hKato x s.1 s.2
  have hGint (s : Fin N × Fin M) : Integrable (G s) := (hG s).1
  have hF (r : KatoPlane × KatoPlane) : F r = ∑ s, G s r := by
    simp only [F, G, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hKall (i j : I) (h : i ≠ j) : Integrable (K i j) :=
    integrable_physicalMehler_pairTerm hx hy ht hw hKato i j h x
  have hLorder {s : I × I} (hs : s ∈ L) : s.1 < s.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hRorder {s : I × I} (hs : s ∈ R) : s.1 < s.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hL (s : I × I) (hs : s ∈ L) : (∫ y, K s.1 s.2 y) = 0 := by
    have horder := hLorder hs
    have h2 : s.2.val < N := (Finset.mem_filter.mp hs).2
    let i : Fin N := ⟨s.1.val, Nat.lt_trans (show s.1.val < s.2.val from horder) h2⟩
    let j : Fin N := ⟨s.2.val, h2⟩
    have hij : i ≠ j := fun he => (ne_of_lt horder) (Fin.ext (congrArg (fun k : Fin N => k.val) he))
    have hi : i.castAdd M = s.1 := Fin.ext rfl
    have hj : j.castAdd M = s.2 := Fin.ext rfl
    simpa only [K, hi, hj] using
      physicalMehlerPairTerm_first_zero hx hy ht hw hKato (by omega : 1 ≤ M) x hij huv hM
  have hR (s : I × I) (hs : s ∈ R) : (∫ y, K s.1 s.2 y) = 0 := by
    have horder := hRorder hs
    have h1 : N ≤ s.1.val := (Finset.mem_filter.mp hs).2
    have h2 : N ≤ s.2.val := h1.trans (Nat.le_of_lt (show s.1.val < s.2.val from horder))
    let i : Fin M := ⟨s.1.val - N, by have := s.1.isLt; omega⟩
    let j : Fin M := ⟨s.2.val - N, by have := s.2.isLt; omega⟩
    have hi : i.natAdd N = s.1 := Fin.ext (by change N + (s.1.val - N) = _; omega)
    have hj : j.natAdd N = s.2 := Fin.ext (by change N + (s.2.val - N) = _; omega)
    have hij : i ≠ j := fun he => (ne_of_lt horder) (by rw [← hi, ← hj, he])
    simpa only [K, hi, hj] using
      physicalMehlerPairTerm_second_zero hx hy ht hw hKato (by omega : 1 ≤ N) x hij hpq hN
  have hCint (s : Fin N × Fin M) : Integrable (K (s.1.castAdd M) (s.2.natAdd N)) := by
    apply hKall
    intro h
    have := congrArg (fun k : I => k.val) h
    have := s.1.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at *
    omega
  have hsum (y : X) :
      configurationHarmonicMehler ωx ωy t x y *
        (configurationPairWeight w y * zeroCouplingWavefunction ωx ωy y) =
      (∑ s ∈ L, K s.1 s.2 y) + (∑ s : Fin N × Fin M, K (s.1.castAdd M) (s.2.natAdd N) y) +
        (∑ s ∈ R, K s.1 s.2 y) := by
    rw [configurationPairWeight_population_split, configurationPairWeight_cross_population_sum]
    simp only [L, R, K, physicalMehlerPairTerm, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have hIL := integrable_finsetSum L (fun s hs => hKall s.1 s.2 (ne_of_lt (hLorder hs)))
  have hIR := integrable_finsetSum R (fun s hs => hKall s.1 s.2 (ne_of_lt (hRorder hs)))
  have hIC := integrable_finsetSum Finset.univ (fun s _ => hCint s)
  refine ⟨(integrable_finsetSum Finset.univ fun s _ => hGint s).congr
    (ae_of_all _ fun r => (hF r).symm), ?_⟩
  simp_rw [hsum, hF]
  have hAdd1 := integral_add (hIL.add hIC) hIR
  simp only [Pi.add_apply] at hAdd1
  rw [hAdd1, integral_add hIL hIC,
    integral_finsetSum L (fun s hs => hKall s.1 s.2 (ne_of_lt (hLorder hs))),
    integral_finsetSum R (fun s hs => hKall s.1 s.2 (ne_of_lt (hRorder hs))),
    integral_finsetSum Finset.univ (fun s _ => hCint s),
    integral_finsetSum Finset.univ (fun s _ => hGint s)]
  rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero hR, zero_add, add_zero]
  exact Finset.sum_congr rfl fun s _ => (hG s).2

end

end C187.PassB
