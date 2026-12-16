/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Count
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinRectangleChains
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinRectangleCount
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinSquareComparison
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinThirdLargest
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinThirdLargestAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinTailsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinTailsAuxArith

/-!
# Tail bounds in thin rectangles

Source: Part V, Section 6.2. Generic probability on a translate `Λ = c + S ℤ²` of `S ℤ²` (site `k ∈
ℤ²` at position
`pos k = c + S k`, `S > 0`; in Section 7 `S` is an even integer and `c` an integer vector). `Y k`
are nonnegative iid
(common law arbitrary: the "law index `n`" is the probability space and the field) and satisfy the
collection
assumption Part V, (6.4) (Part V, (6.4)), which is a hypothesis of this generic lemma (and is
proved for the access field by `collection`): for every deterministic coordinate square of radius `L
≥ 1` about any
`x`, the expected largest sum of `Y` over a list of sites whose successive displacements have both
coordinates
`≥ 2S` (index increments `≥ 2`; singletons and the empty list included) is `≤ C₀ L + C₁`.
For `E` in a fixed compact set `𝓔` of invertible matrices, `a > 0`, `H ≥ 0`, `m₀ ≥ 1`, consider
lists of sites in
which each site occurs at most `m₀` times with `E⁻¹ (z_j - z_i) ≥ -H (1,1)` for `i < j` and
`E⁻¹ z_i ∈ [-H, aN+H] × [-H, δN+H]` (Part V, Lemma 6.3 and (6.5)). For all `N ≥ 1`, integers `F ≥
1`, `0 ≤ δ ≤ F⁻²`, `T ≥ 1`:
`E sup_lists ∑_i Y_{z_i} 1{Y_{z_i} > T} ≤ C N/F + C_F + C_F (N+1)/√T`, `C` independent of `F`, and
both constants
independent of `N, T, δ, E`, the probability space, the field and the translate `c` (Part V, Lemma
6.3).
Proof: assembly of `thin_rectangle_chains` (four weakly increasing chains of rectangle indices),
`thin_rectangle_count` (`thin_rectangle_chains`', at most `m = ⌈C_* F²⌉` sites per rectangle),
`thin_square_comparison` (rectangle
maxima, with `b = ⌈√m⌉`, `I = ⌈aN/F²⌉ + 1`, `J = ⌈δN⌉ + 1`) and `thin_third_largest` (third largest
values, with
`A₀ = C₀ + C₁` from the collection assumption at `L = 1` about one site), plus the pointwise
inequality (Part V, (6.7))
`∑_{sites of a rectangle, with multiplicity} Y 1{Y > T} ≤ m₀ (2 M + m D 1{D > T})` and the
decomposition of the
`∑` over the four parity chains. The hypothesis `δ ≤ F⁻²` is used to bound `F δ N ≤ N/F`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Rectangles in the two ordered coordinates (Lemma 6.3). -/
theorem thin_tails.{v} (𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ)) (h𝓔 : IsCompact 𝓔)
    (hdet : ∀ E ∈ 𝓔, E.det ≠ 0) (S a H C₀ C₁ : ℝ) (hS : 0 < S) (ha : 0 < a) (hH : 0 ≤ H)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℕ, 1 ≤ F → ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ℤ × ℤ → Ω → ℝ≥0), (∀ k, Measurable (Y k)) → iIndepFun Y P →
        (∀ k k', IdentDistrib (Y k) (Y k') P P) →
        ∀ c : Fin 2 → ℝ,
        (∀ (x : Fin 2 → ℝ) (L : ℝ), 1 ≤ L →
          ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
              (_ : l.Pairwise (fun u v => 2 ≤ v.1 - u.1 ∧ 2 ≤ v.2 - u.2) ∧
                ∀ k ∈ l, |c 0 + S * (k.1 : ℝ) - x 0| ≤ L ∧ |c 1 + S * (k.2 : ℝ) - x 1| ≤ L),
              (l.map fun k => (Y k ω : ℝ≥0∞)).sum ∂P ≤ ENNReal.ofReal (C₀ * L + C₁)) →
        ∀ E ∈ 𝓔, ∀ N : ℕ, 1 ≤ N → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (F : ℝ) ^ 2 → ∀ T : ℝ, 1 ≤ T →
          let pos : ℤ × ℤ → Fin 2 → ℝ := fun k => ![c 0 + S * (k.1 : ℝ), c 1 + S * (k.2 : ℝ)]
          ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
              (_ : (∀ k, l.count k ≤ m₀) ∧
                l.Pairwise (fun u v => ∀ i : Fin 2, -H ≤ (E⁻¹ *ᵥ (pos v - pos u)) i) ∧
                ∀ k ∈ l, -H ≤ (E⁻¹ *ᵥ pos k) 0 ∧ (E⁻¹ *ᵥ pos k) 0 ≤ a * N + H ∧
                  -H ≤ (E⁻¹ *ᵥ pos k) 1 ∧ (E⁻¹ *ᵥ pos k) 1 ≤ δ * N + H),
              (l.map fun k => if T < (Y k ω : ℝ) then (Y k ω : ℝ≥0∞) else 0).sum ∂P ≤
            ENNReal.ofReal (C * N / F + C_F + C_F * ((N : ℝ) + 1) / Real.sqrt T) := by
  classical
  obtain ⟨Cs, hCs, hcnt⟩ := thin_rectangle_count 𝓔 h𝓔 hdet S H hS hH
  have hK1 : 1 ≤ ⌈Cs⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hCs).ne'
  set K : ℕ := ⌈Cs⌉₊ with hK
  have hKCs : Cs ≤ (K : ℝ) := Nat.le_ceil Cs
  refine ⟨8 * m₀ * C₀ * S * K * (4 * a + 8) + 1, by positivity, ?_⟩
  intro F hF
  have hF2 : 1 ≤ F ^ 2 := Nat.one_le_pow _ _ hF
  have hm1 : 1 ≤ K * F ^ 2 := Nat.mul_pos hK1 hF2
  have hb1 : 1 ≤ K * F := Nat.mul_pos hK1 hF
  obtain ⟨C₃, hC₃, h3⟩ := thin_third_largest (C₀ + C₁) (by positivity) (K * F ^ 2) hm1
  refine ⟨1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁) + 4 * m₀ * C₃ * (a + 5), by positivity, ?_⟩
  intro Ω _ P _ Y hYm hind hid c hcoll E hE N hN δ hδ0 hδF T hT pos
  set rect : ℤ × ℤ → ℤ × ℤ := fun k =>
    (⌊(E⁻¹ *ᵥ pos k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋, ⌊(E⁻¹ *ᵥ pos k) 1 / (H + 2)⌋) with hrect
  have hcount : ∀ idx, (ThinTailsAux.grp rect idx).Finite ∧
      (ThinTailsAux.grp rect idx).ncard ≤ K * F ^ 2 := by
    intro idx
    obtain ⟨hfin, hcard⟩ := hcnt c E hE F hF idx
    refine ⟨hfin, ?_⟩
    have h1 : ((ThinTailsAux.grp rect idx).ncard : ℝ) ≤ (K : ℝ) * (F : ℝ) ^ 2 :=
      hcard.trans (by gcongr)
    exact_mod_cast h1
  have hdisj : Pairwise fun idx idx' => Disjoint (ThinTailsAux.grp rect idx) (ThinTailsAux.grp rect
    idx') :=
    fun idx idx' hne => Set.disjoint_left.2 fun k hk hk' => hne (hk.symm.trans hk')
  have hcountb : ∀ idx, (ThinTailsAux.grp rect idx).Finite ∧
      (ThinTailsAux.grp rect idx).ncard ≤ (K * F) ^ 2 := by
    intro idx
    refine ⟨(hcount idx).1, (hcount idx).2.trans ?_⟩
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero K)
  set I : ℕ := ⌈a * N / (F : ℝ) ^ 2⌉₊ + 1 with hI
  set J : ℕ := ⌈δ * N⌉₊ + 1 with hJ
  have hSqr := thin_square_comparison S C₀ C₁ hS hC₀ hC₁ (K * F) hb1 Ω P Y hYm hind hid c hcoll
    (ThinTailsAux.grp rect) hdisj hcountb I J
  have hmean : ∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (C₀ + C₁) := by
    intro k
    have h1 := hcoll ![c 0 + S * (k.1 : ℝ), c 1 + S * (k.2 : ℝ)] 1 le_rfl
    refine le_trans (lintegral_mono fun ω => ?_) (h1.trans (by rw [mul_one]))
    refine le_iSup₂_of_le [k] ⟨List.pairwise_singleton _ _, ?_⟩ (by simp)
    intro k' hk'
    rw [List.mem_singleton] at hk'
    subst hk'
    simp
  have hThird := h3 Ω P Y hYm hind hmean (ThinTailsAux.grp rect) hdisj hcount I J T hT
  have hmeasD : Measurable (ThinTailsAux.supD rect (K * F ^ 2) I J Y T) := by
    refine ThinTailsAux.measurable_chainSup (ThinTailsAux.chainCond I J)
      (fun idx ω => ((K * F ^ 2 : ℕ) : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
        (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ ThinTailsAux.grp rect idx ∧ s.card = 3),
          ⨅ k ∈ s, (Y k ω : ℝ≥0∞))) (fun idx => ?_)
    exact measurable_const.mul ((measurable_id.indicator measurableSet_Ioi).comp
      (ThinThirdLargestAux.measurable_third fun k _ => hYm k))
  have hchains := thin_rectangle_chains S H a hS hH ha c E (hdet E hE) F N hF δ hδ0
  dsimp only at hchains
  have hpt : ∀ (ω : Ω) (l : List (ℤ × ℤ)), (l.Pairwise (fun u v => ∀ i : Fin 2, -H ≤ (E⁻¹ *ᵥ (pos v
    - pos u)) i)) →
      (∀ k ∈ l, -H ≤ (E⁻¹ *ᵥ pos k) 0 ∧ (E⁻¹ *ᵥ pos k) 0 ≤ a * N + H ∧
        -H ≤ (E⁻¹ *ᵥ pos k) 1 ∧ (E⁻¹ *ᵥ pos k) 1 ≤ δ * N + H) → (∀ k, l.count k ≤ m₀) →
      (l.map fun k => if T < (Y k ω : ℝ) then (Y k ω : ℝ≥0∞) else 0).sum ≤
        ((m₀ : ℝ≥0∞) * 4) * (2 * ThinTailsAux.supM rect I J Y ω +
          ThinTailsAux.supD rect (K * F ^ 2) I J Y T ω) := by
    intro ω l hpair hrange hcl
    obtain ⟨ch, hch, hcov⟩ := hchains l hpair hrange
    refine ThinTailsAux.tail_le_sup (K * F ^ 2) m₀ I J rect hcount Y T (by linarith) ω l hcl ch
      (fun i => ⟨(hch i).1, (hch i).2.1, fun idx hidx => ?_⟩) hcov
    obtain ⟨h1, h2, h3, h4⟩ := (hch i).2.2 idx hidx
    have hx0 : (0 : ℝ) ≤ a * N / (F : ℝ) ^ 2 := by positivity
    have hy0 : (0 : ℝ) ≤ δ * N := by positivity
    have hIx : a * N / (F : ℝ) ^ 2 + 1 ≤ (I : ℝ) := by
      rw [hI]; push_cast; linarith [Nat.le_ceil (a * N / (F : ℝ) ^ 2)]
    have hJx : δ * N + 1 ≤ (J : ℝ) := by
      rw [hJ]; push_cast; linarith [Nat.le_ceil (δ * N)]
    have hIi : (idx.1 : ℝ) ≤ ((I : ℤ) : ℝ) := by push_cast; linarith
    have hJi : (idx.2 : ℝ) ≤ ((J : ℤ) : ℝ) := by push_cast; linarith
    have hIi' : idx.1 ≤ (I : ℤ) := by exact_mod_cast hIi
    have hJi' : idx.2 ≤ (J : ℤ) := by exact_mod_cast hJi
    have hI1 : (1 : ℤ) ≤ I := by rw [hI]; omega
    have hJ1 : (1 : ℤ) ≤ J := by rw [hJ]; omega
    exact ⟨abs_le.2 ⟨by omega, hIi'⟩, abs_le.2 ⟨by omega, hJi'⟩⟩
  refine le_trans (lintegral_mono (g := fun ω => ((m₀ : ℝ≥0∞) * 4) *
    (2 * ThinTailsAux.supM rect I J Y ω + ThinTailsAux.supD rect (K * F ^ 2) I J Y T ω))
    fun ω => iSup₂_le fun l hl => hpt ω l hl.2.1 hl.2.2 hl.1) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top),
    lintegral_add_right _ hmeasD, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hu0 : 0 ≤ C₀ * (1 + S * ((K * F : ℕ) : ℝ) * (4 * ((I : ℝ) + 2 * J) + 1)) + C₁ :=
    by positivity
  have hv0 : 0 ≤ C₃ * ((I : ℝ) + J + 1) / Real.sqrt T := by positivity
  calc ((m₀ : ℝ≥0∞) * 4) * (2 * ∫⁻ ω, ThinTailsAux.supM rect I J Y ω ∂P +
        ∫⁻ ω, ThinTailsAux.supD rect (K * F ^ 2) I J Y T ω ∂P)
      ≤ ((m₀ : ℝ≥0∞) * 4) * (2 * ENNReal.ofReal (C₀ * (1 + S * ((K * F : ℕ) : ℝ) *
            (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) + ENNReal.ofReal (C₃ * ((I : ℝ) + J + 1) / Real.sqrt
              T)) := by
        gcongr
        · exact hSqr
        · exact hThird
    _ = ENNReal.ofReal (((m₀ : ℝ) * 4) * (2 * (C₀ * (1 + S * ((K * F : ℕ) : ℝ) *
            (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) + C₃ * ((I : ℝ) + J + 1) / Real.sqrt T)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) hv0, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((m₀ : ℝ) * 4) * (2 * (C₀ * (1 + S * ((K * F : ℕ) : ℝ) *
              (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) + C₃ * ((I : ℝ) + J + 1) / Real.sqrt T)
            = 8 * (m₀ : ℝ) * (C₀ * (1 + S * ((K * F : ℕ) : ℝ) *
              (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) +
              4 * m₀ * (C₃ * ((I : ℝ) + J + 1) / Real.sqrt T) := by ring
          _ ≤ _ := ThinTailsAux.final_bound a C₀ C₁ S T C₃ δ _ _ hS ha hC₀ hC₁ hC₃.le m₀ K F N hF
            hδ0 hδF
              hT rfl rfl

end AhlbergHoffman.Strict.Improvement
