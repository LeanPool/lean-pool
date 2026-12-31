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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinTails
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TailLossAuxBasic

/-!
# Helpers for `tailLoss`: the tail loss of a field that is iid on every translate of `S ℤ²`

Let `J : ℤ² → Ω → [0, ∞]` be measurable, almost surely finite, iid on every translate `c + S ℤ²`,
and satisfy the
collection assumption for chains of increments `≥ 2 S` in a square, with constant `C (L + 1)`.
Splitting a list of
cells into the sublists in the `S²` translates and applying `thin_tails` to each (with `Y_k = J_{c +
S k}`, whose
collection assumption is that of `J` in the square of side `2 L`) gives the bound of `thin_tails`
multiplied by `S²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.TailLossAux

variable {Ω : Type} [MeasurableSpace Ω]

/-- The field `J` read on the translate `c + S ℤ²`, as a nonnegative real field indexed by `ℤ²`. -/
noncomputable def Y (S : ℕ) (c : ℤ × ℤ) (J : ℤ × ℤ → Ω → ℝ≥0∞) (k : ℤ × ℤ) (x : Ω) : ℝ≥0 :=
  (J (cell S c k) x).toNNReal

/-- The supremum over the retained lists of indices of the translate `c + S ℤ²` of the tail sum of
`J`.
-/
noncomputable def tailSup (S : ℕ) (c : ℤ × ℤ) (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (E : Matrix (Fin 2) (Fin 2) ℝ)
    (a Hord : ℝ) (m₀ Nl : ℕ) (δ T : ℝ) (x : Ω) : ℝ≥0∞ :=
  ⨆ (l : List (ℤ × ℤ))
    (_ : (∀ k, l.count k ≤ m₀) ∧
      l.Pairwise (fun u v => ∀ i : Fin 2,
        -Hord ≤ (E⁻¹ *ᵥ (cellCoord (cell S c v) - cellCoord (cell S c u))) i) ∧
      ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord (cell S c k)) 0 ∧
        (E⁻¹ *ᵥ cellCoord (cell S c k)) 0 ≤ a * Nl + Hord ∧
        -Hord ≤ (E⁻¹ *ᵥ cellCoord (cell S c k)) 1 ∧
        (E⁻¹ *ᵥ cellCoord (cell S c k)) 1 ≤ δ * Nl + Hord),
    (l.map fun k => if ENNReal.ofReal T < J (cell S c k) x then J (cell S c k) x else 0).sum

theorem measurable_list_sum_map {ι : Type*} (l : List ι) (g : ι → Ω → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) : Measurable fun x => (l.map fun i => g i x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a).add ih

theorem measurable_tailSup (S : ℕ) (c : ℤ × ℤ) (J : ℤ × ℤ → Ω → ℝ≥0∞) (hJm : ∀ z, Measurable (J z))
    (E : Matrix (Fin 2) (Fin 2) ℝ)
    (a Hord : ℝ) (m₀ Nl : ℕ) (δ T : ℝ) :
    Measurable (tailSup S c J E a Hord m₀ Nl δ T) := by
  unfold tailSup
  refine Measurable.iSup fun l => Measurable.iSup_Prop _ ?_
  refine measurable_list_sum_map l _ fun k => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (hJm _)) (hJm _) measurable_const

theorem sum_map_le_sum_map {ι : Type*} (l : List ι) (f g : ι → ℝ≥0∞) (h : ∀ i, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a) ih

theorem iIndepFun_Y {μ : Measure Ω} {S : ℕ} (hS : 0 < S) (c : ℤ × ℤ) (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (hind : iIndepFun (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
      J z.val) μ) :
    iIndepFun (Y S c J) μ := by
  have h1 := hind.precomp (g := fun k : ℤ × ℤ =>
    (⟨cell S c k, cell_dvd S c k⟩ : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2}))
    (fun k k' h => cell_injective hS c (congrArg Subtype.val h))
  exact h1.comp (fun _ => ENNReal.toNNReal) (fun _ => ENNReal.measurable_toNNReal)

theorem identDistrib_Y {μ : Measure Ω} {S : ℕ} (c : ℤ × ℤ) (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (hid : ∀ z z' : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 →
      (S : ℤ) ∣ z'.1 - c.1 → (S : ℤ) ∣ z'.2 - c.2 → IdentDistrib (J z) (J z') μ μ)
    (k k' : ℤ × ℤ) : IdentDistrib (Y S c J k) (Y S c J k') μ μ :=
  (hid _ _ (cell_dvd S c k).1 (cell_dvd S c k).2 (cell_dvd S c k').1 (cell_dvd S c k').2).comp
    ENNReal.measurable_toNNReal

theorem cellCoord_cell (S : ℕ) (c k : ℤ × ℤ) :
    cellCoord (cell S c k) =
      ![cellCoord c 0 + (S : ℝ) * (k.1 : ℝ), cellCoord c 1 + (S : ℝ) * (k.2 : ℝ)] := by
  ext i
  fin_cases i <;> simp [cellCoord, cell]

/-- The collection assumption of `thin_tails` for the field `Y` of the translate `c + S ℤ²`, from
that of `J`.
-/
theorem collection_Y {μ : Measure Ω} {S : ℕ} (J : ℤ × ℤ → Ω → ℝ≥0∞) (C : ℝ)
    (hcoll : ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
      ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
          (_ : l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) ∧
            ∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
              a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L),
          (l.map fun z => J z x).sum ∂μ ≤ ENNReal.ofReal (C * (L + 1)))
    (c : ℤ × ℤ) (x : Fin 2 → ℝ) (L : ℝ) (hL : 1 ≤ L) :
    ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
        (_ : l.Pairwise (fun u v => 2 ≤ v.1 - u.1 ∧ 2 ≤ v.2 - u.2) ∧
          ∀ k ∈ l, |cellCoord c 0 + (S : ℝ) * (k.1 : ℝ) - x 0| ≤ L ∧
            |cellCoord c 1 + (S : ℝ) * (k.2 : ℝ) - x 1| ≤ L),
        (l.map fun k => (Y S c J k ω : ℝ≥0∞)).sum ∂μ ≤ ENNReal.ofReal (2 * C * L + C) := by
  have h := hcoll c (x 0 - L, x 1 - L) (2 * L) (by linarith)
  refine le_trans (lintegral_mono fun ω => ?_) (h.trans (le_of_eq (by congr 1; ring)))
  refine iSup₂_le fun l hl => ?_
  obtain ⟨hpair, hmem⟩ := hl
  refine le_trans ?_ (le_iSup₂_of_le (l.map (cell S c)) ?_ le_rfl)
  · rw [List.map_map]
    exact sum_map_le_sum_map l _ _ fun k => ENNReal.coe_toNNReal_le_self
  · refine ⟨?_, ?_⟩
    · rw [List.pairwise_map]
      refine hpair.imp fun {u v} huv => ?_
      simp only [cell]
      constructor
      · have := huv.1
        nlinarith [(Int.natCast_nonneg S)]
      · have := huv.2
        nlinarith [(Int.natCast_nonneg S)]
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
      obtain ⟨h1, h2⟩ := hmem k hk
      obtain ⟨h1a, h1b⟩ := abs_le.1 h1
      obtain ⟨h2a, h2b⟩ := abs_le.1 h2
      have e0 : cellCoord c 0 = (c.1 : ℝ) := by simp [cellCoord]
      have e1 : cellCoord c 1 = (c.2 : ℝ) := by simp [cellCoord]
      rw [e0] at h1a h1b
      rw [e1] at h2a h2b
      refine ⟨(cell_dvd S c k).1, (cell_dvd S c k).2, ?_, ?_, ?_, ?_⟩ <;>
        simp only [cell] <;> push_cast <;> linarith

omit [MeasurableSpace Ω] in
/-- The tail sum over the retained lists of cells is at most the sum over the translates of `S ℤ²`
of the
suprema over the retained lists of indices. -/
theorem tail_le_sum_tailSup {S : ℕ} (hS : 0 < S) (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (a Hord : ℝ) (m₀ Nl : ℕ) (δ T : ℝ) (x : Ω) :
    (⨆ (l : List (ℤ × ℤ))
      (_ : (∀ k, l.count k ≤ m₀) ∧
        l.Pairwise (fun u v => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord v - cellCoord u)) i) ∧
        ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nl + Hord ∧
          -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nl + Hord),
      (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum) ≤
    ∑ c ∈ cls S, tailSup S c J E a Hord m₀ Nl δ T x := by
  refine iSup₂_le fun l hl => ?_
  obtain ⟨hcount, hpair, hbox⟩ := hl
  rw [sum_map_split hS]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨l', hl'⟩ := exists_lift_sub (S := S) c l
  rw [← hl', List.map_map]
  unfold tailSup
  refine le_iSup₂_of_le l' ⟨?_, ?_, ?_⟩ le_rfl
  · intro k
    have h1 := List.count_map_of_injective l' (cell S c) (cell_injective hS c) k
    rw [← h1, hl']
    exact ((sub_sublist S c l).count_le _).trans (hcount _)
  · have hp : (l'.map (cell S c)).Pairwise (fun u v => ∀ i : Fin 2,
        -Hord ≤ (E⁻¹ *ᵥ (cellCoord v - cellCoord u)) i) := by
      rw [hl']
      exact List.Pairwise.sublist (sub_sublist S c l) hpair
    exact List.pairwise_map.1 hp
  · intro k hk
    have hmem : cell S c k ∈ sub S c l := by
      rw [← hl']
      exact List.mem_map_of_mem hk
    exact hbox _ (mem_sub hmem).1

omit [MeasurableSpace Ω] in
/-- On the event that `J` is finite, the tail sum of `J` is that of `Y`. -/
theorem tailSup_le_thin {S : ℕ} {c : ℤ × ℤ} (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (a Hord : ℝ) (m₀ Nl : ℕ) (δ T : ℝ) (hT : 0 ≤ T) (x : Ω)
    (hx : ∀ z, J z x < ⊤) (pos : ℤ × ℤ → Fin 2 → ℝ) (hpos : ∀ k, pos k = cellCoord (cell S c k)) :
    tailSup S c J E a Hord m₀ Nl δ T x ≤
      ⨆ (l : List (ℤ × ℤ))
        (_ : (∀ k, l.count k ≤ m₀) ∧
          l.Pairwise (fun u v => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (pos v - pos u)) i) ∧
          ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ pos k) 0 ∧ (E⁻¹ *ᵥ pos k) 0 ≤ a * Nl + Hord ∧
            -Hord ≤ (E⁻¹ *ᵥ pos k) 1 ∧ (E⁻¹ *ᵥ pos k) 1 ≤ δ * Nl + Hord),
        (l.map fun k => if T < (Y S c J k x : ℝ) then (Y S c J k x : ℝ≥0∞) else 0).sum := by
  unfold tailSup
  refine iSup₂_le fun l hl => ?_
  simp only [hpos]
  refine le_iSup₂_of_le l hl (le_of_eq ?_)
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  have hne : J (cell S c k) x ≠ ⊤ := (hx _).ne
  have h1 : (Y S c J k x : ℝ≥0∞) = J (cell S c k) x := ENNReal.coe_toNNReal hne
  have h2 : (Y S c J k x : ℝ) = (J (cell S c k) x).toReal := rfl
  rw [h1, h2]
  exact if_congr (ENNReal.ofReal_lt_iff_lt_toReal hT hne) rfl rfl

/-- The tail loss of a field that is iid on every translate of `S ℤ²` and satisfies the collection
assumption in
every square (the constants `C'`, `C_F` are chosen before the field). -/
theorem tail_loss (S : ℕ) (hS : 0 < S) (C : ℝ) (hC : 0 ≤ C)
    (𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ)) (h𝓔 : IsCompact 𝓔) (hdet : ∀ E ∈ 𝓔, E.det ≠ 0)
    (a Hord : ℝ) (ha : 0 < a) (hH : 0 ≤ Hord) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ F' : ℕ, 1 ≤ F' → ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (J : ℤ × ℤ → Ω → ℝ≥0∞), (∀ z, Measurable (J z)) → (∀ᵐ x ∂μ, ∀ z, J z x < ⊤) →
        (∀ c : ℤ × ℤ, iIndepFun
          (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} => J z.val) μ) →
        (∀ c z z' : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 →
          (S : ℤ) ∣ z'.1 - c.1 → (S : ℤ) ∣ z'.2 - c.2 → IdentDistrib (J z) (J z') μ μ) →
        (∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
          ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
              (_ : l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) ∧
                ∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
                  a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L),
              (l.map fun z => J z x).sum ∂μ ≤ ENNReal.ofReal (C * (L + 1))) →
        ∀ E ∈ 𝓔, ∀ Nl : ℕ, 1 ≤ Nl → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (F' : ℝ) ^ 2 → ∀ T : ℝ, 1 ≤ T →
          ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
              (_ : (∀ k, l.count k ≤ m₀) ∧
                l.Pairwise (fun u v => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord v - cellCoord u)) i)
                ∧
                ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nl + Hord ∧
                  -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nl + Hord),
              (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum ∂μ ≤
            ENNReal.ofReal (C' * Nl / F' + C_F + C_F * ((Nl : ℝ) + 1) / Real.sqrt T) := by
  classical
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨C₁, hC₁, hthin⟩ := thin_tails.{0} 𝓔 h𝓔 hdet (S : ℝ) a Hord (2 * C) C hS' ha hH
    (by positivity) hC m₀ hm₀
  have hSS : (0 : ℝ) < ((S * S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hS hS
  refine ⟨((S * S : ℕ) : ℝ) * C₁, by positivity, fun F' hF' => ?_⟩
  obtain ⟨C₂, hC₂, hF⟩ := hthin F' hF'
  refine ⟨((S * S : ℕ) : ℝ) * C₂, by positivity,
    fun Ω _ μ _ J hJm hfin hind hid hcoll E hE Nl hNl δ hδ0 hδF T hT => ?_⟩
  have hclass : ∀ c ∈ cls S, ∫⁻ x, tailSup S c J E a Hord m₀ Nl δ T x ∂μ ≤
      ENNReal.ofReal (C₁ * Nl / F' + C₂ + C₂ * ((Nl : ℝ) + 1) / Real.sqrt T) := by
    intro c _
    have key := hF Ω μ (Y S c J) (fun k => ENNReal.measurable_toNNReal.comp (hJm _))
      (iIndepFun_Y hS c J (hind c)) (identDistrib_Y c J (hid c)) (cellCoord c)
      (collection_Y J C hcoll c) E hE Nl hNl δ hδ0 hδF T hT
    dsimp only at key
    refine le_trans (lintegral_mono_ae ?_) key
    filter_upwards [hfin] with x hx
    exact tailSup_le_thin J E a Hord m₀ Nl δ T (by linarith) x hx _ fun k => (cellCoord_cell S c
    k).symm
  calc ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
          (_ : (∀ k, l.count k ≤ m₀) ∧
            l.Pairwise (fun u v => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord v - cellCoord u)) i) ∧
            ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nl + Hord ∧
              -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nl + Hord),
          (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum ∂μ
      ≤ ∫⁻ x, ∑ c ∈ cls S, tailSup S c J E a Hord m₀ Nl δ T x ∂μ :=
        lintegral_mono fun x => tail_le_sum_tailSup hS J E a Hord m₀ Nl δ T x
    _ = ∑ c ∈ cls S, ∫⁻ x, tailSup S c J E a Hord m₀ Nl δ T x ∂μ :=
        lintegral_finsetSum _ fun c _ => measurable_tailSup S c J hJm E a Hord m₀ Nl δ T
    _ ≤ ∑ _c ∈ cls S, ENNReal.ofReal (C₁ * Nl / F' + C₂ + C₂ * ((Nl : ℝ) + 1) / Real.sqrt T) :=
        Finset.sum_le_sum hclass
    _ = ENNReal.ofReal (((S * S : ℕ) : ℝ) *
          (C₁ * Nl / F' + C₂ + C₂ * ((Nl : ℝ) + 1) / Real.sqrt T)) := by
        rw [Finset.sum_const, card_cls, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ = _ := by
        congr 1
        ring

end AhlbergHoffman.Strict.Improvement.TailLossAux
