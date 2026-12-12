/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.TopologyByExample.Spaces.CompactUltrafilterSpaces
public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.CompactScatteredAndT1Biconnected
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.PointAttachment
public import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD

/-!
# Compact T₁ and T₀ non-strongly-connected biconnected spaces

This file constructs three pure-ZFC compact, paracompact, non-normal, non-strongly-connected
biconnected spaces settling the remaining compact biconnected rows of the 30-property study:

1. `TopologyByExample.CantorFiberSpace`: an auxiliary compact, T₁, totally disconnected topology
   on `C × C` (where `C = ℕ → Bool`) admitting a continuous surjection onto `[0, 1]` whose fibres
   over `1` are hit by every nonempty clopen subset.
2. `TopologyByExample.CompactDispersionCantor`: the quotient of `CantorFiberSpace` collapsing the
   height-`1` fibre to a single apex. It is compact, T₁, has a dispersion point, and is not
   strongly connected.
3. `TopologyByExample.AttachedCompactDispersionCantor`: `PointAttachment` at the apex of
   `CompactDispersionCantor`. It is compact, T₀, not T₁, has a dispersion point, and is neither
   strongly connected, path connected, nor locally connected.
4. `TopologyByExample.CompactUltrafilterCantor`: `(ℕ ∪ {∞}) ⊔ CantorFiberSpace`, attaching the
   height-`1` fibre to `hyperfilter ℕ`. It is compact, T₁, biconnected, dispersion-free, and not
   strongly connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ### Binary surjection from the Cantor space onto `[0, 1]` -/

section CantorSurjection

/-- The all-`true` point of the Cantor space `ℕ → Bool`. -/
def cantorTop : ℕ → Bool := fun _ ↦ true

/-- The all-`false` point of the Cantor space `ℕ → Bool`. -/
def cantorBot : ℕ → Bool := fun _ ↦ false

/-- Standard binary expansion map `ℕ → Bool → ℝ`, mapping onto `[0, 1]`. -/
def cantorToUnit (c : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if c n then ((1 : ℝ) / 2) ^ (n + 1) else 0

private theorem hasSum_half_pow_succ : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
  have h0 : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) 2 := by
    simpa [one_div] using hasSum_geometric_two
  have h1 : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ n) ((1 / 2) * 2) :=
    h0.mul_left (1 / 2)
  simpa [pow_succ', mul_comm] using h1

private theorem summable_half_pow_succ : Summable (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) :=
  hasSum_half_pow_succ.summable

private theorem summable_cantorToUnit (c : ℕ → Bool) :
    Summable (fun n : ℕ ↦ if c n then ((1 : ℝ) / 2) ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> positivity)
    (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
    summable_half_pow_succ

/-- `cantorToUnit` is continuous on the Cantor space `ℕ → Bool`. -/
theorem continuous_cantorToUnit : Continuous cantorToUnit := by
  refine continuous_tsum (f := fun (n : ℕ) (c : ℕ → Bool) ↦
      if c n then ((1 : ℝ) / 2) ^ (n + 1) else 0)
    (u := fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1))
    (fun n ↦ ?_) summable_half_pow_succ (fun n c ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then ((1 : ℝ) / 2) ^ (n + 1) else 0)).comp (continuous_apply n)
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity

theorem cantorToUnit_nonneg (c : ℕ → Bool) : 0 ≤ cantorToUnit c :=
  tsum_nonneg fun n ↦ by split_ifs <;> positivity

theorem cantorToUnit_le_one (c : ℕ → Bool) : cantorToUnit c ≤ 1 := by
  calc cantorToUnit c
      ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) :=
        (summable_cantorToUnit c).tsum_le_tsum
          (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
          summable_half_pow_succ
    _ = 1 := hasSum_half_pow_succ.tsum_eq

theorem cantorToUnit_bot : cantorToUnit cantorBot = 0 := by
  simp [cantorToUnit, cantorBot]

theorem cantorToUnit_top : cantorToUnit cantorTop = 1 := by
  simpa [cantorToUnit, cantorTop] using hasSum_half_pow_succ.tsum_eq

theorem cantorToUnit_eq_one_iff {c : ℕ → Bool} : cantorToUnit c = 1 ↔ c = cantorTop := by
  constructor
  · intro hc
    funext k
    by_contra hck
    have hck_false : c k = false := by cases h : c k <;> simp_all [cantorTop]
    have hlt : cantorToUnit c < 1 := by
      rw [← hasSum_half_pow_succ.tsum_eq]
      exact (summable_cantorToUnit c).tsum_lt_tsum (i := k)
        (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
        (by simp [hck_false])
        summable_half_pow_succ
    linarith
  · rintro rfl
    exact cantorToUnit_top

private def binaryRem (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => if (1 : ℝ) / 2 ≤ binaryRem t n then 2 * binaryRem t n - 1 else 2 * binaryRem t n

private def binaryDigits (t : ℝ) (n : ℕ) : Bool :=
  decide ((1 : ℝ) / 2 ≤ binaryRem t n)

private theorem binaryRem_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 0 ≤ binaryRem t n ∧ binaryRem t n ≤ 1 := by
  intro n
  induction n with
  | zero => exact ⟨ht0, ht1⟩
  | succ n ih =>
    simp only [binaryRem]
    split_ifs with h <;> constructor <;> linarith

private theorem binary_expansion_step (t : ℝ) :
    ∀ N : ℕ, t =
      (∑ n ∈ Finset.range N, if binaryDigits t n then ((1 : ℝ) / 2) ^ (n + 1) else 0) +
      binaryRem t N * ((1 : ℝ) / 2) ^ N := by
  intro N
  induction N with
  | zero => simp [binaryRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        (if binaryDigits t N then ((1 : ℝ) / 2) ^ (N + 1) else 0) +
          binaryRem t (N + 1) * ((1 : ℝ) / 2) ^ (N + 1) =
        binaryRem t N * ((1 : ℝ) / 2) ^ N := by
      simp only [binaryDigits, binaryRem, decide_eq_true_eq]
      split_ifs <;> ring
    rw [hstep]
    exact ih

/-- Every `t ∈ [0, 1]` lies in the range of `cantorToUnit`. -/
theorem range_cantorToUnit : range cantorToUnit = Icc (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨cantorToUnit_nonneg c, cantorToUnit_le_one c⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨binaryDigits t, ?_⟩
    have hsum : HasSum (fun n : ℕ ↦ if binaryDigits t n then ((1 : ℝ) / 2) ^ (n + 1) else 0) t := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by split_ifs <;> positivity)]
      have hrem : Tendsto (fun N : ℕ ↦ binaryRem t N * ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) := by
        refine squeeze_zero (fun N ↦ mul_nonneg (binaryRem_mem_Icc ht0 ht1 N).1 (by positivity))
          (fun N ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num))
        calc binaryRem t N * ((1 : ℝ) / 2) ^ N
            ≤ 1 * ((1 : ℝ) / 2) ^ N :=
              mul_le_mul_of_nonneg_right (binaryRem_mem_Icc ht0 ht1 N).2 (by positivity)
          _ = ((1 : ℝ) / 2) ^ N := one_mul _
      have hsub : Tendsto (fun N : ℕ ↦ t - binaryRem t N * ((1 : ℝ) / 2) ^ N) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hrem
      refine hsub.congr fun N ↦ ?_
      linarith [binary_expansion_step t N]
    exact hsum.tsum_eq

/-- `ℕ → Bool` has no isolated points. -/
private theorem cantor_exists_ne_of_isOpen {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {c : ℕ → Bool} (hcW : c ∈ W) : ∃ c' ∈ W, c' ≠ c := by
  obtain ⟨I, U, hUo, hsub⟩ := isOpen_pi_iff.mp hWo c hcW
  let N : ℕ := I.sup id + 1
  have hN : N ∉ I := fun h ↦ by
    have : N ≤ I.sup id := Finset.le_sup (f := id) h
    omega
  let c' : ℕ → Bool := Function.update c N (!c N)
  refine ⟨c', hsub ?_, fun h ↦ ?_⟩
  · intro i hi
    have hiN : i ≠ N := fun h ↦ hN (h ▸ hi)
    simpa [c', hiN] using (hUo i hi).2
  · have := congrFun h N
    simp [c'] at this

end CantorSurjection

/-! ### Auxiliary compact T₁ totally disconnected space `CantorFiberSpace` -/

/-- `(ℕ → Bool) × (ℕ → Bool)` equipped with a coarser compact T₁ totally disconnected topology
in which pairs `(x, y₁)` and `(x, y₂)` with `cantorToUnit y₁ = cantorToUnit y₂` cannot be separated
by disjoint open sets. -/
structure CantorFiberSpace : Type where
  /-- First (horizontal) Cantor coordinate. -/
  fst : ℕ → Bool
  /-- Second (vertical) Cantor coordinate. -/
  snd : ℕ → Bool

namespace CantorFiberSpace

/-- Topology on `CantorFiberSpace`. -/
instance instTopologicalSpace : TopologicalSpace CantorFiberSpace where
  IsOpen U :=
    ∀ p ∈ U,
      ∃ (A B : Set (ℕ → Bool)) (J : Set ℝ),
        IsOpen A ∧ p.fst ∈ A ∧
        IsOpen B ∧ p.snd ∈ B ∧
        IsOpen J ∧ cantorToUnit p.snd ∈ J ∧
        (∀ y' ∈ B, (⟨p.fst, y'⟩ : CantorFiberSpace) ∈ U) ∧
        (∀ x' ∈ A, x' ≠ p.fst → ∀ y' : ℕ → Bool,
          cantorToUnit y' ∈ J → (⟨x', y'⟩ : CantorFiberSpace) ∈ U)
  isOpen_univ _ _ :=
    ⟨univ, univ, univ, isOpen_univ, mem_univ _, isOpen_univ, mem_univ _, isOpen_univ, mem_univ _,
      fun _ _ ↦ mem_univ _, fun _ _ _ _ _ ↦ mem_univ _⟩
  isOpen_inter U₁ U₂ h₁ h₂ p hp := by
    obtain ⟨A₁, B₁, J₁, hA₁o, hpA₁, hB₁o, hpB₁, hJ₁o, hpJ₁, hV₁, hH₁⟩ := h₁ p hp.1
    obtain ⟨A₂, B₂, J₂, hA₂o, hpA₂, hB₂o, hpB₂, hJ₂o, hpJ₂, hV₂, hH₂⟩ := h₂ p hp.2
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, J₁ ∩ J₂,
      hA₁o.inter hA₂o, ⟨hpA₁, hpA₂⟩,
      hB₁o.inter hB₂o, ⟨hpB₁, hpB₂⟩,
      hJ₁o.inter hJ₂o, ⟨hpJ₁, hpJ₂⟩,
      fun y' hy' ↦ ⟨hV₁ y' hy'.1, hV₂ y' hy'.2⟩,
      fun x' hx' hne y' hy' ↦ ⟨hH₁ x' hx'.1 hne y' hy'.1, hH₂ x' hx'.2 hne y' hy'.2⟩⟩
  isOpen_sUnion S hS p hp := by
    obtain ⟨U, hUS, hpU⟩ := hp
    obtain ⟨A, B, J, hAo, hpA, hBo, hpB, hJo, hpJ, hV, hH⟩ := hS U hUS p hpU
    exact ⟨A, B, J, hAo, hpA, hBo, hpB, hJo, hpJ,
      fun y' hy' ↦ ⟨U, hUS, hV y' hy'⟩,
      fun x' hx' hne y' hy' ↦ ⟨U, hUS, hH x' hx' hne y' hy'⟩⟩

theorem isOpen_iff {U : Set CantorFiberSpace} :
    IsOpen U ↔
      ∀ p ∈ U,
        ∃ (A B : Set (ℕ → Bool)) (J : Set ℝ),
          IsOpen A ∧ p.fst ∈ A ∧
          IsOpen B ∧ p.snd ∈ B ∧
          IsOpen J ∧ cantorToUnit p.snd ∈ J ∧
          (∀ y' ∈ B, (⟨p.fst, y'⟩ : CantorFiberSpace) ∈ U) ∧
          (∀ x' ∈ A, x' ≠ p.fst → ∀ y' : ℕ → Bool,
            cantorToUnit y' ∈ J → (⟨x', y'⟩ : CantorFiberSpace) ∈ U) :=
  Iff.rfl

/-- The identity map from the product Cantor space `(ℕ → Bool) × (ℕ → Bool)` onto
`CantorFiberSpace` is continuous. -/
theorem continuous_ofProd :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (⟨p.1, p.2⟩ : CantorFiberSpace)) := by
  rw [continuous_def]
  intro U hUo
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨A, B, J, hAo, hpA, hBo, hpB, hJo, hpJ, hV, hH⟩ := hUo ⟨p.1, p.2⟩ hp
  refine ⟨A ×ˢ (B ∩ cantorToUnit ⁻¹' J), ?_,
    hAo.prod (hBo.inter (hJo.preimage continuous_cantorToUnit)), ⟨hpA, hpB, hpJ⟩⟩
  rintro ⟨x', y'⟩ ⟨hx'A, hy'B, hy'J⟩
  by_cases hxx : x' = p.1
  · subst hxx
    exact hV y' hy'B
  · exact hH x' hx'A hxx y' hy'J

/-- `CantorFiberSpace` is compact, being a continuous image of `(ℕ → Bool) × (ℕ → Bool)`. -/
instance compactSpace : CompactSpace CantorFiberSpace := by
  rw [← isCompact_univ_iff]
  have hrange : range (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (⟨p.1, p.2⟩ : CantorFiberSpace)) = univ :=
    eq_univ_of_forall fun ⟨x, y⟩ ↦ ⟨(x, y), rfl⟩
  rw [← hrange, ← image_univ]
  exact isCompact_univ.image continuous_ofProd

/-- The first projection `CantorFiberSpace → (ℕ → Bool)` is continuous. -/
theorem continuous_fst : Continuous (fun p : CantorFiberSpace ↦ p.fst) := by
  rw [continuous_def]
  intro A hAo p hpA
  exact ⟨A, univ, univ, hAo, hpA, isOpen_univ, mem_univ _, isOpen_univ, mem_univ _,
    fun _ _ ↦ hpA, fun _ hx' _ _ _ ↦ hx'⟩

/-- The height map `p ↦ cantorToUnit p.snd` is continuous on `CantorFiberSpace`. -/
theorem continuous_height : Continuous (fun p : CantorFiberSpace ↦ cantorToUnit p.snd) := by
  rw [continuous_def]
  intro J hJo p hpJ
  exact ⟨univ, cantorToUnit ⁻¹' J, J, isOpen_univ, mem_univ _,
    hJo.preimage continuous_cantorToUnit, hpJ, hJo, hpJ,
    fun _ hy' ↦ hy', fun _ _ _ _ hy' ↦ hy'⟩

/-- For any fixed `x : ℕ → Bool` and open `B ⊆ ℕ → Bool`, the set `{p | p.fst = x → p.snd ∈ B}` is
open in `CantorFiberSpace`. -/
theorem isOpen_slice_imp (x : ℕ → Bool) {B : Set (ℕ → Bool)} (hBo : IsOpen B) :
    IsOpen {p : CantorFiberSpace | p.fst = x → p.snd ∈ B} := by
  intro p hp
  by_cases hpx : p.fst = x
  · refine ⟨univ, B, univ, isOpen_univ, mem_univ _, hBo, hp hpx, isOpen_univ, mem_univ _,
      fun y' hy' _ ↦ hy', fun x' _ hne _ _ hx' ↦ (hne (hx'.trans hpx.symm)).elim⟩
  · refine ⟨{x}ᶜ, univ, univ, isClosed_singleton.isOpen_compl, hpx, isOpen_univ, mem_univ _,
      isOpen_univ, mem_univ _, fun _ _ h ↦ (hpx h).elim, fun x' hx' _ _ _ h ↦ (hx' h).elim⟩

/-- `CantorFiberSpace` is T₁. -/
instance t1Space : T1Space CantorFiberSpace := by
  refine ⟨fun ⟨x, y⟩ ↦ isOpen_compl_iff.mp ?_⟩
  have heq : ({⟨x, y⟩}ᶜ : Set CantorFiberSpace) =
      {p : CantorFiberSpace | p.fst = x → p.snd ∈ ({y}ᶜ : Set (ℕ → Bool))} := by
    ext ⟨x', y'⟩
    simp only [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, CantorFiberSpace.mk.injEq, not_and]
  rw [heq]
  exact isOpen_slice_imp x isClosed_singleton.isOpen_compl

/-- `CantorFiberSpace` is totally disconnected. -/
instance totallyDisconnectedSpace : TotallyDisconnectedSpace CantorFiberSpace := by
  refine ⟨fun S _ hS p hp q hq ↦ ?_⟩
  have hfst : p.fst = q.fst := by
    have himg : IsPreconnected ((fun r : CantorFiberSpace ↦ r.fst) '' S) :=
      hS.image _ continuous_fst.continuousOn
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  cases p with | mk xp yp =>
  cases q with | mk xq yq =>
  dsimp only at hfst
  subst hfst
  congr 1
  funext k
  by_contra hne
  let B₁ : Set (ℕ → Bool) := {y | y k = yp k}
  let B₂ : Set (ℕ → Bool) := {y | y k ≠ yp k}
  have hB₁o : IsOpen B₁ :=
    (isOpen_discrete ({yp k} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)
  have hB₂o : IsOpen B₂ :=
    (isOpen_discrete ({yp k}ᶜ : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ ↦ Bool) k)
  let U₁ : Set CantorFiberSpace := {r | r.fst = xp → r.snd ∈ B₁}
  let U₂ : Set CantorFiberSpace := {r | r.fst = xp → r.snd ∈ B₂}
  have hU₁o : IsOpen U₁ := isOpen_slice_imp xp hB₁o
  have hU₂o : IsOpen U₂ := isOpen_slice_imp xp hB₂o
  have hcov : S ⊆ U₁ ∪ U₂ := fun r _ ↦ by
    by_cases h : r.snd k = yp k
    · exact Or.inl fun _ ↦ h
    · exact Or.inr fun _ ↦ h
  obtain ⟨r, hrS, hr₁, hr₂⟩ := hS U₁ U₂ hU₁o hU₂o hcov
    ⟨⟨xp, yp⟩, hp, fun _ ↦ rfl⟩ ⟨⟨xp, yq⟩, hq, fun _ ↦ Ne.symm hne⟩
  have hrfst : r.fst = xp := by
    have himg : IsPreconnected ((fun r : CantorFiberSpace ↦ r.fst) '' S) :=
      hS.image _ continuous_fst.continuousOn
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
      (mem_image_of_mem _ hrS) (mem_image_of_mem _ hp)
  exact hr₂ hrfst (hr₁ hrfst)

/-- Two points on the same vertical slice with equal `cantorToUnit` values cannot be separated by
disjoint open sets in `CantorFiberSpace`. -/
theorem not_disjoint_open_of_height_eq {x y₁ y₂ : ℕ → Bool}
    (h : cantorToUnit y₁ = cantorToUnit y₂) {U₁ U₂ : Set CantorFiberSpace}
    (hU₁o : IsOpen U₁) (hU₂o : IsOpen U₂)
    (h1 : (⟨x, y₁⟩ : CantorFiberSpace) ∈ U₁) (h2 : (⟨x, y₂⟩ : CantorFiberSpace) ∈ U₂) :
    (U₁ ∩ U₂).Nonempty := by
  obtain ⟨A₁, _, J₁, hA₁o, hxA₁, _, _, hJ₁o, hy₁J₁, _, hH₁⟩ := hU₁o ⟨x, y₁⟩ h1
  obtain ⟨A₂, _, J₂, hA₂o, hxA₂, _, _, hJ₂o, hy₂J₂, _, hH₂⟩ := hU₂o ⟨x, y₂⟩ h2
  obtain ⟨x', hx'A, hne⟩ := cantor_exists_ne_of_isOpen (hA₁o.inter hA₂o) ⟨hxA₁, hxA₂⟩
  exact ⟨⟨x', y₁⟩, hH₁ x' hx'A.1 hne y₁ hy₁J₁, hH₂ x' hx'A.2 hne y₁ (h ▸ hy₂J₂)⟩

/-- Every clopen subset of `CantorFiberSpace` is saturated along every vertical slice; in
particular, if it meets slice `x` then it contains `⟨x, cantorTop⟩`. -/
theorem mem_top_of_isClopen {W : Set CantorFiberSpace} (hW : IsClopen W) {x y : ℕ → Bool}
    (hxy : (⟨x, y⟩ : CantorFiberSpace) ∈ W) : (⟨x, cantorTop⟩ : CantorFiberSpace) ∈ W := by
  let ι : (ℕ → Bool) → CantorFiberSpace := fun z ↦ ⟨x, z⟩
  have hι : Continuous ι := continuous_ofProd.comp (continuous_const.prodMk continuous_id)
  let S₁ : Set (ℕ → Bool) := ι ⁻¹' W
  let S₂ : Set (ℕ → Bool) := ι ⁻¹' Wᶜ
  have hS₁c : IsClosed S₁ := hW.isClosed.preimage hι
  have hS₂c : IsClosed S₂ := hW.isOpen.isClosed_compl.preimage hι
  have hK₁c : IsClosed (cantorToUnit '' S₁) :=
    (hS₁c.isCompact.image continuous_cantorToUnit).isClosed
  have hK₂c : IsClosed (cantorToUnit '' S₂) :=
    (hS₂c.isCompact.image continuous_cantorToUnit).isClosed
  have hcov : Icc (0 : ℝ) 1 ⊆ cantorToUnit '' S₁ ∪ cantorToUnit '' S₂ := by
    intro t ht
    obtain ⟨z, rfl⟩ := range_cantorToUnit.symm ▸ ht
    by_cases hz : (⟨x, z⟩ : CantorFiberSpace) ∈ W
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  have hdisj : Icc (0 : ℝ) 1 ∩ (cantorToUnit '' S₁ ∩ cantorToUnit '' S₂) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro t ⟨_, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hyeq⟩⟩
    obtain ⟨p, hpW, hpWc⟩ := not_disjoint_open_of_height_eq hyeq.symm
      hW.isOpen hW.isClosed.isOpen_compl hy₁ hy₂
    exact hpWc hpW
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc _ _
      hK₁c hK₂c hcov hdisj with hsub1 | hsub2
  · have htop : (1 : ℝ) ∈ cantorToUnit '' S₁ := hsub1 (right_mem_Icc.mpr zero_le_one)
    obtain ⟨z, hz, hzg⟩ := htop
    rw [cantorToUnit_eq_one_iff.mp hzg] at hz
    exact hz
  · exfalso
    have hyIcc : cantorToUnit y ∈ Icc (0 : ℝ) 1 := ⟨cantorToUnit_nonneg y, cantorToUnit_le_one y⟩
    obtain ⟨y₂, hy₂, hyeq⟩ := hsub2 hyIcc
    obtain ⟨p, hpW, hpWc⟩ := not_disjoint_open_of_height_eq hyeq.symm
      hW.isOpen hW.isClosed.isOpen_compl hxy hy₂
    exact hpWc hpW

end CantorFiberSpace

/-! ### 1. `CompactDispersionCantor` (Row 1) -/

/-- Equivalence relation on `CantorFiberSpace` collapsing the height-`1` fibre
`{p | p.snd = cantorTop}` to a single point. -/
def cantorDispersionSetoid : Setoid CantorFiberSpace where
  r p q := p = q ∨ (p.snd = cantorTop ∧ q.snd = cantorTop)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
     fun h1 h2 ↦ h1.elim (fun e ↦ e ▸ h2) fun ⟨hp, hq⟩ ↦
       h2.elim (fun e ↦ e ▸ Or.inr ⟨hp, hq⟩) fun ⟨_, hr⟩ ↦ Or.inr ⟨hp, hr⟩⟩

/-- Quotient of `CantorFiberSpace` collapsing the height-`1` fibre to a single apex. -/
abbrev CompactDispersionCantor : Type := Quotient cantorDispersionSetoid

namespace CompactDispersionCantor

/-- The quotient projection from `CantorFiberSpace`. -/
def mk (p : CantorFiberSpace) : CompactDispersionCantor :=
  Quotient.mk cantorDispersionSetoid p

/-- The collapsed apex (height `1`). -/
def apex : CompactDispersionCantor := mk ⟨cantorBot, cantorTop⟩

/-- A point at height `0`. -/
def basePt : CompactDispersionCantor := mk ⟨cantorBot, cantorBot⟩

theorem mk_eq_apex_iff (p : CantorFiberSpace) : mk p = apex ↔ p.snd = cantorTop := by
  change Quotient.mk cantorDispersionSetoid p =
    Quotient.mk cantorDispersionSetoid ⟨cantorBot, cantorTop⟩ ↔ _
  rw [Quotient.eq]
  change (p = ⟨cantorBot, cantorTop⟩ ∨ (p.snd = cantorTop ∧ cantorTop = cantorTop)) ↔
    p.snd = cantorTop
  constructor
  · rintro (rfl | ⟨h, _⟩)
    · rfl
    · exact h
  · intro h
    exact Or.inr ⟨h, rfl⟩

theorem mk_eq_mk_of_ne_top {p q : CantorFiberSpace} (hp : p.snd ≠ cantorTop) :
    mk p = mk q ↔ p = q := by
  change Quotient.mk cantorDispersionSetoid p = Quotient.mk cantorDispersionSetoid q ↔ _
  rw [Quotient.eq]
  change (p = q ∨ (p.snd = cantorTop ∧ q.snd = cantorTop)) ↔ p = q
  exact ⟨fun h ↦ h.elim id fun ⟨h1, _⟩ ↦ (hp h1).elim, Or.inl⟩

theorem continuous_mk : Continuous mk := continuous_quotient_mk'

instance : Nonempty CompactDispersionCantor := ⟨apex⟩

/-- The height map `CompactDispersionCantor → ℝ`, descending from `cantorToUnit p.snd`. -/
def height : CompactDispersionCantor → ℝ :=
  Quotient.lift (fun p : CantorFiberSpace ↦ cantorToUnit p.snd) fun _ _ h ↦
    h.elim (fun e ↦ e ▸ rfl) fun ⟨h1, h2⟩ ↦ by rw [h1, h2]

theorem continuous_height : Continuous height :=
  CantorFiberSpace.continuous_height.quotient_lift _

theorem height_apex : height apex = 1 := cantorToUnit_top

theorem height_basePt : height basePt = 0 := cantorToUnit_bot

instance : Nontrivial CompactDispersionCantor :=
  ⟨⟨basePt, apex, fun h ↦ by
    have := congrArg height h
    rw [height_basePt, height_apex] at this
    norm_num at this⟩⟩

/-- `CompactDispersionCantor` is compact. -/
instance compactSpace : CompactSpace CompactDispersionCantor :=
  Quotient.compactSpace

/-- `CompactDispersionCantor` is T₁. -/
instance t1Space : T1Space CompactDispersionCantor := by
  refine ⟨fun q ↦ ?_⟩
  refine Quotient.inductionOn q fun p ↦ ?_
  rw [isClosed_coinduced]
  by_cases htop : p.snd = cantorTop
  · have hpre : mk ⁻¹' {mk p} = (fun r : CantorFiberSpace ↦ cantorToUnit r.snd) ⁻¹' {1} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff]
      have hpa : mk p = apex := (mk_eq_apex_iff p).mpr htop
      rw [hpa, mk_eq_apex_iff, cantorToUnit_eq_one_iff]
    change IsClosed (mk ⁻¹' {mk p})
    rw [hpre]
    exact isClosed_singleton.preimage CantorFiberSpace.continuous_height
  · have hpre : mk ⁻¹' {mk p} = {p} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ ((mk_eq_mk_of_ne_top htop).mp h.symm).symm, fun h ↦ h ▸ rfl⟩
    change IsClosed (mk ⁻¹' {mk p})
    rw [hpre]
    exact isClosed_singleton

/-- `CompactDispersionCantor` is connected. -/
instance preconnectedSpace : PreconnectedSpace CompactDispersionCantor := by
  refine preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_
  by_cases ha : apex ∈ U
  · right
    have hUc : IsClopen (mk ⁻¹' Uᶜ) := ⟨hU.isOpen.isClosed_compl.preimage continuous_mk,
      hU.isClosed.isOpen_compl.preimage continuous_mk⟩
    have hemp : mk ⁻¹' Uᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      have htop : (⟨p.fst, cantorTop⟩ : CantorFiberSpace) ∈ mk ⁻¹' Uᶜ :=
        CantorFiberSpace.mem_top_of_isClopen hUc hp
      have hmk : mk ⟨p.fst, cantorTop⟩ = apex := (mk_eq_apex_iff _).mpr rfl
      exact htop (hmk ▸ ha)
    refine eq_univ_of_forall fun q ↦ Quotient.inductionOn q fun p ↦ ?_
    by_contra hp
    exact (hemp ▸ hp : p ∈ (∅ : Set CantorFiberSpace))
  · left
    have hUm : IsClopen (mk ⁻¹' U) := ⟨hU.isClosed.preimage continuous_mk,
      hU.isOpen.preimage continuous_mk⟩
    have hemp : mk ⁻¹' U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      have htop : (⟨p.fst, cantorTop⟩ : CantorFiberSpace) ∈ mk ⁻¹' U :=
        CantorFiberSpace.mem_top_of_isClopen hUm hp
      have hmk : mk ⟨p.fst, cantorTop⟩ = apex := (mk_eq_apex_iff _).mpr rfl
      exact ha (hmk ▸ htop)
    refine eq_empty_iff_forall_notMem.mpr fun q hq ↦ Quotient.inductionOn q (fun p hp ↦ ?_) hq
    exact (hemp ▸ hp : p ∈ (∅ : Set CantorFiberSpace))

/-- The complement of `apex` in `CompactDispersionCantor` is totally disconnected. -/
theorem isTotallyDisconnected_compl_apex :
    IsTotallyDisconnected ({apex}ᶜ : Set CompactDispersionCantor) := by
  intro S hScompl hSc
  let T : Set CantorFiberSpace := mk ⁻¹' S
  have hT_ne_top : ∀ p ∈ T, p.snd ≠ cantorTop := fun p hp htop ↦
    hScompl hp ((mk_eq_apex_iff p).mpr htop)
  have hTc : IsPreconnected T := by
    intro V₁ V₂ hV₁o hV₂o hTcov ⟨p₁, hp₁T, hp₁V₁⟩ ⟨p₂, hp₂T, hp₂V₂⟩
    let nonTop : Set CantorFiberSpace := {p | p.snd ≠ cantorTop}
    have hnonTop_open : IsOpen nonTop := by
      have heq : nonTop = (fun p : CantorFiberSpace ↦ cantorToUnit p.snd) ⁻¹' ({1}ᶜ : Set ℝ) := by
        ext p; simp [nonTop, cantorToUnit_eq_one_iff]
      rw [heq]
      exact isClosed_singleton.isOpen_compl.preimage CantorFiberSpace.continuous_height
    let U₁ : Set CompactDispersionCantor := mk '' (V₁ ∩ nonTop)
    let U₂ : Set CompactDispersionCantor := mk '' (V₂ ∩ nonTop)
    have hpre_eq : ∀ V : Set CantorFiberSpace, mk ⁻¹' (mk '' (V ∩ nonTop)) = V ∩ nonTop := by
      intro V
      ext p
      constructor
      · rintro ⟨q, ⟨hqV, hqnt⟩, hqp⟩
        have hEq : q = p := (mk_eq_mk_of_ne_top hqnt).mp hqp
        exact hEq ▸ ⟨hqV, hqnt⟩
      · exact fun hp ↦ ⟨p, hp, rfl⟩
    have hU₁o : IsOpen U₁ := by
      change IsOpen (mk ⁻¹' U₁)
      rw [hpre_eq V₁]
      exact hV₁o.inter hnonTop_open
    have hU₂o : IsOpen U₂ := by
      change IsOpen (mk ⁻¹' U₂)
      rw [hpre_eq V₂]
      exact hV₂o.inter hnonTop_open
    have hScov : S ⊆ U₁ ∪ U₂ := fun z hzS ↦ Quotient.inductionOn z (fun p hpS ↦ by
      have hpnt : p ∈ nonTop := hT_ne_top p hpS
      rcases hTcov hpS with h1 | h2
      · exact Or.inl ⟨p, ⟨h1, hpnt⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨h2, hpnt⟩, rfl⟩) hzS
    obtain ⟨z, hzS, hz₁, hz₂⟩ := hSc U₁ U₂ hU₁o hU₂o hScov
      ⟨mk p₁, hp₁T, p₁, ⟨hp₁V₁, hT_ne_top p₁ hp₁T⟩, rfl⟩
      ⟨mk p₂, hp₂T, p₂, ⟨hp₂V₂, hT_ne_top p₂ hp₂T⟩, rfl⟩
    obtain ⟨p, ⟨hpV₁, hpnt⟩, rfl⟩ := hz₁
    have hpV₂ : p ∈ V₂ := by
      obtain ⟨q, ⟨hqV₂, hqnt⟩, hqp⟩ := hz₂
      exact (mk_eq_mk_of_ne_top hqnt).mp hqp ▸ hqV₂
    exact ⟨p, hzS, hpV₁, hpV₂⟩
  have hTsub : T.Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ T (subset_univ _) hTc
  intro z₁ hz₁ z₂ hz₂
  exact Quotient.inductionOn₂ z₁ z₂ (fun p₁ p₂ hp₁ hp₂ ↦ congrArg mk (hTsub hp₁ hp₂)) hz₁ hz₂

/-- `CompactDispersionCantor` has a dispersion point (`apex`). -/
instance hasDispersionPoint : HasDispersionPoint CompactDispersionCantor where
  exists_point := ⟨apex, isTotallyDisconnected_compl_apex⟩

/-- `CompactDispersionCantor` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace CompactDispersionCantor := by
  intro h
  have heq : height basePt = height apex :=
    StronglyConnectedSpace.apply_eq_apply ⟨height, continuous_height⟩ basePt apex
  rw [height_basePt, height_apex] at heq
  norm_num at heq

/-- `CompactDispersionCantor` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace CompactDispersionCantor := by
  intro hLC
  have : BiconnectedSpace CompactDispersionCantor := inferInstance
  have : PreirreducibleSpace CompactDispersionCantor :=
    preirreducibleSpace_of_t1Space_of_locallyConnectedSpace_of_biconnectedSpace
  exact not_stronglyConnectedSpace inferInstance

/-- `CompactDispersionCantor` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace CompactDispersionCantor := by
  intro hPC
  have : BiconnectedSpace CompactDispersionCantor := inferInstance
  have hsub : Subsingleton CompactDispersionCantor :=
    BiconnectedSpace.subsingleton_of_t1Space_of_pathPreconnectedSpace
  exact false_of_nontrivial_of_subsingleton CompactDispersionCantor

end CompactDispersionCantor

/-! ### 2. `AttachedCompactDispersionCantor` (Row 2) -/

/-- `CompactDispersionCantor` with an open point attached above its dispersion point `apex`. -/
abbrev AttachedCompactDispersionCantor := PointAttachment CompactDispersionCantor.apex

namespace AttachedCompactDispersionCantor

instance nonempty : Nonempty AttachedCompactDispersionCantor :=
  ⟨PointAttachment.point CompactDispersionCantor.apex⟩

instance nontrivial : Nontrivial AttachedCompactDispersionCantor :=
  ⟨⟨PointAttachment.point CompactDispersionCantor.apex,
    PointAttachment.base CompactDispersionCantor.apex CompactDispersionCantor.apex,
    fun h ↦ by
      have := congrArg (fun z : AttachedCompactDispersionCantor ↦ z.val.2) h
      exact true_ne_false this⟩⟩

/-- `AttachedCompactDispersionCantor` is T₀. -/
theorem t0Space : T0Space AttachedCompactDispersionCantor := inferInstance

/-- `AttachedCompactDispersionCantor` is not T₁. -/
theorem not_t1Space : ¬T1Space AttachedCompactDispersionCantor :=
  PointAttachment.not_t1Space _

/-- `AttachedCompactDispersionCantor` is compact. -/
instance compactSpace : CompactSpace AttachedCompactDispersionCantor := by
  rw [← isCompact_univ_iff]
  have huniv : (univ : Set AttachedCompactDispersionCantor) =
      range (PointAttachment.base CompactDispersionCantor.apex) ∪
        {PointAttachment.point CompactDispersionCantor.apex} := by
    ext z
    simp only [mem_univ, mem_union, mem_range, mem_singleton_iff, true_iff]
    rcases PointAttachment.eq_base_or_point CompactDispersionCantor.apex z with ⟨x, rfl⟩ | rfl
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr rfl
  rw [huniv]
  have hbase_comp : IsCompact (range (PointAttachment.base CompactDispersionCantor.apex)) := by
    rw [← image_univ]
    exact isCompact_univ.image (PointAttachment.continuous_base CompactDispersionCantor.apex)
  exact hbase_comp.union isCompact_singleton

/-- `AttachedCompactDispersionCantor` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint AttachedCompactDispersionCantor :=
  PointAttachment.hasDispersionPoint _ CompactDispersionCantor.isTotallyDisconnected_compl_apex

/-- `AttachedCompactDispersionCantor` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace AttachedCompactDispersionCantor := by
  intro _
  exact CompactDispersionCantor.not_stronglyConnectedSpace
    (PointAttachment.stronglyConnectedSpace_base CompactDispersionCantor.apex)

/-- `AttachedCompactDispersionCantor` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace AttachedCompactDispersionCantor := by
  intro _
  exact CompactDispersionCantor.not_pathPreconnectedSpace
    (PointAttachment.pathPreconnectedSpace_base CompactDispersionCantor.apex)

/-- `AttachedCompactDispersionCantor` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace AttachedCompactDispersionCantor := by
  intro _
  exact CompactDispersionCantor.not_locallyConnectedSpace
    (PointAttachment.locallyConnectedSpace_base CompactDispersionCantor.apex)

end AttachedCompactDispersionCantor

/-! ### 3. `CompactUltrafilterCantor` (Row 3) -/

/-- `(ℕ ∪ {∞}) ⊔ CantorFiberSpace`, attaching the height-`1` fibre of `CantorFiberSpace` to
`hyperfilter ℕ`, giving a pure-ZFC compact, T₁, biconnected, dispersion-free, non-strongly-connected
space. -/
inductive CompactUltrafilterCantor : Type where
  /-- The compactifying point for the ultrafilter piece `ℕ`. -/
  | infty
  /-- A point of the free-ultrafilter copy of `ℕ`. -/
  | nat (n : ℕ)
  /-- A point of `CantorFiberSpace`. -/
  | pt (p : CantorFiberSpace)

namespace CompactUltrafilterCantor

/-- Topology on `CompactUltrafilterCantor`. -/
instance instTopologicalSpace : TopologicalSpace CompactUltrafilterCantor where
  IsOpen U :=
    ((∃ n : ℕ, nat n ∈ U) → {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
    (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite) ∧
    IsOpen (pt ⁻¹' U) ∧
    (∀ x : ℕ → Bool, pt ⟨x, cantorTop⟩ ∈ U →
      {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ))
  isOpen_univ :=
    ⟨fun _ ↦ Filter.univ_mem, fun _ ↦ by simp, isOpen_univ, fun _ _ ↦ Filter.univ_mem⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun ⟨n, hn⟩ ↦ Filter.inter_mem (h₁.1 ⟨n, hn.1⟩) (h₂.1 ⟨n, hn.2⟩),
      fun hinf ↦ ?_, h₁.2.2.1.inter h₂.2.2.1,
      fun x hx ↦ Filter.inter_mem (h₁.2.2.2 x hx.1) (h₂.2.2.2 x hx.2)⟩
    have hsub : {n : ℕ | nat n ∉ U₁ ∩ U₂} ⊆
        {n : ℕ | nat n ∉ U₁} ∪ {n : ℕ | nat n ∉ U₂} := fun n hn ↦
      or_iff_not_imp_left.mpr fun h1 h2 ↦ hn ⟨not_not.mp h1, h2⟩
    exact ((h₁.2.1 hinf.1).union (h₂.2.1 hinf.2)).subset hsub
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨n, U, hUS, hnU⟩ ↦
        Filter.mem_of_superset ((hS U hUS).1 ⟨n, hnU⟩) fun k hk ↦ ⟨U, hUS, hk⟩,
      fun ⟨U, hUS, hinfU⟩ ↦ ((hS U hUS).2.1 hinfU).subset fun k hk hkU ↦ hk ⟨U, hUS, hkU⟩,
      by rw [preimage_sUnion]; exact isOpen_biUnion fun U hUS ↦ (hS U hUS).2.2.1,
      fun x ⟨U, hUS, hxU⟩ ↦
        Filter.mem_of_superset ((hS U hUS).2.2.2 x hxU) fun k hk ↦ ⟨U, hUS, hk⟩⟩

theorem isOpen_iff {U : Set CompactUltrafilterCantor} :
    IsOpen U ↔
      ((∃ n : ℕ, nat n ∈ U) → {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) ∧
      (infty ∈ U → {n : ℕ | nat n ∉ U}.Finite) ∧
      IsOpen (pt ⁻¹' U) ∧
      (∀ x : ℕ → Bool, pt ⟨x, cantorTop⟩ ∈ U →
        {n : ℕ | nat n ∈ U} ∈ (hyperfilter ℕ : Filter ℕ)) :=
  Iff.rfl

instance : Nonempty CompactUltrafilterCantor := ⟨infty⟩

instance : Nontrivial CompactUltrafilterCantor := ⟨⟨infty, nat 0, fun h ↦ by cases h⟩⟩

/-- `pt : CantorFiberSpace → CompactUltrafilterCantor` is continuous. -/
theorem continuous_pt : Continuous pt :=
  continuous_def.mpr fun _ hU ↦ hU.2.2.1

/-- The inclusion of `CompactUltrafilterTopology` into `CompactUltrafilterCantor`. -/
private def ofUltrafilter : CompactUltrafilterTopology → CompactUltrafilterCantor
  | ⟨none⟩ => infty
  | ⟨some n⟩ => nat n

private theorem continuous_ofUltrafilter : Continuous ofUltrafilter := by
  rw [continuous_def]
  intro U hUo
  by_cases hemp : ofUltrafilter ⁻¹' U = ∅
  · exact Or.inl hemp
  · obtain ⟨⟨o⟩, ho⟩ := (nonempty_iff_ne_empty.symm).mp hemp
    refine Or.inr ⟨?_, fun hinf ↦ hUo.2.1 hinf⟩
    cases o with
    | none =>
      exact hyperfilter_le_cofinite (mem_cofinite.mpr (hUo.2.1 ho))
    | some n =>
      exact hUo.1 ⟨n, ho⟩

/-- `CompactUltrafilterCantor` is compact. -/
instance compactSpace : CompactSpace CompactUltrafilterCantor := by
  rw [← isCompact_univ_iff]
  have huniv : (univ : Set CompactUltrafilterCantor) = range ofUltrafilter ∪ range pt := by
    ext x
    simp only [mem_univ, mem_union, mem_range, true_iff]
    cases x with
    | infty => exact Or.inl ⟨⟨none⟩, rfl⟩
    | nat n => exact Or.inl ⟨⟨some n⟩, rfl⟩
    | pt p => exact Or.inr ⟨p, rfl⟩
  rw [huniv]
  have h1 : IsCompact (range ofUltrafilter) := by
    rw [← image_univ]
    exact isCompact_univ.image continuous_ofUltrafilter
  have h2 : IsCompact (range pt) := by
    rw [← image_univ]
    exact isCompact_univ.image continuous_pt
  exact h1.union h2

/-- `CompactUltrafilterCantor` is T₁. -/
instance t1Space : T1Space CompactUltrafilterCantor := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  cases x with
  | infty =>
    have hnat : {n : ℕ | nat n ∈ ({infty}ᶜ : Set CompactUltrafilterCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    have hpt : pt ⁻¹' ({infty}ᶜ : Set CompactUltrafilterCantor) = univ := by ext p; simp
    exact ⟨fun _ ↦ hnat, fun h ↦ (h rfl).elim, hpt ▸ isOpen_univ, fun _ _ ↦ hnat⟩
  | nat m =>
    have hcof : ({n : ℕ | nat n ∉ ({nat m}ᶜ : Set CompactUltrafilterCantor)}).Finite := by
      refine (finite_singleton m).subset fun n hn ↦ ?_
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, not_not, nat.injEq] at hn
      exact hn
    have hmem : {n : ℕ | nat n ∈ ({nat m}ᶜ : Set CompactUltrafilterCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
    have hpt : pt ⁻¹' ({nat m}ᶜ : Set CompactUltrafilterCantor) = univ := by ext p; simp
    exact ⟨fun _ ↦ hmem, fun _ ↦ hcof, hpt ▸ isOpen_univ, fun _ _ ↦ hmem⟩
  | pt p₀ =>
    have hnat : {n : ℕ | nat n ∈ ({pt p₀}ᶜ : Set CompactUltrafilterCantor)} ∈
        (hyperfilter ℕ : Filter ℕ) :=
      Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ by cases h
    have hpt : pt ⁻¹' ({pt p₀}ᶜ : Set CompactUltrafilterCantor) =
        ({p₀}ᶜ : Set CantorFiberSpace) := by
      ext p; simp
    exact ⟨fun _ ↦ hnat, fun _ ↦ by simp, hpt ▸ isClosed_singleton.isOpen_compl, fun _ _ ↦ hnat⟩

/-- The continuous height map `CompactUltrafilterCantor → ℝ`. -/
def height : CompactUltrafilterCantor → ℝ
  | infty => 1
  | nat _ => 1
  | pt p => cantorToUnit p.snd

theorem continuous_height : Continuous height := by
  rw [continuous_def]
  intro G hGo
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ hn
  · intro hinf
    exact finite_empty.subset fun _ hn ↦ hn hinf
  · exact hGo.preimage CantorFiberSpace.continuous_height
  · intro x hx
    have h1 : (1 : ℝ) ∈ G := by simpa [height, cantorToUnit_top] using hx
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ h1

/-- `CompactUltrafilterCantor` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace CompactUltrafilterCantor := by
  intro _
  have heq : height (pt ⟨cantorBot, cantorBot⟩) = height infty :=
    StronglyConnectedSpace.apply_eq_apply ⟨height, continuous_height⟩
      (pt ⟨cantorBot, cantorBot⟩) infty
  simp only [height, cantorToUnit_bot] at heq
  norm_num at heq

/-- `CompactUltrafilterCantor` is connected. -/
instance preconnectedSpace : PreconnectedSpace CompactUltrafilterCantor := by
  refine preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_
  have helper : ∀ V : Set CompactUltrafilterCantor, IsClopen V →
      {n : ℕ | nat n ∈ V} ∉ (hyperfilter ℕ : Filter ℕ) → V = ∅ := by
    intro V hV hnot
    refine eq_empty_iff_forall_notMem.mpr fun z hzV ↦ ?_
    cases z with
    | infty =>
      exact hnot (hyperfilter_le_cofinite (mem_cofinite.mpr (hV.isOpen.2.1 hzV)))
    | nat n =>
      exact hnot (hV.isOpen.1 ⟨n, hzV⟩)
    | pt p =>
      have hVpt : IsClopen (pt ⁻¹' V) :=
        ⟨hV.isClosed.preimage continuous_pt, hV.isOpen.preimage continuous_pt⟩
      have htop : pt ⟨p.fst, cantorTop⟩ ∈ V :=
        CantorFiberSpace.mem_top_of_isClopen hVpt hzV
      exact hnot (hV.isOpen.2.2.2 p.fst htop)
  rcases (hyperfilter ℕ).mem_or_compl_mem {n : ℕ | nat n ∈ U} with hmem | hcmem
  · right
    have hnot : {n : ℕ | nat n ∈ Uᶜ} ∉ (hyperfilter ℕ : Filter ℕ) := by
      intro hc
      obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem hc)
      exact hn2 hn1
    have hce : Uᶜ = ∅ := helper Uᶜ hU.compl hnot
    exact compl_empty_iff.mp hce
  · left
    have hnot : {n : ℕ | nat n ∈ U} ∉ (hyperfilter ℕ : Filter ℕ) := by
      intro h
      obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem h hcmem)
      exact hn2 hn1
    exact helper U hU hnot

/-- Combining an open subset of `CantorFiberSpace` with a hyperfilter subset of `ℕ` yields an open
subset of `CompactUltrafilterCantor`. -/
private theorem isOpen_pt_union_nat {V : Set CantorFiberSpace} (hVo : IsOpen V)
    {A : Set ℕ} (hA : A ∈ (hyperfilter ℕ : Filter ℕ)) :
    IsOpen (pt '' V ∪ nat '' A) := by
  refine ⟨fun _ ↦ Filter.mem_of_superset hA fun n hn ↦ Or.inr ⟨n, hn, rfl⟩,
    (fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h), ?_,
    fun _ _ ↦ Filter.mem_of_superset hA fun n hn ↦ Or.inr ⟨n, hn, rfl⟩⟩
  have heq : pt ⁻¹' (pt '' V ∪ nat '' A) = V := by
    ext p
    simp only [mem_preimage, mem_union, mem_image]
    constructor
    · rintro (⟨q, hq, hqp⟩ | ⟨_, _, h⟩)
      · exact pt.inj hqp ▸ hq
      · cases h
    · exact fun hp ↦ Or.inl ⟨p, hp, rfl⟩
  rw [heq]
  exact hVo

/-- Every nondegenerate connected subset of `CompactUltrafilterCantor` meets `ℕ` in a member of
`hyperfilter ℕ`. -/
private theorem nat_trace_mem_hyperfilter {S : Set CompactUltrafilterCantor}
    (hS : IsPreconnected S) (hnt : ¬S.Subsingleton) :
    {n : ℕ | nat n ∈ S} ∈ (hyperfilter ℕ : Filter ℕ) := by
  by_contra hnot
  have hA : {n : ℕ | nat n ∉ S} ∈ (hyperfilter ℕ : Filter ℕ) :=
    (hyperfilter ℕ).mem_or_compl_mem {n : ℕ | nat n ∈ S} |>.resolve_left hnot
  have hpcS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hno_iso : ∀ x ∈ S, ∀ U : Set CompactUltrafilterCantor,
      IsOpen U → U ∩ S = {x} → False := by
    intro x hxS U hUo hUS
    have hclopen : IsClopen ((Subtype.val : S → CompactUltrafilterCantor) ⁻¹' {x}) := by
      refine ⟨isClosed_singleton.preimage continuous_subtype_val, ?_⟩
      have heq : (Subtype.val : S → CompactUltrafilterCantor) ⁻¹' {x} =
          (Subtype.val : S → CompactUltrafilterCantor) ⁻¹' U := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ h ▸ (hUS ▸ mem_singleton x).1, fun h ↦ mem_singleton_iff.mp (hUS ▸ ⟨h, hy⟩)⟩
      rw [heq]
      exact hUo.preimage continuous_subtype_val
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have : (⟨x, hxS⟩ : S) ∈ (∅ : Set S) := by rw [← hemp]; rfl
      exact this
    · apply hnt
      intro a ha b hb
      have ha' : a = x := by
        have : (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set CompactUltrafilterCantor) := by
          rw [huniv]; trivial
        exact this
      have hb' : b = x := by
        have : (⟨b, hb⟩ : S) ∈ Subtype.val ⁻¹' ({x} : Set CompactUltrafilterCantor) := by
          rw [huniv]; trivial
        exact this
      exact ha'.trans hb'.symm
  -- Step 1: S ∩ range nat = ∅
  have hno_nat : ∀ k : ℕ, nat k ∉ S := by
    intro k hkS
    let U : Set CompactUltrafilterCantor := nat '' ({n : ℕ | nat n ∉ S} ∪ {k})
    have hUo : IsOpen U := by
      refine ⟨fun _ ↦ Filter.mem_of_superset hA fun n hn ↦ ⟨n, Or.inl hn, rfl⟩,
        (fun ⟨_, _, h⟩ ↦ by cases h), by
          have : pt ⁻¹' U = ∅ := by ext p; simp [U]
          rw [this]; exact isOpen_empty,
        (fun _ ⟨_, _, h⟩ ↦ by cases h)⟩
    refine hno_iso (nat k) hkS U hUo ?_
    ext x
    simp only [U, mem_inter_iff, mem_image, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, hn | rfl, rfl⟩, hxS⟩
      · exact (hn hxS).elim
      · rfl
    · rintro rfl; exact ⟨⟨k, Or.inr rfl, rfl⟩, hkS⟩
  -- Step 2: infty ∉ S
  have hno_infty : infty ∉ S := by
    intro hinfS
    let U : Set CompactUltrafilterCantor := insert infty (range nat)
    have hUo : IsOpen U := by
      refine ⟨fun _ ↦ Filter.mem_of_superset Filter.univ_mem fun n _ ↦ Or.inr ⟨n, rfl⟩,
        fun _ ↦ finite_empty.subset fun n hn ↦ (hn (Or.inr ⟨n, rfl⟩)).elim,
        by
          have : pt ⁻¹' U = ∅ := by ext p; simp [U]
          rw [this]; exact isOpen_empty,
        (fun _ h ↦ by rcases h with h | ⟨_, h⟩ <;> cases h)⟩
    refine hno_iso infty hinfS U hUo ?_
    ext x
    simp only [U, mem_inter_iff, mem_insert_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨n, rfl⟩, hxS⟩
      · rfl
      · exact (hno_nat n hxS).elim
    · rintro rfl; exact ⟨Or.inl rfl, hinfS⟩
  -- Step 3: S ⊆ range pt, so `pt ⁻¹' S` is preconnected in the totally disconnected space
  -- `CantorFiberSpace`, forcing `S` to be a subsingleton.
  have hS_pt : ∀ x ∈ S, ∃ p : CantorFiberSpace, x = pt p := fun x hxS ↦ by
    cases x with
    | infty => exact (hno_infty hxS).elim
    | nat n => exact (hno_nat n hxS).elim
    | pt p => exact ⟨p, rfl⟩
  let S₀ : Set CantorFiberSpace := pt ⁻¹' S
  have hS₀_pc : IsPreconnected S₀ := by
    intro V₁ V₂ hV₁o hV₂o hcov ⟨p₁, hp₁S, hp₁V₁⟩ ⟨p₂, hp₂S, hp₂V₂⟩
    let U₁ : Set CompactUltrafilterCantor := pt '' V₁ ∪ nat '' {n : ℕ | nat n ∉ S}
    let U₂ : Set CompactUltrafilterCantor := pt '' V₂ ∪ nat '' {n : ℕ | nat n ∉ S}
    have hU₁o : IsOpen U₁ := isOpen_pt_union_nat hV₁o hA
    have hU₂o : IsOpen U₂ := isOpen_pt_union_nat hV₂o hA
    have hScov : S ⊆ U₁ ∪ U₂ := fun x hxS ↦ by
      obtain ⟨p, rfl⟩ := hS_pt x hxS
      rcases hcov hxS with h1 | h2
      · exact Or.inl (Or.inl ⟨p, h1, rfl⟩)
      · exact Or.inr (Or.inl ⟨p, h2, rfl⟩)
    obtain ⟨x, hxS, hx₁, hx₂⟩ := hS U₁ U₂ hU₁o hU₂o hScov
      ⟨pt p₁, hp₁S, Or.inl ⟨p₁, hp₁V₁, rfl⟩⟩ ⟨pt p₂, hp₂S, Or.inl ⟨p₂, hp₂V₂, rfl⟩⟩
    obtain ⟨p, rfl⟩ := hS_pt x hxS
    have hp₁ : p ∈ V₁ := by
      rcases hx₁ with ⟨q, hq, hqp⟩ | ⟨_, _, h⟩
      · exact pt.inj hqp ▸ hq
      · cases h
    have hp₂ : p ∈ V₂ := by
      rcases hx₂ with ⟨q, hq, hqp⟩ | ⟨_, _, h⟩
      · exact pt.inj hqp ▸ hq
      · cases h
    exact ⟨p, hxS, hp₁, hp₂⟩
  have hS₀_sub : S₀.Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ S₀ (subset_univ _) hS₀_pc
  apply hnt
  intro x hx y hy
  obtain ⟨p, rfl⟩ := hS_pt x hx
  obtain ⟨q, rfl⟩ := hS_pt y hy
  exact congrArg pt (hS₀_sub hx hy)

/-- `CompactUltrafilterCantor` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CompactUltrafilterCantor := by
  refine ⟨fun S T hS hT hdisj _ ↦ ?_⟩
  by_contra h
  push Not at h
  have hSm := nat_trace_mem_hyperfilter hS (not_subsingleton_iff.mpr h.1)
  have hTm := nat_trace_mem_hyperfilter hT (not_subsingleton_iff.mpr h.2)
  obtain ⟨n, hnS, hnT⟩ := Filter.nonempty_of_mem (Filter.inter_mem hSm hTm)
  exact Set.disjoint_left.mp hdisj hnS hnT

/-- `CompactUltrafilterCantor` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint CompactUltrafilterCantor := by
  intro ⟨p, hp⟩
  let A : Set CompactUltrafilterCantor := nat '' {n : ℕ | nat n ≠ p}
  have hAsub : A ⊆ {p}ᶜ := by
    rintro _ ⟨n, hnp, rfl⟩
    exact hnp
  have hne_p : {n : ℕ | nat n ≠ p} ∈ (hyperfilter ℕ : Filter ℕ) := by
    cases p with
    | nat m =>
      have hcof : ({n : ℕ | nat n ≠ nat m}ᶜ : Set ℕ).Finite := by
        refine (finite_singleton m).subset fun n hn ↦ ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_not, nat.injEq] at hn
        exact hn
      exact hyperfilter_le_cofinite (mem_cofinite.mpr hcof)
    | _ =>
      exact Filter.mem_of_superset Filter.univ_mem fun n _ h ↦ by cases h
  have hApc : IsPreconnected A := by
    intro U V hUo hVo _ ⟨_, ⟨n₁, _, rfl⟩, hU₁⟩ ⟨_, ⟨n₂, _, rfl⟩, hV₂⟩
    have huU := hUo.1 ⟨n₁, hU₁⟩
    have huV := hVo.1 ⟨n₂, hV₂⟩
    obtain ⟨n, ⟨hnU, hnV⟩, hnp⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem huU huV) hne_p)
    exact ⟨nat n, ⟨n, hnp, rfl⟩, hnU, hnV⟩
  have hAnt : ¬A.Subsingleton := by
    intro hs
    have hinf : ({n : ℕ | nat n ≠ p}).Infinite := by
      cases p with
      | nat m =>
        have : {n : ℕ | nat n ≠ nat m} = ({m}ᶜ : Set ℕ) := by ext n; simp
        rw [this]
        exact (finite_singleton m).infinite_compl
      | _ =>
        exact infinite_univ.mono fun n _ h ↦ by cases h
    obtain ⟨n₁, hn₁⟩ := hinf.nonempty
    obtain ⟨n₂, hn₂, hne⟩ := (hinf.sdiff (finite_singleton n₁)).nonempty
    exact hne (nat.inj (hs ⟨n₂, hn₂, rfl⟩ ⟨n₁, hn₁, rfl⟩))
  exact hAnt (hp A hAsub hApc)

end CompactUltrafilterCantor

end TopologyByExample
