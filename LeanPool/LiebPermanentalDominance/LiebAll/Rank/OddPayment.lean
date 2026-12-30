/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.MassRules
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Allocation
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SpectralDrop
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Height drop at the odd widths eleven and thirteen -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

variable {s n : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}

theorem mass_scale (f : Finset (ℕ × ℕ) → ℚ) (c : ℚ) :
    sectorMass γ a w (fun S => c * f S) = c * sectorMass γ a w f := by
  unfold sectorMass
  simp only [Rat.cast_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem pay_one
    (hq : n + 2 = 11 ∨ n + 2 = 13)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ 10)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hw' : IsSymT w)
    (u : ℕ × ℕ) (hu : u ∈ fullStrip (YoungDiagram.ofPartition γ)) :
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    let Y := Z.erase u
    ∃ f : Finset (ℕ × ℕ) → ℚ,
      (∀ S, IsLegalRemoval (YoungDiagram.ofPartition γ) S → 0 ≤ f S) ∧
      (IsLegalRemoval (YoungDiagram.ofPartition γ) Y → deficit (n+2) Y ≤
        share (position (Z.image (shift (n+2))) (shift (n+2) u)) * f Y) ∧
      sectorMass γ a w f ≤ sectorMass γ a w (newtonCoeff (n+2) 1) := by
  intro Z Y
  have hr : (YoungDiagram.ofPartition γ).colLen 0 < n+2 := by omega
  by_cases h : IsLegalRemoval (YoungDiagram.ofPartition γ) Y ∧ 0 < deficit (n+2) Y
  · obtain ⟨heq,hk,v,X,hv,hX,hcard,hxy,hp,hg,hpay⟩ := odd_bound hq hc hw h.1 h.2
    have huv : u = v := by
      apply mem_singleton.mp
      rw [← hv]
      exact mem_sdiff.mpr ⟨hu, notMem_erase _ _⟩
    subst v
    refine ⟨fun S => stripGain (n+2) X Y Z * markedContractionFactor (n+2) Y S,
      fun S hS => mul_nonneg hg (almost_factor_nonneg hr heq hk hS), ?_, ?_⟩
    · intro _
      rw [mul_assoc] at hpay
      exact hpay
    rw [mass_scale]
    exact stripGain_le γ hr heq a ha w hw' hX h.1 hcard hxy hp
  refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
  · intro hy
    rw [mul_zero]
    exact le_of_not_gt (fun h' => h ⟨hy, h'⟩)
  · simpa only [sectorMass, Rat.cast_zero, mul_zero, sum_const_zero] using
      mass_one_nonneg hr hw ha hw'

theorem odd_sector_bound {q : ℕ} (hq : q = 11 ∨ q = 13) : SectorBound q 10 q := by
  classical
  intro s n he γ hc hw a ha w hwprod
  subst q
  have hs := isSymT_of_isSymProd hwprod
  have hr : 10 < n+2 := by omega
  have hcol := hc.trans_lt hr
  let Z := fullStrip (YoungDiagram.ofPartition γ)
  let T := Z.image (shift (n+2))
  let v (u : {x // x ∈ Z}) := share (position T (shift (n+2) u.val))
  have hp (u : {x // x ∈ Z}) := pay_one hq hc hw ha hs u.val u.property
  choose f hnn hpay hle using hp
  have hsum : ∑ u ∈ Z.attach, v u ≤ 1 := by
    unfold v
    rw [sum_attach Z (fun x => share (position T (shift (n+2) x)))]
    exact share_sum hr hc hw
  have hpoint (S : Finset (ℕ × ℕ)) (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S) :
      deficit (n+2) S ≤ ∑ u ∈ Z.attach, v u * f u S := by
    have hpos (u : {x // x ∈ Z}) (_ : u ∈ Z.attach) : 0 ≤ v u * f u S :=
      mul_nonneg (share_nonneg _) (hnn u S hS)
    rcases le_or_gt (deficit (n+2) S) 0 with hd|hd
    · exact hd.trans (sum_nonneg hpos)
    obtain ⟨_,_,x,_,hx,_⟩ := odd_bound hq hc hw hS hd
    have hsub : S ⊆ Z := subset_fullStrip_of_isLegalRemoval hS
    have hx' : x ∈ Z := (mem_sdiff.mp (show x ∈ Z \ S by rw [hx]; exact mem_singleton_self _)).1
    have he : Z.erase x = S := by
      rw [← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self hsub]
    let u : {x // x ∈ Z} := ⟨x,hx'⟩
    apply le_trans _ (single_le_sum hpos (mem_attach Z u))
    have hu := hpay u
    change IsLegalRemoval (YoungDiagram.ofPartition γ) (Z.erase x) →
      deficit (n+2) (Z.erase x) ≤ v u * f u (Z.erase x) at hu
    rw [he] at hu
    exact hu hS
  have hmass := mass_mono hcol hw ha hs hpoint
  change sectorMass γ a w (fun S => newtonCoeff (n+2) 1 S - 6 * mixedGap (n+2) 10 S) ≤ _ at hmass
  rw [mass_sum, mass_sub] at hmass
  have htotal : ∑ u ∈ Z.attach, (v u : ℝ) * sectorMass γ a w (f u) ≤
      sectorMass γ a w (newtonCoeff (n+2) 1) := by
    apply (sum_le_sum (fun u (_ : u ∈ Z.attach) =>
      mul_le_mul_of_nonneg_left (hle u) (Rat.cast_nonneg.mpr (share_nonneg _) : 0 ≤
        (v u : ℝ)))).trans
    rw [← sum_mul, ← Rat.cast_sum]
    exact mul_le_of_le_one_left (mass_one_nonneg hcol hw ha hs) (by exact_mod_cast hsum)
  change 0 ≤ sectorMass γ a w (mixedGap (n+2) 10)
  have h := hmass.trans htotal
  rw [Rat.cast_ofNat] at h
  linarith only [h]

end LiebAll.Rank
