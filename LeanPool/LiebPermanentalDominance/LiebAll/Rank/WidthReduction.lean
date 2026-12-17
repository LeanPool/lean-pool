/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthMass
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCover
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SpectralDrop

/-! # Ruling out extremal shapes covered by the width certificates -/

public section

namespace Lieb.AllOrders

open Finset YoungDiagram Matrix Lieb.SWD Lieb.Durfee Lieb.Durfee.HD7 LiebAll.Rank
open scoped ComplexOrder

/-- Each nonzero price is payable from the corresponding Newton term.
The prices for all removals of a given size are paid simultaneously. -/
@[expose] def Paid : Prop :=
  ∀ {s n r : ℕ} (γ : Nat.Partition s), 1 ≤ r → r < n+2 →
    (ofPartition γ).colLen 0 ≤ r → (ofPartition γ).rowLen 0 ≤ n+2 →
    ∀ (a : (Fin s → Fin (n+2)) → ℂ), centralProj (d := n+2) γ *ᵥ a = a →
    ∀ (w : (Fin (n+2) → Fin (n+2)) → ℂ), IsSymProd w →
    ∀ i k : ℕ, 1 ≤ k → k < i → i ≤ (ofPartition γ).rowLen 0 →
      sectorMass γ a w (fun S => if S.card = i then widthGain (n+2) r S k else 0) ≤
        sectorMass γ a w (fun S => newtonCoeff (n+2) k S / up r k)

variable {n r q : ℕ}

theorem sector_of_cover (hpay : Paid) (p : Nat.Partition n)
    (hh : (ofPartition p).colLen 0 = r + 1) (hq : (ofPartition p).rowLen 0 = q)
    (hr : 1 ≤ r) (hrow : ∀ i < r + 1, r + 1 ≤ (ofPartition p).rowLen i)
    (hcover : Cover n r q) :
    SectorBoundOver q r (stripTail (ofPartition p)) := by
  obtain ⟨hc,hw₀,hw,hcard⟩ :=
    stripTail_properties _ _ hh hr (hrow r (Nat.lt_succ_self _))
  rw [card_ofPartition, hq] at hcard
  rw [hq] at hw
  intro s m h γ hγr hγ a ha w hp
  subst h
  have hγw := ((le_iff_rowLen_le _ _).mp hγ 0).trans hw
  have hcert := hcover _ _ hc hw₀ hγ hw (by omega)
  have hrq : r < m+2 := (hrow 0 (by omega)).trans_eq hq
  exact mass_of_widthCertificate γ hr hrq hγr hγw a ha w hp hcert
    (hpay γ hr hrq hγr hγw a ha w hp)

theorem width_of_cover_of_paid (hpay : Paid) (p : Nat.Partition n)
    (hh : (ofPartition p).colLen 0 = r + 1) (hq : (ofPartition p).rowLen 0 = q)
    (hr : 11 ≤ r) (hrow : ∀ i < r + 1, r + 1 ≤ (ofPartition p).rowLen i)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (ofPartition p).colLen 0 ≤ (ofPartition ν).colLen 0)
    (hcover : Cover n r q) : False := by
  have hsector : SectorBoundOver q r (stripTail (ofPartition p)) :=
    sector_of_cover hpay p hh hq (by omega) hrow hcover
  rw [← hq] at hsector
  obtain ⟨w, hw, hsum, hsup, hineq⟩ :=
    firstRow_height_drop_of_sectorBoundOver p hh (by omega) (hrow 0 (by omega)) hsector
  obtain ⟨ν,hν,hpos⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hstrict : (normImmanant ν A).re < (normImmanant p A).re := by
    refine lt_of_le_of_ne (hmax ν) (fun heq => ?_)
    exact (Nat.not_succ_le_self r) (hh.ge.trans ((hmin ν heq).trans (hsup ν hpos)))
  have hlt : ∑ μ, w μ * (normImmanant μ A).re < ∑ μ, w μ * (normImmanant p A).re :=
    sum_lt_sum (fun μ _ => mul_le_mul_of_nonneg_left (hmax μ) (hw μ))
      ⟨ν,hν,mul_lt_mul_of_pos_left hstrict (lt_of_le_of_ne (hw ν) hpos.symm)⟩
  rw [← sum_mul, hsum, one_mul] at hlt
  exact hlt.not_ge (hineq A ha)

end Lieb.AllOrders
