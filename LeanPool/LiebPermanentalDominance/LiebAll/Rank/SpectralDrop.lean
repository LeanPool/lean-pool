/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-!
# Height drop from a mixed-sector inequality on product states

We separate the lifting argument of ProductInputSoundness from its three specific
families of columns, so it also applies to marks on a proper substrip.
-/

public section
open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

/-- The uniform sector inequality at the given strip width and height cap. -/
@[expose] def SectorBound (q r q1 : ℕ) : Prop :=
  ∀ {s n : ℕ}, q = n+2 →
    ∀ γ : Nat.Partition s, (YoungDiagram.ofPartition γ).colLen 0 ≤ r →
      (YoungDiagram.ofPartition γ).rowLen 0 ≤ q1 →
    ∀ a : (Fin s → Fin (n+2)) → ℂ, centralProj (d := n+2) γ *ᵥ a = a →
    ∀ w : (Fin (n+2) → Fin (n+2)) → ℂ, IsSymProd w →
    0 ≤ ∑ μ : Nat.Partition (s * (n+1)), ∑ ν : Nat.Partition (s * (n+1) + (n+2)),
      (eigenW (dualTN a) w μ ν).re *
        (mixedGap (n+2) r (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n+2)
          (YoungDiagram.ofPartition ν)) : ℝ)

/-- The certificate is needed only on subdiagrams of the tail. -/
@[expose] def SectorBoundOver (q r : ℕ) (β : YoungDiagram) : Prop :=
  ∀ {s n : ℕ}, q = n+2 →
    ∀ γ : Nat.Partition s, (YoungDiagram.ofPartition γ).colLen 0 ≤ r →
      YoungDiagram.ofPartition γ ≤ β →
    ∀ a : (Fin s → Fin (n+2)) → ℂ, centralProj (d := n+2) γ *ᵥ a = a →
    ∀ w : (Fin (n+2) → Fin (n+2)) → ℂ, IsSymProd w →
    0 ≤ ∑ μ : Nat.Partition (s * (n+1)), ∑ ν : Nat.Partition (s * (n+1) + (n+2)),
      (eigenW (dualTN a) w μ ν).re *
        (mixedGap (n+2) r (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n+2)
          (YoungDiagram.ofPartition ν)) : ℝ)

theorem tailDiag_eq_stripTail (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) :
    tailDiag Λ r hΛ = stripTail Λ := by
  apply le_antisymm <;> rw [le_iff_rowLen_le] <;> intro i <;> rw [tailDiag_rowLen, stripTail_rowLen]

theorem stripTail_properties (Λ : YoungDiagram) (r : ℕ) (hh : Λ.colLen 0 = r + 1)
    (hr : 1 ≤ r) (hw : r + 1 ≤ Λ.rowLen r) :
    (stripTail Λ).colLen 0 = r ∧ r + 1 ≤ (stripTail Λ).rowLen (r - 1) ∧
      (stripTail Λ).rowLen 0 ≤ Λ.rowLen 0 ∧ Λ.card = Λ.rowLen 0 + (stripTail Λ).card := by
  rw [← tailDiag_eq_stripTail Λ r hh]
  have hrow : r + 1 ≤ (tailDiag Λ r hh).rowLen (r - 1) := by
    rw [tailDiag_rowLen, Nat.sub_add_cancel hr]; exact hw
  refine ⟨le_antisymm (tailDiag_colLen Λ r hh) ?_, hrow, ?_, ?_⟩
  · by_contra! h
    have := (YoungAux.rowLen_eq_zero_iff (tailDiag Λ r hh) (r-1)).2 (by omega)
    omega
  · rw [tailDiag_rowLen]
    exact Λ.rowLen_anti _ _ (Nat.zero_le _)
  · rw [add_comm, tailDiag_card]

private theorem core_nonneg_of_sectorBound {s n r : ℕ} {B : YoungDiagram} (hr : 1 ≤ r) (hrq : r +
    1 ≤ n + 2)
    (hBq : B.rowLen 0 ≤ n + 2)
    (hcerts : SectorBoundOver (n + 2) r B)
    (a : (Fin s → Fin (n + 2)) → ℂ)
    (ha : ∀ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a ≠ 0 →
      (YoungDiagram.ofPartition γ).colLen 0 ≤ r ∧ YoungDiagram.ofPartition γ ≤ B)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w) :
    0 ≤ mPhi a w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi a w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  rw [mPhi_eq_sum_centralProj a w hwS (r : ℂ), mPhi_eq_sum_centralProj a w hwS (-((n + 2 : ℕ) : ℂ)),
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun γ _ => ?_
  set aγ := centralProj (d := n + 2) γ *ᵥ a
  by_cases haγ0 : aγ = 0
  · have hm0 : ∀ z, mPhi aγ w z = 0 := fun z => by
      simp only [mPhi, mVal, haγ0, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
        mul_zero]
    rw [hm0, hm0]; simp
  obtain ⟨hγr, hγB⟩ := ha γ haγ0
  have hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2 := by omega
  have hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2 :=
    ((le_iff_rowLen_le _ _).mp hγB 0).trans hBq
  have haγ_fix : centralProj (d := n + 2) γ *ᵥ aγ = aγ := by
    simp only [aγ, Matrix.mulVec_mulVec, centralProj_mul_self γ]
  rw [mPhi_gap_eq_sum_mixedGap hr γ hcol hrow aγ haγ_fix w hwS]
  set γd := YoungDiagram.ofPartition γ
  have hgap_nn := hcerts rfl γ hγr hγB aγ haγ_fix w hw
  have hC_eq : (((n + 1).factorial : ℂ) ^ s)⁻¹ *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN aγ) w μ ν *
            ((mixedGap (n + 2) r (stripOfDualDiag γd s (n +
              2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) =
      (((((n + 1).factorial : ℝ) ^ s)⁻¹ *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          (eigenW (dualTN aγ) w μ ν).re *
            (mixedGap (n + 2) r (stripOfDualDiag γd s (n +
              2) (YoungDiagram.ofPartition ν)) : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have heig : eigenW (dualTN aγ) w μ ν = (((eigenW (dualTN aγ) w μ ν).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN aγ) w μ ν)).2])
    conv_lhs => rw [heig]
    rw [Complex.ofReal_ratCast]
  rw [hC_eq]
  exact Complex.zero_le_real.2 (mul_nonneg (inv_nonneg.2 (pow_nonneg
    (Nat.cast_nonneg _) _)) hgap_nn)

/-- Lifting `core_nonneg_of_sectorBound` from `ℂ^q` to `ℂ^d`. -/
private theorem r1_nonneg_of_sectorBound {t n d r : ℕ} {B : YoungDiagram} (hr : 1 ≤ r) (hrq : r +
    1 ≤ n + 2)
    (hBq : B.rowLen 0 ≤ n + 2) (hqd : n + 2 ≤ d)
    (hcerts : SectorBoundOver (n + 2) r B)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβB : YoungDiagram.ofPartition β ≤ B) (u : (Fin t → Fin d) → ℂ)
    (hu : centralProj β *ᵥ u = u) (w : (Fin (n + 2) → Fin d) → ℂ)
    (hw : IsSymProd w) (hwl : IsLowT w) :
    0 ≤ mPhi u w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi u w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  rw [mPhi_eq_sum_patR u w hwl, mPhi_eq_sum_patR u w hwl, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun H _ => ?_
  obtain ⟨e, he1, he2⟩ := exists_equiv_split H
  have hm : t - H.card ≤ t := Nat.sub_le _ _
  set x : (Fin (t - H.card) ⊕ Fin (t - (t - H.card)) → Fin d) → ℂ :=
    fun F => patR (n + 2) u H (F ∘ e.symm)
  have hrel : ∀ z, mPhi (patR (n + 2) u H) w z = mPhi x w z := fun z =>
    (mPhi_relabel e.symm (patR (n + 2) u H) w z).symm
  have hlo : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < n + 2 := by
    intro F hF i
    simp only [x, patR] at hF
    split_ifs at hF with h
    · by_contra hc
      have hm' : e (Sum.inl i) ∈ hiSet (n + 2) (F ∘ e.symm) := by
        simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.symm_apply_apply]
        omega
      rw [h] at hm'
      exact he1 i hm'
    · exact absurd rfl hF
  have hhi : ∀ F, x F ≠ 0 → ∀ j, n + 2 ≤ (F (Sum.inr j) : ℕ) := by
    intro F hF j
    simp only [x, patR] at hF
    split_ifs at hF with h
    · have hj : e (Sum.inr j) ∈ hiSet (n + 2) (F ∘ e.symm) := by rw [h]; exact he2 j
      simpa [hiSet] using hj
    · exact absurd rfl hF
  rw [hrel, hrel, mPhi_slice hqd x w hwl hlo hhi, mPhi_slice hqd x w hwl hlo hhi,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun η _ => ?_
  refine core_nonneg_of_sectorBound hr hrq hBq hcerts _ ?_ _ (isSymProd_wLow hqd hw)
  intro γ hγ
  have ha : sliceT hqd x η = slT hqd e (patR (n + 2) u H) η := rfl
  rw [ha, slT_patR hqd e he1 he2] at hγ
  by_cases hη : ∀ j, n + 2 ≤ (η j : ℕ)
  · rw [ite_eq_left hη] at hγ
    have hle : YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β := by
      by_contra hγβ
      apply hγ
      have h0 := tensorAction_conjBlk_mulVec_eq_zero hm e γ β u hu hγβ
      rw [centralProj, ← slT_tensorAction_conjBlk hqd hm e u η, h0]
      funext f; rfl
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hβr
      rw [← YoungAux.rowLen_eq_zero_iff]
      have h1 := (le_iff_rowLen_le _ _).1 hle ((YoungDiagram.ofPartition β).colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
      omega
    · exact hle.trans hβB
  · rw [ite_eq_right hη, Matrix.mulVec_zero] at hγ
    exact absurd rfl hγ

/-- Product-tensor positivity of `e (F_r - F_{-q}) e` from the sector bound. -/
private theorem dot_matchDiff_nonneg_of_sectorBound {t q r : ℕ} {B : YoungDiagram} (hr : 1 ≤
    r) (hrq : r + 1 ≤ q)
    (hBq : B.rowLen 0 ≤ q)
    (hcerts : SectorBoundOver q r B)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβB : YoungDiagram.ofPartition β ≤ B)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) (g : Perm (Fin (t + q))) :
    0 ≤ ∑ τ : Perm (Fin (t + q)),
      ((blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q) *
        matchDiff t q r *
        (blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q)).coeff τ *
        ∏ i, A i ((g * τ * g⁻¹) i) := by
  obtain ⟨p0, rfl⟩ : ∃ p0, q = p0 + 2 := ⟨q - 2, by omega⟩
  obtain ⟨v, hv, hlow⟩ := exists_gram_low hA (Nat.le_add_left (p0 + 2) t)
    (fun j => g (Fin.natAdd t j))
  rw [← star_tensorVec_comp_dotProduct_tensorAction v hv]
  set U : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∏ l, v (g (Fin.castAdd (p0 + 2) l)) (a l)
  set W : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c => ∏ j, v (g (Fin.natAdd t j)) (c j)
  have hX : (tensorVec fun i => v (g i)) = fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      U (f ∘ Fin.castAdd (p0 + 2)) * W (f ∘ Fin.natAdd t) := by
    funext f; simp [tensorVec, U, W, Fin.prod_univ_add]
  rw [hX, map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _
    (tensorAction_pieriIdem_conjTranspose β), tensorAction_pieriIdem_mulVec]
  set u : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∑ σ : Perm (Fin t),
    spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * U (a ∘ σ)
  set w : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c =>
    ((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (c ∘ τ)
  have hprod : (fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      (∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
        U (f ∘ Fin.castAdd (p0 + 2) ∘ σ)) *
      (((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (f ∘ Fin.natAdd t ∘ τ))) =
      prodT u w := rfl
  rw [hprod]
  have hu : centralProj β *ᵥ u = u := by
    have hu' : u = centralProj β *ᵥ U := by
      funext a
      rw [centralProj_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    rw [hu', Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_self]
  have hwP : IsSymProd w := ⟨fun j => v (g (Fin.natAdd t j)), fun _ => rfl⟩
  have hw : IsSymT w := isSymT_of_isSymProd hwP
  have hwl : IsLowT w := by
    intro c hc j
    simp only [w] at hc
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
    have h1 : v (g (Fin.natAdd t (τ⁻¹ j))) ((c ∘ τ) (τ⁻¹ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 hτ _ (Finset.mem_univ _)
    have e : τ (τ⁻¹ j) = j := by simp
    simp only [Function.comp_apply, e] at h1
    by_contra hcj
    exact h1 (hlow _ _ (not_lt.1 hcj))
  rw [matchDiff, map_sub, Matrix.sub_mulVec, dotProduct_sub,
    dot_matchF_eq u w hw _ (fun i _ => by
      have : (0 : ℝ) < (r : ℝ) + i := by positivity
      exact_mod_cast this.ne'),
    dot_matchF_eq u w hw _ (fun i hi => by
      have : (i : ℂ) ≠ ((p0 + 2 : ℕ) : ℂ) := by exact_mod_cast (show i ≠ p0 + 2 by omega)
      intro h; apply this; linear_combination h)]
  exact r1_nonneg_of_sectorBound hr hrq hBq (Nat.le_add_left _ t) hcerts β hβr hβB u hu w hwP hwl

/-- Combined Pieri inequality from the sector bound. -/
private theorem pieriComb_immanant_nonneg_of_sectorBound {t q r : ℕ} {B : YoungDiagram} (hr : 1 ≤
    r) (hrq : r + 1 ≤ q)
    (hBq : B.rowLen 0 ≤ q)
    (hcerts : SectorBoundOver q r B)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβB : YoungDiagram.ofPartition β ≤ B)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition (t + q), (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re := by
  set e := blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q
  set y := e * matchDiff t q r * e
  have hpos : 0 ≤ ∑ g : Perm (Fin (t + q)), ∑ τ : Perm (Fin (t + q)),
      y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) :=
    Finset.sum_nonneg fun g _ => dot_matchDiff_nonneg_of_sectorBound hr hrq hBq hcerts β hβr hβB
      A hA g
  rw [sum_conj_eq_sum_spechtChar] at hpos
  have hTr : ∀ ν : Nat.Partition (t + q), LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      ∑ k ∈ range (min t q + 1), ((alphaW t q r k : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k)) := by
    intro ν
    have h1 : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchDiff t q r)) := by
      simp only [y]
      rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
        pieriIdem_mul_self]
    rw [h1, matchDiff_eq, Finset.mul_sum]
    simp_rw [mul_smul_comm]
    exact trace_spechtAct_sum_smul ν _ _ _
  have hNβ : spechtChar β 1 = ((Module.finrank ℂ (spechtSpace β) : ℕ) : ℂ) :=
    spechtChar_one_eq_natCast β
  have hNpos : (0 : ℝ) < (Module.finrank ℂ (spechtSpace β) : ℕ) := by
    exact_mod_cast finrank_spechtSpace_pos β
  have hre : ∀ ν : Nat.Partition (t + q),
      (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A).re =
      (Module.finrank ℂ (spechtSpace β) : ℕ) * ((∑ k ∈ range (min t q + 1),
        alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re) := by
    intro ν
    have hIm := normImmanant_im_eq_zero_of_posSemidef ν hA
    have hI : normImmanant ν A = (((normImmanant ν A).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hIm])
    rw [hTr, hI, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpc : pieriCoeff β q k ν = (spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k))).re /
          (Module.finrank ℂ (spechtSpace β) : ℕ) := by
      simp only [pieriCoeff, hNβ, e]; rw [Complex.div_natCast_re]
    rw [hpc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      spechtChar_im_eq_zero, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp
  have h0 := (Complex.nonneg_iff.1 hpos).1
  rw [Complex.re_sum] at h0
  simp_rw [hre] at h0
  rw [← Finset.mul_sum] at h0
  exact (mul_nonneg_iff_of_pos_left hNpos).1 h0

private theorem pieriComb_immanant_nonneg_of_sectorBound' {t q n r : ℕ} {B : YoungDiagram}
    (h : t + q = n)
    (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hBq : B.rowLen 0 ≤ q)
    (hcerts : SectorBoundOver q r B)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβB : YoungDiagram.ofPartition β ≤ B)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCol h β k ν) * (normImmanant ν A).re := by
  subst h
  exact pieriComb_immanant_nonneg_of_sectorBound hr hrq hBq hcerts β hβr hβB A hA

theorem firstRow_height_drop_of_sectorBoundOver {n r : ℕ} (lam : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition lam).colLen 0 = r + 1) (hr : 1 ≤ r)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hcerts : SectorBoundOver ((YoungDiagram.ofPartition lam).rowLen 0) r
      (stripTail (YoungDiagram.ofPartition lam))) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  classical
  set Λ := YoungDiagram.ofPartition lam
  set q := Λ.rowLen 0
  have hΛn : Λ.card = n := YoungDiagram.card_ofPartition lam
  have hq1 : (stripTail Λ).rowLen 0 ≤ q := by
    rw [stripTail_rowLen]; exact Λ.rowLen_anti 0 1 (Nat.zero_le _)
  set Bd := tailDiag Λ r hh
  have hBq : Bd.card + q = Λ.card := tailDiag_card Λ r hh
  have hBcard : Bd.card = n - q := by omega
  set β : Nat.Partition (n - q) := Bd.toPartition hBcard
  have hβ : YoungDiagram.ofPartition β = Bd := YoungDiagram.ofPartition_toPartition hBcard
  have hsum : n - q + q = n := by omega
  have hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r := by rw [hβ]; exact tailDiag_colLen Λ r hh
  have hβB : YoungDiagram.ofPartition β ≤ stripTail Λ := by
    exact (hβ.trans (tailDiag_eq_stripTail Λ r hh)).le
  have hf : ∀ ν : Nat.Partition n, 0 < (spechtChar ν 1).re := fun ν => spechtChar_one_re_pos ν
  set pr : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (r : ℝ)
  set pq : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (-(q : ℝ))
  have hzr : ∀ i < q, (((r : ℝ) : ℝ) : ℂ) + i ≠ 0 := fun i _ => by
    have : (0 : ℝ) < (r : ℝ) + i := by positivity
    exact_mod_cast this.ne'
  have hzq : ∀ i < q, (((-(q : ℝ)) : ℝ) : ℂ) + i ≠ 0 := fun i hi => by
    have : (-(q : ℝ)) + i ≠ 0 := by
      have : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      linarith
    exact_mod_cast this
  have hcomb : ∀ ν, ∑ k ∈ range (min (n - q) q + 1), alphaW (n - q) q r k * pieriCol hsum β k ν =
      (spechtChar ν 1).re * (pr ν - pq ν) := by
    intro ν
    have h1 := sum_pieriCol_eq hsum β ν (r : ℝ) hzr
    have h2 := sum_pieriCol_eq hsum β ν (-(q : ℝ)) hzq
    rw [hβ] at h1 h2
    rw [mul_sub, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [alphaW]; ring
  have hnorm : ∀ z : ℝ, (∀ i < q, ((z : ℝ) : ℂ) + i ≠ 0) →
      ∑ ν : Nat.Partition n, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ ν : Nat.Partition n, pieriCol hsum β 0 ν := by
    intro z hz
    have h1 : ∀ ν : Nat.Partition n, (spechtChar ν 1).re *
      pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ k ∈ range (min (n - q) q + 1), ((n - q).choose k * q.descFactorial k : ℝ) /
          (∏ i ∈ range k, (z + i)) * pieriCol hsum β k ν := by
      intro ν; rw [sum_pieriCol_eq hsum β ν z hz, hβ]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [← Finset.mul_sum, sum_pieriCol_eq_zero hsum β (Nat.pos_of_ne_zero hk), mul_zero]
    · simp
  have hpq0 : ∀ ν, ν ≠ lam → pq ν = 0 := fun ν hν =>
    pieriEvalR_neg_eq_zero Λ r hh (by rw [YoungDiagram.card_ofPartition, hΛn])
      (fun h => hν (ofPartition_injective (n := n) h))
  have hpqlam : 0 < pq lam := pieriEvalR_neg_self_pos Λ r hh
  set N0 := ∑ ν, (spechtChar ν 1).re * pr ν
  have hN0 : N0 = (spechtChar lam 1).re * pq lam := by
    have := hnorm (r : ℝ) hzr
    have h2 := hnorm (-(q : ℝ)) hzq
    rw [show N0 = ∑ ν, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q
      (r : ℝ) from rfl,
      this, ← h2, Finset.sum_eq_single lam (fun ν _ hν => by
        change (spechtChar ν 1).re * pq ν = 0; rw [hpq0 ν hν, mul_zero]) (by simp)]
  have hN0pos : 0 < N0 := by rw [hN0]; exact mul_pos (hf lam) hpqlam
  have hpr_nonneg : ∀ ν, 0 ≤ pr ν := by
    intro ν
    by_cases hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ r
    · exact pieriEvalR_nonneg _ _ _ _ hc
    · exact (pieriEvalR_eq_zero_of_colLen (tailDiag_colLen Λ r hh) (by omega)).ge
  refine ⟨fun ν => (spechtChar ν 1).re * pr ν / N0, fun ν => div_nonneg
    (mul_nonneg (hf ν).le (hpr_nonneg ν)) hN0pos.le, ?_, fun ν hν => ?_, fun A hA => ?_⟩
  · rw [← Finset.sum_div, div_self hN0pos.ne']
  · by_contra hc
    apply hν
    simp only [pr]
    have h0 := pieriEvalR_eq_zero_of_colLen (r := r) (N := YoungDiagram.ofPartition ν)
      (p := q) (tailDiag_colLen Λ r hh) (by omega)
    rw [h0, mul_zero, zero_div]
  · have h := pieriComb_immanant_nonneg_of_sectorBound' hsum hr hq hq1 hcerts β hβr hβB A hA
    simp_rw [hcomb] at h
    have hsplit : ∑ ν, (spechtChar ν 1).re * (pr ν - pq ν) * (normImmanant ν A).re =
        ∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re -
          (spechtChar lam 1).re * pq lam * (normImmanant lam A).re := by
      rw [← Finset.sum_eq_single (s := Finset.univ) lam (f := fun ν => (spechtChar ν 1).re * pq ν *
        (normImmanant ν A).re) (fun ν _ hν => by rw [hpq0 ν hν, mul_zero, zero_mul]) (by simp),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsplit, ← hN0] at h
    have : ∑ ν, (spechtChar ν 1).re * pr ν / N0 * (normImmanant ν A).re =
        (∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re) / N0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ν _ => by ring
    rw [this, le_div_iff₀ hN0pos]
    linarith

theorem firstRow_height_drop_of_sectorBound {n r : ℕ} (lam : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition lam).colLen 0 = r + 1) (hr : 1 ≤ r)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hcerts : SectorBound ((YoungDiagram.ofPartition lam).rowLen 0) r
      ((YoungDiagram.ofPartition lam).rowLen 1)) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  apply firstRow_height_drop_of_sectorBoundOver lam hh hr hq
  intro s n' h γ hγr hγ
  apply hcerts h γ hγr
  rw [← stripTail_rowLen (YoungDiagram.ofPartition lam) 0]
  exact (le_iff_rowLen_le _ _).mp hγ 0

end Lieb.Durfee
