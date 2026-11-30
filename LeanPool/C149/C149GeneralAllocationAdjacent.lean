/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralAllocationScalar
public import LeanPool.C149.C149IntegerRounding

/-! Generic exact adjacent-integer allocation and compact-uniform feasibility.
The continuous quantities are exactly the source active input and value,
extended to real active fractions; they are algebraically joined to rankValue.
Scalar shape facts are an intermediate interface, not final assumptions on the
manuscript's H. -/

@[expose] public section

noncomputable section
open Filter
namespace C149.GeneralAllocationAdjacent
open C149.GeneralAllocationScalar C149DRE43AnchorRounding

/-- The active input rate at the indicated allocation fraction. -/
def fractionInput (beta xi u : ℝ) : ℝ := beta-(beta-xi)/u
/-- The allocation value obtained from the active input at this fraction. -/
def fractionValue (H : ℝ → ℝ) (a beta xi u : ℝ) : ℝ :=
  (1-u)*a*beta+u*H (fractionInput beta xi u)
/-- The allocation fraction that gives the stated interior contact rate. -/
def theta (beta contact xi : ℝ) : ℝ := (beta-xi)/(beta-contact)

theorem theta_mem (beta contact xi : ℝ) (hxi : contact < xi) (hxb : xi < beta) :
    0 < theta beta contact xi ∧ theta beta contact xi < 1 := by
  have hg : 0 < beta-contact := by linarith
  exact ⟨div_pos (by linarith) hg,(div_lt_one hg).mpr (by linarith)⟩

theorem fractionInput_theta (beta contact xi : ℝ) (hcb : contact < beta) (hxb : xi < beta) :
    fractionInput beta xi (theta beta contact xi)=contact := by
  have htheta : 0 < theta beta contact xi := div_pos (sub_pos.mpr hxb) (sub_pos.mpr hcb)
  have hdiv : (beta - xi) / theta beta contact xi = beta - contact := by
    apply (div_eq_iff htheta.ne').2
    unfold theta
    field_simp [ne_of_gt (sub_pos.mpr hcb)]
  rw [fractionInput, hdiv]
  ring

theorem activeInput_fraction {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (beta xi : ℝ) :
    fractionInput beta xi ((m:ℝ)/(N:ℝ))=activeInput N m beta xi := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold fractionInput activeInput
  field_simp [hn,hm0]

theorem rankValue_fraction (H : ℝ → ℝ) (a beta : ℝ) {N m : ℕ}
    (hN : 0 < N) (hm : 1 ≤ m) (xi : ℝ) :
    rankValue H N m a beta xi=fractionValue H a beta xi ((m:ℝ)/(N:ℝ)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold fractionValue
  rw [activeInput_fraction hN hm]
  unfold rankValue
  field_simp [hn]

theorem candidateValue_fraction (H : ℝ → ℝ) (a beta : ℝ) {N m : ℕ}
    (hN : 0 < N) (hm : 1 ≤ m) (hmN : m ≤ N) (xi : ℝ)
    (hy : 0 ≤ activeInput N m beta xi) :
    candidateValue H a beta N xi m=fractionValue H a beta xi ((m:ℝ)/(N:ℝ)) := by
  rw [candidateValue,ite_eq_left ⟨hm,hmN,hy⟩,rankValue_fraction H a beta hN hm]

theorem fractionInput_mono (beta xi : ℝ) (hxb : xi ≤ beta) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : fractionInput beta xi u ≤ fractionInput beta xi v := by
  have hh : (beta-xi)/v ≤ (beta-xi)/u :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hxb) hu huv
  unfold fractionInput
  linarith

theorem adjacent_bounds {N : ℕ} (hN : 0 < N) (beta contact xi : ℝ)
    (hxi : contact < xi) (hxb : xi < beta) :
    Nat.floor ((N:ℝ)*theta beta contact xi) ≤ N ∧
      1 ≤ Nat.ceil ((N:ℝ)*theta beta contact xi) ∧
      Nat.ceil ((N:ℝ)*theta beta contact xi) ≤ N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht := theta_mem beta contact xi hxi hxb
  have hp : 0 < (N:ℝ)*theta beta contact xi := mul_pos hn ht.1
  have hb : (N:ℝ)*theta beta contact xi ≤ (N:ℝ) := by nlinarith [ht.2]
  exact ⟨Nat.floor_le_of_le hb,Nat.one_le_ceil_iff.mpr hp,Nat.ceil_le.mpr hb⟩

theorem rank_sides (_N m : ℕ) (t : ℝ) : m ≤ Nat.floor t ∨ Nat.ceil t ≤ m := by
  by_cases hm : m ≤ Nat.floor t
  · exact Or.inl hm
  · exact Or.inr (Nat.ceil_le.mpr (Nat.lt_of_floor_lt (by omega : Nat.floor t < m)).le)

/-- Before/after monotonicity reduces every feasible rank to an adjacent
integer. Rank-zero and infeasible floor indices retain the product candidate. -/
theorem finiteAllocation_adjacent_of_shape (H : ℝ → ℝ) (a beta contact : ℝ)
    (hc0 : 0 ≤ contact) {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : contact < xi) (hxb : xi < beta)
    (hbefore : ∀ u v, 0 < u → 0 ≤ fractionInput beta xi u →
      u ≤ v → v ≤ theta beta contact xi → fractionValue H a beta xi u ≤ fractionValue H a beta xi v)
    (hafter : ∀ u v, theta beta contact xi ≤ u → u ≤ v →
      fractionValue H a beta xi v ≤ fractionValue H a beta xi u) :
    finiteAllocation H a beta N xi=max (a*xi)
      (max (candidateValue H a beta N xi (Nat.floor ((N:ℝ)*theta beta contact xi)))
        (candidateValue H a beta N xi (Nat.ceil ((N:ℝ)*theta beta contact xi)))) := by
  let lo := Nat.floor ((N:ℝ)*theta beta contact xi)
  let hi := Nat.ceil ((N:ℝ)*theta beta contact xi)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht := theta_mem beta contact xi hxi hxb
  have hb := adjacent_bounds hN beta contact xi hxi hxb
  have hloN : lo ≤ N := hb.1
  have hhi1 : 1 ≤ hi := hb.2.1
  have hhiN : hi ≤ N := hb.2.2
  have hloθ : (lo:ℝ)/(N:ℝ) ≤ theta beta contact xi := by
    apply (div_le_iff₀ hn).mpr
    have hh := Nat.floor_le (mul_nonneg hn.le ht.1.le)
    dsimp [lo]
    nlinarith [hh]
  have hθhi : theta beta contact xi ≤ (hi:ℝ)/(N:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    have hh := Nat.le_ceil ((N:ℝ)*theta beta contact xi)
    dsimp [hi]
    nlinarith [hh]
  have hyhi : 0 ≤ activeInput N hi beta xi := by
    rw [← activeInput_fraction hN hhi1]
    have hh := fractionInput_mono beta xi hxb.le ht.1 hθhi
    rw [fractionInput_theta beta contact xi (hxi.trans hxb) hxb] at hh
    exact hc0.trans hh
  apply le_antisymm
  · apply finiteAllocation_le H a beta N xi _ (le_max_left _ _) ?_
    intro m hm hmN hym
    have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmf : 0 < (m:ℝ)/(N:ℝ) := div_pos hmR hn
    have hymf : 0 ≤ fractionInput beta xi ((m:ℝ)/(N:ℝ)) := by
      rw [activeInput_fraction hN hm]
      exact hym
    rw [rankValue_fraction H a beta hN hm]
    rcases rank_sides N m ((N:ℝ)*theta beta contact xi) with hml | hhm
    · have hmlo : m ≤ lo := hml
      have hlo1 : 1 ≤ lo := by omega
      have hmlR : (m:ℝ) ≤ (lo:ℝ) := by exact_mod_cast hmlo
      have hmlf := div_le_div_of_nonneg_right hmlR hn.le
      have hylo : 0 ≤ activeInput N lo beta xi := by
        rw [← activeInput_fraction hN hlo1]
        exact hymf.trans (fractionInput_mono beta xi hxb.le hmf hmlf)
      have hh := hbefore _ _ hmf hymf hmlf hloθ
      rw [← candidateValue_fraction H a beta hN hlo1 hloN xi hylo] at hh
      exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hhim : hi ≤ m := hhm
      have hhmR : (hi:ℝ) ≤ (m:ℝ) := by exact_mod_cast hhim
      have hhmf := div_le_div_of_nonneg_right hhmR hn.le
      have hh := hafter _ _ hθhi hhmf
      rw [← candidateValue_fraction H a beta hN hhi1 hhiN xi hyhi] at hh
      exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact max_le (product_le_finiteAllocation H a beta N xi)
      (max_le (candidateValue_le_finiteAllocation H a beta N lo hloN xi)
        (candidateValue_le_finiteAllocation H a beta N hi hhiN xi))

theorem ceil_candidateValue_fraction (H : ℝ → ℝ) (a beta contact : ℝ)
    (hc0 : 0 ≤ contact) {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : contact < xi) (hxb : xi < beta) :
    candidateValue H a beta N xi (Nat.ceil ((N:ℝ)*theta beta contact xi))=
      fractionValue H a beta xi ((Nat.ceil ((N:ℝ)*theta beta contact xi):ℝ)/(N:ℝ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht := theta_mem beta contact xi hxi hxb
  have hb := adjacent_bounds hN beta contact xi hxi hxb
  have hh : theta beta contact xi ≤ (Nat.ceil ((N:ℝ)*theta beta contact xi):ℝ)/(N:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    nlinarith [Nat.le_ceil ((N:ℝ)*theta beta contact xi)]
  apply candidateValue_fraction H a beta hN hb.2.1 hb.2.2
  rw [← activeInput_fraction hN hb.2.1]
  have hm := fractionInput_mono beta xi hxb.le ht.1 hh
  rw [fractionInput_theta beta contact xi (hxi.trans hxb) hxb] at hm
  exact hc0.trans hm

theorem floor_feasible_of_resolution (beta contact : ℝ) (hb : 0 < beta)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxb : xi < beta)
    (hres : 1 ≤ (N : ℝ) * (theta beta contact xi - (beta - xi) / beta)) :
    1 ≤ Nat.floor ((N:ℝ)*theta beta contact xi) ∧
      0 ≤ activeInput N (Nat.floor ((N:ℝ)*theta beta contact xi)) beta xi := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hfl := Nat.lt_floor_add_one ((N:ℝ)*theta beta contact xi)
  have hcut : (N:ℝ)*((beta-xi)/beta) < (Nat.floor ((N:ℝ)*theta beta contact xi):ℝ) := by
    nlinarith
  have hlo : 0 < (Nat.floor ((N:ℝ)*theta beta contact xi):ℝ) :=
    (mul_pos hn (div_pos (sub_pos.mpr hxb) hb)).trans hcut
  refine ⟨by exact_mod_cast (show 1 ≤ Nat.floor ((N:ℝ)*theta beta contact xi) by
    have hp : 0 < Nat.floor ((N:ℝ)*theta beta contact xi) := by exact_mod_cast hlo
    omega),?_⟩
  unfold activeInput
  have hh : (N:ℝ)*(beta-xi)/(Nat.floor ((N:ℝ)*theta beta contact xi):ℝ) ≤ beta := by
    apply (div_le_iff₀ hlo).mpr
    have hc := mul_lt_mul_of_pos_right hcut hb
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne'] at hc
    nlinarith [hc]
  linarith

theorem feasibility_gap_eq (beta contact xi : ℝ) (hb : beta ≠ 0) (hbc : beta - contact ≠ 0) :
    theta beta contact xi-(beta-xi)/beta=(beta-xi)*contact/(beta*(beta-contact)) := by
  unfold theta
  field_simp [hb,hbc]
  ring

/-- The actual lower adjacent index is feasible uniformly on every compact
subinterval of the open chord. No N-dependent choice of Taylor neighborhood
or noise limit is involved. -/
theorem eventually_floor_feasible_uniform (beta contact L U : ℝ)
    (hc : 0 < contact) (hcb : contact < beta) (hU : U < beta) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ xi ∈ Set.Icc L U,
      1 ≤ Nat.floor ((N:ℝ)*theta beta contact xi) ∧
      0 ≤ activeInput N (Nat.floor ((N:ℝ)*theta beta contact xi)) beta xi := by
  let gap := theta beta contact U-(beta-U)/beta
  have hb : 0 < beta := hc.trans hcb
  have hden : 0 < beta*(beta-contact) := mul_pos hb (sub_pos.mpr hcb)
  have hgap : 0 < gap := by
    rw [show gap=theta beta contact U-(beta-U)/beta from rfl,
      feasibility_gap_eq beta contact U hb.ne' (sub_pos.mpr hcb).ne']
    exact div_pos (mul_pos (sub_pos.mpr hU) hc) hden
  filter_upwards [eventually_ge_atTop (Nat.ceil (1/gap)+1)] with N hN
  have hNp : 0 < N := by omega
  have hlarge : 1/gap < (N:ℝ) := by
    have hh : (Nat.ceil (1/gap):ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hN
    nlinarith [Nat.le_ceil (1/gap)]
  have hresU : 1 ≤ (N:ℝ)*gap := ((div_lt_iff₀ hgap).mp hlarge).le
  refine ⟨hNp,?_⟩
  intro xi hxi
  have hgapmono : gap ≤ theta beta contact xi-(beta-xi)/beta := by
    dsimp [gap]
    rw [feasibility_gap_eq beta contact U hb.ne' (sub_pos.mpr hcb).ne',
      feasibility_gap_eq beta contact xi hb.ne' (sub_pos.mpr hcb).ne']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [hxi.2]) hc.le) hden.le
  exact floor_feasible_of_resolution beta contact hb hNp xi (hxi.2.trans_lt hU)
    (hresU.trans (mul_le_mul_of_nonneg_left hgapmono (Nat.cast_nonneg N)))

end C149.GeneralAllocationAdjacent
