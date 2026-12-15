/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPrintedAllocation
public import LeanPool.C149.C149GeneralContactStrict

/-!
Contact equality on the integer allocation grid and the saturated allocation value.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.GeneralAllocationScalar C149.GeneralAllocationAdjacent C149.GeneralAllocationTaylor
open C149.GeneralAllocationQuantization C149DRE43AnchorRounding
variable (P : C149.GeneralQubitScalar.Params)

lemma activeInput_lt_beta {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (xi : ℝ) (hx : xi < P.beta) :
    activeInput N m P.beta xi < P.beta := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  dsimp [activeInput]
  linarith [div_pos (mul_pos hn (sub_pos.mpr hx)) hm']

lemma rank_contact_gap {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (contact xi : ℝ) :
    contactLine P.H P.a P.beta contact xi-rankValue P.H N m P.a P.beta xi=
      (m:ℝ)/(N:ℝ)*(contactLine P.H P.a P.beta contact (activeInput N m P.beta xi)-
        P.H (activeInput N m P.beta xi)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold contactLine rankValue activeInput
  field_simp [hn,hm']
  ring

lemma activeInput_eq_contact_iff {N m : ℕ} (hm : 1 ≤ m)
    (contact xi : ℝ) (hcb : contact < P.beta) :
    activeInput N m P.beta xi=contact ↔
      (N:ℝ)*theta P.beta contact xi=(m:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hd : P.beta-contact ≠ 0 := (sub_pos.mpr hcb).ne'
  unfold activeInput theta
  rw [←mul_div_assoc]
  constructor
  · intro h
    apply (div_eq_iff hd).mpr
    have he := (div_eq_iff hm').mp (show (N:ℝ)*(P.beta-xi)/(m:ℝ)=P.beta-contact by linarith)
    nlinarith
  · intro h
    have he := (div_eq_iff hd).mp h
    have he' : (N:ℝ)*(P.beta-xi)/(m:ℝ)=P.beta-contact :=
      (div_eq_iff hm').mpr (by nlinarith)
    linarith

/-- Exact contact-envelope equality, with both directions. This is an
integer-grid statement, independent of the asymptotic remainder estimate. -/
theorem allocationValue_eq_contactLine_iff_integer {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxc : P.contactInput h.spectrum h.noise h.exponents ≤ xi) (hxb : xi < P.beta) :
    allocationValue P.H P.a P.beta N xi=
      contactLine P.H P.a P.beta (P.contactInput h.spectrum h.noise h.exponents) xi ↔
      ∃ k : ℤ, (N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi=(k:ℝ) := by
  classical
  let contact := P.contactInput h.spectrum h.noise h.exponents
  have hc0 : 0 < contact := P.contactInput_pos h.spectrum h.noise h.exponents
  have hcb : contact < P.beta := P.contactInput_lt_beta h.spectrum h.noise h.exponents
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 0 < theta P.beta contact xi ∧ theta P.beta contact xi ≤ 1 := by
    unfold theta
    exact ⟨div_pos (sub_pos.mpr hxb) (sub_pos.mpr hcb),
      (div_le_one (sub_pos.mpr hcb)).mpr (by linarith)⟩
  have hp : P.a*xi < contactLine P.H P.a P.beta contact xi := by
    have hg := product_gap P.H P.a P.beta contact xi
    have hs : deriv P.H contact < P.a := by
      rw [P.deriv_H_contact h.spectrum h.noise h.exponents]
      exact (P.contactSlope_bounds h.spectrum h.noise h.exponents).2
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hxb)]
  have hrupper : ∀ m, 1 ≤ m  →  m ≤ N  →  0 ≤ activeInput N m P.beta xi  →
      rankValue P.H N m P.a P.beta xi ≤ contactLine P.H P.a P.beta contact xi := by
    intro m hm _ _
    have hg := P.rank_contact_gap hN hm contact xi
    have hh := P.H_le_contactLine h.spectrum h.noise h.exponents
      (activeInput N m P.beta xi) (P.activeInput_lt_beta hN hm xi hxb)
    have hm' : 0 ≤ (m:ℝ)/(N:ℝ) := by positivity
    nlinarith [mul_nonneg hm' (sub_nonneg.mpr hh)]
  rw [allocationValue,ite_eq_left hxb.le]
  constructor
  · intro he
    obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup'
      (show (Finset.range (N+1)).Nonempty from ⟨0,Finset.mem_range.mpr (by omega)⟩)
      (candidateValue P.H P.a P.beta N xi)
    change finiteAllocation P.H P.a P.beta N xi=candidateValue P.H P.a P.beta N xi m at hmax
    by_cases hf : 1 ≤ m ∧ m ≤ N ∧ 0 ≤ activeInput N m P.beta xi
    · have hmpos : 0 < (m:ℝ)/(N:ℝ) := div_pos (by exact_mod_cast (show 0 < m by omega)) hn
      have hr : rankValue P.H N m P.a P.beta xi=contactLine P.H P.a P.beta contact xi := by
        simpa only [candidateValue,ite_eq_left hf] using hmax.symm.trans he
      have hy : activeInput N m P.beta xi=contact := by
        by_contra hne
        have hs := P.strict_H_contactLine h.spectrum h.noise h.exponents
          (activeInput N m P.beta xi) (P.activeInput_lt_beta hN hf.1 xi hxb) hne
        have hg := P.rank_contact_gap hN hf.1 contact xi
        nlinarith [mul_pos hmpos (sub_pos.mpr hs)]
      exact ⟨(m:ℤ),by simpa using (P.activeInput_eq_contact_iff hf.1 contact xi hcb).mp hy⟩
    · have he' : P.a*xi=contactLine P.H P.a P.beta contact xi := by
        simpa only [candidateValue,ite_eq_right hf] using hmax.symm.trans he
      linarith
  · rintro ⟨k,hk⟩
    have hk0 : 0 < (k:ℝ) := by rw [←hk]; exact mul_pos hn ht.1
    have hkn : 0 ≤ k := by exact_mod_cast hk0.le
    let m := k.toNat
    have hmcast : (m:ℝ)=(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
    have hm : 1 ≤ m := by
      have hmpos : 0 < (m:ℝ) := by rw [hmcast]; exact hk0
      have : 0 < m := by exact_mod_cast hmpos
      omega
    have hmN : m ≤ N := by
      have : (m:ℝ) ≤ (N:ℝ) := by rw [hmcast,←hk]; nlinarith [ht.2]
      exact_mod_cast this
    have hy : activeInput N m P.beta xi=contact :=
      (P.activeInput_eq_contact_iff hm contact xi hcb).mpr (hk.trans hmcast.symm)
    apply le_antisymm (finiteAllocation_le P.H P.a P.beta N xi _ hp.le hrupper)
    have hl := rankValue_le_finiteAllocation P.H P.a P.beta xi hm hmN (by rw [hy]; exact hc0.le)
    have hg := P.rank_contact_gap hN hm contact xi
    have hcH := P.H_contactLine_contact h.spectrum h.noise h.exponents
    rw [hy,←hcH,sub_self,mul_zero] at hg
    linarith

/-- The all-input formula includes its saturation endpoint, not only inputs
strictly above beta. -/
theorem allocationValue_saturation {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : P.beta ≤ xi) :
    allocationValue P.H P.a P.beta N xi=P.a*P.beta := by
  have hm := P.allocationValue_isGreatest h hN xi (P.beta_pos.le.trans hxi)
  apply le_antisymm
  · obtain ⟨v,hv,hmean,he⟩ := hm.1
    rw [←he,←C149.GeneralRepeatedAllocationClassical.constant_mean hN (P.a*P.beta)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => P.H_le_saturation (v i))) (by positivity)
  · apply hm.2
    refine ⟨fun _=>P.beta,fun _=>P.beta_pos.le,?_,?_⟩
    · simpa only [C149.GeneralRepeatedAllocationClassical.constant_mean hN] using hxi
    · rw [C149.GeneralRepeatedAllocationClassical.constant_mean hN,
        P.H_product P.beta ⟨P.Cap_one_le_beta,le_rfl⟩]

/-- The grid equivalence includes both ends of the closed contact chord. -/
theorem allocationValue_eq_contactLine_iff_integer_closed {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.contactInput h.spectrum h.noise h.exponents) P.beta) :
    allocationValue P.H P.a P.beta N xi=
      contactLine P.H P.a P.beta (P.contactInput h.spectrum h.noise h.exponents) xi ↔
      ∃ k : ℤ, (N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi=(k:ℝ) := by
  by_cases hb : xi=P.beta
  · subst xi
    rw [P.allocationValue_saturation h hN P.beta le_rfl]
    simp only [contactLine,sub_self,mul_zero,sub_zero,theta,zero_div]
    exact ⟨fun _=>⟨0,by norm_num⟩,fun _=>trivial⟩
  · exact P.allocationValue_eq_contactLine_iff_integer h hN xi hxi.1
      (lt_of_le_of_ne hxi.2 hb)

/-- The literal attained maximum is exactly the actual full compatible
complex repeated-helper rate profile, for all finite nonnegative budgets. -/
theorem repeated_profile_isGreatest {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    IsGreatest (C149.GeneralRepeatedAllocationClassical.scalarAllocationValues P.H N xi)
      (C149.GeneralRateProfile.profile
        (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
        P.c P.alpha P.beta xi) := by
  rw [P.repeated_profile_eq_allocationValue h hN xi hxi]
  exact P.allocationValue_isGreatest h hN xi hxi


end C149.GeneralQubitScalar.Params
