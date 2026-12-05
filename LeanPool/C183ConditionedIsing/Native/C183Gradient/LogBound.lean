/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! The exact square-torus inverse-gradient row bound has logarithmic
growth. Signed folded residue shells count actual frequencies, including
the zero-frequency exclusion and the even-side Nyquist residue. -/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace C183Gradient
variable {L : ℕ} [NeZero L]

/-- The folded distance of a cyclic index from zero. -/
def gapIndex (k : ZMod L) : ℕ := min k.val (L-k.val)

theorem gap_lt (k : ZMod L) : gapIndex k<L :=
  (min_le_left _ _).trans_lt (ZMod.val_lt k)

theorem gap_twice_le (k : ZMod L) : 2*gapIndex k≤L := by
  have klt := ZMod.val_lt k
  have p : gapIndex k≤k.val := min_le_left _ _
  have q : gapIndex k≤L-k.val := min_le_right _ _
  omega

theorem gap_eq_zero (k : ZMod L) : gapIndex k=0 ↔ k=0 := by
  have h := ZMod.val_lt k
  unfold gapIndex
  by_cases a : k.val≤L-k.val
  · rw [min_eq_left a,ZMod.val_eq_zero]
  · rw [min_eq_right (le_of_not_ge a)]
    constructor
    · omega
    · intro e
      subst k
      simp at a

theorem folded_sine (k : ZMod L) :
    Real.sin (Real.pi*(k.val:ℝ)/L)=Real.sin (Real.pi*(gapIndex k:ℝ)/L) := by
  unfold gapIndex
  by_cases h : k.val≤L-k.val
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h),Nat.cast_sub (ZMod.val_lt k).le]
    have l : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have e : Real.pi*((L:ℝ)-k.val)/L=Real.pi-Real.pi*k.val/L := by field_simp
    rw [e,Real.sin_pi_sub]

theorem step_norm_sq (k : ZMod L) :
    normSq (stepSymbol k)=4*(Real.sin (Real.pi*(gapIndex k:ℝ)/L))^2 := by
  have e : stepSymbol k=conj (1-chi k) := by simp [stepSymbol,chi_neg]
  rw [e,normSq_eq_norm_sq,Complex.norm_conj,norm_sub_rev]
  unfold chi
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  have f : (2:ℂ)*(Real.pi:ℂ)*Complex.I*(k.val:ℂ)/(L:ℂ)=
      Complex.I*((2*Real.pi*(k.val:ℝ)/L:ℝ):ℂ) := by push_cast; ring
  rw [f,Complex.norm_exp_I_mul_ofReal_sub_one]
  have d : 2*Real.pi*(k.val:ℝ)/L/2=Real.pi*k.val/L := by ring
  rw [d,folded_sine,Real.norm_eq_abs,sq_abs]
  ring

theorem step_gap_lower (k : ZMod L) :
    (16:ℝ)*(gapIndex k:ℝ)^2/(L:ℝ)^2≤normSq (stepSymbol k) := by
  let r := (gapIndex k:ℝ)
  have l0 : 0<(L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hr : 2*r≤L := by
    change (2:ℝ)*(gapIndex k:ℝ)≤(L:ℝ)
    exact_mod_cast gap_twice_le k
  have hp : Real.pi*r/L≤Real.pi/2 := by
    apply (div_le_iff₀ l0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have si := Real.mul_le_sin (by positivity : 0≤Real.pi*r/L) hp
  have si' : 2*r/L≤Real.sin (Real.pi*r/L) := by
    convert si using 1
    field_simp [Real.pi_ne_zero]
  have sq := pow_le_pow_left₀ (by positivity : 0≤2*r/L) si' 2
  rw [step_norm_sq]
  change 16*r^2/(L:ℝ)^2≤4*Real.sin (Real.pi*r/L)^2
  calc
    _ = 4*(2*r/L)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by norm_num)

/-- The maximum of the two folded coordinate distances. -/
def ringIndex (k : Site L) : ℕ := max (gapIndex k.1) (gapIndex k.2)

theorem ring_lt (k : Site L) : ringIndex k<L :=
  max_lt (gap_lt k.1) (gap_lt k.2)

theorem ring_zero (k : Site L) : ringIndex k=0 ↔ k=0 := by
  unfold ringIndex
  constructor
  · intro h
    apply Prod.ext
    · apply (gap_eq_zero k.1).mp
      exact Nat.eq_zero_of_le_zero (h ▸ le_max_left _ _)
    · apply (gap_eq_zero k.2).mp
      exact Nat.eq_zero_of_le_zero (h ▸ le_max_right _ _)
  · rintro rfl
    simp [(gap_eq_zero (0:ZMod L)).2 rfl]

theorem symbol_ring_lower (k : Site L) :
    (16:ℝ)*(ringIndex k:ℝ)^2/(L:ℝ)^2≤lapSymbol k := by
  unfold ringIndex lapSymbol
  rcases le_total (gapIndex k.1) (gapIndex k.2) with h|h
  · rw [max_eq_right h]
    exact (step_gap_lower k.2).trans (le_add_of_nonneg_left (normSq_nonneg _))
  · rw [max_eq_left h]
    exact (step_gap_lower k.1).trans (le_add_of_nonneg_right (normSq_nonneg _))

/-- Encodes a cyclic index by its folded distance and its choice of half-circle. -/
def foldCode (k : ZMod L) : ℕ×Bool := (gapIndex k,decide (k.val≤L-k.val))

theorem foldCode_injective : Function.Injective (foldCode (L:=L)) := by
  intro k j e
  have e1 : gapIndex k=gapIndex j := congrArg Prod.fst e
  have e2 : decide (k.val≤L-k.val)=decide (j.val≤L-j.val) := congrArg Prod.snd e
  have hk := ZMod.val_lt k
  have hj := ZMod.val_lt j
  apply ZMod.val_injective L
  unfold gapIndex at e1
  by_cases kh : k.val≤L-k.val <;> by_cases jh : j.val≤L-j.val
  · simpa [min_eq_left kh,min_eq_left jh] using e1
  · simp [kh,jh] at e2
  · simp [kh,jh] at e2
  · rw [min_eq_right (le_of_not_ge kh),min_eq_right (le_of_not_ge jh)] at e1
    omega

/-- The cyclic indices at exactly the given folded distance from zero. -/
def gapLevel (r : ℕ) : Finset (ZMod L) := univ.filter (fun k=>gapIndex k=r)
/-- The cyclic indices at most the given folded distance from zero. -/
def gapBall (r : ℕ) : Finset (ZMod L) := univ.filter (fun k=>gapIndex k≤r)

theorem gap_level_card (r : ℕ) : (gapLevel (L:=L) r).card≤2 := by
  calc
    _ ≤ (({r}:Finset ℕ) ×ˢ (univ:Finset Bool)).card := by
      apply card_le_card_of_injOn foldCode
      · intro x hx
        have s : gapIndex x=r := (mem_filter.1 hx).2
        exact mem_product.mpr ⟨mem_singleton.mpr s,mem_univ _⟩
      · exact foldCode_injective.injOn
    _ = _ := by simp

theorem gap_ball_card (r : ℕ) : (gapBall (L:=L) r).card≤2*(r+1) := by
  calc
    _ ≤ ((range (r+1)) ×ˢ (univ:Finset Bool)).card := by
      apply card_le_card_of_injOn foldCode
      · intro x hx
        have s : gapIndex x≤r := (mem_filter.1 hx).2
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s),mem_univ _⟩
      · exact foldCode_injective.injOn
    _ = _ := by simp [mul_comm]

/-- Torus sites with the given maximum folded coordinate distance. -/
def ringSites (r : ℕ) : Finset (Site L) := univ.filter (fun k=>ringIndex k=r)

theorem native_ring_card (r : ℕ) : (ringSites (L:=L) r).card≤8*(r+1) := by
  let A := gapLevel (L:=L) r ×ˢ gapBall (L:=L) r
  let B := gapBall (L:=L) r ×ˢ gapLevel (L:=L) r
  have le : ringSites (L:=L) r ⊆ A∪B := by
    intro k h
    have h0 : max (gapIndex k.1) (gapIndex k.2)=r := (mem_filter.1 h).2
    rcases le_total (gapIndex k.1) (gapIndex k.2) with rl|lr
    · rw [max_eq_right rl] at h0
      exact mem_union_right _ (by simp [B,gapLevel,gapBall,h0,rl.trans_eq h0])
    · rw [max_eq_left lr] at h0
      exact mem_union_left _ (by simp [A,gapLevel,gapBall,h0,lr.trans_eq h0])
  calc
    _ ≤ (A∪B).card := card_le_card le
    _ ≤ A.card+B.card := card_union_le _ _
    _ ≤ 2*(2*(r+1))+(2*(r+1))*2 := by
      simp only [A,B,card_product]
      exact add_le_add (Nat.mul_le_mul (gap_level_card r) (gap_ball_card r))
        (Nat.mul_le_mul (gap_ball_card r) (gap_level_card r))
    _ = _ := by ring

/-- The inverse Laplacian symbol at a frequency divided by the torus area. -/
def inverseRowTerm (k : Site L) : ℝ := ((L:ℝ)^2)⁻¹*(lapSymbol k)⁻¹

theorem ring_term_bound {k : Site L} {r : ℕ} (hr : 0 < r) (e : ringIndex k = r) :
    inverseRowTerm k≤(16*(r:ℝ)^2)⁻¹ := by
  have l : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have r0 : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have d := symbol_ring_lower k
  rw [e] at d
  have dp : 0<(16:ℝ)*(r:ℝ)^2/(L:ℝ)^2 := by positivity
  have dq := inv_anti₀ dp d
  unfold inverseRowTerm
  apply (mul_le_mul_of_nonneg_left dq (by positivity)).trans_eq
  field_simp

theorem nonzero_shell_comparison (r : ℕ) (hr : 0 < r) :
    (∑ k ∈ ringSites (L:=L) r,inverseRowTerm k)≤(r:ℝ)⁻¹ := by
  have r0 : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have cast : ((ringSites (L:=L) r).card:ℝ)≤8*((r:ℝ)+1) := by
    exact_mod_cast native_ring_card (L:=L) r
  calc
    _ ≤ ∑ _k ∈ ringSites (L:=L) r,(16*(r:ℝ)^2)⁻¹ :=
      sum_le_sum (fun k m=>ring_term_bound hr (mem_filter.1 m).2)
    _ = ((ringSites (L:=L) r).card:ℝ)*(16*(r:ℝ)^2)⁻¹ := by simp [nsmul_eq_mul]
    _ ≤ (16*(r:ℝ))*(16*(r:ℝ)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_right (cast.trans ?_) (by positivity)
      have : 1≤(r:ℝ) := by exact_mod_cast hr
      linarith
    _ = _ := by field_simp

theorem native_logarithmic_row_bound :
    (∑ k : Site L,inverseRowTerm k)≤1+Real.log (L:ℝ) := by
  classical
  let R := Icc 0 L
  have hf : ∀ k ∈ (univ:Finset (Site L)),ringIndex k∈R := by
    intro k _
    exact mem_Icc.2 ⟨Nat.zero_le _,(ring_lt k).le⟩
  have sumE : (∑ r ∈ R,∑ k ∈ ringSites (L:=L) r,inverseRowTerm k) =
      ∑ k : Site L,inverseRowTerm k := sum_fiberwise_of_maps_to hf _
  rw [←sumE]
  have hh : (∑ r ∈ R,(r:ℝ)⁻¹)=(harmonic L:ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    have hI : R.erase 0=Icc 1 L := by
      ext r
      simp [R]
      omega
    have zR : (0:ℕ)∈R := mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩
    calc
      _ = (∑ r ∈ R.erase 0,(r:ℝ)⁻¹)+(0:ℝ)⁻¹ :=
        by simpa only [Nat.cast_zero] using (sum_erase_add R (fun r : ℕ=>(r:ℝ)⁻¹) zR).symm
      _ = _ := by simp [hI]
  calc
    _ ≤ ∑ r ∈ R,(r:ℝ)⁻¹ := by
      apply sum_le_sum
      intro r _
      by_cases hr : r=0
      · subst r
        apply le_of_eq
        simp only [Nat.cast_zero,inv_zero]
        apply sum_eq_zero
        intro k m
        have e := (ring_zero k).mp (mem_filter.1 m).2
        simp [inverseRowTerm,(lap_eq_zero k).2 e]
      · exact nonzero_shell_comparison r (Nat.pos_of_ne_zero hr)
    _ = _ := hh
    _ ≤ _ := harmonic_le_one_add_log L

theorem inverse_gradient_row_energy :
    (∑ x : Site L,((realKX (L:=L) x)^2+(realKY (L:=L) x)^2))≤1+Real.log (L:ℝ) := by
  apply (real_kernel_energy_le (L:=L)).trans
  rw [mul_sum]
  exact native_logarithmic_row_bound (L:=L)

end C183Gradient
