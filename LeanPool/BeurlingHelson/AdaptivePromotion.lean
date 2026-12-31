/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! # Level promotion counting and base encoding -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace AdaptivePromotion
open scoped BigOperators

theorem gain_floor (G η : ℝ) (hη : 0 < η) (hG : η ≤ G) :
    let k := ⌊G/η⌋₊
    1≤k ∧ (k:ℝ)*η≤G ∧ G<(k+1:ℕ)*η ∧ G≤2*(k:ℝ)*η := by
  let k := ⌊G/η⌋₊
  have hq : 1≤G/η := (le_div_iff₀ hη).2 (by simpa using hG)
  have hk : 1≤k := by
    have hfl := Nat.lt_floor_add_one (G/η)
    by_contra! hb
    have hk0 : k=0 := by omega
    change G/η < (k:ℝ)+1 at hfl
    rw [hk0,Nat.cast_zero,zero_add] at hfl
    linarith
  have hle : (k:ℝ)*η≤G := (le_div_iff₀ hη).1 (Nat.floor_le (by linarith : 0≤G/η))
  have hlt : G<((k+1:ℕ):ℝ)*η := by
    apply (div_lt_iff₀ hη).mp
    push_cast
    exact Nat.lt_floor_add_one (G/η)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have h2 : G≤2*(k:ℝ)*η := by
    push_cast at hlt
    nlinarith [mul_le_mul_of_nonneg_right hkR hη.le]
  exact ⟨hk,hle,hlt,h2⟩

theorem adaptive_jump_budget (G η θ : ℝ) (hη : 0 < η) (hθ : 0 ≤ θ) (hG : η ≤ G)
    (l : ℕ) : let k := ⌊G/η⌋₊
    1≤k ∧ θ*(G+η)/4≤θ*(k:ℝ)*η ∧
      θ*(l:ℝ)*η+θ*(G+η)/4≤θ*((l+k:ℕ):ℝ)*η := by
  obtain ⟨hk,hkG,hlt,h2⟩ := gain_floor G η hη hG
  let k := ⌊G/η⌋₊
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hbound : G+η≤4*(k:ℝ)*η := by nlinarith [mul_le_mul_of_nonneg_right hkR hη.le]
  have hb : θ*(G+η)/4≤θ*(k:ℝ)*η := by nlinarith [mul_le_mul_of_nonneg_left hbound hθ]
  change 1≤k ∧ θ*(G+η)/4≤θ*(k:ℝ)*η ∧ _
  refine ⟨hk,hb,?_⟩
  push_cast
  nlinarith

theorem promotion_within_cap (G η M : ℝ) (hη : 0 < η) (hG : η ≤ G) (l : ℕ)
    (hcap : (l : ℝ) * η + G ≤ M) :
    l+⌊G/η⌋₊≤⌊M/η⌋₊ := by
  have h := (gain_floor G η hη hG).2.1
  have he : (((l+⌊G/η⌋₊:ℕ):ℝ))≤M/η := by
    apply (le_div_iff₀ hη).2
    push_cast
    nlinarith
  exact Nat.le_floor he

/-- The number with digits `c i`, for `i < L`, in base `R + 1`, that is `∑ i < L, c i * (R+1)^i`. -/
def encodedCount (R L : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i∈Finset.range L,c i*(R+1)^i

theorem encodedCount_bound (R L : ℕ) (c : ℕ → ℕ) (hc : ∀ i < L, c i ≤ R) :
    encodedCount R L c+1≤(R+1)^L := by
  induction L with
  | zero => simp [encodedCount]
  | succ L ih =>
    have hprev := ih (fun i hi=>hc i (by omega))
    have hlast := Nat.mul_le_mul_right ((R+1)^L) (hc L (by omega))
    unfold encodedCount at *
    rw [Finset.sum_range_succ,pow_succ]
    simp only [Nat.mul_add,mul_one] at *
    rw [mul_comm ((R+1)^L) R]
    omega

theorem encodedCount_promotion (R L k : ℕ) (c d : ℕ → ℕ) (hk : k < L)
    (hc : ∀ i < L, c i ≤ R) (hdk : d k = c k + 1)
    (hhigh : ∀ i, k < i → i < L → d i = c i) :
    encodedCount R L c<encodedCount R L d := by
  have hlow := encodedCount_bound R k c (fun i hi=>hc i (hi.trans hk))
  let f := fun i=>c i*(R+1)^i
  let g := fun i=>d i*(R+1)^i
  have hs : L=(k+1)+(L-(k+1)) := by omega
  have hi : (∑ i∈Finset.range (L-(k+1)),f ((k+1)+i))=
      ∑ i∈Finset.range (L-(k+1)),g ((k+1)+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    unfold f g
    rw [hhigh _ (by omega) (by omega)]
  unfold encodedCount
  change (∑ i∈Finset.range L,f i)<∑ i∈Finset.range L,g i
  conv_lhs => rw [hs,Finset.sum_range_add]
  conv_rhs => rw [hs,Finset.sum_range_add]
  rw [hi,Finset.sum_range_succ,Finset.sum_range_succ]
  have hkg : g k=f k+(R+1)^k := by unfold g f; rw [hdk,Nat.add_mul,one_mul]
  rw [hkg]
  change (∑ i∈Finset.range k,f i)+f k+_ < (∑ i∈Finset.range k,g i)+(f k+(R+1)^k)+_
  change (∑ i∈Finset.range k,f i)+1≤(R+1)^k at hlow
  omega

theorem encodedCount_finite_steps (R L N : ℕ) (c : ℕ → ℕ → ℕ)
    (hc : ∀ i < L, c N i ≤ R)
    (hstep : ∀ n < N, encodedCount R L (c n) < encodedCount R L (c (n + 1))) :
    N+1≤(R+1)^L := by
  have hmono (n : ℕ) (hn : n≤N) : n≤encodedCount R L (c n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hprev := ih (by omega)
      have h := hstep n (by omega)
      omega
  exact (Nat.add_le_add_right (hmono N (by omega)) 1).trans (encodedCount_bound R L (c N) hc)

theorem adaptive_raw_budget (M c s : ℝ) (hM : 0 < M) (_hc : 0 ≤ c) (hs : s ≤ M) :
    2*(c/M)^2+(c^2/M^3)*s≤3*c^2/M^2 := by
  have h : (c^2/M^3)*s≤(c^2/M^3)*M :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have he : 2*(c/M)^2+(c^2/M^3)*M=3*c^2/M^2 := by field_simp; ring
  linarith

theorem adaptive_root_budget (M c s : ℝ) (hM : 0 < M) (hc : 0 ≤ c) (hs : s ≤ M) :
    2*(c/M)+Real.sqrt ((c^2/M^3)*s)≤3*c/M := by
  have h : (c^2/M^3)*s≤(c^2/M^3)*M :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have he : (c^2/M^3)*M=(c/M)^2 := by field_simp
  rw [he] at h
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (div_nonneg hc hM.le)] at hsqrt
  rw [show 3*c/M=3*(c/M) by ring]
  linarith

theorem smooth_adaptive_self_threshold (M c E : ℝ) (hM : 1 ≤ M) (_hc : 0 ≤ c)
    (hc1 : c ≤ 1 / 1000000)
    (hE : E ≤ 3 * c / M) :
    2*M^2*Real.sqrt ((1:ℝ)/(1000000000000*M^4))+2*M*E<1/10000 := by
  have hM0 : 0<M := by linarith
  have hδ : Real.sqrt ((1:ℝ)/(1000000000000*M^4))=1/(1000000*M^2) := by
    rw [show ((1:ℝ)/(1000000000000*M^4))=(1/(1000000*M^2))^2 by field_simp; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hδ]
  have he : 2*M^2*(1/(1000000*M^2))=(2:ℝ)/1000000 := by field_simp
  rw [he]
  have h := mul_le_mul_of_nonneg_left hE (by positivity : 0≤2*M)
  have hh : 2*M*(3*c/M)=6*c := by field_simp; ring
  rw [hh] at h
  linarith

end AdaptivePromotion


end
end FourierBank
