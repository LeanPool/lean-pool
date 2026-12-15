/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.NearReduce
public import LeanPool.SharpSingularity.NearDual.CapFourier
public import LeanPool.SharpSingularity.TypeSum.Twist3

/-!
# Release of the primal far tests (Section 4)

The gate of estimate (6) is `g(x) = G(x_p) D(x_r)` with `G = 1[¬N_p ∧ ¬E_p]` and
`D = 1[¬N_r]`. Writing `G = 1[¬E_p] - 1[N_p ∧ ¬E_p]` and `D = 1 - 1[N_r]`, the near-dual
form `F_q(g, N_q)` differs from the released form
`∑_{y ∈ N_q} f̂_p(α A y_p) 1[A y_r = 0]`, `f = 1[¬E_p]`, by at most
`|N_q| (P(x_p ∈ N_p) + P(x_r ∈ N_r))`. Similarly for the one-prime form of (5), where the
expectation of the bad kernel count is the `k = 0` twisted form.

We also record the Fourier bounds of the two cap gates `1[E_p]` and `1[¬E_p]`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex

variable {n : ℕ}

/-- The uniform probability of an event on `(ℤ/ℓ)^n`. -/
noncomputable def Pm (ℓ : ℕ) [NeZero ℓ] (X : (Fin n → ZMod ℓ) → Prop) : ℝ := by
  classical
  exact ((univ.filter X).card : ℝ) / (ℓ : ℝ) ^ n

section basic

variable {ℓ : ℕ} [NeZero ℓ]

theorem Pm_eq (X : (Fin n → ZMod ℓ) → Prop) [DecidablePred X] :
    Pm ℓ X = ((univ.filter X).card : ℝ) / (ℓ : ℝ) ^ n := by
  unfold Pm; congr

theorem Pm_nonneg (X : (Fin n → ZMod ℓ) → Prop) : 0 ≤ Pm ℓ X := by
  unfold Pm; positivity

theorem Pm_le_one (X : (Fin n → ZMod ℓ) → Prop) : Pm ℓ X ≤ 1 := by
  classical
  rw [Pm_eq]
  have hℓ : (0 : ℝ) < (ℓ : ℝ) ^ n := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
    positivity
  rw [div_le_one hℓ]
  have h := card_filter_le (univ : Finset (Fin n → ZMod ℓ)) X
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact_mod_cast h

theorem Pm_mono {X Y : (Fin n → ZMod ℓ) → Prop} (h : ∀ x, X x → Y x) : Pm ℓ X ≤ Pm ℓ Y := by
  classical
  rw [Pm_eq, Pm_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card (fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h x hx)

theorem norm_fhat_le_sum (h : (Fin n → ZMod ℓ) → ℝ) (w : Fin n → ZMod ℓ) :
    ‖fhat ℓ h w‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ * ∑ x, |h x| := by
  unfold fhat
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
  refine sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_eM, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_fhat_indicator_le (X : (Fin n → ZMod ℓ) → Prop) [DecidablePred X]
    (w : Fin n → ZMod ℓ) :
    ‖fhat ℓ (fun x => if X x then 1 else 0) w‖ ≤ Pm ℓ X := by
  refine (norm_fhat_le_sum _ w).trans (le_of_eq ?_)
  rw [Pm_eq, inv_mul_eq_div]
  congr 1
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem norm_fhat_indicator_le_one (X : (Fin n → ZMod ℓ) → Prop) [DecidablePred X]
    (w : Fin n → ZMod ℓ) :
    ‖fhat ℓ (fun x => if X x then 1 else 0) w‖ ≤ 1 :=
  (norm_fhat_indicator_le X w).trans (Pm_le_one X)

theorem fhat_one (w : Fin n → ZMod ℓ) :
    fhat ℓ (fun _ => 1) w = if w = 0 then 1 else 0 := by
  unfold fhat
  simp only [ofReal_one, one_mul]
  simp_rw [dotProduct_comm w]
  rw [sum_eM_dotProduct]
  have hℓ : (ℓ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
  split_ifs <;> simp [hℓ]

theorem fhat_sub (f g : (Fin n → ZMod ℓ) → ℝ) (w : Fin n → ZMod ℓ) :
    fhat ℓ (fun x => f x - g x) w = fhat ℓ f w - fhat ℓ g w := by
  unfold fhat
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  push_cast
  ring

theorem fhat_congr {f g : (Fin n → ZMod ℓ) → ℝ} (h : ∀ x, f x = g x) (w : Fin n → ZMod ℓ) :
    fhat ℓ f w = fhat ℓ g w := by
  rw [show f = g from funext h]

theorem fhat_zero_indicator (X : (Fin n → ZMod ℓ) → Prop) [DecidablePred X] :
    fhat ℓ (fun x => if X x then 1 else 0) 0 = (Pm ℓ X : ℂ) := by
  unfold fhat
  rw [Pm_eq]
  simp only [zero_dotProduct, AddChar.map_zero_eq_one, mul_one]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  push_cast
  rw [inv_mul_eq_div]

end basic

theorem smul_vec_eq_zero_iff {ℓ : ℕ} [Fact ℓ.Prime] {β : ZMod ℓ} (hβ : β ≠ 0)
    (v : Fin n → ZMod ℓ) : β • v = 0 ↔ v = 0 :=
  smul_eq_zero.trans (or_iff_right hβ)

/-- The inner sum of `fourierForm` is a Fourier coefficient at `A y`, for symmetric `A`. -/
theorem inner_fhat {q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = A j i) (g : (Fin n → ZMod q) → ℝ) (y : Fin n → ZMod q) :
    ((q : ℂ) ^ n)⁻¹ * ∑ x, (g x : ℂ) * eM q (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x)) =
      fhat q g (A.map (Int.cast : ℤ → ZMod q) *ᵥ y) := by
  simp_rw [intMatrix_mulVec_symm A hA y]
  rfl

theorem pairMat_symm {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ) (i j : Fin n) :
    pairMat σ i j = pairMat σ j i :=
  (isDeg3_pairMat hσ).2.1 i j

/-- Averages: a pointwise bound on pairings bounds the difference of expectations. -/
theorem norm_pairExpC_sub_le {d : ℕ} (F G : Equiv.Perm (Fin n × Fin d) → ℂ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ σ ∈ pairings n d, ‖F σ - G σ‖ ≤ c) :
    ‖pairExpC n d F - pairExpC n d G‖ ≤ c := by
  unfold pairExpC
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (pairings n d).card with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact hc
  · have hpos' : (0 : ℝ) < (pairings n d).card := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ ∈ pairings n d, ‖F σ - G σ‖ ≤ ∑ _σ ∈ pairings n d, c := sum_le_sum h
      _ = c * (pairings n d).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The algebra of the release step. -/
theorem norm_release_alg (c x e y : ℂ) :
    ‖(c - x) * (e - y) - c * e‖ ≤ ‖c‖ * ‖y‖ + ‖x‖ * ‖e - y‖ := by
  have : (c - x) * (e - y) - c * e = -(c * y) - x * (e - y) := by ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]

/-! ### The two-prime release (estimate (6)) -/

section two

variable {p r : ℕ} [NeZero p] [NeZero r] [NeZero (p * r)]

open Classical in
omit [NeZero (p * r)] [NeZero p] [NeZero r] in
theorem gateFun_eq (T cap : ℕ) (x : Fin n → ZMod (p * r)) :
    gateFun p r T cap x =
      (((fun xp : Fin n → ZMod p => if ¬ NearConst T xp ∧ ¬ CapExceeded cap xp then (1 : ℝ) else 0)
          (fun i => (x i).cast) *
        (fun xr : Fin n → ZMod r => if ¬ NearConst T xr then (1 : ℝ) else 0)
          (fun i => (x i).cast) : ℝ) : ℂ) := by
  unfold gateFun witnessGate
  by_cases h1 : NearConst T (fun i => ((x i).cast : ZMod p)) <;>
    by_cases h2 : CapExceeded cap (fun i => ((x i).cast : ZMod p)) <;>
    by_cases h3 : NearConst T (fun i => ((x i).cast : ZMod r)) <;>
    simp [h1, h2, h3]

open Classical in
omit [NeZero (p * r)] in
/-- Per-word release bound for the two-prime gate. -/
theorem release_two_word (T cap : ℕ) {α : ZMod p} {β : ZMod r} [Fact r.Prime] (hβ : β ≠ 0)
    (vp : Fin n → ZMod p) (vr : Fin n → ZMod r) :
    ‖fhat p (fun xp => if ¬ NearConst T xp ∧ ¬ CapExceeded cap xp then (1 : ℝ) else 0)
          (α • vp) * fhat r (fun xr => if ¬ NearConst T xr then (1 : ℝ) else 0) (β • vr) -
        fhat p (fun x => if CapExceeded cap x then 0 else 1) (α • vp) *
          (if vr = 0 then 1 else 0)‖ ≤ Pm p (NearConst (n := n) T) + Pm r (NearConst (n :=
            n) T) := by
  set f : (Fin n → ZMod p) → ℝ := fun x => if CapExceeded cap x then 0 else 1
  set hp : (Fin n → ZMod p) → ℝ := fun x => if NearConst T x ∧ ¬ CapExceeded cap x then 1 else 0
  set hr : (Fin n → ZMod r) → ℝ := fun x => if NearConst T x then 1 else 0
  have hG : fhat p (fun xp => if ¬ NearConst T xp ∧ ¬ CapExceeded cap xp then (1 : ℝ) else 0)
      (α • vp) = fhat p f (α • vp) - fhat p hp (α • vp) := by
    rw [← fhat_sub]
    refine fhat_congr (fun x => ?_) _
    simp only [f, hp]
    split_ifs <;> simp_all
  have hD : fhat r (fun xr => if ¬ NearConst T xr then (1 : ℝ) else 0) (β • vr) =
      (if vr = 0 then 1 else 0) - fhat r hr (β • vr) := by
    have : (if vr = 0 then (1 : ℂ) else 0) = fhat r (fun _ => 1) (β • vr) := by
      rw [fhat_one]
      simp only [smul_vec_eq_zero_iff hβ]
    rw [this, ← fhat_sub]
    refine fhat_congr (fun x => ?_) _
    simp only [hr]
    split_ifs <;> simp_all
  rw [hG, hD]
  refine (norm_release_alg _ _ _ _).trans ?_
  have h1 : ‖fhat p f (α • vp)‖ ≤ 1 := by
    have := norm_fhat_indicator_le_one (fun x : Fin n → ZMod p => ¬ CapExceeded cap x) (α • vp)
    refine le_of_eq_of_le ?_ this
    congr 2
    funext x
    simp only [f]
    split_ifs <;> simp_all
  have h2 : ‖fhat r hr (β • vr)‖ ≤ Pm r (NearConst (n := n) T) :=
    norm_fhat_indicator_le (NearConst T) _
  have h3 : ‖fhat p hp (α • vp)‖ ≤ Pm p (NearConst (n := n) T) :=
    (norm_fhat_indicator_le (fun x => NearConst T x ∧ ¬ CapExceeded cap x) _).trans
      (Pm_mono fun x hx => hx.1)
  have h4 : ‖(if vr = 0 then (1 : ℂ) else 0) - fhat r hr (β • vr)‖ ≤ 1 := by
    rw [← hD]
    exact norm_fhat_indicator_le_one (fun x : Fin n → ZMod r => ¬ NearConst T x) _
  have hPr := Pm_nonneg (ℓ := r) (NearConst (n := n) T)
  have hPp := Pm_nonneg (ℓ := p) (NearConst (n := n) T)
  calc ‖fhat p f (α • vp)‖ * ‖fhat r hr (β • vr)‖ +
        ‖fhat p hp (α • vp)‖ * ‖(if vr = 0 then (1 : ℂ) else 0) - fhat r hr (β • vr)‖
      ≤ 1 * Pm r (NearConst (n := n) T) + Pm p (NearConst (n := n) T) * 1 := by
        gcongr
    _ = Pm p (NearConst (n := n) T) + Pm r (NearConst (n := n) T) := by ring

open Classical in
/-- **The two-prime release.** -/
theorem release_two (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) {α : ZMod p} {β : ZMod r}
    (hβ : β ≠ 0)
    (hα : ∀ z : ZMod (p * r),
      eM (p * r) z = eM p (α * (z.cast : ZMod p)) * eM r (β * (z.cast : ZMod r)))
    (T cap : ℕ) :
    ‖fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1) -
        pairExpC n 3 (fun σ => ∑ y ∈ univ.filter (fun y : Fin n → ZMod (p * r) => NearConst T y),
          fhat p (fun x => if CapExceeded cap x then 0 else 1)
              (α • ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ fun i => (y i).cast)) *
            (if (pairMat σ).map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => (y i).cast) = 0
              then 1 else 0))‖ ≤
      ((univ.filter fun y : Fin n → ZMod (p * r) => NearConst T y).card : ℝ) *
        (Pm p (NearConst (n := n) T) + Pm r (NearConst (n := n) T)) := by
  have := Fact.mk hr
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  unfold fourierForm
  refine norm_pairExpC_sub_le _ _ (by
    have := Pm_nonneg (ℓ := p) (NearConst (n := n) T); have := Pm_nonneg (ℓ := r) (NearConst (n :=
      n) T)
    positivity) fun σ hσ => ?_
  have hsymm := pairMat_symm (isPairing_of_mem hσ)
  simp only [ofReal_one, one_mul]
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  have hin := inner_split hcop hα (pairMat σ) hsymm
    (fun xp : Fin n → ZMod p => if ¬ NearConst T xp ∧ ¬ CapExceeded cap xp then (1 : ℝ) else 0)
    (fun xr : Fin n → ZMod r => if ¬ NearConst T xr then (1 : ℝ) else 0) y
  simp_rw [gateFun_eq T cap]
  rw [hin]
  exact release_two_word T cap hβ _ _

end two

/-! ### The one-prime forms (estimate (5)) -/

section one

variable {p : ℕ} [NeZero p]

theorem twistSum_zero_eq (A : Matrix (Fin n) (Fin n) ℤ) (g : (Fin n → ZMod p) → ℂ) :
    twistSum A p g 0 =
      ∑ x, g x * (if A.map (Int.cast : ℤ → ZMod p) *ᵥ x = 0 then 1 else 0) := by
  unfold twistSum
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, Int.cast_zero, AddChar.map_zero_eq_one,
    mul_one]
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_eM_dotProduct]
  split_ifs
  · field_simp
  · simp

open Classical in
/-- **The expectation of the bad kernel count is the `k = 0` twisted form.** -/
theorem pairExp_badKernel_eq (T cap : ℕ) :
    ((pairExp n 3 (fun σ => (badKernelCount (pairMat σ) p T cap : ℝ)) : ℝ) : ℂ) =
      twistForm n 3 p (fun x => if ¬ NearConst T x ∧ CapExceeded cap x then 1 else 0)
        (fun _ => 1) 0 := by
  rw [pairExp_ofReal]
  unfold twistForm
  congr 1
  funext σ
  rw [ofReal_one, one_mul, twistSum_zero_eq]
  unfold badKernelCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  unfold IsBadKernelVec
  split_ifs <;> simp_all

open Classical in
/-- **The one-prime release.** -/
theorem release_one (T cap : ℕ) :
    ‖fourierForm n 3 p (fun x => if ¬ NearConst T x ∧ CapExceeded cap x then 1 else 0)
        (NearConst T) (fun _ => 1) -
      pairExpC n 3 (fun σ => ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => NearConst T y),
        fhat p (fun x => if CapExceeded cap x then 1 else 0)
          ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y))‖ ≤
      ((univ.filter fun y : Fin n → ZMod p => NearConst T y).card : ℝ) *
        Pm p (NearConst (n := n) T) := by
  unfold fourierForm
  refine norm_pairExpC_sub_le _ _ (by have := Pm_nonneg (ℓ := p) (NearConst (n := n) T); positivity)
    fun σ hσ => ?_
  have hsymm := pairMat_symm (isPairing_of_mem hσ)
  simp only [ofReal_one, one_mul]
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  have hg : ∀ x : Fin n → ZMod p, (if ¬ NearConst T x ∧ CapExceeded cap x then (1 : ℂ) else 0) =
      (((fun x => if ¬ NearConst T x ∧ CapExceeded cap x then (1 : ℝ) else 0) x : ℝ) : ℂ) := by
    intro x; split_ifs with h <;> simp [h]
  simp_rw [hg]
  rw [inner_fhat _ hsymm]
  have hsub : fhat p (fun x => if ¬ NearConst T x ∧ CapExceeded cap x then (1 : ℝ) else 0)
      ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y) =
      fhat p (fun x => if CapExceeded cap x then 1 else 0)
          ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y) -
        fhat p (fun x => if NearConst T x ∧ CapExceeded cap x then 1 else 0)
          ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y) := by
    rw [← fhat_sub]
    refine fhat_congr (fun x => ?_) _
    split_ifs <;> simp_all
  rw [hsub, sub_sub_cancel_left, norm_neg]
  exact (norm_fhat_indicator_le (fun x => NearConst T x ∧ CapExceeded cap x) _).trans
    (Pm_mono fun x hx => hx.1)

end one

/-! ### Fourier bounds for the cap gates -/

section gates

variable {p : ℕ} [NeZero p]

open Classical in
/-- `1[E_p]`. -/
noncomputable def capOn (cap : ℕ) (x : Fin n → ZMod p) : ℝ :=
  if CapExceeded cap x then 1 else 0

open Classical in
/-- `1[¬E_p]`. -/
noncomputable def capOff (cap : ℕ) (x : Fin n → ZMod p) : ℝ :=
  if CapExceeded cap x then 0 else 1

open Classical in
omit [NeZero p] in
theorem capOn_eq (cap : ℕ) :
    (capOn cap : (Fin n → ZMod p) → ℝ) = fun x => if CapExceeded cap x then 1 else 0 := rfl

open Classical in
omit [NeZero p] in
theorem capOff_eq (cap : ℕ) :
    (capOff cap : (Fin n → ZMod p) → ℝ) = fun x => if CapExceeded cap x then 0 else 1 := rfl

theorem fhat_capOff (cap : ℕ) (v : Fin n → ZMod p) :
    fhat p (capOff cap) v = (if v = 0 then 1 else 0) - fhat p (capOn cap) v := by
  rw [← fhat_one, ← fhat_sub]
  refine fhat_congr (fun x => ?_) _
  unfold capOff capOn
  split_ifs <;> simp

/-- The occupancy Fourier bound (13) for `1[E_p]`. -/
theorem norm_fhat_capOn_le (cap : ℕ) (v : Fin n → ZMod p) :
    ‖fhat p (capOn cap) v‖ ≤
      ((p : ℝ) + 1) ^ (n / (cap + 1)) *
        ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (wsupp v).card := by
  exact capFourier_le (p := p) cap v

theorem norm_fhat_capOff_eq (cap : ℕ) {v : Fin n → ZMod p} (hv : v ≠ 0) :
    ‖fhat p (capOff cap) v‖ = ‖fhat p (capOn cap) v‖ := by
  rw [fhat_capOff]; simp only [hv, ↓reduceIte, zero_sub, norm_neg]

theorem norm_fhat_capOff_le (cap : ℕ) {v : Fin n → ZMod p} (hv : v ≠ 0) :
    ‖fhat p (capOff cap) v‖ ≤
      ((p : ℝ) + 1) ^ (n / (cap + 1)) *
        ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (wsupp v).card := by
  rw [norm_fhat_capOff_eq cap hv]; exact norm_fhat_capOn_le cap v

theorem norm_fhat_capOn_le_prob (cap : ℕ) (v : Fin n → ZMod p) :
    ‖fhat p (capOn cap) v‖ ≤ Pm p (CapExceeded (n := n) cap) := by
  classical
  exact norm_fhat_indicator_le (CapExceeded cap) v

theorem norm_fhat_capOff_le_prob (cap : ℕ) (v : Fin n → ZMod p) :
    ‖fhat p (capOff cap) v‖ ≤ (if v = 0 then 1 else 0) + Pm p (CapExceeded (n := n) cap) := by
  rw [fhat_capOff]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (norm_fhat_capOn_le_prob cap v))
  split_ifs <;> simp

theorem fhat_capOn_zero (cap : ℕ) :
    fhat p (capOn cap) (0 : Fin n → ZMod p) = (Pm p (CapExceeded (n := n) cap) : ℂ) := by
  classical
  exact fhat_zero_indicator (CapExceeded cap)

theorem fhat_capOff_zero (cap : ℕ) :
    fhat p (capOff cap) (0 : Fin n → ZMod p) = 1 - (Pm p (CapExceeded (n := n) cap) : ℂ) := by
  rw [fhat_capOff, fhat_capOn_zero]; simp

omit [NeZero p] in
theorem capOn_nonneg (cap : ℕ) (x : Fin n → ZMod p) : 0 ≤ capOn cap x := by
  unfold capOn; split_ifs <;> norm_num

omit [NeZero p] in
theorem capOn_le_one (cap : ℕ) (x : Fin n → ZMod p) : capOn cap x ≤ 1 := by
  unfold capOn; split_ifs <;> norm_num

omit [NeZero p] in
theorem capOff_nonneg (cap : ℕ) (x : Fin n → ZMod p) : 0 ≤ capOff cap x := by
  unfold capOff; split_ifs <;> norm_num

omit [NeZero p] in
theorem capOff_le_one (cap : ℕ) (x : Fin n → ZMod p) : capOff cap x ≤ 1 := by
  unfold capOff; split_ifs <;> norm_num

omit [NeZero p] in
theorem capExceeded_comp_perm (cap : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod p) :
    CapExceeded cap (x ∘ π) ↔ CapExceeded cap x := by
  unfold CapExceeded
  have h : ∀ a : ZMod p, Set.ncard {i | (x ∘ π) i = a} = Set.ncard {i | x i = a} := by
    intro a
    have : {i | (x ∘ π) i = a} = π ⁻¹' {i | x i = a} := rfl
    rw [this, Set.ncard_preimage_of_injective_subset_range π.injective]
    rw [Equiv.range_eq_univ]; exact Set.subset_univ _
  simp only [h]

omit [NeZero p] in
theorem capOn_perm (cap : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod p) :
    capOn cap (x ∘ π) = capOn cap x := by
  by_cases h : CapExceeded cap x
  · have h' := (capExceeded_comp_perm cap π x).mpr h
    simp [capOn, h, h']
  · have h' : ¬ CapExceeded cap (x ∘ π) := fun h' => h ((capExceeded_comp_perm cap π x).mp h')
    simp [capOn, h, h']

omit [NeZero p] in
theorem capOff_perm (cap : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod p) :
    capOff cap (x ∘ π) = capOff cap x := by
  by_cases h : CapExceeded cap x
  · have h' := (capExceeded_comp_perm cap π x).mpr h
    simp [capOff, h, h']
  · have h' : ¬ CapExceeded cap (x ∘ π) := fun h' => h ((capExceeded_comp_perm cap π x).mp h')
    simp [capOff, h, h']

end gates

end SharpSingularity
