/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process.Draw
public import LeanPool.PlanarHalvingLines.BoundaryDiscrete
public import LeanPool.PlanarHalvingLines.Packing

/-! # Dyadic shifts and their nested cells -/

@[expose] public section

noncomputable section


namespace Halving
namespace Choices

open Finset Process

section Grid

open Boundary

variable {k : ℕ}

open Classical in
/-- The nshift given by `fun c => -(((b c : ℕ) : ℝ) / 2 ^ M)`. -/
def nshift {n : ℕ} (M : ℕ) (b : Fin k → Fin n) : Fin k → ℝ :=
  fun c => -(((b c : ℕ) : ℝ) / 2 ^ M)

open Classical in
lemma cell_succ_subset (ω z : Fin k → ℝ) (j : ℕ) : cell ω (j + 1) z ⊆ cell ω j z := by
  intro y hy c
  have := hy c
  unfold cellIdx at this ⊢
  have e : ∀ u : ℝ, ⌊u * 2 ^ j⌋ = ⌊u * 2 ^ (j + 1)⌋ / 2 := by
    intro u
    rw [mul_comm, mul_comm u]
    exact Rectangles.floor_half u j
  rw [e, e (z c - ω c), this]

open Classical in
lemma countedTrunc_nonneg {σ : Set (Fin k → ℝ) → ℝ} (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    {C D κ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ω z : Fin k → ℝ) (j : ℕ) :
    0 ≤ countedTrunc σ C D κ ω z j := by
  unfold countedTrunc truncInfo
  split_ifs with h1 h2
  · exact mul_nonneg hC hD
  · apply le_min _ (mul_nonneg hC hD)
    have hc : 0 < σ (cell ω (j + 1) z) := lt_of_le_of_ne (hσ0 _) (Ne.symm h2)
    have hp : σ (cell ω (j + 1) z) ≤ σ (cell ω j z) := hσm (cell_succ_subset ω z j)
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hc]; linarith
  · exact le_rfl

open Classical in
lemma cellIdx_nshift {n M i : ℕ} (hi : i ≤ M) (b : Fin k → Fin n) (y : Fin k → ℝ) (c : Fin k) :
    cellIdx (nshift M b) i y c =
      (⌊(2 : ℝ) ^ M * y c⌋ + ((b c : ℕ) : ℤ)) / ((2 ^ (M - i) : ℕ) : ℤ) := by
  unfold cellIdx nshift
  have e2 : (2 : ℝ) ^ M = 2 ^ i * 2 ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have hq : (0 : ℝ) < 2 ^ (M - i) := by positivity
  have hi0 : (0 : ℝ) < 2 ^ i := by positivity
  have e : (y c - -(((b c : ℕ) : ℝ) / 2 ^ M)) * 2 ^ i =
      ((2 : ℝ) ^ M * y c + (((b c : ℕ) : ℤ) : ℝ)) / (((2 ^ (M - i) : ℕ) : ℝ)) := by
    push_cast
    rw [e2]
    field_simp
    ring
  rw [e, Int.floor_div_natCast, Int.floor_add_intCast]

open Classical in
lemma cellIdx_nshift_congr {n M i : ℕ} (hi : i ≤ M) (b : Fin k → Fin n) {y y' : Fin k → ℝ}
    (c : Fin k) (h : ⌊(2 : ℝ) ^ M * y c⌋ = ⌊(2 : ℝ) ^ M * y' c⌋) :
    cellIdx (nshift M b) i y c = cellIdx (nshift M b) i y' c := by
  rw [cellIdx_nshift hi, cellIdx_nshift hi, h]

open Classical in
lemma exists_perturb (z : Fin k → ℝ) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z' : Fin k → ℝ, ∀ c, ⌊(2 : ℝ) ^ M * z' c⌋ = ⌊(2 : ℝ) ^ M * z c⌋ ∧
      (∀ n : ℤ, (2 : ℝ) ^ M * z' c ≠ n) ∧ z c ≤ z' c ∧ z' c - z c ≤ δ := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  refine ⟨fun c => z c + min (δ * 2 ^ M) ((⌊(2 : ℝ) ^ M * z c⌋ : ℝ) + 1 - 2 ^ M * z c) / 2 / 2 ^ M,
    fun c => ?_⟩
  set t := (2 : ℝ) ^ M * z c with ht
  have hg : 0 < (⌊t⌋ : ℝ) + 1 - t := by linarith [Int.lt_floor_add_one t]
  have hδM : 0 < δ * 2 ^ M := mul_pos hδ hM
  set s := min (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; exact div_pos (lt_min hδM hg) two_pos
  have hs1 : s < (⌊t⌋ : ℝ) + 1 - t := by
    have := min_le_right (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t); rw [hs]; linarith
  have hs2 : s ≤ δ * 2 ^ M / 2 := by
    have := min_le_left (δ * 2 ^ M) ((⌊t⌋ : ℝ) + 1 - t); rw [hs]; linarith
  have et : (2 : ℝ) ^ M * (z c + s / 2 ^ M) = t + s := by rw [ht]; field_simp
  have hfl : ⌊t + s⌋ = ⌊t⌋ := by
    rw [Int.floor_eq_iff]; constructor <;> linarith [Int.floor_le t]
  refine ⟨?_, fun n hn => ?_, ?_, ?_⟩
  · change ⌊(2 : ℝ) ^ M * (z c + s / 2 ^ M)⌋ = _
    rw [et, hfl]
  · change (2 : ℝ) ^ M * (z c + s / 2 ^ M) = n at hn
    rw [et] at hn
    have h1 : ⌊t + s⌋ = n := by rw [hn, Int.floor_intCast]
    rw [hfl] at h1
    have h2 := Int.floor_le t
    rw [h1] at h2
    linarith
  · change z c ≤ z c + s / 2 ^ M
    have : 0 < s / 2 ^ M := div_pos hs0 hM
    linarith
  · change z c + s / 2 ^ M - z c ≤ δ
    rw [add_sub_cancel_left, div_le_iff₀ hM]
    linarith

open Classical in
theorem eq3_2_half (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    (hσ1 : σ Set.univ ≤ 1) {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (z : Fin k → ℝ) {J J' : ℕ} (hJ : J' ≤ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J + 1) a) z j) /
        ((2 : ℝ) ^ J) ^ k ≤
      2 ^ k * (36 * k * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * ((1 + C) * D) +
        8 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ (J + 1)) := by
  obtain ⟨z', hz'⟩ := exists_perturb z (J + 1) (show 0 < κ / 2 ^ J' by positivity)
  have hidx : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 → ∀ c,
      cellIdx (nshift (J + 1) b) i z' c = cellIdx (nshift (J + 1) b) i z c :=
    fun b i hi c => cellIdx_nshift_congr hi b c (hz' c).1
  have hcell : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 →
      cell (nshift (J + 1) b) i z' = cell (nshift (J + 1) b) i z := by
    intro n b i hi
    ext y
    simp only [cell, Set.mem_ofPred_eq, hidx b i hi]
  have hlo : ∀ {n : ℕ} (b : Fin k → Fin n) (i : ℕ), i ≤ J + 1 → ∀ c,
      lo (nshift (J + 1) b) i z' c = lo (nshift (J + 1) b) i z c := by
    intro n b i hi c
    unfold lo
    rw [hidx b i hi c]
  have hnear : ∀ a : Fin k → Fin (2 ^ J), ∀ j, j + 1 ≤ J' →
      NearBdry κ (nshift (J + 1) a) j z → NearBdry (2 * κ) (nshift (J + 1) a) j z' := by
    intro a j hj h
    have hr : κ / 2 ^ J' ≤ κ / 2 ^ j :=
      div_le_div_of_nonneg_left hκ0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have e : 2 * κ / 2 ^ j = κ / 2 ^ j + κ / 2 ^ j := by ring
    have key : ∀ i, i ≤ J + 1 → NearCellBdry (nshift (J + 1) a) i z (κ / 2 ^ j) →
        NearCellBdry (nshift (J + 1) a) i z' (2 * κ / 2 ^ j) := by
      rintro i hi ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hlo a i hi c, e]
      obtain ⟨-, -, h1, h2⟩ := hz' c
      rcases hc with hc | hc
      · left; linarith
      · right; linarith
    rcases h with h | h
    · exact Or.inl (key j (by omega) h)
    · exact Or.inr (key (j + 1) (by omega) h)
  have hpt : ∀ a : Fin k → Fin (2 ^ J), ∀ j ∈ range J',
      countedTrunc σ C D κ (nshift (J + 1) a) z j ≤
        countedTrunc σ C D (2 * κ) (nshift (J + 1) a) z' j := by
    intro a j hj
    have hjJ : j + 1 ≤ J' := by rw [mem_range] at hj; omega
    have htr : truncInfo σ C D (nshift (J + 1) a) z' j = truncInfo σ C D (nshift (J +
        1) a) z j := by
      unfold truncInfo
      rw [hcell a j (by omega), hcell a (j + 1) (by omega)]
    unfold countedTrunc
    rw [hcell a j (by omega), htr]
    by_cases h : (2 : ℝ) ^ (-D) ≤ σ (cell (nshift (J + 1) a) j z) ∧ NearBdry κ (nshift (J +
        1) a) j z
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, hnear a j hjJ h.2⟩]
    · rw [ite_eq_right h]
      have := countedTrunc_nonneg hσm hσ0 (κ := 2 * κ) hC hD (nshift (J + 1) a) z' j
      unfold countedTrunc at this
      rw [hcell a j (by omega), htr] at this
      exact this
  have hsum1 : ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J +
      1) a) z j ≤
      ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D (2 * κ) (nshift (J +
          1) a) z' j :=
    sum_le_sum fun a _ => sum_le_sum fun j hj => hpt a j hj
  set G : (Fin k → Fin (2 ^ (J + 1))) → ℝ :=
    fun b => ∑ j ∈ range J', countedTrunc σ C D (2 * κ) (nshift (J + 1) b) z' j with hGdef
  have hG0 : ∀ b, 0 ≤ G b := fun b => sum_nonneg fun j _ =>
    countedTrunc_nonneg hσm hσ0 hC hD _ _ _
  have hle2 : (2 : ℕ) ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let ι : (Fin k → Fin (2 ^ J)) → (Fin k → Fin (2 ^ (J + 1))) := fun a c => Fin.castLE hle2 (a c)
  have hι : Function.Injective ι := by
    intro a a' h
    funext c
    exact Fin.castLE_injective hle2 (congrFun h c)
  have hnι : ∀ a, nshift (J + 1) (ι a) = nshift (J + 1) a := by
    intro a; funext c; simp [nshift, ι]
  have hsum2 : ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
      countedTrunc σ C D (2 * κ) (nshift (J + 1) a) z' j ≤ ∑ b, G b := by
    calc _ = ∑ a, G (ι a) := by simp only [hGdef, hnι]
      _ = ∑ b ∈ univ.image ι, G b := (sum_image fun a _ a' _ h => hι h).symm
      _ ≤ ∑ b, G b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hG0 b
  set ω₀ : Fin k → ℝ := fun _ => -(((2 ^ (J + 1) - 1 : ℕ) : ℝ) / 2 ^ (J + 1)) with hω₀
  have hrev : ∀ b : Fin k → Fin (2 ^ (J + 1)),
      nshift (J + 1) b = dshift ω₀ (J + 1) (fun c => Fin.rev (b c)) := by
    intro b; funext c
    have hb : (b c : ℕ) + 1 ≤ 2 ^ (J + 1) := (b c).isLt
    have h1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
    simp only [nshift, dshift, hω₀, Fin.val_rev]
    rw [Nat.cast_sub hb, Nat.cast_sub h1]
    push_cast
    ring
  have hsum3 : ∑ b, G b = ∑ b : Fin k → Fin (2 ^ (J + 1)), ∑ j ∈ range J',
      countedTrunc σ C D (2 * κ) (dshift ω₀ (J + 1) b) z' j := by
    simp only [hGdef, hrev]
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm) _ _ (fun b => rfl)
  have hz'' : ∀ c, ∀ n : ℤ, z' c ≠ ω₀ c + n / 2 ^ (J + 1) := by
    intro c n h
    apply (hz' c).2.1 (n - ((2 ^ (J + 1) - 1 : ℕ) : ℤ))
    rw [h, hω₀]
    push_cast
    field_simp
    ring
  have hmain := eq3_2_disc σ hσm hσ1 (by linarith : 0 < 2 * κ) (by linarith : 2 * κ ≤ 1) hC hD
    ω₀ z' (by omega : J' ≤ J + 1) hz''
  rw [← hsum3] at hmain
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ k := by positivity
  have hpos' : (0 : ℝ) < ((2 : ℝ) ^ (J + 1)) ^ k := by positivity
  have e : ((2 : ℝ) ^ (J + 1)) ^ k = 2 ^ k * ((2 : ℝ) ^ J) ^ k := by
    rw [pow_succ, mul_pow, mul_comm]
  rw [div_le_iff₀ hpos'] at hmain
  rw [div_le_iff₀ hpos]
  calc _ ≤ ∑ b, G b := hsum1.trans hsum2
    _ ≤ _ := hmain
    _ = _ := by rw [e]; ring

open Classical in
/-- The numerical kgrid used in the choices estimate. -/
def Kgrid (κ C : ℝ) (J' J : ℕ) : ℝ :=
  4 * (36 * 2 * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * (1 + C) +
    8 * 2 * (1 + C) * 2 ^ J' / 2 ^ (J + 1))

open Classical in
theorem Kgrid_nonneg {κ C : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (J' J : ℕ) :
    0 ≤ Kgrid κ C J' J := by
  unfold Kgrid
  have : 0 ≤ Real.logb 2 (1 / (2 * κ)) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  positivity

open Classical in
theorem Kgrid_le {κ C : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (J' J : ℕ) :
    Kgrid κ C J' J ≤
      (576 * κ * (1 + Real.logb 2 (1 / κ)) + 32 * 2 ^ J' / 2 ^ J) * (1 + C) := by
  unfold Kgrid
  have hl : Real.logb 2 (1 / (2 * κ)) ≤ Real.logb 2 (1 / κ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hκ0 (by linarith))
  have e : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
  rw [e]
  have h2 : (0 : ℝ) < 2 ^ J := by positivity
  have hC1 : 0 ≤ 1 + C := by linarith
  have : 4 * (36 * 2 * (2 * κ) * (1 + Real.logb 2 (1 / (2 * κ))) * (1 + C)) ≤
      576 * κ * (1 + Real.logb 2 (1 / κ)) * (1 + C) := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 576 * κ * (1 + C))
    nlinarith
  have e2 : 4 * (8 * 2 * (1 + C) * 2 ^ J' / (2 * 2 ^ J)) = 32 * 2 ^ J' / 2 ^ J * (1 + C) := by
    field_simp; ring
  nlinarith

open Classical in
theorem eq3_2_half_two (σ : Set (Fin 2 → ℝ) → ℝ) (hσm : Monotone σ) (hσ0 : ∀ S, 0 ≤ σ S)
    (hσ1 : σ Set.univ ≤ 1) {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (z : Fin 2 → ℝ) {J J' : ℕ} (hJ : J' ≤ J) :
    (∑ a : Fin 2 → Fin (2 ^ J), ∑ j ∈ range J', countedTrunc σ C D κ (nshift (J + 1) a) z j) /
        ((2 : ℝ) ^ J) ^ 2 ≤ Kgrid κ C J' J * D := by
  refine (eq3_2_half σ hσm hσ0 hσ1 hκ0 hκ1 hC hD z hJ).trans (le_of_eq ?_)
  unfold Kgrid
  push_cast
  ring
end Grid

section Family

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
/--
The th fun functions of type `ℕ → C × List (SegRec N) → Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) × Fin
Pa.nR`.
-/
abbrev ThFun (N : ℕ) (C : Type) (Pa : Params) : Type :=
  ℕ → C × List (SegRec N) → Fin (2 ^ Pa.J) × Fin (2 ^ Pa.J) × Fin Pa.nR

open Classical in
/-- The mk given by `{ toInput := I, toParams := Pa, θ := th }`. -/
def mk (I : Input N Φ C) (Pa : Params) (th : ThFun N C Pa) : Proc N Φ C :=
  { toInput := I, toParams := Pa, θ := th }

open Classical in
theorem stepRec_mk (I : Input N Φ C) (Pa : Params) (th th' : ThFun N C Pa) (l : ℕ)
    (h : th l = th' l) : (mk I Pa th).stepRec l = (mk I Pa th').stepRec l := by
  have e1 : (mk I Pa th).stepRec l = (mk I Pa (fun _ => th l)).stepRec l := rfl
  have e2 : (mk I Pa th').stepRec l = (mk I Pa (fun _ => th' l)).stepRec l := rfl
  rw [e1, e2, h]

open Classical in
theorem RecF_mk (I : Input N Φ C) (Pa : Params) (th th' : ThFun N C Pa) :
    ∀ l, (∀ k < l, th k = th' k) → (mk I Pa th).RecF l = (mk I Pa th').RecF l
  | 0, _ => rfl
  | l + 1, h => by
    funext p c
    rw [Proc.RecF_succ, Proc.RecF_succ, RecF_mk I Pa th th' l (fun k hk => h k (by omega)),
      stepRec_mk I Pa th th' l (h l (by omega))]
    rfl

end Family

section Scales

open Classical in
theorem scl_of_lt {L : ℕ} [NeZero L] {X : Type} (ω : Fin L → X) {l : ℕ} (hl : l < L) :
    scl L ω l = ω ⟨l, hl⟩ := by
  unfold scl
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hl)

end Scales

section Geom

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
open Classical in
/-- The svec given by `![a.1, a.2]`. -/
def svec {J : ℕ} (a : Fin (2 ^ J) × Fin (2 ^ J)) : Fin 2 → Fin (2 ^ J) := ![a.1, a.2]

open Classical in
theorem svec_eq {J : ℕ} (a : Fin (2 ^ J) × Fin (2 ^ J)) :
    svec a = (piFinTwoEquiv fun _ => Fin (2 ^ J)).symm a := by
  funext i
  fin_cases i <;> rfl

open Classical in
/-- The numerical z n used in the choices estimate. -/
def zN (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (p : Fin N) : Fin 2 → ℝ :=
  ![(π.x p - hx0 h) / rootW h + Int.fract (π.tail l 0) / 2 ^ (π.J + 1),
    (π.sy c p - (v : ℝ) * π.sh (hρ h) c) / π.rootH h c + Int.fract (π.tail l 1) / 2 ^ (π.J + 1)]

open Classical in
/-- The gshift given by `nshift (π.J + 1) (svec ((π.θ l h).1, (π.θ l h).2.1))`. -/
def gshift (l : ℕ) (h : C × List (SegRec N)) : Fin 2 → ℝ :=
  nshift (π.J + 1) (svec ((π.θ l h).1, (π.θ l h).2.1))

open Classical in
omit [DecidableEq C] in
theorem cellAt_eq (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ) (j : ℕ) (p : Fin N)
    (hW : 0 < rootW h) (hH : 0 < π.rootH h c) :
    π.cellAt l h c v j p = (Boundary.cellIdx (gshift π l h) j (zN π l h c v p) 0,
      Boundary.cellIdx (gshift π l h) j (zN π l h c v p) 1) := by
  have hρ0 : hρ h ≠ 0 := by
    unfold rootW at hW; intro h0; rw [h0] at hW; simp at hW
  have hs : π.sh (hρ h) c ≠ 0 := by
    unfold Proc.rootH at hH; intro h0; rw [h0] at hH; simp at hH
  simp only [Proc.cellAt, Rectangles.dyadicCell, Boundary.cellIdx, gshift, nshift, svec, zN,
    Proc.rootX, Proc.rootY, Proc.rootH, rootW, frac, Proc.sy, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.mk.injEq]
  constructor
  · congr 1; field_simp; ring
  · congr 1; field_simp; ring

open Classical in
/--
The sum over `q : {p // p ∈ π.locSet h c v}` of `π.σloc prev l h c v q * (if zN π l h c v q.1
∈ S then 1 else 0)`.
-/
def σN (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (S : Set (Fin 2 → ℝ)) : ℝ :=
  ∑ q : {p // p ∈ π.locSet h c v}, π.σloc prev l h c v q * (if zN π l h c v q.val ∈ S then 1 else 0)

open Classical in
theorem σN_nonneg (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) (S : Set (Fin 2 → ℝ)) : 0 ≤ σN π prev l h c v S :=
  sum_nonneg fun q _ => mul_nonneg (π.σloc_nonneg prev l h c v q) (by split_ifs <;> norm_num)

open Classical in
theorem σN_mono (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : Monotone (σN π prev l h c v) := by
  intro S T hST
  apply sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (π.σloc_nonneg prev l h c v q)
  by_cases hS : zN π l h c v q.val ∈ S
  · rw [ite_eq_left hS, ite_eq_left (hST hS)]
  · rw [ite_eq_right hS]; split_ifs <;> norm_num

open Classical in
theorem σN_univ_le (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N)) (c : C)
    (v : ℤ) : σN π prev l h c v Set.univ ≤ 1 := by
  unfold σN
  simp only [Set.mem_univ, ite_true, mul_one]
  by_cases hne : (π.locSet h c v).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    rw [π.σloc_sum prev l h c v hp₀]
  · have : IsEmpty {p // p ∈ π.locSet h c v} := ⟨fun q => hne ⟨q.val, q.property⟩⟩
    rw [Finset.univ_eq_empty, sum_empty]; norm_num
open Classical in
theorem tree_mass_eq (prev : Fin N → C → List (SegRec N)) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) (hg : π.Good h c v p) (j : ℕ) (q : {q // q ∈ π.locSet h c v}) :
    (π.tree prev l h c v p hg).mass j q =
      σN π prev l h c v (Boundary.cell (gshift π l h) j (zN π l h c v q.val)) := by
  have hcell : ∀ y : {q // q ∈ π.locSet h c v},
      (zN π l h c v y.val ∈ Boundary.cell (gshift π l h) j (zN π l h c v q.val) ↔
        (π.tree prev l h c v p hg).cell j y = (π.tree prev l h c v p hg).cell j q) := by
    intro y
    change (∀ c', Boundary.cellIdx (gshift π l h) j (zN π l h c v y.val) c' =
        Boundary.cellIdx (gshift π l h) j (zN π l h c v q.val) c') ↔
      π.cellAt l h c v j y.val = π.cellAt l h c v j q.val
    rw [cellAt_eq π l h c v j y.val (π.rootW_pos hg) (π.rootH_pos hg),
      cellAt_eq π l h c v j q.val (π.rootW_pos hg) (π.rootH_pos hg), Prod.mk.injEq,
      Fin.forall_fin_two]
  unfold Rectangles.Tree.mass Rectangles.Tree.node σN
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (π.tree prev l h c v p hg).cell j y = (π.tree prev l h c v p hg).cell j q
  · rw [ite_eq_left hy, ite_eq_left ((hcell y).2 hy), mul_one]; rfl
  · rw [ite_eq_right hy, ite_eq_right (fun h' => hy ((hcell y).1 h')), mul_zero]

open Classical in
/-- The sum defining the bterm in the choices calculation. -/
def Bterm (prev : Fin N → C → List (SegRec N)) (κ D : ℝ) (Jt l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) (p : Fin N) : ℝ :=
  ∑ j ∈ range Jt, Boundary.countedTrunc (σN π prev l h c v) π.Cc D κ (nshift (π.J + 1) (svec a))
    (zN π l h c v p) j

open Classical in
theorem Bterm_nonneg (prev : Fin N → C → List (SegRec N)) (κ : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hC : 0 ≤ π.Cc) (Jt l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (a : Fin (2 ^ π.J) × Fin (2 ^ π.J)) (p : Fin N) : 0 ≤ Bterm π prev κ D Jt l h c v a p :=
  sum_nonneg fun j _ => countedTrunc_nonneg (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _) hC hD
    _ _ j

open Classical in
theorem sum_Bterm_le (prev : Fin N → C → List (SegRec N)) {κ D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hD : 0 ≤ D) {Jt : ℕ} (hJt : Jt ≤ π.J) (hC : 0 ≤ π.Cc) (l : ℕ) (h : C × List (SegRec N))
    (c : C) (v : ℤ) (p : Fin N) :
    ∑ a, Bterm π prev κ D Jt l h c v a p ≤ Kgrid κ π.Cc Jt π.J * D * ((2 : ℝ) ^ π.J) ^ 2 := by
  have e : ∑ a : Fin (2 ^ π.J) × Fin (2 ^ π.J), Bterm π prev κ D Jt l h c v a p =
      ∑ b : Fin 2 → Fin (2 ^ π.J), ∑ j ∈ range Jt, Boundary.countedTrunc (σN π prev l h c v) π.Cc D
        κ (nshift (π.J + 1) b) (zN π l h c v p) j :=
    Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin (2 ^ π.J)).symm _ _ fun a => by
      simp only [Bterm, svec_eq]
  rw [e]
  have := eq3_2_half_two (σN π prev l h c v) (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _)
    (σN_univ_le π _ _ _ _ _) hκ0 hκ1 hC hD (zN π l h c v p) hJt
  rwa [div_le_iff₀ (by positivity)] at this

end Geom

section Construction

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
variable (I : Input N Φ C) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L]

open Classical in
/--
The choice fam given by `mk I Pa (fun l _ => ((scl L ω.2 l).1, (scl L ω.2 l).2, scl L ω.1
l))`.
-/
def choiceFam (I : Input N Φ C) (Pa : Params) (L : ℕ)
    [NeZero L] (ω : Draw L Pa.nR Pa.J) : Proc N Φ C :=
  mk I Pa (fun l _ => ((scl L ω.2 l).1, (scl L ω.2 l).2, scl L ω.1 l))

open Classical in
omit [DecidableEq C] in
theorem scale_choiceFam (ω : Draw L Pa.nR Pa.J) (l : ℕ) (h : C × List (SegRec N)) :
    ((choiceFam I Pa L ω).θ l h).2.2 = scl L ω.1 l := rfl

open Classical in
theorem Dsc_choiceFam (ω : Draw L Pa.nR Pa.J) (l : ℕ) (g : Φ) :
    (choiceFam I Pa L ω).Dsc l g = Rectangles.Dh Pa.δK (scl L ω.1 l : Fin Pa.nR) := rfl

open Classical in
theorem scl_update {X : Type} {ω : Fin L → X} {k : Fin L} {d : X} {j : ℕ} (hj : j < k.val) :
    scl L (Function.update ω k d) j = scl L ω j := by
  unfold scl
  apply Function.update_of_ne
  intro h
  have h1 := congrArg Fin.val h
  simp only at h1
  rw [Nat.mod_eq_of_lt (by omega : j < L)] at h1
  omega

open Classical in
theorem RecF_update (ω : Draw L Pa.nR Pa.J) {l : ℕ} (hl : l < L) (d : Fin Pa.nR) :
    (choiceFam I Pa L (Function.update ω.1 ⟨l, hl⟩ d, ω.2)).RecF l =
      (choiceFam I Pa L ω).RecF l := by
  unfold choiceFam
  apply RecF_mk
  intro j hj
  dsimp only
  rw [scl_update L (k := ⟨l, hl⟩) hj]

open Classical in
theorem RecF_update_shift (ω : Draw L Pa.nR Pa.J) {l : ℕ} (hl : l < L) (a : Shift Pa.J) :
    (choiceFam I Pa L (ω.1, Function.update ω.2 ⟨l, hl⟩ a)).RecF l =
      (choiceFam I Pa L ω).RecF l := by
  unfold choiceFam
  apply RecF_mk
  intro j hj
  dsimp only
  rw [scl_update L (k := ⟨l, hl⟩) hj]

open Classical in
theorem hDbar (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (l : ℕ) (g : Φ) :
    Packing.avg (wθ L Pa.δK) (fun ω => (choiceFam I Pa L ω).Dsc l g) =
        Rectangles.Dbar Pa.δK Pa.nR := by
  let k : Fin L := ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩
  have e := resample_scale (J := Pa.J) hδ hR k
    (fun _ d => Rectangles.Dh Pa.δK d) (fun _ _ _ => rfl)
  simp only [expect_D_fin hδ hR, ← sum_mul, sum_wθ hδ hR, one_mul] at e
  exact e

open Classical in
/-- The boundary data in the choices construction. -/
def bnd (π : Proc N Φ C) (κ : ℝ) (Jt l : ℕ) (g : Φ) : ℝ :=
  Bterm π (π.RecF l) κ (π.Dsc l g) Jt l (π.hist l g) (π.cOf l g) (π.vOf l g)
    ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1) (π.P g)

open Classical in
theorem bnd_nonneg (π : Proc N Φ C) (κ : ℝ) (Jt l : ℕ) (g : Φ) (hδ : 0 < π.δK)
    (hC : 0 ≤ π.Cc) : 0 ≤ bnd π κ Jt l g :=
  Bterm_nonneg π _ _ (by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le)
    hC _ _ _ _ _ _ _

open Classical in
/-- The term at data in the choices construction. -/
def termAt (I : Input N Φ C) (Pa : Params) (th : ThFun N C Pa)
    (prev : Fin N → C → List (SegRec N)) (Jt l : ℕ) (κ D : ℝ) (g : Φ) (a : Shift Pa.J) : ℝ :=
  let π := mk I Pa th
  let h := π.histW prev l g
  Bterm π prev κ D Jt l h (π.cOf l g) (π.vIdx (hρ h) (π.cOf l g) (π.P g)) a (π.P g)

open Classical in
theorem termAt_mk (th th' : ThFun N C Pa) (prev : Fin N → C → List (SegRec N))
    (l : ℕ) (κ D : ℝ) (g : Φ) (a : Shift Pa.J) :
    termAt I Pa th prev Jt l κ D g a = termAt I Pa th' prev Jt l κ D g a := rfl

open Classical in
/-- The shifted term data in the choices construction. -/
def shiftedTerm (κ : ℝ) (l : ℕ) (g : Φ) (ω : Draw L Pa.nR Pa.J) (a : Shift Pa.J) : ℝ :=
  let π := choiceFam I Pa L ω
  termAt I Pa π.θ (π.RecF l) Jt l κ (Rectangles.Dh Pa.δK (scl L ω.1 l : Fin Pa.nR)) g a

open Classical in
theorem shiftedTerm_update (κ : ℝ) (g : Φ) {l : ℕ} (hl : l < L) (ω : Draw L Pa.nR Pa.J)
    (a b : Shift Pa.J) :
    shiftedTerm I Pa Jt L κ l g (ω.1, Function.update ω.2 ⟨l, hl⟩ b) a =
      shiftedTerm I Pa Jt L κ l g ω a := by
  simp only [shiftedTerm, RecF_update_shift I Pa L ω hl b]
  exact termAt_mk I Pa Jt _ _ _ _ _ _ _ _

open Classical in
theorem bnd_point (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) {l : ℕ} (hl : l < L) (g : Φ) :
    ∑ ω, wθ L Pa.δK ω * bnd (choiceFam I Pa L ω) κ Jt l g ≤
      Kgrid κ Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR := by
  have hb (ω : Draw L Pa.nR Pa.J) :
      bnd (choiceFam I Pa L ω) κ Jt l g = shiftedTerm I Pa Jt L κ l g ω (ω.2 ⟨l, hl⟩) := by
    change shiftedTerm I Pa Jt L κ l g ω (scl L ω.2 l) = _
    rw [scl_of_lt _ hl]
  simp only [hb]
  rw [resample_shift Pa.δK ⟨l, hl⟩ (shiftedTerm I Pa Jt L κ l g)
    (shiftedTerm_update I Pa Jt L κ g hl)]
  have hd := hDbar I Pa L hδ hR l g
  unfold Packing.avg at hd
  rw [← hd, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm (Kgrid _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (wθ_nonneg hδ hR ω)
  simp only [uniform]
  rw [← mul_sum, ← div_eq_inv_mul]
  rw [div_le_iff₀ (by positivity)]
  have hD : 0 ≤ (choiceFam I Pa L ω).Dsc l g := by
    rw [Dsc_choiceFam]; exact (Rectangles.Dh_pos hδ _).le
  exact sum_Bterm_le (choiceFam I Pa L ω) _ hκ0 hκ1 hD hJt hC _ _ _ _ _

open Classical in
omit [DecidableEq C] in
theorem ite_selected_choiceFam (ω : Draw L Pa.nR Pa.J) (l : ℕ) (g : Φ) (a b : ℝ) :
    (if (choiceFam I Pa L ω).selected l g then a else b) =
      (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true then a else b) := by
  by_cases hs : I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true
  · rw [ite_eq_left hs, ite_eq_left (show (choiceFam I Pa L ω).selected l g from hs)]
  · rw [ite_eq_right hs, ite_eq_right (show ¬ (choiceFam I Pa L ω).selected l g from hs)]

open Classical in
theorem bnd_seg_le (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2) {l : ℕ} (hl : l < L) :
    ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
        (if (choiceFam I Pa L ω).selected l g then bnd (choiceFam I Pa L ω) (κs i) Jt l g
          else 0) ≤
      m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR *
        ∑ g, I.μ g * (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) =
            true then (1 : ℝ) else 0) := by
  simp only [ite_selected_choiceFam I Pa L, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  split_ifs with h
  · simp only [mul_one, mul_left_comm (wθ L Pa.δK _) (I.μ g), ← mul_sum]
    rw [mul_comm _ (I.μ g)]
    apply mul_le_mul_of_nonneg_left _ (I.μ_pos g).le
    refine (bnd_point I Pa Jt L hδ hR hC hJt hκ0 hκ1 hl g).trans ?_
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤
        m from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
    have h2 := Kgrid_nonneg hκ0 hκ1 hC Jt Pa.J
    have h3 : 0 ≤ Rectangles.Dbar Pa.δK Pa.nR :=
      div_nonneg (Nat.cast_nonneg _) (Rectangles.Zsc_pos hδ hR).le
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h1
  · simp

open Classical in
theorem bnd_total (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2) {n : ℕ} (hn : n ≤ L) :
    Packing.avg (wθ L Pa.δK) (fun ω => Packing.Ex (choiceFam I Pa L ω) (fun g =>
      ∑ l ∈ range n, if (choiceFam I Pa L ω).selected l g then
        bnd (choiceFam I Pa L ω) (κs i) Jt l g else 0)) ≤
    m * Kgrid (κs i) Pa.Cc Jt Pa.J *
      Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam I Pa L ω) n) := by
  set S : ℕ → ℝ := fun l => ∑ g, I.μ g *
    (if I.sel (l + 1) (I.P g) (I.cell (l + 1) (I.S g)) = true then (1 : ℝ) else 0) with hS
  have hseg : ∀ l ∈ range n, ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
      (if (choiceFam I Pa L ω).selected l g then bnd (choiceFam I Pa L ω) (κs i) Jt l g
        else 0) ≤ m * Kgrid (κs i) Pa.Cc Jt Pa.J * Rectangles.Dbar Pa.δK Pa.nR * S l := by
    intro l hl
    have hlL : l < L := lt_of_lt_of_le (mem_range.1 hl) hn
    exact bnd_seg_le I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hlL
  have hL : Packing.avg (wθ L Pa.δK) (fun ω => Packing.Ex (choiceFam I Pa L ω) (fun g =>
      ∑ l ∈ range n, if (choiceFam I Pa L ω).selected l g then
        bnd (choiceFam I Pa L ω) (κs i) Jt l g else 0)) =
      ∑ l ∈ range n, ∑ ω, wθ L Pa.δK ω * ∑ g, I.μ g *
        (if (choiceFam I Pa L ω).selected l g then bnd (choiceFam I Pa L ω) (κs i) Jt l g
          else 0) := by
    unfold Packing.avg Packing.Ex
    simp only [mul_sum]
    rw [Finset.sum_comm (s := range n)]
    refine sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_comm (s := range n)]
    rfl
  let ω0 := origin L Pa.J hR
  have hD := Packing.avg_Dsel_eq (w := wθ L Pa.δK) (π := choiceFam I Pa L) I (fun ω => rfl)
    (Rectangles.Dbar Pa.δK Pa.nR) (hDbar I Pa L hδ hR) ω0 n
  have hN : Packing.Nsel (choiceFam I Pa L ω0) n = ∑ l ∈ range n, S l := by
    unfold Packing.Nsel Packing.Ex
    simp only [hS, mul_sum, ite_selected_choiceFam I Pa L ω0]
    rw [Finset.sum_comm (s := range n)]
    rfl
  rw [hL, hD, hN, mul_sum, mul_sum]
  refine sum_le_sum fun l hl => (hseg l hl).trans (le_of_eq ?_)
  ring

open Classical in
theorem nearBdry_of_mid {k : ℕ} {κ : ℝ} (ω z : Fin k → ℝ) (j : ℕ) (c : Fin k)
    (h : |(z c - ω c) - ((⌊(z c - ω c) * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j| ≤ κ / 2 ^ j) :
    Boundary.NearBdry κ ω j z := by
  right
  refine ⟨c, ?_⟩
  set t := z c - ω c with ht
  set f := ⌊t * 2 ^ j⌋ with hf
  have hhalf : f = ⌊t * 2 ^ (j + 1)⌋ / 2 := by
    rw [hf, mul_comm, mul_comm t]
    exact Rectangles.floor_half t j
  have hgf : ⌊t * 2 ^ (j + 1)⌋ = 2 * f ∨ ⌊t * 2 ^ (j + 1)⌋ = 2 * f + 1 := by omega
  have hlo : Boundary.lo ω (j + 1) z c = ω c + (⌊t * 2 ^ (j + 1)⌋ : ℝ) / 2 ^ (j + 1) := rfl
  have e2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨hab1, hab2⟩ := abs_le.1 h
  rw [hlo]
  rcases hgf with e | e
  · right
    rw [e, e2]
    push_cast
    have : ω c + 2 * (f : ℝ) / (2 * 2 ^ j) + 1 / (2 * 2 ^ j) - z c =
        -((z c - ω c) - ((f : ℝ) + 1 / 2) / 2 ^ j) := by field_simp; ring
    rw [this]
    linarith
  · left
    rw [e, e2]
    push_cast
    have : z c - (ω c + (2 * (f : ℝ) + 1) / (2 * 2 ^ j)) =
        (z c - ω c) - ((f : ℝ) + 1 / 2) / 2 ^ j := by field_simp; ring
    rw [this]
    linarith

open Classical in
omit [DecidableEq C] in
theorem zN_sub_gshift_x (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hW : 0 < rootW h) :
    zN π l h c v p 0 - gshift π l h 0 = (π.x p - π.rootX l h) / rootW h := by
  have hρ0 : hρ h ≠ 0 := by
    unfold rootW at hW; intro h0; rw [h0] at hW; simp at hW
  simp only [zN, gshift, nshift, svec, Proc.rootX, rootW, frac, Matrix.cons_val_zero]
  field_simp
  ring

open Classical in
omit [DecidableEq C] in
theorem zN_sub_gshift_y (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hH : 0 < π.rootH h c) :
    zN π l h c v p 1 - gshift π l h 1 = (π.sy c p - π.rootY l h c v) / π.rootH h c := by
  have hs : π.sh (hρ h) c ≠ 0 := by
    unfold Proc.rootH at hH; intro h0; rw [h0] at hH; simp at hH
  simp only [zN, gshift, nshift, svec, Proc.rootY, Proc.rootH, frac, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  field_simp
  ring

open Classical in
omit [DecidableEq C] in
theorem nearBdry_of_xmid (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (p : Fin N) (hW : 0 < rootW h) (j : ℕ) {κ : ℝ}
    (hx : |(π.x p - π.rootX l h) / rootW h -
      (⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ / 2 ^ j + 1 / 2 ^ (j + 1))| ≤ κ / 2 ^ j) :
    Boundary.NearBdry κ (gshift π l h) j (zN π l h c v p) := by
  apply nearBdry_of_mid _ _ j 0
  rw [zN_sub_gshift_x π l h c v p hW, mul_comm _ ((2 : ℝ) ^ j)]
  have e : ((⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ : ℝ) + 1 / 2) / 2 ^ j =
      ⌊(2 : ℝ) ^ j * ((π.x p - π.rootX l h) / rootW h)⌋ / 2 ^ j + 1 / 2 ^ (j + 1) := by
    rw [pow_succ]; field_simp
  rw [e]
  exact hx

open Classical in
omit [DecidableEq C] in
theorem nearBdry_of_xcell (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c) {κ : ℝ}
    (hx : |π.x p - (π.rootX l h + (((π.cellAt l h c v j p).1 : ℝ) + 1 / 2) * (rootW h / 2 ^ j))| ≤
      κ * (rootW h / 2 ^ j)) :
    Boundary.NearBdry κ (gshift π l h) j (zN π l h c v p) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  apply nearBdry_of_mid _ _ j 0
  rw [cellAt_eq π l h c v j p hW hH] at hx
  simp only [] at hx
  unfold Boundary.cellIdx at hx
  rw [zN_sub_gshift_x π l h c v p hW] at hx ⊢
  set t := (π.x p - π.rootX l h) / rootW h with ht
  have e : π.x p - (π.rootX l h + ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) * (rootW h / 2 ^ j)) =
      rootW h * (t - ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j) := by
    rw [ht]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hW] at hx
  rw [show κ * (rootW h / 2 ^ j) = rootW h * (κ / 2 ^ j) by ring] at hx
  exact le_of_mul_le_mul_left hx hW

open Classical in
omit [DecidableEq C] in
theorem nearBdry_of_ycell (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c) {κ : ℝ}
    (hy : |π.sy c p - (π.rootY l h c v + (((π.cellAt l h c v j p).2 : ℝ) + 1 / 2) *
      (π.rootH h c / 2 ^ j))| ≤ κ * (π.rootH h c / 2 ^ j)) :
    Boundary.NearBdry κ (gshift π l h) j (zN π l h c v p) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  apply nearBdry_of_mid _ _ j 1
  rw [cellAt_eq π l h c v j p hW hH] at hy
  simp only [] at hy
  unfold Boundary.cellIdx at hy
  rw [zN_sub_gshift_y π l h c v p hH] at hy ⊢
  set t := (π.sy c p - π.rootY l h c v) / π.rootH h c with ht
  have e : π.sy c p - (π.rootY l h c v + ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) * (π.rootH h c / 2 ^ j)) =
      π.rootH h c * (t - ((⌊t * 2 ^ j⌋ : ℝ) + 1 / 2) / 2 ^ j) := by
    rw [ht]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hH] at hy
  rw [show κ * (π.rootH h c / 2 ^ j) = π.rootH h c * (κ / 2 ^ j) by ring] at hy
  exact le_of_mul_le_mul_left hy hH

open Classical in
omit [DecidableEq C] in
theorem nearBdry_of_nearMid (π : Proc N Φ C) (l : ℕ) (h : C × List (SegRec N)) (c : C) (v : ℤ)
    (j : ℕ) (p : Fin N) (hW : 0 < rootW h) (hH : 0 < π.rootH h c)
    (hf : π.farX l h c v j p = false ∨ π.farY l h c v j p = false) :
    Boundary.NearBdry π.κ (gshift π l h) j (zN π l h c v p) := by
  rcases hf with hx | hy
  · unfold Proc.farX at hx
    rw [decide_eq_false_iff_not] at hx
    exact nearBdry_of_xcell π l h c v j p hW hH (not_lt.1 hx)
  · unfold Proc.farY at hy
    rw [decide_eq_false_iff_not] at hy
    exact nearBdry_of_ycell π l h c v j p hW hH (not_lt.1 hy)
end Construction

end Choices
end Halving
