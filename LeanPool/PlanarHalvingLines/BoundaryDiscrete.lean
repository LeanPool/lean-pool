/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Boundary

/-! # Discrete shifts that avoid grid boundaries -/

@[expose] public section

namespace Halving

open Finset

/-- The dshift given by `fun c => ω₀ c + (a c : ℝ) / 2 ^ J`. -/
noncomputable def dshift {k : ℕ} (ω₀ : Fin k → ℝ) (J : ℕ) (a : Fin k → Fin (2 ^ J)) :
    Fin k → ℝ :=
  fun c => ω₀ c + (a c : ℝ) / 2 ^ J

namespace BoundEq32D

open Boundary

variable {k : ℕ}

lemma dshift_grid (ω₀ : Fin k → ℝ) {J ℓ : ℕ} (hℓ : ℓ ≤ J) (a : Fin k → Fin (2 ^ J)) (c : Fin k)
    (n : ℤ) :
    dshift ω₀ J a c + n / 2 ^ ℓ =
      ω₀ c + (((((a c : ℕ) : ℤ) + n * 2 ^ (J - ℓ) : ℤ)) : ℝ) / 2 ^ J := by
  have hJ : (2 : ℝ) ^ J = 2 ^ ℓ * 2 ^ (J - ℓ) := by
    rw [← pow_add, Nat.add_sub_cancel' hℓ]
  unfold dshift
  push_cast
  rw [hJ]
  field_simp
  ring

lemma avoid_level (ω₀ z : Fin k → ℝ) {J ℓ : ℕ} (hℓ : ℓ ≤ J)
    (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) (a : Fin k → Fin (2 ^ J)) :
    ∀ c (n : ℤ), z c ≠ dshift ω₀ J a c + n / 2 ^ ℓ := by
  intro c n
  rw [dshift_grid ω₀ hℓ a c n]
  exact hz c _

lemma exists_sep_lvl {ω z : Fin k → ℝ} {i : ℕ} (hω : ∀ c (n : ℤ), z c ≠ ω c + n / 2 ^ i) :
    ∃ m : ℕ, ∀ c (n : ℤ), 1 / (2 : ℝ) ^ m < |z c - (ω c + n / 2 ^ i)| := by
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have hc : ∀ c, ∃ m : ℕ, ∀ n : ℤ, (1 / 2 : ℝ) ^ m < |z c - (ω c + n / 2 ^ i)| := by
    intro c
    obtain ⟨hlo, hhi⟩ := lo_le_and_lt ω z i c
    have hlo' : lo ω i z c = ω c + (cellIdx ω i z c : ℝ) / 2 ^ i := rfl
    have e1 : 0 < z c - lo ω i z c := by
      rcases hlo.lt_or_eq with h | h
      · linarith
      · exact absurd (h.symm.trans hlo') (hω c _)
    have e2 : 0 < lo ω i z c + 1 / 2 ^ i - z c := by linarith
    have hd : 0 < min (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c) := lt_min e1 e2
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, fun n => lt_of_lt_of_le hm ?_⟩
    have hm1 := min_le_left (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c)
    have hm2 := min_le_right (z c - lo ω i z c) (lo ω i z c + 1 / 2 ^ i - z c)
    rcases le_or_gt n (cellIdx ω i z c) with hn | hn
    · have : (n : ℝ) / 2 ^ i ≤ (cellIdx ω i z c : ℝ) / 2 ^ i :=
        div_le_div_of_nonneg_right (by exact_mod_cast hn) hp.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hn' : (cellIdx ω i z c : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have : ((cellIdx ω i z c : ℝ) + 1) / 2 ^ i ≤ n / 2 ^ i :=
        div_le_div_of_nonneg_right hn' hp.le
      rw [add_div] at this
      rw [abs_of_neg (by linarith)]
      linarith
  choose m hm using hc
  refine ⟨Finset.univ.sup m, fun c n => lt_of_le_of_lt ?_ (hm c n)⟩
  rw [← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup (Finset.mem_univ c))

open Classical in
/-- The indicator given by `if ω ∈ S then 1 else 0`. -/
noncomputable def ind (S : Set (Fin k → ℝ)) (ω : Fin k → ℝ) : ℝ := if ω ∈ S then 1 else 0

lemma ind_nonneg (S : Set (Fin k → ℝ)) (ω : Fin k → ℝ) : 0 ≤ ind S ω := by
  unfold ind; split_ifs <;> norm_num
lemma ind_of_mem {S : Set (Fin k → ℝ)} {ω : Fin k → ℝ} (h : ω ∈ S) : ind S ω = 1 := by
  unfold ind; rw [ite_eq_left h]
lemma ind_of_not_mem {S : Set (Fin k → ℝ)} {ω : Fin k → ℝ} (h : ω ∉ S) : ind S ω = 0 := by
  unfold ind; rw [ite_eq_right h]

lemma ind_mono {S T : Set (Fin k → ℝ)} (h : S ⊆ T) (ω : Fin k → ℝ) : ind S ω ≤ ind T ω := by
  by_cases hS : ω ∈ S
  · rw [ind_of_mem hS, ind_of_mem (h hS)]
  · rw [ind_of_not_mem hS]; exact ind_nonneg T ω

lemma term_le_sum {σ : Set (Fin k → ℝ) → ℝ} {ε κ : ℝ} {z : Fin k → ℝ}
    (f : (Fin k → ℝ) → ℕ → ℝ)
    (hnear : ∀ ω j, 0 < f ω j → NearGrid ω z (j + 1) (κ / 2 ^ j))
    (hdrop : ∀ ω j ρ, 0 < ρ → Boundary.box z ρ ⊆ cell ω (j + 1) z → 0 < f ω j →
      f ω j ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z ρ))
    (hσ : Monotone σ) (hε : 0 < ε) {ω : Fin k → ℝ} {j : ℕ}
    (hω : ∀ c (n : ℤ), z c ≠ ω c + n / 2 ^ (j + 1)) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → f ω j ≤ ∑ i ∈ range M,
      (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) ω else 0) := by
  classical
  have hterm : ∀ i, 0 ≤ (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) ω else 0) :=
    fun i => by
      split_ifs
      · exact mul_nonneg (drop_nonneg hσ hε z i) (ind_nonneg _ _)
      · exact le_rfl
  rcases le_or_gt (f ω j) 0 with hf | hf
  · exact ⟨0, fun M _ => hf.trans (Finset.sum_nonneg fun i _ => hterm i)⟩
  have H : ∃ l : ℕ, ∀ c (n : ℤ),
      1 / (2 : ℝ) ^ (j + l + 1) < |z c - (ω c + n / 2 ^ (j + 1))| := by
    obtain ⟨m, hm⟩ := exists_sep_lvl hω
    exact ⟨m, fun c n => lt_of_le_of_lt
      (one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega)) (hm c n)⟩
  have hlspec := Nat.find_spec H
  have hρ : (0 : ℝ) < 1 / 2 ^ (j + Nat.find H + 1) := by positivity
  have hfb := hdrop ω j _ hρ (box_subset_cell hlspec) hf
  have hsum := sum_drop σ ε z j (Nat.find H + 1)
  rw [← add_assoc] at hsum
  refine ⟨j + Nat.find H + 1, fun M hM => ?_⟩
  calc f ω j ≤ ∑ i ∈ Finset.Ico j (j + Nat.find H + 1), Boundary.drop σ ε z i :=
        hfb.trans hsum.symm.le
    _ = ∑ i ∈ Finset.Ico j (j + Nat.find H + 1),
          (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) ω else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hmem : ω ∈ Ev κ z j i := by
          refine ⟨hnear ω j hf, ?_⟩
          rcases eq_or_lt_of_le hi.1 with h | h
          · exact Or.inl h.symm
          · right
            have hl1 : Nat.find H - 1 < Nat.find H := by omega
            have := Nat.find_min H hl1
            push Not at this
            obtain ⟨c, n, hcn⟩ := this
            exact ⟨c, n, hcn.trans
              (one_div_pow_le_one_div_pow_of_le (by norm_num) (by omega))⟩
        rw [ite_eq_left hi.1, ind_of_mem hmem, mul_one]
    _ ≤ ∑ i ∈ range M, (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) ω else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hterm i
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega

/-- The existence condition `∃ n : ℤ, |x - ((s : ℝ) / 2 ^ J + n / 2 ^ ℓ)| ≤ r`. -/
def NearRes (x r : ℝ) (J ℓ : ℕ) (s : ℕ) : Prop :=
  ∃ n : ℤ, |x - ((s : ℝ) / 2 ^ J + n / 2 ^ ℓ)| ≤ r

open Classical in
lemma count_one_dim {J ℓ : ℕ} (hℓ : ℓ ≤ J) (x r : ℝ) (hr : 0 ≤ r) :
    (∑ b : Fin (2 ^ J), if NearRes x r J ℓ b then (1 : ℝ) else 0) ≤
      2 ^ ℓ * (2 * r * 2 ^ J + 1) := by
  classical
  have hNP : 2 ^ ℓ * 2 ^ (J - ℓ) = 2 ^ J := by rw [← pow_add, Nat.add_sub_cancel' hℓ]
  have hNPr : (2 : ℝ) ^ J = 2 ^ ℓ * 2 ^ (J - ℓ) := by rw [← pow_add, Nat.add_sub_cancel' hℓ]
  have hpos : (0 : ℝ) < 2 ^ J := by positivity
  let e : Fin (2 ^ ℓ) × Fin (2 ^ (J - ℓ)) ≃ Fin (2 ^ J) := finProdFinEquiv.trans (finCongr hNP)
  have he : ∀ (q : Fin (2 ^ ℓ)) (s : Fin (2 ^ (J - ℓ))),
      ((e (q, s) : Fin (2 ^ J)) : ℕ) = s + 2 ^ (J - ℓ) * q := fun q s => rfl
  have hcond : ∀ (q : Fin (2 ^ ℓ)) (s : Fin (2 ^ (J - ℓ))),
      NearRes x r J ℓ (e (q, s)) ↔ NearRes x r J ℓ s := by
    intro q s
    have key : ∀ n : ℤ, ((((e (q, s) : Fin (2 ^ J)) : ℕ) : ℝ) / 2 ^ J + n / 2 ^ ℓ) =
        ((s : ℕ) : ℝ) / 2 ^ J + ((n + ((q : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ ℓ := by
      intro n
      rw [he, hNPr]
      push_cast
      field_simp
      ring
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + ((q : ℕ) : ℤ), by rw [← key]; exact hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨n - ((q : ℕ) : ℤ), ?_⟩
      rw [key]
      simpa using hn
  have h1 : (∑ b : Fin (2 ^ J), if NearRes x r J ℓ b then (1 : ℝ) else 0) =
      2 ^ ℓ * ∑ s : Fin (2 ^ (J - ℓ)), if NearRes x r J ℓ s then (1 : ℝ) else 0 := by
    calc (∑ b : Fin (2 ^ J), if NearRes x r J ℓ b then (1 : ℝ) else 0)
        = ∑ qs : Fin (2 ^ ℓ) × Fin (2 ^ (J - ℓ)),
            if NearRes x r J ℓ (e qs) then (1 : ℝ) else 0 :=
          (Equiv.sum_comp e (fun b => if NearRes x r J ℓ b then (1 : ℝ) else 0)).symm
      _ = ∑ _q : Fin (2 ^ ℓ), ∑ s : Fin (2 ^ (J - ℓ)),
            if NearRes x r J ℓ s then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
            if_congr (hcond q s) rfl rfl
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h2 : (∑ s : Fin (2 ^ (J - ℓ)), if NearRes x r J ℓ s then (1 : ℝ) else 0) ≤
      2 * r * 2 ^ J + 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => if NearRes x r J ℓ s then (1 : ℝ) else 0),
      Finset.sum_boole]
    have hsub : (range (2 ^ (J - ℓ))).filter (fun s => NearRes x r J ℓ s) ⊆
        (Icc ⌈(x - r) * 2 ^ J⌉ ⌊(x + r) * 2 ^ J⌋).image
          (fun m : ℤ => (m % ((2 ^ (J - ℓ) : ℕ) : ℤ)).toNat) := by
      intro s hs
      rw [mem_filter, mem_range] at hs
      obtain ⟨hsP, n, hn⟩ := hs
      rw [mem_image]
      refine ⟨(s : ℤ) + n * ((2 ^ (J - ℓ) : ℕ) : ℤ), ?_, ?_⟩
      · have hm : ((((s : ℤ) + n * ((2 ^ (J - ℓ) : ℕ) : ℤ) : ℤ)) : ℝ) =
            ((s : ℝ) / 2 ^ J + n / 2 ^ ℓ) * 2 ^ J := by
          rw [hNPr]
          push_cast
          field_simp
        rw [abs_le] at hn
        rw [mem_Icc, Int.ceil_le, Int.le_floor, hm]
        constructor
        · exact mul_le_mul_of_nonneg_right (by linarith [hn.2]) hpos.le
        · exact mul_le_mul_of_nonneg_right (by linarith [hn.1]) hpos.le
      · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hsP)]
        simp
    refine le_trans (Nat.cast_le.2 ((card_le_card hsub).trans card_image_le)) ?_
    rw [Int.card_Icc]
    have h1 : ((⌊(x + r) * 2 ^ J⌋ : ℤ) : ℝ) ≤ (x + r) * 2 ^ J := Int.floor_le _
    have h2 : (x - r) * 2 ^ J ≤ ((⌈(x - r) * 2 ^ J⌉ : ℤ) : ℝ) := Int.le_ceil _
    rcases le_total 0 (⌊(x + r) * 2 ^ J⌋ + 1 - ⌈(x - r) * 2 ^ J⌉) with h | h
    · have e : (((⌊(x + r) * 2 ^ J⌋ + 1 - ⌈(x - r) * 2 ^ J⌉).toNat : ℕ) : ℝ) =
          ((⌊(x + r) * 2 ^ J⌋ + 1 - ⌈(x - r) * 2 ^ J⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      rw [e]
      push_cast
      nlinarith
    · rw [Int.toNat_of_nonpos h]
      have : (0 : ℝ) ≤ 2 * r * 2 ^ J + 1 := by
        have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) hpos.le
        linarith
      simpa using this
  calc (∑ b : Fin (2 ^ J), if NearRes x r J ℓ b then (1 : ℝ) else 0)
      = 2 ^ ℓ * ∑ s : Fin (2 ^ (J - ℓ)), if NearRes x r J ℓ s then (1 : ℝ) else 0 := h1
    _ ≤ 2 ^ ℓ * (2 * r * 2 ^ J + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma sum_eval (N : ℕ) (c : Fin k) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ g : Fin N → ℝ, ∑ a : Fin k → Fin N, g (a c) = T * ∑ b, g b := by
  refine ⟨((Finset.univ : Finset ({j // j ≠ c} → Fin N)).card : ℝ), Nat.cast_nonneg _,
    fun g => ?_⟩
  calc ∑ a : Fin k → Fin N, g (a c)
      = ∑ p : Fin N × ({j // j ≠ c} → Fin N), g p.1 :=
        Fintype.sum_equiv (Equiv.funSplitAt c (Fin N)) _ _ (fun a => rfl)
    _ = ∑ b : Fin N, ∑ _rest : {j // j ≠ c} → Fin N, g b := Fintype.sum_prod_type _
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
lemma count_near {J ℓ : ℕ} (hℓ : ℓ ≤ J) (ω₀ z : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ a : Fin k → Fin (2 ^ J), ind {ω | NearGrid ω z ℓ r} (dshift ω₀ J a)) ≤
      (2 ^ J) ^ k * (k * (2 * 2 ^ ℓ * r + 2 ^ ℓ / 2 ^ J)) := by
  classical
  have hpos : (0 : ℝ) < 2 ^ J := by positivity
  have hc : ∀ c : Fin k, (∑ a : Fin k → Fin (2 ^ J),
      if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0) ≤
      (2 ^ J) ^ k * (2 * 2 ^ ℓ * r + 2 ^ ℓ / 2 ^ J) := by
    intro c
    obtain ⟨T, hT0, hT⟩ := sum_eval (k := k) (2 ^ J) c
    have hcard := hT (fun _ => (1 : ℝ))
    have hL : ∑ _a : Fin k → Fin (2 ^ J), (1 : ℝ) = ((2 : ℝ) ^ J) ^ k := by simp
    have hR : ∑ _b : Fin (2 ^ J), (1 : ℝ) = (2 : ℝ) ^ J := by simp
    rw [hL, hR] at hcard
    rw [hT (fun b => if NearRes (z c - ω₀ c) r J ℓ b then (1 : ℝ) else 0)]
    have h1 := count_one_dim hℓ (z c - ω₀ c) r hr
    calc T * (∑ b : Fin (2 ^ J), if NearRes (z c - ω₀ c) r J ℓ b then (1 : ℝ) else 0)
        ≤ T * (2 ^ ℓ * (2 * r * 2 ^ J + 1)) := mul_le_mul_of_nonneg_left h1 hT0
      _ = (T * 2 ^ J) * (2 * 2 ^ ℓ * r + 2 ^ ℓ / 2 ^ J) := by
          field_simp
      _ = _ := by rw [hcard]
  have hnn : ∀ (a : Fin k → Fin (2 ^ J)) (c : Fin k),
      (0 : ℝ) ≤ if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0 :=
    fun a c => by split_ifs <;> norm_num
  have hpt : ∀ a : Fin k → Fin (2 ^ J), ind {ω | NearGrid ω z ℓ r} (dshift ω₀ J a) ≤
      ∑ c, if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0 := by
    intro a
    by_cases h : dshift ω₀ J a ∈ {ω | NearGrid ω z ℓ r}
    · rw [ind_of_mem h]
      obtain ⟨c, n, hn⟩ := h
      have hc1 : (if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0) = 1 := by
        refine ite_eq_left ⟨n, ?_⟩
        have e : z c - ω₀ c - (((a c : ℕ) : ℝ) / 2 ^ J + n / 2 ^ ℓ) =
            z c - (dshift ω₀ J a c + n / 2 ^ ℓ) := by
          unfold dshift
          ring
        rw [e]
        exact hn
      exact hc1.symm.trans_le (Finset.single_le_sum (fun c _ => hnn a c) (Finset.mem_univ c))
    · rw [ind_of_not_mem h]
      exact Finset.sum_nonneg fun c _ => hnn a c
  calc (∑ a : Fin k → Fin (2 ^ J), ind {ω | NearGrid ω z ℓ r} (dshift ω₀ J a))
      ≤ ∑ a : Fin k → Fin (2 ^ J), ∑ c, if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ∑ c, ∑ a : Fin k → Fin (2 ^ J),
          if NearRes (z c - ω₀ c) r J ℓ (a c) then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _c : Fin k, (2 ^ J) ^ k * (2 * 2 ^ ℓ * r + 2 ^ ℓ / 2 ^ J) :=
        Finset.sum_le_sum fun c _ => hc c
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma count_Ev {J : ℕ} (ω₀ z : Fin k → ℝ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {j i : ℕ}
    (hjJ : j + 1 ≤ J) (hji : j ≤ i) :
    (∑ a : Fin k → Fin (2 ^ J), ind (Ev κ z j i) (dshift ω₀ J a)) ≤
      (2 ^ J) ^ k * (4 * k * min κ (1 / 2 ^ (i - j)) + 2 * k * 2 ^ j / 2 ^ J) := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : (∑ a : Fin k → Fin (2 ^ J), ind (Ev κ z j i) (dshift ω₀ J a)) ≤
      (2 ^ J) ^ k * (4 * k * κ + 2 * k * 2 ^ j / 2 ^ J) := by
    refine (Finset.sum_le_sum fun a _ =>
      ind_mono (S := Ev κ z j i) (T := {ω | NearGrid ω z (j + 1) (κ / 2 ^ j)})
        (fun _ hω => hω.1) _).trans ?_
    refine (count_near (r := κ / 2 ^ j) hjJ ω₀ z (div_nonneg hκ0.le hp.le)).trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [pow_zero, div_one, min_eq_left hκ1]
    exact h1
  have h2 : (∑ a : Fin k → Fin (2 ^ J), ind (Ev κ z j (j + d)) (dshift ω₀ J a)) ≤
      (2 ^ J) ^ k * (4 * k * (1 / 2 ^ d) + 2 * k * 2 ^ j / 2 ^ J) := by
    refine (Finset.sum_le_sum fun a _ =>
      ind_mono (T := {ω | NearGrid ω z (j + 1) (1 / 2 ^ (j + d))}) (fun ω hω => ?_) _).trans ?_
    · rcases hω.2 with h | h
      · omega
      · exact h
    refine (count_near (r := 1 / 2 ^ (j + d)) hjJ ω₀ z (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ, pow_add]
    field_simp
    ring
  rcases le_total κ (1 / 2 ^ d) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

lemma sum_min_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (n : ℕ) :
    ∑ l ∈ range n, min κ (1 / 2 ^ l) ≤ 3 * κ * (1 + Real.logb 2 (1 / κ)) := by
  have hw0 : ∀ l : ℕ, 0 ≤ min κ (1 / 2 ^ l) := fun l => le_min hκ0.le (by positivity)
  have hS0 : 0 ≤ 3 * κ * (1 + Real.logb 2 (1 / κ)) := by
    have : 0 ≤ Real.logb 2 (1 / κ) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
    have : 0 ≤ 1 + Real.logb 2 (1 / κ) := by linarith
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hS0, ENNReal.ofReal_sum_of_nonneg fun l _ => hw0 l]
  exact (sum_le_tsum _).trans (tsum_min_le hκ0 hκ1)

lemma G1_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (d : ℕ → ℝ) (hd0 : ∀ i, 0 ≤ d i) {L : ℝ}
    (hdL : ∀ M, ∑ i ∈ range M, d i ≤ L) (J' M : ℕ) :
    ∑ j ∈ range J', ∑ i ∈ range M, (if j ≤ i then d i * min κ (1 / 2 ^ (i - j)) else 0) ≤
      3 * κ * (1 + Real.logb 2 (1 / κ)) * L := by
  have hw0 : ∀ l : ℕ, 0 ≤ min κ (1 / 2 ^ l) := fun l => le_min hκ0.le (by positivity)
  have hS0 : 0 ≤ 3 * κ * (1 + Real.logb 2 (1 / κ)) := by
    have : 0 ≤ Real.logb 2 (1 / κ) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
    have : 0 ≤ 1 + Real.logb 2 (1 / κ) := by linarith
    positivity
  have hinner : ∀ i, ∑ j ∈ range J', (if j ≤ i then min κ (1 / 2 ^ (i - j)) else 0) ≤
      3 * κ * (1 + Real.logb 2 (1 / κ)) := by
    intro i
    calc ∑ j ∈ range J', (if j ≤ i then min κ (1 / 2 ^ (i - j)) else 0)
        = ∑ j ∈ (range J').filter (fun j => j ≤ i), min κ (1 / 2 ^ (i - j)) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ range (i + 1), min κ (1 / 2 ^ (i - j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hw0 _
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_range]
          omega
      _ = ∑ l ∈ range (i + 1), min κ (1 / 2 ^ l) := by
          have := Finset.sum_range_reflect (fun l => min κ (1 / (2 : ℝ) ^ l)) (i + 1)
          simp only [Nat.add_sub_cancel] at this
          exact this
      _ ≤ _ := sum_min_le hκ0 hκ1 (i + 1)
  calc ∑ j ∈ range J', ∑ i ∈ range M, (if j ≤ i then d i * min κ (1 / 2 ^ (i - j)) else 0)
      = ∑ i ∈ range M, ∑ j ∈ range J', (if j ≤ i then d i * min κ (1 / 2 ^ (i - j)) else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ range M, d i * ∑ j ∈ range J', (if j ≤ i then min κ (1 / 2 ^ (i - j)) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_ite, mul_zero]
    _ ≤ ∑ i ∈ range M, d i * (3 * κ * (1 + Real.logb 2 (1 / κ))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinner i) (hd0 i)
    _ = (∑ i ∈ range M, d i) * (3 * κ * (1 + Real.logb 2 (1 / κ))) := by rw [Finset.sum_mul]
    _ ≤ L * (3 * κ * (1 + Real.logb 2 (1 / κ))) := mul_le_mul_of_nonneg_right (hdL M) hS0
    _ = _ := by ring

lemma G2_le (d : ℕ → ℝ) (hd0 : ∀ i, 0 ≤ d i) {L : ℝ} (hdL : ∀ M, ∑ i ∈ range M, d i ≤ L)
    (hL : 0 ≤ L) (J' M : ℕ) :
    ∑ j ∈ range J', ∑ i ∈ range M, (if j ≤ i then (2 : ℝ) ^ j * d i else 0) ≤ 2 ^ J' * L := by
  calc ∑ j ∈ range J', ∑ i ∈ range M, (if j ≤ i then (2 : ℝ) ^ j * d i else 0)
      ≤ ∑ j ∈ range J', (2 : ℝ) ^ j * L := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc ∑ i ∈ range M, (if j ≤ i then (2 : ℝ) ^ j * d i else 0)
            ≤ ∑ i ∈ range M, (2 : ℝ) ^ j * d i := Finset.sum_le_sum fun i _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (by positivity) (hd0 i)
          _ = 2 ^ j * ∑ i ∈ range M, d i := by rw [Finset.mul_sum]
          _ ≤ 2 ^ j * L := mul_le_mul_of_nonneg_left (hdL M) (by positivity)
    _ = (∑ j ∈ range J', (2 : ℝ) ^ j) * L := by rw [Finset.sum_mul]
    _ = (2 ^ J' - 1) * L := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    _ ≤ 2 ^ J' * L := by nlinarith

theorem core_disc {σ : Set (Fin k → ℝ) → ℝ} {ε : ℝ} (hσ : Monotone σ) (hσ1 : σ Set.univ ≤ 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ω₀ z : Fin k → ℝ)
    {J J' : ℕ} (hJ : J' ≤ J) (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J)
    (f : (Fin k → ℝ) → ℕ → ℝ)
    (hnear : ∀ ω j, 0 < f ω j → NearGrid ω z (j + 1) (κ / 2 ^ j))
    (hdrop : ∀ ω j ρ, 0 < ρ → Boundary.box z ρ ⊆ cell ω (j + 1) z → 0 < f ω j →
      f ω j ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) - Real.logb 2 (Mb σ ε z ρ)) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', f (dshift ω₀ J a) j) / (2 ^ J) ^ k ≤
      12 * k * κ * (1 + Real.logb 2 (1 / κ)) * (-Real.logb 2 ε) +
        2 * k * (-Real.logb 2 ε) * 2 ^ J' / 2 ^ J := by
  have hd0 : ∀ i, 0 ≤ Boundary.drop σ ε z i := fun i => drop_nonneg hσ hε0 z i
  have hL0 : 0 ≤ -Real.logb 2 ε := by
    have := Real.logb_nonpos (b := 2) (by norm_num) hε0.le hε1
    linarith
  have hdL : ∀ M, ∑ i ∈ range M, Boundary.drop σ ε z i ≤ -Real.logb 2 ε := by
    intro M
    have h := sum_drop σ ε z 0 M
    rw [zero_add, ← Finset.range_eq_Ico] at h
    rw [h]
    have h1 : Real.logb 2 (Mb σ ε z (1 / 2 ^ 0)) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (Mb_pos hε0 z _).le
        (max_le ((hσ (Set.subset_univ _)).trans hσ1) hε1)
    have h2 : Real.logb 2 ε ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ M)) :=
      Real.logb_le_logb_of_le (by norm_num) hε0 (le_max_right _ _)
    linarith
  have hpt : ∀ (a : Fin k → Fin (2 ^ J)) (j : ℕ), ∃ M₀ : ℕ, j < J' → ∀ M, M₀ ≤ M →
      f (dshift ω₀ J a) j ≤ ∑ i ∈ range M,
        (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) (dshift ω₀ J a) else 0) := by
    intro a j
    by_cases hj : j < J'
    · obtain ⟨M₀, h⟩ := term_le_sum (j := j) f hnear hdrop hσ hε0
        (avoid_level (ℓ := j + 1) ω₀ z (by omega) hz a)
      exact ⟨M₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  obtain ⟨M, hfle⟩ : ∃ M : ℕ, ∀ a : Fin k → Fin (2 ^ J), ∀ j ∈ range J',
      f (dshift ω₀ J a) j ≤ ∑ i ∈ range M,
        (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) (dshift ω₀ J a) else 0) := by
    choose M₀ hM₀ using hpt
    refine ⟨Finset.univ.sup fun a => (range J').sup (M₀ a), fun a j hj => ?_⟩
    exact hM₀ a j (mem_range.1 hj) _ ((Finset.le_sup (f := M₀ a) hj).trans
      (Finset.le_sup (f := fun a => (range J').sup (M₀ a)) (mem_univ a)))
  have main : ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', f (dshift ω₀ J a) j ≤
      (2 ^ J) ^ k * (12 * k * κ * (1 + Real.logb 2 (1 / κ)) * (-Real.logb 2 ε) +
        2 * k * (-Real.logb 2 ε) * 2 ^ J' / 2 ^ J) := by
    calc ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', f (dshift ω₀ J a) j
        ≤ ∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J', ∑ i ∈ range M,
            (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) (dshift ω₀ J a) else 0) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j hj => hfle a j hj
      _ = ∑ j ∈ range J', ∑ a : Fin k → Fin (2 ^ J), ∑ i ∈ range M,
            (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) (dshift ω₀ J a) else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ range J', ∑ i ∈ range M, ∑ a : Fin k → Fin (2 ^ J),
            (if j ≤ i then Boundary.drop σ ε z i * ind (Ev κ z j i) (dshift ω₀ J a) else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j ∈ range J', ∑ i ∈ range M, (if j ≤ i then Boundary.drop σ ε z i *
            ∑ a : Fin k → Fin (2 ^ J), ind (Ev κ z j i) (dshift ω₀ J a) else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ ≤ ∑ j ∈ range J', ∑ i ∈ range M,
            ((2 ^ J) ^ k * (4 * k) *
                (if j ≤ i then Boundary.drop σ ε z i * min κ (1 / 2 ^ (i - j)) else 0) +
              (2 ^ J) ^ k * (2 * k / 2 ^ J) *
                (if j ≤ i then (2 : ℝ) ^ j * Boundary.drop σ ε z i else 0)) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => ?_
          have hjJ : j + 1 ≤ J := by
            rw [mem_range] at hj
            omega
          split_ifs with h
          · have hc := count_Ev ω₀ z hκ0 hκ1 hjJ h
            calc Boundary.drop σ ε z i * ∑ a : Fin k → Fin (2 ^ J), ind (Ev κ z j i) (dshift ω₀ J a)
                ≤ Boundary.drop σ ε z i * ((2 ^ J) ^ k * (4 * k * min κ (1 / 2 ^ (i - j)) +
                    2 * k * 2 ^ j / 2 ^ J)) := mul_le_mul_of_nonneg_left hc (hd0 i)
              _ = _ := by ring
          · simp
      _ = (2 ^ J) ^ k * (4 * k) * ∑ j ∈ range J', ∑ i ∈ range M,
              (if j ≤ i then Boundary.drop σ ε z i * min κ (1 / 2 ^ (i - j)) else 0) +
            (2 ^ J) ^ k * (2 * k / 2 ^ J) * ∑ j ∈ range J', ∑ i ∈ range M,
              (if j ≤ i then (2 : ℝ) ^ j * Boundary.drop σ ε z i else 0) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (2 ^ J) ^ k * (4 * k) * (3 * κ * (1 + Real.logb 2 (1 / κ)) * (-Real.logb 2 ε)) +
            (2 ^ J) ^ k * (2 * k / 2 ^ J) * (2 ^ J' * (-Real.logb 2 ε)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (G1_le hκ0 hκ1 _ hd0 hdL J' M) (by positivity))
            (mul_le_mul_of_nonneg_left (G2_le _ hd0 hdL hL0 J' M) (by positivity))
      _ = _ := by ring
  have hpos : (0 : ℝ) < (2 ^ J) ^ k := by positivity
  rw [div_le_iff₀ hpos]
  exact main.trans (le_of_eq (mul_comm _ _))

theorem eq3_2_disc_aux (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ1 : σ Set.univ ≤ 1)
    {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ω₀ z : Fin k → ℝ) {J J' : ℕ} (hJ : J' ≤ J)
    (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
        Boundary.countedTrunc σ C D κ (dshift ω₀ J a) z j) / (2 ^ J) ^ k ≤
      36 * k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D) +
        8 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ J := by
  set ε : ℝ := (2 : ℝ) ^ (-((1 + C) * D)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hlogε : Real.logb 2 ε = -((1 + C) * D) := Real.logb_rpow (by norm_num) (by norm_num)
  have hlogD : Real.logb 2 ((2 : ℝ) ^ (-D)) = -D := Real.logb_rpow (by norm_num) (by norm_num)
  have key := core_disc (σ := σ) (ε := ε) hσm hσ1 hκ0 hκ1 hε0 hε1 ω₀ z hJ hz
    (fun ω j => countedTrunc σ C D κ ω z j) ?_ ?_
  · rw [hlogε, neg_neg] at key
    refine key.trans ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlg : 0 ≤ 1 + Real.logb 2 (1 / κ) := by
      have : 0 ≤ Real.logb 2 (1 / κ) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
      linarith
    have hCD : 0 ≤ (1 + C) * D := mul_nonneg (by linarith) hD
    have hX : 0 ≤ k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D) :=
      mul_nonneg (mul_nonneg (mul_nonneg hk hκ0.le) hlg) hCD
    have hY : 0 ≤ k * ((1 + C) * D) * 2 ^ J' / 2 ^ J :=
      div_nonneg (mul_nonneg (mul_nonneg hk hCD) (by positivity)) (by positivity)
    have e1 : 12 * k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D) =
        12 * (k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D)) := by ring
    have e2 : 36 * k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D) =
        36 * (k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D)) := by ring
    have e3 : 2 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ J =
        2 * (k * ((1 + C) * D) * 2 ^ J' / 2 ^ J) := by ring
    have e4 : 8 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ J =
        8 * (k * ((1 + C) * D) * 2 ^ J' / 2 ^ J) := by ring
    rw [e1, e2, e3, e4]
    linarith
  · intro ω j hpos
    simp only [countedTrunc] at hpos
    split_ifs at hpos with h
    · exact nearGrid_of_nearBdry h.2
    · exact absurd hpos (lt_irrefl 0)
  · intro ω j ρ hρ hbox hpos
    simp only [countedTrunc] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · obtain ⟨ha, -⟩ := h
      have hs : σ (Boundary.box z ρ) ≤ σ (cell ω (j + 1) z) := hσm hbox
      have hA : σ (cell ω j z) ≤ Mb σ ε z (1 / 2 ^ j) :=
        (hσm (cell_subset_box ω z j)).trans (le_max_left _ _)
      have ha0 : 0 < σ (cell ω j z) := lt_of_lt_of_le (by positivity) ha
      have hlogA : Real.logb 2 (σ (cell ω j z)) ≤ Real.logb 2 (Mb σ ε z (1 / 2 ^ j)) :=
        Real.logb_le_logb_of_le (by norm_num) ha0 hA
      have hlog2D : -D ≤ Real.logb 2 (σ (cell ω j z)) := by
        rw [← hlogD]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) ha
      unfold truncInfo
      by_cases hbε : σ (cell ω (j + 1) z) < ε
      · have hMρ : Mb σ ε z ρ = ε := max_eq_right (hs.trans hbε.le)
        rw [hMρ, hlogε]
        have : (if σ (cell ω (j + 1) z) = 0 then C * D
            else min (Real.logb 2 (σ (cell ω j z) / σ (cell ω (j + 1) z))) (C * D)) ≤ C * D := by
          split_ifs
          · exact le_rfl
          · exact min_le_right _ _
        nlinarith
      · push Not at hbε
        have hb0 : 0 < σ (cell ω (j + 1) z) := lt_of_lt_of_le hε0 hbε
        have hMρ : Mb σ ε z ρ ≤ σ (cell ω (j + 1) z) := max_le hs hbε
        rw [ite_eq_right hb0.ne']
        refine (min_le_left _ _).trans ?_
        rw [Real.logb_div ha0.ne' hb0.ne']
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε0 z ρ) hMρ
        linarith
    · exact absurd hpos (lt_irrefl 0)

theorem eq3_2_untrunc_disc_aux (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ)
    (hσ1 : σ Set.univ ≤ 1) {κ D₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (ω₀ z : Fin k → ℝ) (hzD : (2 : ℝ) ^ (-D₀) ≤ σ {z}) {J J' : ℕ} (hJ : J' ≤ J)
    (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
        Boundary.countedFull σ κ (dshift ω₀ J a) z j) / (2 ^ J) ^ k ≤
      36 * k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ + 8 * k * D₀ * 2 ^ J' / 2 ^ J := by
  set ε : ℝ := (2 : ℝ) ^ (-D₀) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := hzD.trans ((hσm (Set.subset_univ _)).trans hσ1)
  have hlogε : Real.logb 2 ε = -D₀ := Real.logb_rpow (by norm_num) (by norm_num)
  have hD₀ : 0 ≤ D₀ := by
    have := Real.logb_nonpos (b := 2) (by norm_num) hε0.le hε1
    linarith
  have key := core_disc (σ := σ) (ε := ε) hσm hσ1 hκ0 hκ1 hε0 hε1 ω₀ z hJ hz
    (fun ω j => countedFull σ κ ω z j) ?_ ?_
  · rw [hlogε, neg_neg] at key
    refine key.trans ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlg : 0 ≤ 1 + Real.logb 2 (1 / κ) := by
      have : 0 ≤ Real.logb 2 (1 / κ) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hκ0]; linarith)
      linarith
    have hX : 0 ≤ k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg hk hκ0.le) hlg) hD₀
    have hY : 0 ≤ k * D₀ * 2 ^ J' / 2 ^ J :=
      div_nonneg (mul_nonneg (mul_nonneg hk hD₀) (by positivity)) (by positivity)
    have e1 : 12 * k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ =
        12 * (k * κ * (1 + Real.logb 2 (1 / κ)) * D₀) := by ring
    have e2 : 36 * k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ =
        36 * (k * κ * (1 + Real.logb 2 (1 / κ)) * D₀) := by ring
    have e3 : 2 * k * D₀ * 2 ^ J' / 2 ^ J = 2 * (k * D₀ * 2 ^ J' / 2 ^ J) := by ring
    have e4 : 8 * k * D₀ * 2 ^ J' / 2 ^ J = 8 * (k * D₀ * 2 ^ J' / 2 ^ J) := by ring
    rw [e1, e2, e3, e4]
    linarith
  · intro ω j hpos
    simp only [countedFull] at hpos
    split_ifs at hpos with h
    · exact nearGrid_of_nearBdry h
    · exact absurd hpos (lt_irrefl 0)
  · intro ω j ρ hρ hbox hpos
    simp only [countedFull] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · have hs : σ (Boundary.box z ρ) ≤ σ (cell ω (j + 1) z) := hσm hbox
      have hza : σ {z} ≤ σ (cell ω j z) :=
        hσm (Set.singleton_subset_iff.mpr (mem_cell_self ω z j))
      have hzb : σ {z} ≤ σ (cell ω (j + 1) z) :=
        hσm (Set.singleton_subset_iff.mpr (mem_cell_self ω z (j + 1)))
      have ha0 : 0 < σ (cell ω j z) := lt_of_lt_of_le hε0 (hzD.trans hza)
      have hb0 : 0 < σ (cell ω (j + 1) z) := lt_of_lt_of_le hε0 (hzD.trans hzb)
      have hA : σ (cell ω j z) ≤ Mb σ ε z (1 / 2 ^ j) :=
        (hσm (cell_subset_box ω z j)).trans (le_max_left _ _)
      have hMρ : Mb σ ε z ρ ≤ σ (cell ω (j + 1) z) := max_le hs (hzD.trans hzb)
      rw [Real.logb_div ha0.ne' hb0.ne']
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) ha0 hA
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Mb_pos hε0 z ρ) hMρ
      linarith
    · exact absurd hpos (lt_irrefl 0)

end BoundEq32D

theorem eq3_2_disc {k : ℕ} (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ) (hσ1 : σ Set.univ ≤ 1)
    {κ C D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ω₀ z : Fin k → ℝ) {J J' : ℕ} (hJ : J' ≤ J)
    (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
        Boundary.countedTrunc σ C D κ (dshift ω₀ J a) z j) / (2 ^ J) ^ k ≤
      36 * k * κ * (1 + Real.logb 2 (1 / κ)) * ((1 + C) * D) +
        8 * k * ((1 + C) * D) * 2 ^ J' / 2 ^ J := by
  exact BoundEq32D.eq3_2_disc_aux σ hσm hσ1 hκ0 hκ1 hC hD ω₀ z hJ hz

theorem eq3_2_untrunc_disc {k : ℕ} (σ : Set (Fin k → ℝ) → ℝ) (hσm : Monotone σ)
    (hσ1 : σ Set.univ ≤ 1) {κ D₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (ω₀ z : Fin k → ℝ) (hzD : (2 : ℝ) ^ (-D₀) ≤ σ {z}) {J J' : ℕ} (hJ : J' ≤ J)
    (hz : ∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) :
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
        Boundary.countedFull σ κ (dshift ω₀ J a) z j) / (2 ^ J) ^ k ≤
      36 * k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ + 8 * k * D₀ * 2 ^ J' / 2 ^ J := by
  exact BoundEq32D.eq3_2_untrunc_disc_aux σ hσm hσ1 hκ0 hκ1 ω₀ z hzD hJ hz

end Halving
