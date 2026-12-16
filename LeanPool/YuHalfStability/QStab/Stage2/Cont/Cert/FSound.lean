/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.ElemSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Scalar

/-!
# C-B5 certificate: soundness of the `J`-table and of the enclosures `FI`, `FsupI`

Real semantics of the `J`-table interface of `QStab/Stage2/Cont/Cert/Iv.lean` (W4): the table
property
`TabOK t` (every step of `stepOK` holds, as checked by the kernel chunks `JCheck*.lean`), and the
enclosures
`FI t X ∋ F(x)` (`x ∈ X ⊆ [0, 1)`) and `FsupI t ∋ F(1) = J(s₀)`
(`(M)` Lemma 10.3, `(C)` l. 518–529; interface `scratch/cb5/W5_SPEC.lean`).

Mathematics. `e` is continuous, nondecreasing and convex on `[0, s₀]` (`eFun_convexOn`,
`Scalar.lean`), so on
each grid step `[t_k, t_{k+1}]`, `t_k = k/4096`, Hermite–Hadamard gives
`e(m_k)/N ≤ ∫_{t_k}^{t_{k+1}} e ≤ (e(t_k) + e(t_{k+1}))/(2N)` (`integral_eFun_HH`). `stepOK`
certifies
`lo_{k+1} - lo_k ≤ e(m_k)/N` and `hi_{k+1} - hi_k ≥ (e(t_k) + e(t_{k+1}))/(2N)` (`step_real`), hence
by
telescoping `lo_k - lo_j ≤ J(t_k) - J(t_j) ≤ hi_k - hi_j` (`J_table_diff`, `table_diff`). With
`F(x) = F(1) - J(s(x))` (`F_eq_Fsup_sub_J`),
`F(x) = (J(t_K) - J(t_k)) + ∫_{t_K}^{s₀} e - ∫_{t_k}^{s(x)} e`, and the top and partial pieces are
enclosed by
Hermite–Hadamard (`mem_topI`, `mem_pieceI`).

This file contains no `sorry`.
-/

@[expose] public section

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## Real-analysis layer -/

private lemma fs_s0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _

private lemma fs_s0_pow_four : s0 ^ 4 = 1 / 2 := by
  have h1 : s0 ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
  rw [h2, h1, Real.sq_sqrt (by norm_num)]

private lemma fs_eFun_nonneg (s : ℝ) : 0 ≤ eFun s := by unfold eFun; positivity

private lemma fs_sOf_nonneg (x : ℝ) : 0 ≤ sOf x := Real.sqrt_nonneg _

private lemma fs_sOf_le_s0 {x : ℝ} (hx : 0 ≤ x) : sOf x ≤ s0 := by
  unfold sOf s0
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  linarith

private lemma fs_eFun_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    IntervalIntegrable eFun MeasureTheory.volume a b :=
  (eFun_continuousOn.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

/-- Hermite–Hadamard bounds for `e` on `[a, b] ⊆ [0, s₀]` (`(C)` l. 524–525). -/
theorem integral_eFun_HH {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    eFun ((a + b) / 2) * (b - a) ≤ ∫ s in a..b, eFun s ∧
      ∫ s in a..b, eFun s ≤ (eFun a + eFun b) / 2 * (b - a) :=
  hermite_hadamard_subinterval hab
    (eFun_convexOn.subset (Icc_subset_Icc ha hb) (convex_Icc a b))
    (eFun_continuousOn.mono (Icc_subset_Icc ha hb))

/-- `J b - J a = ∫_a^b e` for `0 ≤ a ≤ b ≤ s₀`. -/
theorem J_sub_J {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s0) :
    J b - J a = ∫ s in a..b, eFun s := by
  unfold J
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    (fs_eFun_intervalIntegrable le_rfl ha (hab.trans hb)) (fs_eFun_intervalIntegrable ha hab hb)]

private lemma fs_J_zero : J 0 = 0 := by
  unfold J
  simp

/-- `∫_a^b e ≤ ∫_a^c e` for `0 ≤ a ≤ b ≤ c ≤ s₀` (`e ≥ 0`). -/
theorem integral_eFun_mono_right {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ s0) : ∫ s in a..b, eFun s ≤ ∫ s in a..c, eFun s := by
  have h1 := J_sub_J ha hab (hbc.trans hc)
  have h2 := J_sub_J ha (hab.trans hbc) hc
  have h3 := J_sub_J (ha.trans hab) hbc hc
  have h4 : 0 ≤ ∫ s in b..c, eFun s :=
    intervalIntegral.integral_nonneg hbc (fun s _ => fs_eFun_nonneg s)
  linarith

/-- Correlated telescoping of a real-valued `J`-table on the grid `t_k = k / N`, `k ≤ K`, `t_K ≤
s₀`:
if every step satisfies the midpoint (lower) and trapezoid (upper) inequalities, then
`lo k - lo j ≤ J (t_k) - J (t_j) ≤ hi k - hi j` for `j ≤ k ≤ K`. -/
theorem J_table_diff {N : ℝ} (hN : 0 < N) {K : ℕ} (hK : (K : ℝ) / N ≤ s0) {lo hi : ℕ → ℝ}
    (hlo : ∀ k < K, lo (k + 1) - lo k ≤ eFun ((2 * k + 1) / (2 * N)) / N)
    (hhi : ∀ k < K, (eFun (k / N) + eFun ((k + 1) / N)) / (2 * N) ≤ hi (k + 1) - hi k) :
    ∀ j k : ℕ, j ≤ k → k ≤ K →
      lo k - lo j ≤ J ((k : ℝ) / N) - J ((j : ℝ) / N) ∧
        J ((k : ℝ) / N) - J ((j : ℝ) / N) ≤ hi k - hi j := by
  intro j k hjk hkK
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hkK' : k < K := hkK
    obtain ⟨ih1, ih2⟩ := ih hkK'.le
    have ha : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hab : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      linarith
    have hb : ((k : ℝ) + 1) / N ≤ s0 := by
      refine le_trans ?_ hK
      apply div_le_div_of_nonneg_right _ hN.le
      have : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK'
      rw [hcast] at this
      exact this
    obtain ⟨hHH1, hHH2⟩ := integral_eFun_HH ha hab hb
    have hJ := J_sub_J ha hab hb
    have hmid : ((k : ℝ) / N + ((k : ℝ) + 1) / N) / 2 = (2 * k + 1) / (2 * N) := by
      field_simp; ring
    have hlen : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by
      field_simp; ring
    rw [hmid, hlen] at hHH1
    rw [hlen] at hHH2
    have hs1 := hlo k hkK'
    have hs2 := hhi k hkK'
    rw [hcast]
    constructor
    · have : eFun ((2 * k + 1) / (2 * N)) / N = eFun ((2 * k + 1) / (2 * N)) * (1 / N) := by ring
      linarith
    · have : (eFun (k / N) + eFun ((k + 1) / N)) / (2 * N) =
          (eFun (k / N) + eFun ((k + 1) / N)) / 2 * (1 / N) := by
        field_simp
      linarith

/-! ## The grid `t_k = k / 4096` inside `[0, s₀]` -/

/-- `t_K = 3444/4096 ≤ s₀` (since `(3444/4096)^4 ≤ 1/2 = s₀^4`). -/
theorem KT_div_le_s0 : (3444 : ℝ) / 4096 ≤ s0 :=
  le_of_pow_le_pow_left₀ (n := 4) (by norm_num) fs_s0_nonneg (by rw [fs_s0_pow_four]; norm_num)

theorem KT_cast : ((KT : ℕ) : ℝ) = 3444 := by unfold KT; norm_num

theorem S_eq : (S : ℝ) = 18446744073709551616 := by unfold S; norm_num

theorem grid_real (k : ℕ) : ((gridN k : ℕ) : ℝ) / S = (k : ℝ) / 4096 := by
  change ((k * GS : ℕ) : ℝ) / S = (k : ℝ) / 4096
  rw [Nat.cast_mul, S_eq]
  unfold GS
  push_cast
  ring

theorem kGS_real (k : ℕ) : ((Nat.mul k GS : ℕ) : ℝ) / S = (k : ℝ) / 4096 :=
  grid_real k

theorem mid_real (k : ℕ) : ((midN k : ℕ) : ℝ) / S = (2 * (k : ℝ) + 1) / (2 * 4096) := by
  change (((2 * k + 1) * 2251799813685248 : ℕ) : ℝ) / S = (2 * (k : ℝ) + 1) / (2 * 4096)
  rw [S_eq]
  push_cast
  ring

theorem grid_mem {k : ℕ} (hk : k ≤ KT) : (k : ℝ) / 4096 ∈ Icc 0 s0 := by
  refine ⟨by positivity, le_trans ?_ KT_div_le_s0⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have : (k : ℝ) ≤ (KT : ℕ) := by exact_mod_cast hk
  rwa [KT_cast] at this

theorem mid_mem {k : ℕ} (hk : k < KT) : (2 * (k : ℝ) + 1) / (2 * 4096) ∈ Icc 0 s0 := by
  refine ⟨by positivity, le_trans ?_ KT_div_le_s0⟩
  have : (k : ℝ) + 1 ≤ (KT : ℕ) := by exact_mod_cast hk
  rw [KT_cast] at this
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-! ## Rounding helpers -/

private lemma fs_toNat_le {z : ℤ} {v : ℝ} (h : (z : ℝ) / S ≤ v) (hv : 0 ≤ v) :
    ((z.toNat : ℕ) : ℝ) ≤ v * S := by
  rcases le_or_gt 0 z with hz | hz
  · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [this]
    exact (div_le_iff₀ S_pos).mp h
  · have : z.toNat = 0 := Int.toNat_eq_zero.mpr hz.le
    rw [this, Nat.cast_zero]
    exact mul_nonneg hv S_pos.le

private lemma fs_le_toNat {z : ℤ} {v : ℝ} (h : v ≤ (z : ℝ) / S) : v * S ≤ ((z.toNat : ℕ) : ℝ) := by
  have h1 : v * S ≤ (z : ℝ) := (le_div_iff₀ S_pos).mp h
  have h2 : (z : ℝ) ≤ ((z.toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat z
  linarith

private lemma fs_toNat_div_le {z : ℤ} {v : ℝ} (h : (z : ℝ) / S ≤ v) (hv : 0 ≤ v) :
    ((z.toNat : ℕ) : ℝ) / S ≤ v :=
  (div_le_iff₀ S_pos).mpr (fs_toNat_le h hv)

private lemma fs_le_toNat_div {z : ℤ} {v : ℝ} (h : v ≤ (z : ℝ) / S) : v ≤ ((z.toNat : ℕ) : ℝ) / S :=
  (le_div_iff₀ S_pos).mpr (fs_le_toNat h)

private lemma fs_ceil8192 (x : ℕ) : (x : ℝ) / 8192 ≤ (((x + 8191) / 8192 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := x + 8191) (b := 8192) (by norm_num)
  have h' : x ≤ (x + 8191) / 8192 * 8192 := by omega
  have h'' : (x : ℝ) ≤ (((x + 8191) / 8192 : ℕ) : ℝ) * 8192 := by exact_mod_cast h'
  rw [div_le_iff₀ (by norm_num)]
  exact h''

/-! ## The table property and the step inequalities -/

/-- The table property checked by the kernel chunks. -/
def TabOK (t : JT) : Prop := ∀ k < KT, stepOK t k = true

theorem stepOK_of_tabOK {t : JT} {n k : ℕ} (h : tabOK t n k (eI (pt (gridN k))) = true) :
    ∀ j, k ≤ j → j < k + n → stepOK t j = true := by
  induction n generalizing k with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    intro j h1 h2
    have h' : stepOK' t k (eI (pt (gridN k))) (eI (pt (gridN (Nat.succ k)))) = true ∧
        tabOK t n (Nat.succ k) (eI (pt (gridN (Nat.succ k)))) = true := by
      have := h
      simp only [tabOK, Bool.and_eq_true] at this
      exact this
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h'.1
    · exact ih h'.2 j hlt (by omega)

/-- Real form of one certified step (`k < K`): midpoint lower and trapezoid upper increments. -/
theorem step_real {t : JT} {k : ℕ} (hk : k < KT) (h : stepOK t k = true) :
    ((JT.get t (k + 1)).1 : ℝ) / S - ((JT.get t k).1 : ℝ) / S ≤
        eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) / 4096 ∧
      (eFun ((k : ℝ) / 4096) + eFun (((k : ℝ) + 1) / 4096)) / (2 * 4096) ≤
        ((JT.get t (k + 1)).2 : ℝ) / S - ((JT.get t k).2 : ℝ) / S := by
  have hS := S_pos
  -- memberships of the three `e`-evaluations
  have hem := mem_eI (by rw [mid_real]; exact mid_mem hk) (Iv.mem_pt (midN k))
  rw [mid_real] at hem
  have he0 := mem_eI (by rw [grid_real]; exact grid_mem hk.le) (Iv.mem_pt (gridN k))
  rw [grid_real] at he0
  have he1 := mem_eI (by rw [grid_real]; exact grid_mem hk) (Iv.mem_pt (gridN (k + 1)))
  rw [grid_real] at he1
  have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hc1] at he1
  -- the Boolean step
  have h' : (eI (pt (midN k))).ok = true ∧ (eI (pt (gridN k))).ok = true ∧
      (eI (pt (gridN (k + 1)))).ok = true ∧
      (JT.get t (k + 1)).1 ≤ (JT.get t k).1 + (eI (pt (midN k))).lo.toNat / 4096 ∧
      (JT.get t k).2 + ((eI (pt (gridN k))).hi.toNat + (eI (pt (gridN (k + 1)))).hi.toNat + 8191) /
        8192
        ≤ (JT.get t (k + 1)).2 := by
    have := h
    simp only [stepOK, stepOK', Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hok_m, hok0, hok1, hlo, hhi⟩ := h'
  generalize eI (pt (midN k)) = em at hem hok_m hlo
  generalize eI (pt (gridN k)) = e0 at he0 hok0 hhi
  generalize eI (pt (gridN (k + 1))) = e1 at he1 hok1 hhi
  obtain ⟨hm1, _⟩ := hem hok_m
  obtain ⟨_, h02⟩ := he0 hok0
  obtain ⟨_, h12⟩ := he1 hok1
  constructor
  · -- lower increment
    have hle : ((em.lo.toNat : ℕ) : ℝ) ≤ eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) * S :=
      fs_toNat_le hm1 (fs_eFun_nonneg _)
    have hdiv : (((em.lo.toNat / 4096 : ℕ) : ℕ) : ℝ) ≤ ((em.lo.toNat : ℕ) : ℝ) / 4096 :=
      Nat.cast_div_le
    have hlo' : ((JT.get t (k + 1)).1 : ℝ) ≤ ((JT.get t k).1 : ℝ) + ((em.lo.toNat / 4096 : ℕ) : ℝ)
      := by
      exact_mod_cast hlo
    rw [← sub_div, div_le_iff₀ hS]
    have : eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) / 4096 * S =
        eFun ((2 * (k : ℝ) + 1) / (2 * 4096)) * S / 4096 := by ring
    rw [this]
    linarith
  · -- upper increment
    have h0' : eFun ((k : ℝ) / 4096) * S ≤ ((e0.hi.toNat : ℕ) : ℝ) := fs_le_toNat h02
    have h1' : eFun (((k : ℝ) + 1) / 4096) * S ≤ ((e1.hi.toNat : ℕ) : ℝ) := fs_le_toNat h12
    have hceil := fs_ceil8192 (e0.hi.toNat + e1.hi.toNat)
    have hhi' : ((JT.get t k).2 : ℝ) + (((e0.hi.toNat + e1.hi.toNat + 8191) / 8192 : ℕ) : ℝ) ≤
        ((JT.get t (k + 1)).2 : ℝ) := by exact_mod_cast hhi
    push_cast at hceil
    rw [← sub_div, le_div_iff₀ hS]
    have : (eFun ((k : ℝ) / 4096) + eFun (((k : ℝ) + 1) / 4096)) / (2 * 4096) * S =
        (eFun ((k : ℝ) / 4096) * S + eFun (((k : ℝ) + 1) / 4096) * S) / 8192 := by ring
    rw [this]
    have h3 : (eFun ((k : ℝ) / 4096) * S + eFun (((k : ℝ) + 1) / 4096) * S) / 8192 ≤
        (((e0.hi.toNat : ℕ) : ℝ) + ((e1.hi.toNat : ℕ) : ℝ)) / 8192 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith

/-- Correlated table differences from `TabOK`: `lo_k - lo_j ≤ J(t_k) - J(t_j) ≤ hi_k - hi_j`. -/
theorem table_diff {t : JT} (ht : TabOK t) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ KT) :
    ((JT.get t k).1 : ℝ) / S - ((JT.get t j).1 : ℝ) / S ≤ J ((k : ℝ) / 4096) - J ((j : ℝ) / 4096) ∧
      J ((k : ℝ) / 4096) - J ((j : ℝ) / 4096) ≤
        ((JT.get t k).2 : ℝ) / S - ((JT.get t j).2 : ℝ) / S := by
  have hK : ((KT : ℕ) : ℝ) / 4096 ≤ s0 := by rw [KT_cast]; exact KT_div_le_s0
  have key := J_table_diff (N := 4096) (by norm_num) hK
    (lo := fun i => ((JT.get t i).1 : ℝ) / S) (hi := fun i => ((JT.get t i).2 : ℝ) / S)
    (fun i hi => by
      have := (step_real hi (ht i hi)).1
      simpa using this)
    (fun i hi => by
      have := (step_real hi (ht i hi)).2
      simpa using this)
    j k hjk hk
  exact key

/-! ## Partial and top pieces -/

private lemma fs_evenDown_spec {a lo : ℕ} (h : a ≤ lo) :
    a ≤ evenDown a lo ∧ evenDown a lo ≤ lo ∧
      2 * Nat.div (Nat.add a (evenDown a lo)) 2 = a + evenDown a lo := by
  unfold evenDown
  change a ≤ a + 2 * ((lo - a) / 2) ∧ a + 2 * ((lo - a) / 2) ≤ lo ∧
    2 * ((a + (a + 2 * ((lo - a) / 2))) / 2) = a + (a + 2 * ((lo - a) / 2))
  omega

private lemma fs_two_S : ((36893488147419103232 : ℕ) : ℝ) = 2 * (S : ℝ) := by
  rw [S_eq]; norm_num

private lemma fs_cast_le {m n : ℕ} (h : m ≤ n) : (m : ℝ) / S ≤ (n : ℝ) / S :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le

private lemma fs_mid_real {a b m : ℕ} (h : 2 * m = a + b) :
    (m : ℝ) / S = ((a : ℝ) / S + (b : ℝ) / S) / 2 := by
  have h' : (2 : ℝ) * (m : ℝ) = (a : ℝ) + (b : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using this
  have hS := S_pos
  field_simp
  linarith

/-- The midpoint lower bound in scaled integers: `fdS(e_lo (b - a)) / S ≤ ∫_{a/S}^{b/S} e`. -/
private lemma fs_lower {a b m : ℕ} {em : Iv} {I : ℝ} (hab : a ≤ b) (hm : 2 * m = a + b)
    (hb : (b : ℝ) / S ≤ s0) (hI : ∫ u in (a : ℝ) / S..(b : ℝ) / S, eFun u ≤ I)
    (hem : em.mem (eFun ((m : ℝ) / S))) (hok : em.ok = true) :
    ((fdS (Int.mul em.lo (Int.ofNat (Nat.sub b a))) : Int) : ℝ) / S ≤ I := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  apply fdS_div_le
  have ha_b := fs_cast_le hab
  have hHH := (integral_eFun_HH (hScast a) ha_b hb).1
  rw [← fs_mid_real hm] at hHH
  have hba0 : (0 : ℝ) ≤ (b : ℝ) / S - (a : ℝ) / S := by linarith
  have h1 : (em.lo : ℝ) / S * ((b : ℝ) / S - (a : ℝ) / S) ≤
      eFun ((m : ℝ) / S) * ((b : ℝ) / S - (a : ℝ) / S) :=
    mul_le_mul_of_nonneg_right (hem hok).1 hba0
  have hsub : ((Nat.sub b a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
  have h2 : ((Int.mul em.lo (Int.ofNat (Nat.sub b a)) : Int) : ℝ) / S / S =
      (em.lo : ℝ) / S * ((b : ℝ) / S - (a : ℝ) / S) := by
    simp only [Int.mul_def, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [hsub]
    field_simp
  rw [h2]
  linarith

/-- The trapezoid upper bound in scaled integers: `∫_{a/S}^{h/S} e ≤ cdN((ea + eh)(h - a), 2S) / S`.
-/
private lemma fs_upper {a h : ℕ} {ea eh : Iv} {I : ℝ} (hah : a ≤ h) (hh : (h : ℝ) / S ≤ s0)
    (hI : I ≤ ∫ u in (a : ℝ) / S..(h : ℝ) / S, eFun u)
    (hea : ea.mem (eFun ((a : ℝ) / S))) (heh : eh.mem (eFun ((h : ℝ) / S)))
    (hoka : ea.ok = true) (hokh : eh.ok = true) :
    I ≤ ((cdN (Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub h a))) 36893488147419103232 :
      Int) : ℝ) / S := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_cdN _ (by norm_num)) hS.le)
  have ha_h := fs_cast_le hah
  have hHH := (integral_eFun_HH (hScast a) ha_h hh).2
  have hha0 : (0 : ℝ) ≤ (h : ℝ) / S - (a : ℝ) / S := by linarith
  have h1 : (eFun ((a : ℝ) / S) + eFun ((h : ℝ) / S)) / 2 * ((h : ℝ) / S - (a : ℝ) / S) ≤
      ((ea.hi : ℝ) / S + (eh.hi : ℝ) / S) / 2 * ((h : ℝ) / S - (a : ℝ) / S) := by
    have := (hea hoka).2
    have := (heh hokh).2
    exact mul_le_mul_of_nonneg_right (by linarith) hha0
  have hsub : ((Nat.sub h a : ℕ) : ℝ) = (h : ℝ) - a := Nat.cast_sub hah
  have h2 : ((Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub h a)) : Int) : ℝ) /
      ((36893488147419103232 : ℕ) : ℝ) / S =
      ((ea.hi : ℝ) / S + (eh.hi : ℝ) / S) / 2 * ((h : ℝ) / S - (a : ℝ) / S) := by
    simp only [Int.mul_def, Int.add_def, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast,
      Int.cast_natCast]
    rw [hsub, fs_two_S]
    field_simp
  rw [h2]
  linarith

/-- Midpoint/trapezoid enclosure of a piece `∫_{a/S}^{s} e`, `s ∈ [lo/S, hi/S]`, `hi/S ≤ s₀`. -/
theorem mem_pieceI {a lo hi : ℕ} {s : ℝ} (hs1 : (lo : ℝ) / S ≤ s) (hs2 : s ≤ (hi : ℝ) / S)
    (hhi : (hi : ℝ) / S ≤ s0) : (pieceI a lo hi).mem (∫ u in (a : ℝ) / S..s, eFun u) := by
  have hS := S_pos
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  unfold pieceI
  dsimp only
  intro hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hokm, hoka⟩, hokh⟩, hal⟩, hlh⟩ := hok
  obtain ⟨hab, hbl, hm2⟩ := fs_evenDown_spec hal
  generalize evenDown a lo = b at hab hbl hm2 hokm ⊢
  generalize Nat.div (Nat.add a b) 2 = m at hm2 hokm ⊢
  have hlo_hi := fs_cast_le hlh
  have ha_lo := fs_cast_le hal
  have hb_lo := fs_cast_le hbl
  have ha_b := fs_cast_le hab
  have hs0 : s ≤ s0 := hs2.trans hhi
  have hm_mem : (m : ℝ) / S ∈ Icc 0 s0 := by
    refine ⟨hScast m, ?_⟩
    rw [fs_mid_real hm2]
    linarith
  have hemM := mem_eI hm_mem (Iv.mem_pt m)
  have heaM := mem_eI ⟨hScast a, by linarith⟩ (Iv.mem_pt a)
  have hehM := mem_eI ⟨hScast hi, hhi⟩ (Iv.mem_pt hi)
  generalize eI (pt m) = em at hemM hokm ⊢
  generalize eI (pt a) = ea at heaM hoka ⊢
  generalize eI (pt hi) = eh at hehM hokh ⊢
  constructor
  · exact fs_lower hab hm2 (hb_lo.trans (hs1.trans hs0))
      (integral_eFun_mono_right (hScast a) ha_b (hb_lo.trans hs1) hs0) hemM hokm
  · exact fs_upper (hal.trans hlh) hhi
      (integral_eFun_mono_right (hScast a) (ha_lo.trans hs1) hs2 hhi) heaM hehM hoka hokh

/-- `e(s₀) = 2√2 = √8`. -/
private lemma fs_sqrt8 : Real.sqrt 8 = eFun s0 := by
  rw [eFun_s0, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma fs_s0I_ok : s0I.ok = true := rfl

/-- Enclosure of the top piece `∫_{t_K}^{s₀} e` (midpoint below, trapezoid with `e(s₀) = √8` above).
-/
theorem mem_topI : topI.mem (∫ u in (3444 : ℝ) / 4096..s0, eFun u) := by
  have hS := S_pos
  have hKs0 := KT_div_le_s0
  have hScast : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) / S := fun n => by positivity
  have htK_real : ((Nat.mul KT GS : ℕ) : ℝ) / S = 3444 / 4096 := by
    have h := grid_real KT
    rw [KT_cast] at h
    exact h
  have hs0M := mem_s0I
  have he8M := Iv.mem_sqrt (Iv.mem_pt 147573952589676412928)
  have h8 : ((147573952589676412928 : ℕ) : ℝ) / S = 8 := by rw [S_eq]; norm_num
  rw [h8, fs_sqrt8] at he8M
  unfold topI
  dsimp only
  generalize s0I = s0v at hs0M ⊢
  generalize Iv.sqrt (pt 147573952589676412928) = e8 at he8M ⊢
  generalize Nat.mul KT GS = tK at htK_real ⊢
  intro hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hok0, hokm⟩, hokK⟩, hok8⟩, htK⟩ := hok
  obtain ⟨hs0l, hs0h⟩ := hs0M hok0
  have hs0l' : ((s0v.lo.toNat : ℕ) : ℝ) / S ≤ s0 := fs_toNat_div_le hs0l fs_s0_nonneg
  have hs0h' : s0 ≤ ((s0v.hi.toNat : ℕ) : ℝ) / S := fs_le_toNat_div hs0h
  generalize s0v.lo.toNat = s0l at hs0l' htK hokm ⊢
  generalize s0v.hi.toNat = s0h at hs0h' ⊢
  obtain ⟨hab, hbl, hm2⟩ := fs_evenDown_spec htK
  generalize evenDown tK s0l = b at hab hbl hm2 hokm ⊢
  generalize Nat.div (Nat.add tK b) 2 = m at hm2 hokm ⊢
  have htb := fs_cast_le hab
  have hbs := fs_cast_le hbl
  have hm_mem : (m : ℝ) / S ∈ Icc 0 s0 := by
    refine ⟨hScast m, ?_⟩
    rw [fs_mid_real hm2]
    linarith
  have hemM := mem_eI hm_mem (Iv.mem_pt m)
  have heKM := mem_eI (s := (tK : ℝ) / S) ⟨hScast tK, by rw [htK_real]; exact hKs0⟩ (Iv.mem_pt tK)
  generalize eI (pt m) = em at hemM hokm ⊢
  generalize eI (pt tK) = eK at heKM hokK ⊢
  have htK_s0h : tK ≤ s0h := by
    have h1 : (tK : ℝ) / S ≤ (s0h : ℝ) / S := by rw [htK_real]; linarith
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp h1)
  constructor
  · -- lower: midpoint on `[t_K, b] ⊆ [t_K, s₀]`
    have hmono := integral_eFun_mono_right (hScast tK) htb (hbs.trans hs0l') le_rfl
    rw [htK_real] at hmono
    have h := fs_lower hab hm2 (hbs.trans hs0l') (I := ∫ u in (3444 : ℝ) / 4096..s0, eFun u)
      (by rw [htK_real]; exact hmono) hemM hokm
    exact h
  · -- upper: trapezoid on `[t_K, s0h/S] ⊇ [t_K, s₀]`, with `e(s0h/S)` replaced by `e(s₀) ≤ e8`
    -- direct trapezoid on `[t_K, s₀]` and widening of the length to `s0h/S - t_K`
    apply le_trans _ (div_le_div_of_nonneg_right (div_le_cdN _ (by norm_num)) hS.le)
    have hHH := (integral_eFun_HH (a := 3444 / 4096) (b := s0) (by norm_num) hKs0 le_rfl).2
    have hst0 : (0 : ℝ) ≤ s0 - 3444 / 4096 := by linarith
    have hlen : s0 - 3444 / 4096 ≤ (s0h : ℝ) / S - (tK : ℝ) / S := by rw [htK_real]; linarith
    have heK2 := (heKM hokK).2
    have he82 := (he8M hok8).2
    rw [htK_real] at heK2
    have h1 : (eFun (3444 / 4096) + eFun s0) / 2 * (s0 - 3444 / 4096) ≤
        ((eK.hi : ℝ) / S + (e8.hi : ℝ) / S) / 2 * ((s0h : ℝ) / S - (tK : ℝ) / S) := by
      apply mul_le_mul (by linarith) hlen hst0
      have := fs_eFun_nonneg (3444 / 4096)
      have := fs_eFun_nonneg s0
      linarith
    have hsub : ((Nat.sub s0h tK : ℕ) : ℝ) = (s0h : ℝ) - tK := Nat.cast_sub htK_s0h
    have h2 : ((Int.mul (Int.add eK.hi e8.hi) (Int.ofNat (Nat.sub s0h tK)) : Int) : ℝ) /
        ((36893488147419103232 : ℕ) : ℝ) / S =
        ((eK.hi : ℝ) / S + (e8.hi : ℝ) / S) / 2 * ((s0h : ℝ) / S - (tK : ℝ) / S) := by
      simp only [Int.mul_def, Int.add_def, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast,
        Int.cast_natCast]
      rw [hsub, fs_two_S]
      field_simp
    rw [h2]
    linarith

/-! ## `F(1)` and `F(x)` -/

private lemma fs_mem_diff {t : JT} (ht : TabOK t) {k : ℕ} (hk : k ≤ KT) :
    (⟨Int.subNatNat (JT.get t KT).1 (JT.get t k).1, Int.subNatNat (JT.get t KT).2 (JT.get t k).2,
      true⟩ : Iv).mem (J (3444 / 4096) - J ((k : ℝ) / 4096)) := by
  intro _
  obtain ⟨h1, h2⟩ := table_diff ht hk le_rfl
  rw [KT_cast] at h1 h2
  simp only [Int.subNatNat_eq_coe, Int.cast_sub, Int.cast_natCast, sub_div]
  exact ⟨h1, h2⟩

/-- `F(1) = J(s₀) ∈ FsupI t` for a valid table. -/
theorem mem_FsupI {t : JT} (ht : TabOK t) : (FsupI t).mem Fsup := by
  have hd := fs_mem_diff ht (Nat.zero_le KT)
  have h := Iv.mem_add hd mem_topI
  have hval : J (3444 / 4096) - J (((0 : ℕ) : ℝ) / 4096) + ∫ u in (3444 : ℝ) / 4096..s0, eFun u =
      Fsup := by
    rw [Nat.cast_zero, zero_div, fs_J_zero, sub_zero, ← J_sub_J (by norm_num) KT_div_le_s0 le_rfl]
    unfold Fsup
    ring
  rw [hval] at h
  exact h

/-- `F(x) ∈ FI t X` for every `x ∈ X ∩ [0, 1)`, for a valid table. -/
theorem mem_FI {t : JT} (ht : TabOK t) {X : Iv} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (h : X.mem x) :
    (FI t X).mem (F x) := by
  have hS := S_pos
  unfold FI
  cases hX : ile X.hi 0
  · simp only [Bool.cond_false]
    have hsI := mem_sOfI h
    have hs0M := mem_s0I
    generalize sOfI X = sI at hsI ⊢
    intro hok
    have hok' : (sub (add ⟨Int.subNatNat (JT.get t KT).1 (JT.get t (sI.lo.toNat / GS)).1,
        Int.subNatNat (JT.get t KT).2 (JT.get t (sI.lo.toNat / GS)).2, true⟩ topI)
        (pieceI (Nat.mul (sI.lo.toNat / GS) GS) sI.lo.toNat sI.hi.toNat)).ok = true ∧
        X.ok = true ∧ sI.ok = true ∧ sI.hi.toNat ≤ s0I.lo.toNat ∧ sI.lo.toNat / GS ≤ KT := by
      have := hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hrok, _, hsIok, hshi, hkK⟩ := hok'
    have hs0l : ((s0I.lo.toNat : ℕ) : ℝ) / S ≤ s0 :=
      fs_toNat_div_le (hs0M fs_s0I_ok).1 fs_s0_nonneg
    generalize s0I.lo.toNat = s0l at hshi hs0l
    obtain ⟨hsl, hsh⟩ := hsI hsIok
    have hs_nonneg := fs_sOf_nonneg x
    have hs1 : ((sI.lo.toNat : ℕ) : ℝ) / S ≤ sOf x := fs_toNat_div_le hsl hs_nonneg
    have hs2 : sOf x ≤ ((sI.hi.toNat : ℕ) : ℝ) / S := fs_le_toNat_div hsh
    have hhi : ((sI.hi.toNat : ℕ) : ℝ) / S ≤ s0 := (fs_cast_le hshi).trans hs0l
    have hkS : ((sI.lo.toNat / GS : ℕ) : ℝ) / 4096 ≤ sOf x := by
      have h1 : Nat.mul (sI.lo.toNat / GS) GS ≤ sI.lo.toNat := by
        change sI.lo.toNat / GS * GS ≤ sI.lo.toNat
        exact Nat.div_mul_le_self _ GS
      have h2 := fs_cast_le h1
      rw [kGS_real] at h2
      linarith
    have hP := mem_pieceI (a := Nat.mul (sI.lo.toNat / GS) GS) hs1 hs2 hhi
    rw [kGS_real] at hP
    have hD := fs_mem_diff ht hkK
    have hr := Iv.mem_sub (Iv.mem_add hD mem_topI) hP
    have hs0 : sOf x ≤ s0 := fs_sOf_le_s0 hx.1
    have e1 := J_sub_J (by norm_num) KT_div_le_s0 le_rfl
    have e2 := J_sub_J (by positivity) hkS hs0
    have e3 := F_eq_Fsup_sub_J hx
    have hval : J (3444 / 4096) - J (((sI.lo.toNat / GS : ℕ) : ℝ) / 4096) +
        (∫ u in (3444 : ℝ) / 4096..s0, eFun u) -
        (∫ u in ((sI.lo.toNat / GS : ℕ) : ℝ) / 4096..sOf x, eFun u) = F x := by
      unfold Fsup at e3
      linarith
    rw [hval] at hr
    exact hr hrok
  · simp only [Bool.cond_true]
    intro hok
    have hhi : (X.hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff X.hi 0).mp hX
    have hx0 : x = 0 := by
      have h1 := (h hok).2
      have h2 : (X.hi : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhi hS.le
      linarith [hx.1]
    rw [hx0, F_zero]
    simp

end QStab.Cont.Cert
