/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Intervals

/-! # Realizing approximate rank data by a generic sample -/

@[expose] public section

namespace Halving.Flags

open Finset

private theorem exists_normalized_sweep {N : ℕ} (x2 y2 : Fin N → ℝ) (S0 : Finset ℝ)
    (hx2 : Function.Injective x2)
    (hpair2 : ∀ a b a' b', a ≠ b → a' ≠ b' →
      ¬ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) → cslope x2 y2 a b ≠ cslope x2 y2 a' b')
    (hS2 : ∀ a b, a ≠ b → cslope x2 y2 a b ∉ S0) :
    ∃ (x3 y3 : Fin N → ℝ) (S : Finset ℝ) (φ : ℝ → ℝ) (mu kap : ℝ),
      0 < mu ∧ StrictMono φ ∧ (∀ s ∈ S0, φ s ∈ S) ∧
      (∀ i s, vl x3 y3 i (φ s) = mu * vl x2 y2 i s + kap * φ s) ∧
      Function.Injective x3 ∧
      (∀ a b a' b', a ≠ b → a' ≠ b' →
        ¬ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) → csl x3 y3 a b ≠ csl x3 y3 a' b') ∧
      (∀ a b, a ≠ b → csl x3 y3 a b ∉ S) ∧
      (∀ a b, a ≠ b → ∃ l ∈ S, ∃ r ∈ S, l < csl x3 y3 a b ∧ csl x3 y3 a b < r) ∧
      (∀ s ∈ S, 0 < s ∧ s < 1) ∧ (∀ i, 0 < x3 i ∧ x3 i < 1) := by
  have hcs : ∀ i j, cslope x2 y2 i j = csl x2 y2 i j := fun _ _ => rfl
  set R : ℝ := ∑ i, |x2 i| + 1 with hR
  set W : ℝ := (∑ s ∈ crossSet x2 y2, |s|) + 1 with hW
  have hW0 : 0 < W := by
    rw [hW]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have hWc : ∀ a b, a ≠ b → |csl x2 y2 a b| < W := by
    intro a b hab
    have hs : csl x2 y2 a b ∈ crossSet x2 y2 := mem_crossSet.mpr ⟨a, b, hab, rfl⟩
    have := Finset.single_le_sum (f := fun s => |s|) (fun i _ => abs_nonneg _) hs
    linarith
  set S₁ := insert (-W) (insert W S0) with hS₁
  have hsub : S0 ⊆ S₁ := fun _ hs => mem_insert_of_mem (mem_insert_of_mem hs)
  set Q : ℝ := ∑ s ∈ S₁, |s| + 1 with hQ
  have hR0 : 0 < R := by
    rw [hR]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have hxR : ∀ i, |x2 i| < R := fun i => by
    have := Finset.single_le_sum (f := fun i => |x2 i|) (fun i _ => abs_nonneg _) (mem_univ i)
    linarith
  have hsQ : ∀ s ∈ S₁, |s| < Q := fun s hs => by
    have := Finset.single_le_sum (f := fun s => |s|) (fun i _ => abs_nonneg _) hs
    linarith
  set lam : ℝ := 1 / (2 * R) with hlamdef
  set kap : ℝ := 1 / 2 with hkap
  set mu : ℝ := 1 / (4 * R * Q) with hmu
  set nu : ℝ := 1 / (4 * R) with hnu
  have hlam : lam ≠ 0 := by positivity
  have hmu0 : 0 < mu := by positivity
  set φ : ℝ → ℝ := fun s => (mu * s + nu) / lam with hφ
  have hφeq : ∀ s, φ s = s / (2 * Q) + 1 / 2 := fun s => by
    simp only [hφ, hmu, hnu, hlamdef]; field_simp; ring
  have hφmono : StrictMono φ := fun a b h => by
    rw [hφeq, hφeq]
    have := div_lt_div_of_pos_right h (by positivity : (0 : ℝ) < 2 * Q)
    linarith
  set x3 : Fin N → ℝ := fun i => lam * x2 i + kap with hx3
  set y3 : Fin N → ℝ := fun i => mu * y2 i + nu * x2 i with hy3
  set S : Finset ℝ := S₁.image φ with hS
  have hcsl3 : ∀ i j, i ≠ j → csl x3 y3 i j = φ (csl x2 y2 i j) := fun i j hij =>
    csl_affine x2 y2 hlam kap mu nu (hx2.ne hij)
  have hvl3 : ∀ i s, vl x3 y3 i (φ s) = mu * vl x2 y2 i s + kap * φ s := fun i s =>
    vl_affine x2 y2 hlam kap mu nu i s
  have hx3inj : Function.Injective x3 := by
    intro a b h
    simp only [hx3] at h
    exact hx2 (mul_left_cancel₀ hlam (by linarith))
  have hpair3 : ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
      csl x3 y3 a b ≠ csl x3 y3 a' b' := by
    intro a b a' b' hab hab' hne he
    rw [hcsl3 a b hab, hcsl3 a' b' hab'] at he
    exact hpair2 a b a' b' hab hab' hne (hφmono.injective he)
  have hS3 : ∀ a b, a ≠ b → csl x3 y3 a b ∉ S := by
    intro a b hab hmem
    rw [hcsl3 a b hab] at hmem
    obtain ⟨s, hs, he⟩ := mem_image.mp hmem
    have e : s = csl x2 y2 a b := hφmono.injective he
    have hw := abs_lt.mp (hWc a b hab)
    rw [hS₁, mem_insert, mem_insert] at hs
    rcases hs with h | h | h
    · exact hw.1.ne (h.symm.trans e)
    · exact hw.2.ne (e.symm.trans h)
    · exact hS2 a b hab (by rw [hcs, ← e]; exact h)
  have hcover : ∀ a b, a ≠ b → ∃ l ∈ S, ∃ r ∈ S, l < csl x3 y3 a b ∧ csl x3 y3 a b < r := by
    intro a b hab
    rw [hcsl3 a b hab]
    have hw := abs_lt.mp (hWc a b hab)
    exact ⟨φ (-W), mem_image_of_mem _ (mem_insert_self _ _),
      φ W, mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self _ _)), hφmono hw.1, hφmono hw.2⟩
  have hS01 : ∀ s ∈ S, 0 < s ∧ s < 1 := by
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
    have h := abs_lt.mp (hsQ s hs)
    rw [hφeq]
    constructor
    · have : -(1 / 2 : ℝ) < s / (2 * Q) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : s / (2 * Q) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hx01 : ∀ i, 0 < x3 i ∧ x3 i < 1 := by
    intro i
    have h := abs_lt.mp (hxR i)
    simp only [hx3, hlamdef, hkap]
    constructor
    · have : -(1 / 2 : ℝ) < 1 / (2 * R) * x2 i := by
        rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : 1 / (2 * R) * x2 i < 1 / 2 := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
      linarith
  exact ⟨x3, y3, S, φ, mu, kap, hmu0, hφmono, fun s hs => mem_image_of_mem _ (hsub hs),
    hvl3, hx3inj, hpair3, hS3, hcover, hS01, hx01⟩

theorem generic_of_dval {m : ℕ} (hm : 1 ≤ m) {β0 : ℝ} (hβ0 : 0 < β0) (hD : DVal m β0) (N : ℕ)
    (hNbig : 48 * (m : ℝ) < β0 ^ 2 * N) (hNβ : 16 ≤ β0 * N) :
    ∃ (x y : Fin N → ℝ) (S : Finset ℝ) (us vs : Fin m → ℝ) (k : ℕ),
      Function.Injective x ∧
      (∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
        csl x y a b ≠ csl x y a' b') ∧
      S.Nonempty ∧ (∀ a b, a ≠ b → csl x y a b ∉ S) ∧ (∀ s ∈ S, 0 < s ∧ s < 1) ∧
      (∀ a b, a ≠ b → ∃ l ∈ S, ∃ r ∈ S, l < csl x y a b ∧ csl x y a b < r) ∧
      (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ t, us t ∈ S) ∧ (∀ t, vs t ∈ S) ∧ (∀ t, us t < vs t) ∧
      (∀ t t', t < t' → vs t ≤ us t') ∧ k ≤ N ∧
      (∀ t, ⌈(N : ℝ) * β0 / 2⌉₊ ≤ (topSet x y k (us t) \ topSet x y k (vs t)).card) := by
  classical
  obtain ⟨-, N0, C0, k, I0, hN0, hdist⟩ := hD
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hNβ; linarith
    · exact h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0r : (0 : ℝ) < N0 := by exact_mod_cast hN0
  set S0 : Finset ℝ := univ.image I0.u ∪ univ.image I0.v with hS0
  have huS0 : ∀ t, I0.u t ∈ S0 := fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ t))
  have hvS0 : ∀ t, I0.v t ∈ S0 := fun t => mem_union_right _ (mem_image_of_mem _ (mem_univ t))
  choose θ0 hθ0 using fun s => exists_sep_top (x := C0.x) (y := C0.y) k s
  set M0 : ℝ → Finset (Fin N0) := fun s => topSet C0.x C0.y k s with hM0
  have hgenS0 : ∀ s ∈ S0, GenAt C0.x C0.y s := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact I0.gen_u t
    · obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact I0.gen_v t
  set k0 := min k N0 with hk0
  have hcard0 : ∀ s ∈ S0, (M0 s).card = k0 := fun s hs => card_topSet_min (hgenS0 s hs) k
  have hk0N0 : k0 ≤ N0 := min_le_right _ _
  have hL : ∀ t, β0 * N0 ≤ ((M0 (I0.u t) \ M0 (I0.v t)).card : ℝ) := fun t => hdist t
  set ε := β0 / 8 with hε
  have hεpos : 0 < ε := by positivity
  let g : Fin m × Fin 3 → Finset (Fin N0) := fun p =>
    if p.2.val = 0 then M0 (I0.u p.1) else if p.2.val = 1 then M0 (I0.v p.1)
    else M0 (I0.u p.1) \ M0 (I0.v p.1)
  have hK : ((m * 3 : ℕ) : ℝ) < 4 * ε ^ 2 * N := by
    rw [hε]; push_cast
    have : 4 * (β0 / 8) ^ 2 * (N : ℝ) = β0 ^ 2 * N / 16 := by ring
    rw [this]; linarith
  obtain ⟨f, hf⟩ := exists_good_sample N0 N (m * 3) hN0 hN
    (fun r => g (finProdFinEquiv.symm r)) ε hεpos hK
  have hg : ∀ p, |((univ.filter fun n => f n ∈ g p).card : ℝ) - (N : ℝ) * (g p).card / N0| <
      ε * N := by
    intro p
    have := hf (finProdFinEquiv p)
    simpa using this
  have hgu : ∀ t, |((univ.filter fun n => f n ∈ M0 (I0.u t)).card : ℝ) - (N : ℝ) * k0 / N0| <
      ε * N := by
    intro t
    have := hg (t, 0)
    simp only [g, Fin.isValue, Fin.val_zero, ite_true] at this
    rwa [hcard0 _ (huS0 t)] at this
  have hgv : ∀ t, |((univ.filter fun n => f n ∈ M0 (I0.v t)).card : ℝ) - (N : ℝ) * k0 / N0| <
      ε * N := by
    intro t
    have := hg (t, 1)
    simp only [g, Fin.isValue, Fin.val_one, one_ne_zero, ite_false, ite_true] at this
    rwa [hcard0 _ (hvS0 t)] at this
  have hgL : ∀ t, (N : ℝ) * β0 - ε * N <
      ((univ.filter fun n => f n ∈ M0 (I0.u t) \ M0 (I0.v t)).card : ℝ) := by
    intro t
    have := hg (t, 2)
    simp only [g, Fin.isValue] at this
    have e2 : ((2 : Fin 3).val = 0) = False := by simp
    have e3 : ((2 : Fin 3).val = 1) = False := by simp
    simp only [e2, e3, ite_false] at this
    have h1 := (abs_lt.mp this).1
    have h2 : (N : ℝ) * β0 ≤ (N : ℝ) * ((M0 (I0.u t) \ M0 (I0.v t)).card : ℝ) / N0 := by
      rw [le_div_iff₀ hN0r]
      have := mul_le_mul_of_nonneg_left (hL t) hNr.le
      linarith
    linarith
  set x1 : Fin N → ℝ := fun n => C0.x (f n) with hx1
  set y1 : Fin N → ℝ := fun n => C0.y (f n) with hy1
  have hθ1 : ∀ s ∈ S0, ∀ n, s * x1 n - y1 n ≠ θ0 s := fun s _ n => (hθ0 s (f n)).2
  obtain ⟨x2, y2, hx2, hpair2, hS2, hside2⟩ := exists_generic_perturb x1 y1 S0 θ0 hθ1
  obtain ⟨x3, y3, S, φ, mu, kap, hmu0, hφmono, hmemS, hvl3, hx3inj, hpair3,
    hS3, hcover, hS01, hx01⟩ := exists_normalized_sweep x2 y2 S0 hx2 hpair2 hS2
  set k' := ⌊(N : ℝ) * k0 / N0⌋₊ with hk'
  have hq0 : (0 : ℝ) ≤ (N : ℝ) * k0 / N0 := by positivity
  have hk'1 : (k' : ℝ) ≤ (N : ℝ) * k0 / N0 := Nat.floor_le hq0
  have hk'2 : (N : ℝ) * k0 / N0 - 1 < k' := Nat.sub_one_lt_floor _
  have hk'N : k' ≤ N := by
    have : (N : ℝ) * k0 / N0 ≤ N := by
      rw [div_le_iff₀ hN0r]
      have : (k0 : ℝ) ≤ N0 := by exact_mod_cast hk0N0
      exact mul_le_mul_of_nonneg_left this hNr.le
    exact_mod_cast hk'1.trans this
  have hgen3 : ∀ s ∈ S0, GenAt x3 y3 (φ s) := by
    intro s hs i j he
    by_contra hij
    have := eq_csl_of_vl_eq (hx3inj.ne hij) he
    exact hS3 i j hij (this ▸ hmemS s hs)
  set A : ℝ → Finset (Fin N) := fun s => univ.filter fun n => f n ∈ M0 s with hA
  have hAtop : ∀ s ∈ S0, topSet x3 y3 (A s).card (φ s) = A s := by
    intro s hs
    have hno : ∀ n, vl x3 y3 n (φ s) ≠ mu * θ0 s + kap * φ s := by
      intro n he
      rw [hvl3] at he
      exact (hside2 s hs n).1 (mul_left_cancel₀ hmu0.ne' (by unfold vl at he; linarith))
    have hfil : (univ.filter fun n => mu * θ0 s + kap * φ s < vl x3 y3 n (φ s)) = A s := by
      ext n
      simp only [mem_filter, mem_univ, true_and, hA]
      rw [hvl3]
      have h1 : (mu * θ0 s + kap * φ s < mu * vl x2 y2 n s + kap * φ s) ↔
          θ0 s < s * x2 n - y2 n := by
        constructor
        · intro h
          exact lt_of_mul_lt_mul_left (by linarith : mu * θ0 s < mu * vl x2 y2 n s) hmu0.le
        · intro h
          have := mul_lt_mul_of_pos_left h hmu0
          unfold vl; linarith
      rw [h1, (hside2 s hs n).2]
      exact ((hθ0 s (f n)).1).symm
    have := topSet_eq_of_card (x := x3) (y := y3) (s := φ s) hno (k := (A s).card) (by rw [hfil])
    rw [this, hfil]
  refine ⟨x3, y3, S, fun t => φ (I0.u t), fun t => φ (I0.v t), k', hx3inj, hpair3,
    ⟨φ (I0.u ⟨0, hm⟩), hmemS _ (huS0 _)⟩, hS3, hS01, hcover, hx01,
    fun t => hmemS _ (huS0 t), fun t => hmemS _ (hvS0 t),
    fun t => hφmono (I0.lt t), fun t t' h => hφmono.monotone (I0.disj t t' h), hk'N, fun t => ?_⟩
  set su := I0.u t
  set sv := I0.v t
  have hAu := hAtop su (huS0 t)
  have hAv := hAtop sv (hvS0 t)
  set Mu := topSet x3 y3 k' (φ su)
  set Mv := topSet x3 y3 k' (φ sv)
  have hsub : A su \ A sv ⊆ ((Mu \ Mv) ∪ (A su \ Mu)) ∪ (Mv \ A sv) := by
    intro n hn
    rw [mem_sdiff] at hn
    simp only [mem_union, mem_sdiff]
    by_cases h1 : n ∈ Mu
    · by_cases h2 : n ∈ Mv
      · right; exact ⟨h2, hn.2⟩
      · left; left; exact ⟨h1, h2⟩
    · left; right; exact ⟨hn.1, h1⟩
  have hc1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hAuN : (A su).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  have hAvN : (A sv).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  have hd1 : (((A su) \ Mu).card : ℝ) ≤ max (((A su).card : ℝ) - k') 0 := by
    have := card_topSet_sdiff (hgen3 su (huS0 t)) hAuN hk'N
    rwa [hAu] at this
  have hd2 : ((Mv \ A sv).card : ℝ) ≤ max ((k' : ℝ) - (A sv).card) 0 := by
    have := card_topSet_sdiff (hgen3 sv (hvS0 t)) hk'N hAvN
    rwa [hAv] at this
  have hAA : (A su \ A sv) = univ.filter fun n => f n ∈ M0 su \ M0 sv := by
    ext n; simp [hA, mem_sdiff]
  have hu1 := abs_lt.mp (hgu t)
  have hv1 := abs_lt.mp (hgv t)
  have hL1 := hgL t
  rw [← hAA] at hL1
  have hm1 : max (((A su).card : ℝ) - k') 0 ≤ ε * N + 1 := by
    apply max_le
    · have : ((A su).card : ℝ) < (N : ℝ) * k0 / N0 + ε * N := by
        have := hu1.2; simp only [hA] at this ⊢; linarith
      linarith
    · positivity
  have hm2 : max ((k' : ℝ) - (A sv).card) 0 ≤ ε * N + 1 := by
    apply max_le
    · have : (N : ℝ) * k0 / N0 - ε * N < ((A sv).card : ℝ) := by
        have := hv1.1; simp only [hA] at this ⊢; linarith
      linarith
    · positivity
  have hc1r : ((A su \ A sv).card : ℝ) ≤ ((Mu \ Mv).card : ℝ) + ((A su \ Mu).card : ℝ) +
      ((Mv \ A sv).card : ℝ) := by exact_mod_cast hc1
  rw [Nat.ceil_le]
  rw [hε] at hL1 hm1 hm2
  linarith

end Halving.Flags
