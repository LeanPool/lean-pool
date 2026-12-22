/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Core.DFun
public import LeanPool.PlanarHalvingLines.Core.DExp
public import LeanPool.PlanarHalvingLines.Core.Power
public import LeanPool.PlanarHalvingLines.Core.Lemma2_2
public import LeanPool.PlanarHalvingLines.Core.Lemma4_1
public import LeanPool.PlanarHalvingLines.Forks.DyadicRanges

/-! # The fixed-rank sweep application of Lemma 4.1 -/

@[expose] public section

namespace Halving.SlopeTreeGeom

open Finset
open Halving.Forks

/-- The cl lemma4 1 given by `if h : 0 < ξ then Classical.choose (lemma4_1_sparse h b) else 0`. -/
noncomputable def CL_lemma4_1 (ξ : ℝ) (b : ℕ) : ℝ :=
  if h : 0 < ξ then Classical.choose (lemma4_1_sparse h b) else 0

theorem CL_lemma4_1_nonneg (ξ : ℝ) (b : ℕ) : 0 ≤ CL_lemma4_1 ξ b := by
  unfold CL_lemma4_1
  split_ifs with h
  · exact (Classical.choose_spec (lemma4_1_sparse h b)).1.le
  · exact le_rfl

theorem CL_lemma4_1_spec {ξ : ℝ} (h : 0 < ξ) (b : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (T : TSys ι n) (hv : T.Valid) (hr : T.FixedRank) (s₀ : ℝ)
    (hB : DyadicMult (fun t => T.s t - s₀) b) :
    T.adjDistSum ≤ CL_lemma4_1 ξ b * (n : ℝ) ^ ξ * T.mass univ := by
  have e : CL_lemma4_1 ξ b = Classical.choose (lemma4_1_sparse h b) := dite_eq_left h
  rw [e]
  exact (Classical.choose_spec (lemma4_1_sparse h b)).2 T hv hr s₀ 0 0 (Or.inl hB)

section Thr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι)

/-- The numerical threshold of used in the slope tree geometric estimate. -/
noncomputable def thrOf (R : ℕ) (s : ℝ) : ℝ :=
  if h : (univ.filter fun i => i ∉ C.marked R s).Nonempty then
    (univ.filter fun i => i ∉ C.marked R s).sup' h (fun i => C.val i s)
  else if h' : (univ : Finset ι).Nonempty then univ.inf' h' (fun i => C.val i s) - 1 else 0

theorem thrOf_spec (R : ℕ) (s : ℝ) (i : ι) : thrOf C R s < C.val i s ↔ i ∈ C.marked R s := by
  unfold thrOf
  split_ifs with h h'
  · constructor
    · intro hlt
      by_contra hni
      have hm : i ∈ univ.filter (fun i => i ∉ C.marked R s) := mem_filter.2 ⟨mem_univ i, hni⟩
      have := Finset.le_sup' (fun j => C.val j s) hm
      linarith
    · intro hi
      rw [Finset.sup'_lt_iff]
      intro j hj
      exact DFunAux.lt_of_not_marked C (mem_filter.1 hj).2 hi
  · constructor
    · intro _
      by_contra hni
      have hm : i ∈ univ.filter (fun i => i ∉ C.marked R s) := mem_filter.2 ⟨mem_univ i, hni⟩
      exact h ⟨i, hm⟩
    · intro _
      have := Finset.inf'_le (fun j => C.val j s) (mem_univ i)
      linarith
  · exact absurd ⟨i, mem_univ i⟩ h'

/-- The rk sys given by `C.x y := C.y μ := fun _ => w s := sl a := fun k => thrOf C R (sl k)`. -/
noncomputable def rkSys (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) : TSys ι n where
  x := C.x
  y := C.y
  μ := fun _ => w
  s := sl
  a := fun k => thrOf C R (sl k)

theorem rkSys_Mk (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (k : Fin n) (i : ι) :
    (rkSys C R w sl).Mk k i ↔ i ∈ C.marked R (sl k) :=
  thrOf_spec C R (sl k) i

theorem rkSys_markedSet (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (k : Fin n) :
    (rkSys C R w sl).markedSet k = C.marked R (sl k) := by
  classical
  ext i
  simp only [TSys.markedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rkSys_Mk C R w sl k i

theorem rkSys_mass (R : ℕ) (w : ℝ) {n : ℕ} (sl : Fin n → ℝ) (U : Finset ι) :
    (rkSys C R w sl).mass U = w * U.card := by
  change ∑ i ∈ U, w = w * U.card
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end Thr

open Classical in
theorem rk_bound {ξ : ℝ} (hξ : 0 < ξ) (b1 : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Sweep ι) (R : ℕ) {w : ℝ} (hw : 0 ≤ w) (σ : ℕ → ℝ) (E : Finset ℕ)
    (hσ : ∀ e ∈ E, ∀ e' ∈ E, e < e' → σ e < σ e')
    (hgen : ∀ e ∈ E, C.Generic (σ e)) (s₀ : ℝ) (hne : ∀ e ∈ E, σ e ≠ s₀)
    (hdyadicRange : ∀ (pos : Bool) (i : ℤ), (E.filter fun e => inDyadicRange s₀ pos i
        (σ e)).card ≤ b1)
    {κ : Type*} (K : Finset κ) (a b : κ → ℕ) (ha : ∀ k ∈ K, a k ∈ E) (hb : ∀ k ∈ K, b k ∈ E)
    (hab : ∀ k ∈ K, a k < b k) (hcons : ∀ k ∈ K, ∀ e ∈ E, ¬ (a k < e ∧ e < b k))
    (hinj : ∀ k ∈ K, ∀ k' ∈ K, a k = a k' → k = k') :
    ∑ k ∈ K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ) ≤
      CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * (w * Fintype.card ι) := by
  classical
  set e := E.orderEmbOfFin rfl with he
  have hmemE : ∀ t, e t ∈ E := fun t => Finset.orderEmbOfFin_mem E rfl t
  have hrange : ∀ x ∈ E, ∃ t, e t = x := by
    intro x hx
    have : x ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hx
    exact this
  set sl : Fin E.card → ℝ := fun t => σ (e t) with hsl
  set T := rkSys C R w sl with hT
  have hv : T.Valid :=
    { hx := C.hx
      hs := fun t t' htt => hσ _ (hmemE t) _ (hmemE t') (e.strictMono htt)
      hμ := fun _ => hw }
  have hfr : T.FixedRank := by
    intro t t'
    rw [hT, rkSys_markedSet, rkSys_markedSet, rkSys_mass, rkSys_mass,
      DFunAux.card_marked C (hgen _ (hmemE t)), DFunAux.card_marked C (hgen _ (hmemE t'))]
  have hB : DyadicMult (fun t => T.s t - s₀) b1 := by
    refine ⟨fun t => sub_ne_zero.2 (hne _ (hmemE t)), fun pos i => ?_⟩
    refine le_trans ?_ (hdyadicRange pos i)
    rw [← Finset.card_map e.toEmbedding]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_filter] at ht ⊢
    obtain ⟨-, h1, h2, h3⟩ := ht
    have hne' : σ (e t) - s₀ ≠ 0 := sub_ne_zero.2 (hne _ (hmemE t))
    refine ⟨hmemE t, ?_, h2, h3⟩
    change if pos then 0 < σ (e t) - s₀ else σ (e t) - s₀ < 0
    cases pos
    · simp only [Bool.false_eq_true, iff_false, not_lt] at h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne h1 hne'
    · simp only [↓reduceIte]
      exact h1.2 rfl
  have hL := CL_lemma4_1_spec hξ b1 T hv hfr s₀ hB
  rw [hT, rkSys_mass] at hL
  rw [Finset.card_univ] at hL
  choose idx hidx using fun k : K => hrange _ (ha k k.property)
  have hsucc : ∀ k : K, ∃ h : (idx k).val + 1 < E.card, e ⟨(idx k).val + 1, h⟩ = b k := by
    intro k
    obtain ⟨t', ht'⟩ := hrange _ (hb k k.property)
    have hlt : idx k < t' := by
      rw [← e.lt_iff_lt, hidx k, ht']
      exact hab k k.property
    have heq : t'.val = (idx k).val + 1 := by
      by_contra hne'
      have h1 : (idx k).val + 1 < t'.val := by
        have := Fin.lt_def.1 hlt
        omega
      have h2 : (idx k).val + 1 < E.card := lt_trans h1 t'.isLt
      have c1 : e (idx k) < e ⟨(idx k).val + 1, h2⟩ := e.strictMono (Fin.lt_def.2 (by simp))
      have c2 : e ⟨(idx k).val + 1, h2⟩ < e t' := e.strictMono (Fin.lt_def.2 (by simpa using h1))
      rw [hidx k] at c1
      rw [ht'] at c2
      exact hcons k k.property _ (hmemE _) ⟨c1, c2⟩
    have h2 : (idx k).val + 1 < E.card := by rw [← heq]; exact t'.isLt
    refine ⟨h2, ?_⟩
    rw [← ht']
    congr 1
    exact Fin.ext heq.symm
  set g : Fin E.card → ℝ := fun t => if h : t.val + 1 < E.card then T.dist t ⟨t.val + 1, h⟩ else 0
    with hg
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    simp only [hg]
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => hw
    · exact le_rfl
  have hadj : T.adjDistSum = ∑ t, g t := rfl
  have hterm : ∀ k : K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ) =
      g (idx k) := by
    intro k
    obtain ⟨h2, hb'⟩ := hsucc k
    simp only [hg, dite_eq_left h2]
    unfold TSys.dist
    rw [hT, rkSys_markedSet, rkSys_markedSet, rkSys_mass]
    simp only [hsl, hb', hidx k]
  have hidx_inj : Function.Injective idx := by
    intro k k' h
    apply Subtype.ext
    apply hinj k k.property k' k'.property
    rw [← hidx k, ← hidx k', h]
  rw [← Finset.sum_coe_sort K]
  calc ∑ k : K, w * ((C.marked R (σ (a k)) \ C.marked R (σ (b k))).card : ℝ)
      = ∑ k : K, g (idx k) := Finset.sum_congr rfl (fun k _ => hterm k)
    _ = ∑ t ∈ univ.image idx, g t := (Finset.sum_image hidx_inj.injOn).symm
    _ ≤ ∑ t, g t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => hg0 t)
    _ = T.adjDistSum := hadj.symm
    _ ≤ _ := by
      have : (Fintype.card ι : ℝ) * w = w * Fintype.card ι := by ring
      calc T.adjDistSum ≤ CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * (w * (Fintype.card ι : ℕ)) := hL
        _ = _ := rfl

end Halving.SlopeTreeGeom
