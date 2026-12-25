/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.OrderedPathRamsey.Defs
public import LeanPool.OrderedPathRamsey.Chain
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Level splitting by cones and chunks
-/

@[expose] public section

namespace GJJ2401

open Finset

variable {α : Type*} [LinearOrder α]

open scoped Classical in
/-- cone of `S` inside `X`: vertices above `S` with at least `t` `G`-neighbours in `S` -/
noncomputable def cone (G : SimpleGraph α) (t : ℕ) (X S : Finset α) : Finset α :=
  X.filter (fun v => (∀ x ∈ S, x < v) ∧ t ≤ (S.filter (fun x => G.Adj x v)).card)

open scoped Classical in
/-- witness: a set of size `s₁` that is the last set of a chain of length `≥ ℓ₁` in `X`
whose first set has size `≥ s` -/
def Wit (G : SimpleGraph α) (t s s₁ ℓ₁ : ℕ) (X S : Finset α) : Prop :=
  S.card = s₁ ∧ ∃ A m, ℓ₁ ≤ m ∧ s ≤ A.card ∧ Tail G t X A m S

open scoped Classical in
/-- Claims A, B and (T). -/
theorem level_split (G : SimpleGraph α) (t s s₁ M ℓ₁ ℓ₂ q : ℕ) (X : Finset α)
    (ht : 1 ≤ t) (hs₁ : t ≤ s₁) (hs : 2 * s₁ ≤ s) (hsM : M * (t * 2 ^ s₁) ≤ s)
    (hfree : ¬ HasQ G t s X (ℓ₁ + ℓ₂)) (hq : X.card < M * (q + 1)) :
    ∃ Z A' U : Finset α, Z ⊆ X ∧ A' ⊆ X ∧ U ⊆ X ∧ X.card ≤ Z.card + A'.card + U.card ∧
      ¬ HasQ G t s Z ℓ₁ ∧ ¬ HasQ G t s A' ℓ₂ ∧
      ∀ S, Wit G t s s₁ ℓ₁ X S → (cone G t X S ∩ U).card ≤ q := by
  obtain ⟨F, hFM, hFW, hFq⟩ := exists_cover (Wit G t s s₁ ℓ₁ X) (cone G t X) X
    (fun S => Finset.filter_subset _ _) M q hq
  obtain ⟨A', hA'⟩ : ∃ A', A' = F.biUnion (cone G t X) := ⟨_, rfl⟩
  rw [← hA'] at hFq
  obtain ⟨Aall, hAall⟩ :
    ∃ Aall, Aall = X.filter (fun v => ∃ S, Wit G t s s₁ ℓ₁ X S ∧ v ∈ cone G t X S) := ⟨_, rfl⟩
  have hAallX : Aall ⊆ X := hAall ▸ Finset.filter_subset _ _
  have hA'X : A' ⊆ X := by
    rw [hA']
    exact Finset.biUnion_subset.mpr (fun S _ => Finset.filter_subset _ _)
  have hA'all : A' ⊆ Aall := by
    intro v hv
    have hv' := hv
    rw [hA'] at hv'
    obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hv'
    rw [hAall]
    exact Finset.mem_filter.mpr ⟨hA'X hv, S, hFW S hS, hvS⟩
  refine ⟨X \ Aall, A', Aall \ A', Finset.sdiff_subset, hA'X,
    Finset.sdiff_subset.trans hAallX, ?_, ?_, ?_, ?_⟩
  · have h1 : (X \ Aall).card = X.card - Aall.card := Finset.card_sdiff_of_subset hAallX
    have h2 : (Aall \ A').card = Aall.card - A'.card := Finset.card_sdiff_of_subset hA'all
    have h3 : Aall.card ≤ X.card := Finset.card_le_card hAallX
    have h4 : A'.card ≤ Aall.card := Finset.card_le_card hA'all
    omega
  · -- Claim A
    rintro ⟨A, S, m, hm, hT, hA, hS⟩
    obtain ⟨L, hL, hLc, hlow⟩ := exists_lower S s₁ (by omega)
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    have hTX : Tail G t X A m L := (hT.mono Finset.sdiff_subset).shrink hL hLne
    have hW : Wit G t s s₁ ℓ₁ X L := ⟨hLc, A, m, hm, hA, hTX⟩
    have hne : (S \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hL]; omega
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_sdiff] at hv
    have hvZ := hT.last_sub hv.1
    rw [Finset.mem_sdiff] at hvZ
    apply hvZ.2
    rw [hAall]
    refine Finset.mem_filter.mpr ⟨hvZ.1, L, hW, Finset.mem_filter.mpr ⟨hvZ.1, ?_, ?_⟩⟩
    · intro x hx; exact hlow x hx v hv.1 hv.2
    · have hfl : L.filter (fun x => G.Adj x v) = L := by
        apply Finset.filter_true_of_mem
        intro x hx
        exact hT.last_clq x (hL hx) v hv.1 (fun h => hv.2 (h ▸ hx))
      rw [hfl, hLc]; exact hs₁
  · -- Claim B
    rintro ⟨Y, S', m', hm', hT, hY, hS'⟩
    have hYA : Y ⊆ A' := hT.first_sub
    have hb : 1 ≤ t * 2 ^ s₁ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hex : ∃ S ∈ F, t * 2 ^ s₁ ≤ (Y ∩ cone G t X S).card := by
      by_contra hcon
      simp only [not_exists, not_and, not_le] at hcon
      have h1 : Y = F.biUnion (fun S => Y ∩ cone G t X S) := by
        ext y; constructor
        · intro hy
          have hy' := hYA hy
          rw [hA'] at hy'
          obtain ⟨S, hS, hyS⟩ := Finset.mem_biUnion.mp hy'
          exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_inter.mpr ⟨hy, hyS⟩⟩
        · intro hy
          obtain ⟨S, hS, hyS⟩ := Finset.mem_biUnion.mp hy
          exact (Finset.mem_inter.mp hyS).1
      have h2 : Y.card ≤ ∑ S ∈ F, (Y ∩ cone G t X S).card := by
        conv_lhs => rw [h1]
        exact Finset.card_biUnion_le
      have h3 : ∑ S ∈ F, ((Y ∩ cone G t X S).card + 1) ≤ ∑ _S ∈ F, (t * 2 ^ s₁) :=
        Finset.sum_le_sum (fun S hS => hcon S hS)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one] at h3
      have h4 : F.card * (t * 2 ^ s₁) ≤ M * (t * 2 ^ s₁) := Nat.mul_le_mul_right _ hFM
      have h5 : F = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [h5, Finset.biUnion_empty] at h1
      rw [h1, Finset.card_empty] at hY
      omega
    obtain ⟨S, hSF, hSc⟩ := hex
    obtain ⟨hS₁, A, m, hm, hA, hTA⟩ := hFW S hSF
    have hdeg : ∀ y ∈ Y ∩ cone G t X S, t ≤ (S.filter (fun x => G.Adj x y)).card := by
      intro y hy
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.2
    obtain ⟨U, hUS, U', hU'Y, hUc, hU'c, hcpl⟩ := exists_biclique G t S (Y ∩ cone G t X S) hdeg
      (by rw [hS₁]; exact hSc) (Finset.card_pos.mp (by omega))
    have hbelow : Below U U' := by
      intro a ha b hb'
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hU'Y hb')).2).2.1 a (hUS ha)
    have hglue := hTA.glue ht hUS hUc (hU'Y.trans Finset.inter_subset_left) hU'c hbelow hcpl
      (hT.mono hA'X)
    exact hfree ⟨A, S', m + m', by omega, hglue, hA, hS'⟩
  · -- (T)
    intro S hS
    refine le_trans (Finset.card_le_card ?_) (hFq S hS)
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    exact Finset.mem_sdiff.mpr ⟨hv.1, hv.2.2⟩

/-! ### Chunks -/

open scoped Classical in
/-- rank of `u` in `U` -/
noncomputable def rk (U : Finset α) (u : α) : ℕ := (U.filter (· < u)).card

open scoped Classical in
lemma rk_lt_rk {U : Finset α} {u v : α} (hu : u ∈ U) (huv : u < v) : rk U u < rk U v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, fun h => lt_irrefl u (Finset.mem_filter.mp h).2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans huv⟩

open scoped Classical in
lemma rk_lt_card {U : Finset α} {u : α} (hu : u ∈ U) : rk U u < U.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨u, hu, fun h => lt_irrefl u (Finset.mem_filter.mp h).2⟩

open scoped Classical in
lemma rk_injOn (U : Finset α) : Set.InjOn (rk U) ↑U := by
  intro u hu v hv h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact absurd h (rk_lt_rk hu h').ne
  · exact absurd h (rk_lt_rk hv h').ne'

open scoped Classical in
/-- `a`-th chunk of `U` (chunks of `w` consecutive elements) -/
noncomputable def chunk (U : Finset α) (w a : ℕ) : Finset α := U.filter (fun u => rk U u / w = a)

open scoped Classical in
lemma chunk_sub (U : Finset α) (w a : ℕ) : chunk U w a ⊆ U := Finset.filter_subset _ _

open scoped Classical in
lemma chunk_card_le (U : Finset α) (w a : ℕ) (hw : 1 ≤ w) : (chunk U w a).card ≤ w := by
  have h : (chunk U w a).card ≤ (Finset.Ico (a * w) (a * w + w)).card := by
    apply Finset.card_le_card_of_injOn (rk U)
    · intro u hu
      rw [Finset.mem_coe, chunk, Finset.mem_filter] at hu
      rw [Finset.mem_coe, Finset.mem_Ico]
      have h1 := Nat.div_add_mod (rk U u) w
      have h2 := Nat.mod_lt (rk U u) (by omega : w > 0)
      rw [hu.2] at h1
      have h3 : a * w = w * a := mul_comm a w
      constructor <;> omega
    · exact (rk_injOn U).mono (fun u hu => chunk_sub U w a hu)
  simpa using h

open scoped Classical in
lemma chunk_below (U : Finset α) (w : ℕ) {a b : ℕ} (hab : a < b) :
    Below (chunk U w a) (chunk U w b) := by
  intro u hu v hv
  rw [chunk, Finset.mem_filter] at hu hv
  by_contra h
  have hvu : v ≤ u := not_lt.mp h
  have h1 : rk U v ≤ rk U u := by
    rcases eq_or_lt_of_le hvu with h' | h'
    · rw [h']
    · exact (rk_lt_rk hv.1 h').le
  have h2 := Nat.div_le_div_right (c := w) h1
  omega

open scoped Classical in
lemma chunk_cover (U : Finset α) (K w : ℕ) (hK : 1 ≤ K) (hcov : U.card ≤ K * w + K) :
    U.card ≤ ((Finset.range K).biUnion (chunk U w)).card + K := by
  have hsplit : U = (Finset.range K).biUnion (chunk U w) ∪
      U.filter (fun u => K ≤ rk U u / w) := by
    ext u; constructor
    · intro hu
      by_cases h : rk U u / w < K
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_range.mpr h, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, not_lt.mp h⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with h | h
      · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
        exact chunk_sub U w a ha
      · exact (Finset.mem_filter.mp h).1
  have hrest : (U.filter (fun u => K ≤ rk U u / w)).card ≤ K := by
    have h : (U.filter (fun u => K ≤ rk U u / w)).card ≤ (Finset.Ico (K * w) U.card).card := by
      apply Finset.card_le_card_of_injOn (rk U)
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        rw [Finset.mem_coe, Finset.mem_Ico]
        refine ⟨?_, rk_lt_card hu.1⟩
        by_cases hw : w = 0
        · have h2 := hu.2
          rw [hw, Nat.div_zero] at h2; omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mp hu.2
      · exact (rk_injOn U).mono (fun u hu => (Finset.mem_filter.mp hu).1)
    rw [Nat.card_Ico] at h
    omega
  have h3 := Finset.card_union_le ((Finset.range K).biUnion (chunk U w))
    (U.filter (fun u => K ≤ rk U u / w))
  rw [← hsplit] at h3
  omega

/-! ### Claim C -/

open scoped Classical in
/-- the dense part: vertices of a chunk with many `G`-neighbours in some later chunk -/
noncomputable def denseV (G : SimpleGraph α) (U : Finset α) (w K H : ℕ) : Finset α :=
  U.filter (fun v => ∃ a b, a < b ∧ b < K ∧ v ∈ chunk U w a ∧
    w ≤ 4 * H * ((chunk U w b).filter (fun u => G.Adj v u)).card)

open scoped Classical in
theorem dense_free (G : SimpleGraph α) (t s s₁ ℓ₁ q K w H : ℕ) (X U : Finset α) (hUX : U ⊆ X)
    (hw : 1 ≤ w) (hs₁ : 1 ≤ s₁) (hK : K * K * s₁ ≤ s)
    (hT : ∀ S, Wit G t s s₁ ℓ₁ X S → (cone G t X S ∩ U).card ≤ q)
    (hcnt : 4 * H * (q * s₁ + w * t) < s₁ * w) :
    ¬ HasQ G t s (denseV G U w K H) ℓ₁ := by
  rintro ⟨A, S, m, hm, hTl, hA, hS⟩
  have hSV : S ⊆ denseV G U w K H := hTl.last_sub
  have hch : ∀ v ∈ S, ∃ p : ℕ × ℕ, p ∈ Finset.range K ×ˢ Finset.range K ∧ p.1 < p.2 ∧
      v ∈ chunk U w p.1 ∧
      w ≤ 4 * H * ((chunk U w p.2).filter (fun u => G.Adj v u)).card := by
    intro v hv
    obtain ⟨a, b, hab, hb, hva, hd⟩ := (Finset.mem_filter.mp (hSV hv)).2
    exact ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hb⟩, hab, hva, hd⟩
  choose! f hf using hch
  have hKpos : 1 ≤ K := by
    obtain ⟨v, hv⟩ := hTl.last_nonempty
    have h := (Finset.mem_product.mp (hf v hv).1).2
    rw [Finset.mem_range] at h; omega
  obtain ⟨p, hp, hfib⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := Finset.range K ×ˢ Finset.range K) (f := f) (n := s₁) (fun v hv => (hf v hv).1)
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hKpos, Finset.mem_range.mpr hKpos⟩⟩
    (by rw [Finset.card_product, Finset.card_range]; omega)
  obtain ⟨S₀, hS₀, hS₀c⟩ := Finset.exists_subset_card_eq hfib
  have hS₀S : S₀ ⊆ S := hS₀.trans (Finset.filter_subset _ _)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have hprop : ∀ v ∈ S₀, p.1 < p.2 ∧ v ∈ chunk U w p.1 ∧
      w ≤ 4 * H * ((chunk U w p.2).filter (fun u => G.Adj v u)).card := by
    intro v hv
    have h1 := Finset.mem_filter.mp (hS₀ hv)
    have h2 := hf v h1.1
    rw [h1.2] at h2
    exact h2.2
  have hWit : Wit G t s s₁ ℓ₁ X S₀ :=
    ⟨hS₀c, A, m, hm, hA, (hTl.mono ((Finset.filter_subset _ _).trans hUX)).shrink hS₀S hS₀ne⟩
  have hq := hT S₀ hWit
  have hdc : ∑ v ∈ S₀, ((chunk U w p.2).filter (fun u => G.Adj v u)).card =
      ∑ u ∈ chunk U w p.2, (S₀.filter (fun v => G.Adj v u)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hL : s₁ * w ≤ 4 * H * ∑ v ∈ S₀, ((chunk U w p.2).filter (fun u => G.Adj v u)).card := by
    rw [Finset.mul_sum]
    calc s₁ * w = ∑ _v ∈ S₀, w := by rw [Finset.sum_const, smul_eq_mul, hS₀c]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => (hprop v hv).2.2)
  have hR : ∑ u ∈ chunk U w p.2, (S₀.filter (fun v => G.Adj v u)).card ≤ q * s₁ + w * t := by
    have h1 : ∀ u ∈ chunk U w p.2, (S₀.filter (fun v => G.Adj v u)).card ≤
        (if u ∈ cone G t X S₀ then s₁ else 0) + t := by
      intro u hu
      by_cases huc : u ∈ cone G t X S₀
      · rw [ite_eq_left huc]
        have h := Finset.card_le_card (Finset.filter_subset (fun v => G.Adj v u) S₀)
        omega
      · rw [ite_eq_right huc]
        by_contra hcon
        apply huc
        refine Finset.mem_filter.mpr ⟨hUX (chunk_sub U w _ hu), ?_, by omega⟩
        intro x hx
        exact chunk_below U w (hprop x hx).1 x (hprop x hx).2.1 u hu
    have h2 : ((chunk U w p.2).filter (fun u => u ∈ cone G t X S₀)).card ≤ q := by
      refine le_trans (Finset.card_le_card ?_) hq
      intro u hu
      rw [Finset.mem_filter] at hu
      exact Finset.mem_inter.mpr ⟨hu.2, chunk_sub U w _ hu.1⟩
    have h3 := chunk_card_le U w p.2 hw
    calc _ ≤ ∑ u ∈ chunk U w p.2, ((if u ∈ cone G t X S₀ then s₁ else 0) + t) :=
          Finset.sum_le_sum h1
      _ = ((chunk U w p.2).filter (fun u => u ∈ cone G t X S₀)).card * s₁ +
            (chunk U w p.2).card * t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, smul_eq_mul]
      _ ≤ q * s₁ + w * t :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h3)
  rw [hdc] at hL
  have h4 : 4 * H * ∑ u ∈ chunk U w p.2, (S₀.filter (fun v => G.Adj v u)).card ≤
      4 * H * (q * s₁ + w * t) := Nat.mul_le_mul_left _ hR
  omega

end GJJ2401
