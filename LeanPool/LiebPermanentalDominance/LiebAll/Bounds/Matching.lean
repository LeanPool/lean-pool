/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The matching factor for signed cycle sums

A family of b-cliques in a graph of clique number at most m has weighted density
at most that of the uniform law on an m-clique. At an optimal distribution the
derivative at each active vertex is b times the density. Some active vertex sees
at most (m-1)/m of the mass, by covering the support by the non-neighborhoods of
a maximal clique. Apply induction to the link of that vertex.
-/

public section

namespace Lieb.Matching
open Finset Filter Topology
variable {α : Type*} [DecidableEq α]

/-- The generating polynomial with one monomial per allowed set. -/
@[expose] noncomputable def weight (T : Finset (Finset α)) (w : α → ℝ) : ℝ :=
  ∑ t ∈ T, ∏ i ∈ t, w i

/-- The residual edges that can accompany vertex x in the original edge family. -/
@[expose] def link (T : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (T.filter (x ∈ ·)).image (fun t => t.erase x)

theorem mem_link {T : Finset (Finset α)} {x : α} {u : Finset α} :
    u ∈ link T x ↔ x ∉ u ∧ insert x u ∈ T := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    obtain ⟨ht, hxt⟩ := mem_filter.mp ht
    exact ⟨notMem_erase _ _, by rwa [insert_erase hxt]⟩
  · rintro ⟨h, hu⟩
    exact mem_image.mpr ⟨insert x u, mem_filter.mpr ⟨hu, mem_insert_self ..⟩, erase_insert h⟩

theorem weight_add (T : Finset (Finset α)) (w : α → ℝ) (x : α) (a : ℝ) :
    weight T (fun i => if i = x then w i + a else w i) =
      weight T w + a * weight (link T x) w := by
  have hinj : Set.InjOn (fun t : Finset α => t.erase x) (↑(T.filter (x ∈ ·))) := by
    intro s hs t ht he
    simpa only [insert_erase (mem_filter.mp hs).2, insert_erase (mem_filter.mp ht).2]
      using congrArg (insert x) he
  unfold weight link
  rw [sum_image hinj, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : x ∈ t
  · rw [ite_eq_left h, ← mul_prod_erase t _ h, ← mul_prod_erase t w h, ite_eq_left rfl]
    have hprod : (∏ i ∈ t.erase x, if i = x then w i + a else w i) =
        ∏ i ∈ t.erase x, w i := prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [hprod, add_mul]
  · rw [ite_eq_right h, add_zero]
    exact prod_congr rfl fun i hi => ite_eq_right (fun e : i = x => h (e ▸ hi))

variable {s : Finset α} {T : Finset (Finset α)} {b : ℕ}

omit [DecidableEq α] in
private theorem optimal (hs : s.Nonempty)
    (hT : ∀ t ∈ T, t ⊆ s ∧ t.card = b + 1) :
    ∃ w : α → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ v : α → ℝ, (∀ i ∈ s, 0 ≤ v i) →
        weight T v ≤ (∑ i ∈ s, v i)^(b+1) * weight T w := by
  classical
  let D := Set.Icc (0 : α → ℝ) 1 ∩ {v | ∑ i ∈ s, v i = 1}
  have hc : IsCompact D := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  obtain ⟨x, hx⟩ := hs
  have hne : D.Nonempty := by
    refine ⟨fun i => if i = x then 1 else 0, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp; split <;> simp
    · simp; split <;> simp
    · change ∑ i ∈ s, (if i = x then (1 : ℝ) else 0) = 1
      simp [hx]
  have hcont : Continuous (weight T) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => continuous_apply i
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨w, fun i _ => hw.1.1 i, hw.2, ?_⟩
  intro v hv
  let S := ∑ i ∈ s, v i
  have hS : 0 ≤ S := sum_nonneg hv
  rcases hS.eq_or_lt with hz | hp
  · have hzero : weight T v = 0 := by
      apply sum_eq_zero
      intro t ht
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [(hT t ht).2]; omega : 0 < t.card)
      have his := (hT t ht).1 hi
      exact prod_eq_zero hi (le_antisymm ((single_le_sum hv his).trans hz.ge) (hv i his))
    change weight T v ≤ S^(b+1) * _
    simp [hzero, ← hz]
  let u := fun i => if i ∈ s then v i / S else 0
  have hu : u ∈ D := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · change 0 ≤ u i
      unfold u
      split
      · exact div_nonneg (hv _ ‹_›) hp.le
      · exact le_rfl
    · change u i ≤ 1
      unfold u
      split
      · exact (div_le_one hp).mpr (single_le_sum hv ‹_›)
      · exact zero_le_one
    · change ∑ i ∈ s, u i = 1
      rw [sum_congr rfl (g := fun i => v i / S) fun i hi => ite_eq_left hi,
        ← sum_div, div_self hp.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left (hmax hu) (pow_nonneg hp.le (b+1)))
  change weight T v ≤ S ^ (b+1) * weight T u
  unfold weight
  rw [mul_sum]
  refine sum_le_sum fun t ht => le_of_eq ?_
  rw [← (hT t ht).2, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [show u i = v i / S from ite_eq_left ((hT t ht).1 hi), mul_div_cancel₀ _ hp.ne']

private theorem derivative_at_active {w : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hop : ∀ v : α → ℝ, (∀ i ∈ s, 0 ≤ v i) →
        weight T v ≤ (∑ i ∈ s, v i)^(b+1) * weight T w)
    {x : α} (hx : x ∈ s) (hp : 0 < w x) :
    weight (link T x) w = (b+1 : ℝ) * weight T w := by
  have hloc : IsLocalMax (fun t : ℝ => weight T w + t * weight (link T x) w -
      (1 + t)^(b+1) * weight T w) 0 := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hp)] with t ht
    let v := fun i => if i = x then w i + t else w i
    have hv : ∀ i ∈ s, 0 ≤ v i := by
      intro i hi
      unfold v
      split
      · subst i; linarith
      · exact hw i hi
    have he : ∑ i ∈ s, v i = 1 + t := by
      rw [sum_congr rfl (g := fun i => w i + if i = x then t else 0) (by
        intro i hi; unfold v; split <;> simp), sum_add_distrib, hs]
      simp [hx]
    have h := hop v hv
    rw [he, show weight T v = _ from weight_add T w x t] at h
    simpa using sub_nonpos.mpr h
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (weight (link T x) w)).const_add
    (weight T w)).sub ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow (b+1)).mul_const (weight T w))
  simpa [sub_eq_zero] using hloc.hasDerivAt_eq_zero hd

variable {R : α → α → Prop} [DecidableRel R] {m : ℕ}

omit [DecidableEq α] in
/-- A vertex of positive mass with a light neighborhood. -/
private theorem light_vertex (hirr : ∀ i, ¬ R i i) (hsym : ∀ i j, R i j → R j i)
    (hcl : ∀ a ⊆ s, (a : Set α).Pairwise R → a.card ≤ m + 1)
    {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    ∃ x ∈ s, 0 < w x ∧ (∑ i ∈ s.filter (R x), w i) ≤ m / (m+1 : ℝ) := by
  classical
  let P := s.filter fun i => 0 < w i
  let A := P.powerset.filter (fun a : Finset α => (a : Set α).Pairwise R)
  have hne : ∅ ∈ A := by simp [A]
  obtain ⟨a, ha, hmax⟩ := exists_max_image A Finset.card ⟨_, hne⟩
  obtain ⟨haP, hap⟩ := mem_filter.mp ha
  have has := (mem_powerset.mp haP).trans (filter_subset _ _)
  have hcover : ∀ i ∈ P, ∃ x ∈ a, ¬ R x i := by
    intro i hi
    by_contra! hc
    have hia : i ∉ a := fun h => hirr i (hc i h)
    have hi' : insert i a ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp haP)), ?_⟩
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hxa
      · rcases mem_insert.mp hy with rfl | hy
        · exact (hne rfl).elim
        · exact hsym _ _ (hc y hy)
      · rcases mem_insert.mp hy with rfl | hy
        · exact hc _ hxa
        · exact hap hxa hy hne
    have := hmax (insert i a) hi'
    rw [card_insert_of_notMem hia] at this
    omega
  have ht : 1 ≤ ∑ x ∈ a, ∑ i ∈ s, if R x i then (0 : ℝ) else w i := by
    rw [sum_comm, ← hs]
    refine sum_le_sum fun i hi => ?_
    have hn : ∀ x ∈ a, 0 ≤ if R x i then (0 : ℝ) else w i := by
      intro x _; split; exacts [le_rfl, hw i hi]
    rcases (hw i hi).eq_or_lt with h | h
    · exact h.symm.le.trans (sum_nonneg hn)
    obtain ⟨x, hx, hn'⟩ := hcover i (mem_filter.mpr ⟨hi, h⟩)
    simpa only [ite_eq_right hn'] using single_le_sum hn hx
  have hpos : (0 : ℝ) < m+1 := by positivity
  by_contra! hh
  have hlt : (∑ x ∈ a, ∑ i ∈ s, if R x i then (0 : ℝ) else w i) <
      ∑ _x ∈ a, (1:ℝ)/(m+1) := by
    apply sum_lt_sum_of_nonempty
    · by_contra! h; norm_num [h] at ht
    intro x hx
    have h := hh x (has hx) (mem_filter.mp (mem_powerset.mp haP hx)).2
    have he : (∑ i ∈ s, if R x i then (0 : ℝ) else w i) + ∑ i ∈ s.filter (R x), w i = 1 := by
      rw [sum_filter, ← sum_add_distrib]
      exact (sum_congr rfl fun i _ => by split <;> simp).trans hs
    have hu : (m:ℝ)/(m+1) + 1/(m+1) = 1 := by rw [← add_div, div_self hpos.ne']
    linarith
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hlt
  have hc : (a.card:ℝ) ≤ m+1 := by exact_mod_cast hcl a has hap
  exact (ht.trans_lt hlt).not_ge ((div_le_one hpos).mpr hc)

omit [DecidableEq α] in
private theorem link_card (hsym : ∀ i j, R i j → R j i) (hirr : ∀ i, ¬ R i i)
    (hcl : ∀ a ⊆ s, (a : Set α).Pairwise R → a.card ≤ m + 1) {x : α} (hx : x ∈ s) :
    ∀ a ⊆ s.filter (R x), (a : Set α).Pairwise R → a.card ≤ m := by
  classical
  intro a ha hp
  have hxa : x ∉ a := fun h => hirr x (mem_filter.mp (ha h)).2
  have hu := hcl (insert x a) (insert_subset hx (ha.trans (filter_subset _ _))) (by
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl | hia
    · rcases mem_insert.mp hj with rfl | hja
      · exact False.elim (hne rfl)
      · exact (mem_filter.mp (ha hja)).2
    · rcases mem_insert.mp hj with rfl | hja
      · exact hsym _ _ (mem_filter.mp (ha hia)).2
      · exact hp hia hja hne)
  rwa [card_insert_of_notMem hxa, Nat.add_le_add_iff_right] at hu

omit [DecidableEq α] [DecidableRel R] in
/-- The weighted clique inequality, with a falling factorial counting ordered samples. -/
theorem clique_bound (hirr : ∀ i, ¬ R i i) (hsym : ∀ i j, R i j → R j i)
    (hcl : ∀ a ⊆ s, (a : Set α).Pairwise R → a.card ≤ m)
    (hb : b ≤ m) (hT : ∀ t ∈ T, t ⊆ s ∧ t.card = b ∧ (t : Set α).Pairwise R)
    (w : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    b.factorial * weight T w ≤ (m.descFactorial b : ℝ) * ((∑ i ∈ s, w i) / m)^b := by
  classical
  induction b generalizing m s T w with
  | zero =>
    have ht : T ⊆ {∅} := fun t h => mem_singleton.mpr (card_eq_zero.mp (hT t h).2.1)
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.descFactorial_zero, pow_zero, mul_one]
    calc
      _ ≤ ∑ t ∈ ({∅} : Finset (Finset α)), ∏ i ∈ t, w i := by
        apply sum_le_sum_of_subset_of_nonneg ht
        intro t h _
        simp [mem_singleton.mp h]
      _ = 1 := by simp
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases T.eq_empty_or_nonempty with ht | ⟨t, ht⟩
      · subst T
        simp only [weight, sum_empty, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
          (div_nonneg (sum_nonneg hw) (Nat.cast_nonneg _)) _)
      have hs : s.Nonempty := (card_pos.mp (by rw [(hT t ht).2.1]; omega : 0 < t.card)).mono
        (hT t ht).1
      obtain ⟨v, hv, hvs, hop⟩ := optimal hs (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1⟩)
        (T := T) (b := b)
      obtain ⟨x, hx, hxv, hxl⟩ := light_vertex hirr hsym hcl hv hvs
      have hd := derivative_at_active hv hvs hop hx hxv
      have hL : ∀ u ∈ link T x, u ⊆ s.filter (R x) ∧ u.card = b ∧ (u : Set α).Pairwise R := by
        intro u hu
        obtain ⟨hn, hux⟩ := mem_link.mp hu
        obtain ⟨hsub, hcard, hpair⟩ := hT _ hux
        rw [card_insert_of_notMem hn] at hcard
        refine ⟨fun i hi => mem_filter.mpr ⟨hsub (mem_insert_of_mem hi),
          hpair (mem_insert_self ..) (mem_insert_of_mem hi) (fun e => hn (e.symm ▸ hi))⟩,
          Nat.succ.inj hcard, ?_⟩
        exact fun i hi j hj hij => hpair (mem_insert_of_mem hi) (mem_insert_of_mem hj) hij
      have hi := ih (link_card hsym hirr hcl hx) (Nat.le_of_succ_le_succ hb) hL v
        (fun i hi => hv i (mem_filter.mp hi).1)
      have hfrac : (∑ i ∈ s.filter (R x), v i) / m ≤ 1/(m+1 : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · norm_num
        apply (div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m)).mpr
        exact hxl.trans_eq (by ring)
      have hbnd := hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (sum_nonneg (fun i h => hv i (mem_filter.mp h).1)) (Nat.cast_nonneg _))
        hfrac b) (Nat.cast_nonneg _))
      rw [hd] at hbnd
      refine (mul_le_mul_of_nonneg_left (hop w hw) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.factorial_succ, Nat.succ_descFactorial_succ]
      push_cast
      have hpos : (0:ℝ) < m+1 := by positivity
      calc
        _ = (∑ i ∈ s, w i)^(b+1) * (b.factorial * ((b+1 : ℝ) * weight T v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbnd (pow_nonneg (sum_nonneg hw) _)
        _ = _ := by rw [div_pow, div_pow, one_pow, pow_succ (m+1 : ℝ)]; field_simp
/-- Exactly `k!` injections `Fin k ↪ α` have a given image of size `k`. -/
private theorem card_embedding_map_eq [Fintype α] {k : ℕ} {S : Finset (α)} (hS : S.card = k) :
    (univ.filter (fun f : Fin k ↪ α => univ.map f = S)).card = k.factorial := by
  have hmem : ∀ (f : Fin k ↪ α), univ.map f = S → ∀ a, f a ∈ S := fun f hf a => by
    rw [← hf]; exact Finset.mem_map_of_mem f (mem_univ a)
  let E : {f : Fin k ↪ α // univ.map f = S} ≃ (Fin k ≃ S) :=
    { toFun := fun f => Equiv.ofBijective (fun a => ⟨f.val a, hmem f.val f.property a⟩) (by
        refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h =>
          f.val.injective (congrArg Subtype.val h), ?_⟩
        simp [hS])
      invFun := fun e => ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)), by
          ext b
          simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨a, rfl⟩; exact (e a).property
          · intro hb; exact ⟨e.symm ⟨b, hb⟩, by simp⟩⟩
      left_inv := fun f => by ext; rfl
      right_inv := fun e => by ext; rfl }
  have e0 : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_equiv e0, Fintype.card_fin]

/-- The ordered version sums over all ways to order each member of T. -/
theorem ordered_weight [Fintype α] (T : Finset (Finset α)) (w : α → ℝ)
    (hT : ∀ t ∈ T, t.card = b) :
    ∑ f ∈ univ.filter (fun f : Fin b ↪ α => univ.map f ∈ T), ∏ j, w (f j) =
      b.factorial * weight T w := by
  let U := univ.filter (fun f : Fin b ↪ α => univ.map f ∈ T)
  rw [← sum_fiberwise_of_maps_to (g := fun f : Fin b ↪ α => univ.map f) (t := T)
    (fun _ hf => (mem_filter.mp hf).2), weight, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have he : U.filter (fun f => univ.map f = t) =
      univ.filter (fun f : Fin b ↪ α => univ.map f = t) := by
    ext f
    simp only [U, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun e => e.symm ▸ ht
  rw [he, sum_congr rfl (g := fun _ => ∏ j ∈ t, w j) (by
    intro f hf; rw [← (mem_filter.mp hf).2, prod_map])]
  rw [sum_const, card_embedding_map_eq (hT _ ht), nsmul_eq_mul]

variable {n : ℕ}

/-- Keep the orientation when testing that no two edges share an endpoint. -/
@[expose] def ends (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

/-- The set of ordered pairs of distinct vertices for the matching comparison. -/
@[expose] def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 ≠ e.2

/-- The size-b edge families with pairwise disjoint endpoints. -/
@[expose] noncomputable def matchings (n b : ℕ) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact ((edges n).powersetCard b).filter fun t : Finset (Fin n × Fin n) =>
    (t : Set (Fin n × Fin n)).PairwiseDisjoint ends

theorem mem_matchings {t : Finset (Fin n × Fin n)} :
    t ∈ matchings n b ↔ (t ⊆ edges n ∧ t.card = b) ∧
      (t : Set (Fin n × Fin n)).PairwiseDisjoint ends := by
  classical
  rw [matchings, mem_filter, mem_powersetCard]

theorem matching_size {a : Finset (Fin n × Fin n)} (ha : a ⊆ edges n)
    (hd : (a : Set (Fin n × Fin n)).PairwiseDisjoint ends) : a.card ≤ n/2 := by
  have ht := card_le_univ (a.biUnion ends)
  rw [card_biUnion hd, Fintype.card_fin, sum_congr rfl (g := fun _ => 2) (by
    intro e he
    have hne := (mem_filter.mp (ha he)).2
    simp [ends, hne]), sum_const, smul_eq_mul] at ht
  omega

/-- Disjoint directed edges in the signed cycle expansion. No symmetry of the
weights is needed. For dᵢdⱼ|Aᵢⱼ|², the sum in the bound is the squared Frobenius norm. -/
theorem matching_bound (hb : b ≤ n / 2) (w : Fin n × Fin n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ f ∈ univ.filter (fun f : Fin b ↪ (Fin n × Fin n) => univ.map f ∈ matchings n b),
      ∏ j, w (f j) ≤
    ((n/2).descFactorial b : ℝ) / ((n/2 : ℕ) : ℝ)^b * (∑ e ∈ edges n, w e)^b := by
  let R := fun e f : Fin n × Fin n => Disjoint (ends e) (ends f)
  have hirr : ∀ e, ¬ R e e := by simp [R, ends]
  rw [ordered_weight _ _ (fun t ht => (mem_matchings.mp ht).1.2)]
  have h := clique_bound hirr (fun _ _ h => Disjoint.symm h)
    (fun _ ha hd => matching_size ha hd) hb
    (T := matchings n b) (s := edges n)
    (fun t ht => ⟨(mem_matchings.mp ht).1.1, (mem_matchings.mp ht).1.2, (mem_matchings.mp ht).2⟩)
    w (fun e _ => hw e)
  rw [div_pow] at h
  exact h.trans_eq (by ring)

end Lieb.Matching
