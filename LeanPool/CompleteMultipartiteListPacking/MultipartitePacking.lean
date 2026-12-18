/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.CompleteMultipartiteListPacking.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring

/-! # A lower bound on the list packing number of complete multipartite graphs -/

@[expose] public section

namespace CambieBatenburgDaviesKang230301246

/-! ### Complete Multipartite Graphs and Equivalence Transport -/

/-- Complete multipartite graph defined by a part-assignment map `partOf : V → P`:
two vertices are adjacent iff they belong to distinct parts. -/
def completeMultipartite {V P : Type*} (partOf : V → P) : SimpleGraph V where
  Adj u v := partOf u ≠ partOf v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Vertex set of `G_{m, d} = K_{2*m, 3*d}`: `m` parts of size `2` and `d` parts of size `3`. -/
abbrev GmdVert (m d : ℕ) : Type := (Fin m × Fin 2) ⊕ (Fin d × Fin 3)

/-- Part identifier of a vertex in `G_{m, d}`. -/
def gmdPart {m d : ℕ} : GmdVert m d → Fin m ⊕ Fin d
  | .inl (i, _) => .inl i
  | .inr (j, _) => .inr j

/-- The complete `(m + d)`-partite graph `G_{m, d} = K_{2*m, 3*d}`. -/
def gmdGraph (m d : ℕ) : SimpleGraph (GmdVert m d) :=
  completeMultipartite gmdPart

lemma isChoosable_transport_equiv {V W P : Type*} (partOf : V → P) (e : V ≃ W) {k : ℕ}
    (hc : IsChoosable (completeMultipartite partOf) k) :
    IsChoosable (completeMultipartite (fun w ↦ partOf (e.symm w))) k := by
  intro L hL
  obtain ⟨c, hmem, hadj⟩ := hc (fun v ↦ L (e v)) (fun v ↦ hL (e v))
  refine ⟨fun w ↦ c (e.symm w), fun w ↦ ?_, fun u w huw ↦ hadj huw⟩
  simpa using hmem (e.symm w)

lemma not_isListPackable_transport_equiv {V W P : Type*} (partOf : V → P) (e : V ≃ W) {k : ℕ}
    (hnp : ¬ IsListPackable (completeMultipartite partOf) k) :
    ¬ IsListPackable (completeMultipartite (fun w ↦ partOf (e.symm w))) k := by
  intro hp
  apply hnp
  intro L hL
  obtain ⟨p, hprop, hdisj⟩ := hp (fun w ↦ L (e.symm w)) (fun w ↦ hL (e.symm w))
  refine ⟨fun α v ↦ p α (e v), fun α ↦ ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun α β hne v ↦ ?_⟩
  · simpa using (hprop α).1 (e v)
  · exact (hprop α).2 (by simpa [completeMultipartite] using huv)
  · exact hdisj hne (e v)

/-! ### Monotonicity and the finite upper bound for list packability

The integral monotonicity argument is Lemma 3.1 of the initial release note. The finite upper
bound uses the vertex-by-vertex Hall extension from Section 3 of *Packing list-colourings*
(`arXiv:2110.05230v2`, proof of Theorem 9), specialized to lists. Both sources are linked
in `formalization.yaml`.
-/

lemma isChoosable_mono {V : Type*} {G : SimpleGraph V} {k k' : ℕ} (hk : k ≤ k')
    (hc : IsChoosable G k) : IsChoosable G k' := by
  intro L hL
  have hex : ∀ v, ∃ S ⊆ L v, S.card = k := fun v ↦
    Finset.exists_subset_card_eq (by rw [hL v]; exact hk)
  choose L₀ hsub hcard using hex
  obtain ⟨c, hmem, hadj⟩ := hc L₀ hcard
  exact ⟨c, fun v ↦ hsub v (hmem v), hadj⟩

lemma IsListPackable.isChoosable {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsListPackable G k) : IsChoosable G k := by
  intro L hL
  obtain ⟨p, hproper, _⟩ := hp L hL
  exact ⟨p ⟨0, by omega⟩, hproper ⟨0, by omega⟩⟩

lemma isListPackable_succ {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsListPackable G k) : IsListPackable G (k + 1) := by
  have hc1 : IsChoosable G (k + 1) :=
    isChoosable_mono (Nat.le_succ k) (hp.isChoosable hk)
  intro L hL
  obtain ⟨c₀, hc₀_mem, hc₀_adj⟩ := hc1 L hL
  let L' : V → Finset ℕ := fun v ↦ (L v).erase (c₀ v)
  have hL' : ∀ v, (L' v).card = k := by
    intro v
    dsimp only [L']
    rw [Finset.card_erase_of_mem (hc₀_mem v), hL v]
    omega
  obtain ⟨p, hp_prop, hp_disj⟩ := hp L' hL'
  refine ⟨fun i v ↦ if h : i.val = 0 then c₀ v else p ⟨i.val - 1, by omega⟩ v, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      exact ⟨hc₀_mem, hc₀_adj⟩
    · simp only [hi, ↓reduceDIte]
      obtain ⟨hm, ha⟩ := hp_prop ⟨i.val - 1, by omega⟩
      exact ⟨fun v ↦ Finset.erase_subset _ _ (hm v), ha⟩
  · intro i j hij v
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exfalso; apply hij; ext; omega
    · simp only [hi, hj, ↓reduceDIte]
      have hm := (hp_prop ⟨j.val - 1, by omega⟩).1 v
      exact Ne.symm (Finset.mem_erase.mp hm).1
    · simp only [hi, hj, ↓reduceDIte]
      have hm := (hp_prop ⟨i.val - 1, by omega⟩).1 v
      exact (Finset.mem_erase.mp hm).1
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val - 1, by omega⟩ : Fin k) ≠ ⟨j.val - 1, by omega⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        apply hij; ext; omega
      exact hp_disj hne v

lemma isListPackable_mono {V : Type*} {G : SimpleGraph V} {k k' : ℕ} (hk : 1 ≤ k)
    (hle : k ≤ k') (hp : IsListPackable G k) : IsListPackable G k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hp
  | succ d ih => exact isListPackable_succ (Nat.le_add_right_of_le hk) ih

lemma partial_list_packing_two_mul {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) (hL : ∀ v, (L v).card = 2 * n) :
    ∀ m ≤ n, ∃ p : Fin (2 * n) → Fin n → ℕ,
      (∀ i v, p i v ∈ L v) ∧
        (∀ ⦃i j⦄, i ≠ j → ∀ v, p i v ≠ p j v) ∧
          (∀ i (u v : Fin n), u.val < m → v.val < m → G.Adj u v → p i u ≠ p i v) := by
  classical
  intro m hm
  induction m with
  | zero =>
    have heq : ∀ v, Fintype.card (L v) = 2 * n := fun v ↦ by
      rw [Fintype.card_coe, hL v]
    let e : ∀ v, L v ≃ Fin (2 * n) := fun v ↦ Fintype.equivFinOfCardEq (heq v)
    refine ⟨fun i v ↦ ((e v).symm i).1, fun i v ↦ ((e v).symm i).2, ?_, ?_⟩
    · intro i j hij v hval
      apply hij
      exact (e v).symm.injective (Subtype.ext hval)
    · intro i u _ hu
      omega
  | succ m ih =>
    obtain ⟨p, hmem, hdisj, hadj⟩ := ih (by omega)
    let w : Fin n := ⟨m, hm⟩
    let U : Finset (Fin n) := Finset.univ.filter (fun u ↦ u.val < m ∧ G.Adj u w)
    have hU_card : U.card ≤ m := by
      have hinj : Function.Injective
          (fun u : U ↦ (⟨u.1.val, (Finset.mem_filter.mp u.2).2.1⟩ : Fin m)) := by
        intro a b hab
        dsimp only at hab
        exact Subtype.ext (Fin.ext (congrArg (fun z : Fin m ↦ z.val) hab))
      have hle := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_coe, Fintype.card_fin] using hle
    let t : Fin (2 * n) → Finset ℕ := fun i ↦ L w \ U.image (fun u ↦ p i u)
    have hHall : ∀ s : Finset (Fin (2 * n)), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs0 : s.card = 0
      · rw [Finset.card_eq_zero.mp hs0]; simp
      · by_cases hsn : s.card ≤ n + 1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
          have hti : s.card ≤ (t i₀).card := by
            dsimp only [t]
            rw [Finset.card_sdiff, hL w]
            have himg : (U.image (fun u ↦ p i₀ u) ∩ L w).card ≤ m :=
              (Finset.card_le_card Finset.inter_subset_left).trans
                (Finset.card_image_le.trans hU_card)
            omega
          exact hti.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem t hi₀))
        · have hs_le : s.card ≤ 2 * n := by
            simpa [Fintype.card_fin] using s.card_le_univ
          have hsub : L w ⊆ s.biUnion t := by
            intro x hx
            by_contra hxnot
            have hex : ∀ i ∈ s, ∃ u ∈ U, p i u = x := by
              intro i hi
              have hnot_t : x ∉ t i := fun hxt ↦ hxnot (Finset.mem_biUnion.mpr ⟨i, hi, hxt⟩)
              dsimp only [t] at hnot_t
              rw [Finset.mem_sdiff] at hnot_t
              have hximg : x ∈ U.image (fun u ↦ p i u) := by
                by_contra hni
                exact hnot_t ⟨hx, hni⟩
              exact Finset.mem_image.mp hximg
            let f : Fin (2 * n) → Fin n := fun i ↦
              if hi : i ∈ s then Classical.choose (hex i hi) else w
            have hmaps : Set.MapsTo f s U := by
              intro i hi
              have hi' : i ∈ s := hi
              change (if h : i ∈ s then Classical.choose (hex i h) else w) ∈ (U : Set (Fin n))
              simp only [hi', ↓reduceDIte]
              exact (Classical.choose_spec (hex i hi')).1
            have hlt : U.card < s.card := by omega
            obtain ⟨i, hi, j, hj, hij, hfeq⟩ :=
              Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
            have hi_eq : p i (f i) = x := by
              change p i (if h : i ∈ s then Classical.choose (hex i h) else w) = x
              simp only [hi, ↓reduceDIte]
              exact (Classical.choose_spec (hex i hi)).2
            have hj_eq : p j (f j) = x := by
              change p j (if h : j ∈ s then Classical.choose (hex j h) else w) = x
              simp only [hj, ↓reduceDIte]
              exact (Classical.choose_spec (hex j hj)).2
            rw [hfeq] at hi_eq
            exact hdisj hij (f j) (hi_eq.trans hj_eq.symm)
          have hcard_le : s.card ≤ (L w).card := by rw [hL w]; exact hs_le
          exact hcard_le.trans (Finset.card_le_card hsub)
    obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    let p' : Fin (2 * n) → Fin n → ℕ := fun i v ↦ if v = w then g i else p i v
    refine ⟨p', ?_, ?_, ?_⟩
    · intro i v
      dsimp only [p']
      split_ifs with hvw
      · subst hvw
        exact Finset.sdiff_subset (hgmem i)
      · exact hmem i v
    · intro i j hij v
      dsimp only [p']
      split_ifs with hvw
      · exact hginj.ne hij
      · exact hdisj hij v
    · intro i u v hu hv huv
      dsimp only [p']
      have hne : u ≠ v := G.ne_of_adj huv
      by_cases huw : u = w <;> by_cases hvw : v = w
      · exfalso; exact hne (huw.trans hvw.symm)
      · simp only [huw, hvw, ↓reduceIte]
        have hvm : v.val < m := by
          have : v.val ≠ m := fun h ↦ hvw (Fin.ext h)
          omega
        have hvU : v ∈ U := by
          dsimp only [U]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ v, hvm, ?_⟩
          rw [← huw]; exact G.adj_symm huv
        have hgt := Finset.mem_sdiff.mp (hgmem i)
        intro heq
        exact hgt.2 (Finset.mem_image.mpr ⟨v, hvU, heq.symm⟩)
      · simp only [huw, hvw, ↓reduceIte]
        have hum : u.val < m := by
          have : u.val ≠ m := fun h ↦ huw (Fin.ext h)
          omega
        have huU : u ∈ U := by
          dsimp only [U]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, hum, ?_⟩
          rwa [← hvw]
        have hgt := Finset.mem_sdiff.mp (hgmem i)
        intro heq
        exact hgt.2 (Finset.mem_image.mpr ⟨u, huU, heq⟩)
      · simp only [huw, hvw, ↓reduceIte]
        have hum : u.val < m := by
          have : u.val ≠ m := fun h ↦ huw (Fin.ext h)
          omega
        have hvm : v.val < m := by
          have : v.val ≠ m := fun h ↦ hvw (Fin.ext h)
          omega
        exact hadj i u v hum hvm huv

lemma isListPackable_two_mul {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    IsListPackable G (2 * n) := by
  intro L hL
  obtain ⟨p, hmem, hdisj, hadj⟩ := partial_list_packing_two_mul hn G L hL n (le_refl n)
  exact ⟨p, fun i ↦ ⟨hmem i, fun u v huv ↦ hadj i u v u.isLt v.isLt huv⟩, hdisj⟩

lemma gap_of_choosable_and_not_packable {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkr : k + 1 ≤ r)
    {G : SimpleGraph (Fin n)} (hc : IsChoosable G k) (hnp : ¬ IsListPackable G r) :
    listChromaticNumber G + 1 < listPackingNumber G := by
  have hc_le : listChromaticNumber G ≤ k := Nat.sInf_le ⟨hk, hc⟩
  have hp2n : IsListPackable G (2 * n) := isListPackable_two_mul hn G
  have hSp_ne : ({t : ℕ | 1 ≤ t ∧ IsListPackable G t}).Nonempty := ⟨2 * n, by omega, hp2n⟩
  obtain ⟨hp1, hp_pack⟩ := Nat.sInf_mem hSp_ne
  have hr_lt : r < listPackingNumber G := by
    by_contra hnot
    have hle : listPackingNumber G ≤ r := by omega
    exact hnp (isListPackable_mono hp1 hle hp_pack)
  omega

/-! ### The integral slot-counting obstruction on `G_{m, d}` -/

lemma not_isListPackable_of_three_lists {m d r N : ℕ}
    {L₁ L₂ L₃ : Finset ℕ}
    (hsub₁ : L₁ ⊆ Finset.range N) (hsub₂ : L₂ ⊆ Finset.range N) (hsub₃ : L₃ ⊆ Finset.range N)
    (hcard₁ : L₁.card = r) (hcard₂ : L₂.card = r) (hcard₃ : L₃.card = r)
    (hcov : Finset.range N ⊆ L₁ ∪ L₂)
    (hinter : ∀ x, ¬ (x ∈ L₁ ∧ x ∈ L₂ ∧ x ∈ L₃))
    (hineq : N * r < m * N + 2 * d * r) :
    ¬ IsListPackable (gmdGraph m d) r := by
  intro hp
  let L : GmdVert m d → Finset ℕ
    | .inl (_, b) => if b.val = 0 then L₁ else L₂
    | .inr (_, b) => if b.val = 0 then L₁ else if b.val = 1 then L₂ else L₃
  have hL_card : ∀ v, (L v).card = r := by
    rintro (⟨_, b⟩ | ⟨_, b⟩) <;> dsimp only [L] <;> split_ifs <;> assumption
  obtain ⟨p, hprop, hdisj⟩ := hp L hL_card
  have hp_lt : ∀ (α : Fin r) (v : GmdVert m d), p α v < N := by
    intro α v
    have hm : p α v ∈ L v := (hprop α).1 v
    have hr : L v ⊆ Finset.range N := by
      rcases v with ⟨_, b⟩ | ⟨_, b⟩ <;> dsimp only [L] <;> split_ifs <;> assumption
    exact Finset.mem_range.mp (hr hm)
  -- Every vertex uses every color of its list in some coloring α
  have hsurj : ∀ (v : GmdVert m d) {c : ℕ}, c ∈ L v → ∃ α : Fin r, p α v = c := by
    intro v c hc
    have hinj : Function.Injective (fun α : Fin r ↦ p α v) := by
      intro α β hαβ
      by_contra hne
      exact hdisj hne v hαβ
    have himg_sub : (Finset.univ : Finset (Fin r)).image (fun α ↦ p α v) ⊆ L v := by
      intro x hx
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hprop α).1 v
    have himg_card : ((Finset.univ : Finset (Fin r)).image (fun α ↦ p α v)).card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have himg_eq : (Finset.univ : Finset (Fin r)).image (fun α ↦ p α v) = L v :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hL_card v])
    rw [← himg_eq] at hc
    obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hc
    exact ⟨α, hα⟩
  -- Each 2-part i and color c < N appears in at least one coloring α
  have hex2 : ∀ (i : Fin m) (c : Fin N), ∃ (α : Fin r) (b : Fin 2),
      p α (.inl (i, b)) = c.val := by
    intro i c
    have hc_mem : c.val ∈ L₁ ∪ L₂ := hcov (Finset.mem_range.mpr c.isLt)
    rcases Finset.mem_union.mp hc_mem with hc1 | hc2
    · obtain ⟨α, hα⟩ := hsurj (.inl (i, 0)) (by simpa [L] using hc1)
      exact ⟨α, 0, hα⟩
    · obtain ⟨α, hα⟩ := hsurj (.inl (i, 1)) (by simpa [L] using hc2)
      exact ⟨α, 1, hα⟩
  choose α2 b2 hα2 using hex2
  -- Each 3-part j and coloring α uses at least 2 distinct colors
  let b3 : Fin d → Fin r → Bool → Fin 3 := fun j α flag ↦
    if flag then 0
    else if p α (.inr (j, 0)) ≠ p α (.inr (j, 1)) then 1 else 2
  have hb3_ne : ∀ (j : Fin d) (α : Fin r),
      p α (.inr (j, b3 j α true)) ≠ p α (.inr (j, b3 j α false)) := by
    intro j α
    dsimp only [b3]
    simp only [↓reduceIte, Bool.false_eq_true]
    split_ifs with h01
    · exact h01
    · push Not at h01
      intro h02
      have hc0 : p α (.inr (j, 0)) ∈ L₁ := by simpa [L] using (hprop α).1 (.inr (j, 0))
      have hc1 : p α (.inr (j, 1)) ∈ L₂ := by simpa [L] using (hprop α).1 (.inr (j, 1))
      have hc2 : p α (.inr (j, 2)) ∈ L₃ := by simpa [L] using (hprop α).1 (.inr (j, 2))
      exact hinter (p α (.inr (j, 0))) ⟨hc0, h01 ▸ hc1, h02 ▸ hc2⟩
  -- Combined injection into Fin N × Fin r
  let slotMap : (Fin m × Fin N) ⊕ (Fin d × (Fin r × Bool)) → Fin N × Fin r
    | .inl (i, c) => (c, α2 i c)
    | .inr (j, (α, flag)) => (⟨p α (.inr (j, b3 j α flag)), hp_lt α (.inr (j, b3 j α flag))⟩, α)
  have hslot_inj : Function.Injective slotMap := by
    rintro (⟨i₁, c₁⟩ | ⟨j₁, ⟨α₁, f₁⟩⟩) (⟨i₂, c₂⟩ | ⟨j₂, ⟨α₂, f₂⟩⟩) heq
    · dsimp only [slotMap] at heq
      obtain ⟨rfl, hαeq⟩ := Prod.mk.inj heq
      by_cases hi : i₁ = i₂
      · subst hi; rfl
      · exfalso
        have hu := hα2 i₁ c₁
        have hv := hα2 i₂ c₁
        rw [← hαeq] at hv
        have hadj : (gmdGraph m d).Adj (.inl (i₁, b2 i₁ c₁)) (.inl (i₂, b2 i₂ c₁)) := by
          change gmdPart _ ≠ gmdPart _
          simp [gmdPart, hi]
        exact (hprop (α2 i₁ c₁)).2 hadj (hu.trans hv.symm)
    · exfalso
      dsimp only [slotMap] at heq
      obtain ⟨hceq, hαeq⟩ := Prod.mk.inj heq
      have hval : c₁.val = p α₂ (.inr (j₂, b3 j₂ α₂ f₂)) := congrArg Fin.val hceq
      have hu := hα2 i₁ c₁
      rw [hαeq] at hu
      have hadj : (gmdGraph m d).Adj (.inl (i₁, b2 i₁ c₁)) (.inr (j₂, b3 j₂ α₂ f₂)) := by
        change gmdPart _ ≠ gmdPart _
        simp [gmdPart]
      exact (hprop α₂).2 hadj (hu.trans hval)
    · exfalso
      dsimp only [slotMap] at heq
      obtain ⟨hceq, hαeq⟩ := Prod.mk.inj heq
      have hval : p α₁ (.inr (j₁, b3 j₁ α₁ f₁)) = c₂.val := congrArg Fin.val hceq
      have hv := hα2 i₂ c₂
      rw [← hαeq] at hv
      have hadj : (gmdGraph m d).Adj (.inr (j₁, b3 j₁ α₁ f₁)) (.inl (i₂, b2 i₂ c₂)) := by
        change gmdPart _ ≠ gmdPart _
        simp [gmdPart]
      exact (hprop α₁).2 hadj (hval.trans hv.symm)
    · dsimp only [slotMap] at heq
      obtain ⟨hceq, rfl⟩ := Prod.mk.inj heq
      have hval : p α₁ (.inr (j₁, b3 j₁ α₁ f₁)) = p α₁ (.inr (j₂, b3 j₂ α₁ f₂)) :=
        congrArg Fin.val hceq
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hf : f₁ = f₂
        · subst hf; rfl
        · exfalso
          cases f₁ <;> cases f₂
          · exact hf rfl
          · exact hb3_ne j₁ α₁ hval.symm
          · exact hb3_ne j₁ α₁ hval
          · exact hf rfl
      · exfalso
        have hadj : (gmdGraph m d).Adj (.inr (j₁, b3 j₁ α₁ f₁)) (.inr (j₂, b3 j₂ α₁ f₂)) := by
          change gmdPart _ ≠ gmdPart _
          simp [gmdPart, hj]
        exact (hprop α₁).2 hadj hval
  have hcard_le := Fintype.card_le_of_injective slotMap hslot_inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard_le
  have hlin : m * N + 2 * d * r ≤ N * r := by
    calc m * N + 2 * d * r = m * N + d * (r * 2) := by ac_rfl
      _ ≤ N * r := hcard_le
  omega

/-- For positive `m` and `d`, the graph `G_{m, d}` is not `r`-list-packable for
`r = m + ⌈4d / 3⌉ - 1 = m + (4 * d + 2) / 3 - 1`. This is the parity-split argument
in the upstream Lean declaration `not_isListPackable_gmd` linked in `formalization.yaml`. -/
theorem not_isListPackable_gmd (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ¬ IsListPackable (gmdGraph m d) (m + (4 * d + 2) / 3 - 1) := by
  let r := m + (4 * d + 2) / 3 - 1
  have hr_def : r = m + (4 * d + 2) / 3 - 1 := rfl
  have hr_ge : 2 ≤ r := by omega
  have h3r : 3 * r + 1 ≤ 3 * m + 4 * d := by omega
  by_cases heven : r % 2 = 0
  · let t := r / 2
    have hr_eq : r = 2 * t := by omega
    have ht_pos : 1 ≤ t := by omega
    let N := 3 * t
    let X₁ := Finset.Ico 0 t
    let X₂ := Finset.Ico t (2 * t)
    let X₃ := Finset.Ico (2 * t) (3 * t)
    have hd13 : Disjoint X₁ X₃ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      rw [Finset.mem_Ico] at hx1 hx3
      omega
    have hd23 : Disjoint X₂ X₃ := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      rw [Finset.mem_Ico] at hx2 hx3
      omega
    have hd12 : Disjoint X₁ X₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      omega
    refine not_isListPackable_of_three_lists (N := N)
      (L₁ := X₁ ∪ X₃) (L₂ := X₂ ∪ X₃) (L₃ := X₁ ∪ X₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [X₁, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x hx
      simp only [X₂, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x hx
      simp only [X₁, X₂, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · rw [Finset.card_union_of_disjoint hd13, Nat.card_Ico, Nat.card_Ico]; omega
    · rw [Finset.card_union_of_disjoint hd23, Nat.card_Ico, Nat.card_Ico]; omega
    · rw [Finset.card_union_of_disjoint hd12, Nat.card_Ico, Nat.card_Ico]; omega
    · intro x hx
      simp only [X₁, X₂, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x ⟨hx1, hx2, hx3⟩
      simp only [X₁, X₂, X₃, Finset.mem_union, Finset.mem_Ico] at hx1 hx2 hx3
      omega
    · change N * r < m * N + 2 * d * r
      have hlt : 6 * t < 3 * m + 4 * d := by omega
      have hmul : (6 * t) * t < (3 * m + 4 * d) * t := Nat.mul_lt_mul_of_pos_right hlt ht_pos
      have lhs_eq : N * r = (6 * t) * t := by
        dsimp only [N]
        rw [hr_eq]
        ring
      have rhs_eq : m * N + 2 * d * r = (3 * m + 4 * d) * t := by
        dsimp only [N]
        rw [hr_eq]
        ring
      rw [lhs_eq, rhs_eq]
      exact hmul
  · let t := (r + 1) / 2
    have hr_eq : 2 * t = r + 1 := by omega
    have ht_ge2 : 2 ≤ t := by omega
    let N := 3 * t - 1
    have h2N : 2 * N = 3 * r + 1 := by omega
    let X₁ := Finset.Ico 0 t
    let X₂ := Finset.Ico t (2 * t)
    let X₃ := Finset.Ico (2 * t) (3 * t - 1)
    let L₃ := Finset.Ico 1 (2 * t)
    have hd13 : Disjoint X₁ X₃ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      rw [Finset.mem_Ico] at hx1 hx3
      omega
    have hd23 : Disjoint X₂ X₃ := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      rw [Finset.mem_Ico] at hx2 hx3
      omega
    refine not_isListPackable_of_three_lists (N := N)
      (L₁ := X₁ ∪ X₃) (L₂ := X₂ ∪ X₃) (L₃ := L₃)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [X₁, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x hx
      simp only [X₂, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x hx
      simp only [L₃, N, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · rw [Finset.card_union_of_disjoint hd13, Nat.card_Ico, Nat.card_Ico]; omega
    · rw [Finset.card_union_of_disjoint hd23, Nat.card_Ico, Nat.card_Ico]; omega
    · dsimp only [L₃]; rw [Nat.card_Ico]; omega
    · intro x hx
      simp only [X₁, X₂, X₃, N, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    · intro x ⟨hx1, hx2, hx3⟩
      simp only [X₁, X₂, X₃, L₃, Finset.mem_union, Finset.mem_Ico] at hx1 hx2 hx3
      omega
    · change N * r < m * N + 2 * d * r
      have hmul : (3 * r + 1) * r ≤ (3 * m + 4 * d) * r := Nat.mul_le_mul_right r h3r
      have hlhs : 2 * (N * r) = (3 * r + 1) * r := by
        calc 2 * (N * r) = (2 * N) * r := by rw [Nat.mul_assoc]
          _ = (3 * r + 1) * r := by rw [h2N]
      have hrhs : 2 * (m * N + 2 * d * r) = (3 * m + 4 * d) * r + m := by
        calc 2 * (m * N + 2 * d * r) = m * (2 * N) + 4 * d * r := by ring
          _ = m * (3 * r + 1) + 4 * d * r := by rw [h2N]
          _ = (3 * m + 4 * d) * r + m := by ring
      have h2lt : 2 * (N * r) < 2 * (m * N + 2 * d * r) := by
        rw [hlhs, hrhs]
        omega
      omega

end CambieBatenburgDaviesKang230301246
