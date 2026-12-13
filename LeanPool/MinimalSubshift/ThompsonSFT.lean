/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MinimalSubshift.Defs
public import LeanPool.MinimalSubshift.ThompsonV

/-! # A finite-type presentation of the Cantor action of Thompson's group V -/

@[expose] public section

namespace MinimalSubshift

/-! ### Part 1: Clopen Cylinder Algebra `IsClopenCyl` on `Cantor` -/

lemma take_takePrefix (n m : ℕ) (hnm : n ≤ m) (ξ : Cantor) :
    (takePrefix m ξ).take n = takePrefix n ξ := by
  induction n generalizing m ξ with
  | zero => simp [takePrefix]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp [takePrefix, ih m (by omega) (btail ξ)]

lemma mem_cyl_iff_takePrefix (u : List Bool) (ξ : Cantor) :
    ξ ∈ cyl u ↔ takePrefix u.length ξ = u := by
  constructor
  · rintro ⟨η, rfl⟩
    exact takePrefix_prepend u η
  · intro h
    refine ⟨dropPrefixN u.length ξ, ?_⟩
    have hp := prepend_takePrefix_dropPrefixN u.length ξ
    rwa [h] at hp

lemma takePrefix_succ_eq_iff (n : ℕ) (η ξ : Cantor) :
    takePrefix (n + 1) η = takePrefix (n + 1) ξ ↔
      takePrefix n η = takePrefix n ξ ∧ η n = ξ n := by
  induction n generalizing η ξ with
  | zero =>
    simp [takePrefix]
  | succ n ih =>
    change (η 0 :: takePrefix (n + 1) (btail η) = ξ 0 :: takePrefix (n + 1) (btail ξ)) ↔
      ((η 0 :: takePrefix n (btail η) = ξ 0 :: takePrefix n (btail ξ)) ∧ η (n + 1) = ξ (n + 1))
    simp only [List.cons.injEq]
    rw [ih (btail η) (btail ξ)]
    change (η 0 = ξ 0 ∧ takePrefix n (btail η) = takePrefix n (btail ξ) ∧ η (n + 1) = ξ (n + 1)) ↔
      ((η 0 = ξ 0 ∧ takePrefix n (btail η) = takePrefix n (btail ξ)) ∧ η (n + 1) = ξ (n + 1))
    tauto

lemma cyl_takePrefix_zero (ξ : Cantor) : cyl (takePrefix 0 ξ) = Set.univ := by
  ext η
  simp [cyl, takePrefix]

lemma cyl_takePrefix_succ (n : ℕ) (ξ : Cantor) :
    cyl (takePrefix (n + 1) ξ) = cyl (takePrefix n ξ) ∩ {η : Cantor | η n = ξ n} := by
  ext η
  rw [Set.mem_inter_iff, mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix]
  simp only [length_takePrefix]
  exact takePrefix_succ_eq_iff n η ξ

/-- A subset of Cantor space determined by a finite prefix. -/
def IsClopenCyl (U : Set Cantor) : Prop :=
  ∃ N : ℕ, ∀ ξ η : Cantor, takePrefix N ξ = takePrefix N η → (ξ ∈ U ↔ η ∈ U)

lemma isClopenCyl_at_mono {U : Set Cantor} {N M : ℕ} (hNM : N ≤ M)
    (hN : ∀ ξ η : Cantor, takePrefix N ξ = takePrefix N η → (ξ ∈ U ↔ η ∈ U)) :
    ∀ ξ η : Cantor, takePrefix M ξ = takePrefix M η → (ξ ∈ U ↔ η ∈ U) := by
  intro ξ η hM
  apply hN
  rw [← take_takePrefix N M hNM ξ, ← take_takePrefix N M hNM η, hM]

lemma isClopenCyl_empty : IsClopenCyl ∅ := ⟨0, fun _ _ _ => Iff.rfl⟩
lemma isClopenCyl_univ : IsClopenCyl Set.univ := ⟨0, fun _ _ _ => Iff.rfl⟩

lemma isClopenCyl_cyl (u : List Bool) : IsClopenCyl (cyl u) := by
  refine ⟨u.length, fun ξ η h => ?_⟩
  rw [mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix, h]

lemma isClopenCyl_coordEq (n : ℕ) (b : Bool) : IsClopenCyl {η : Cantor | η n = b} := by
  refine ⟨n + 1, fun ξ η h => ?_⟩
  have hn : ξ n = η n := ((takePrefix_succ_eq_iff n ξ η).mp h).2
  simp [hn]

lemma IsClopenCyl.compl {U : Set Cantor} (hU : IsClopenCyl U) : IsClopenCyl Uᶜ := by
  obtain ⟨N, hN⟩ := hU
  exact ⟨N, fun ξ η h => not_congr (hN ξ η h)⟩

lemma IsClopenCyl.union {U₁ U₂ : Set Cantor} (h₁ : IsClopenCyl U₁) (h₂ : IsClopenCyl U₂) :
    IsClopenCyl (U₁ ∪ U₂) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ξ η h => ?_⟩
  have e₁ := isClopenCyl_at_mono (Nat.le_max_left N₁ N₂) hN₁ ξ η h
  have e₂ := isClopenCyl_at_mono (Nat.le_max_right N₁ N₂) hN₂ ξ η h
  exact or_congr e₁ e₂

lemma IsClopenCyl.inter {U₁ U₂ : Set Cantor} (h₁ : IsClopenCyl U₁) (h₂ : IsClopenCyl U₂) :
    IsClopenCyl (U₁ ∩ U₂) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ξ η h => ?_⟩
  have e₁ := isClopenCyl_at_mono (Nat.le_max_left N₁ N₂) hN₁ ξ η h
  have e₂ := isClopenCyl_at_mono (Nat.le_max_right N₁ N₂) hN₂ ξ η h
  exact and_congr e₁ e₂

lemma IsClopenCyl.sdiff {U₁ U₂ : Set Cantor} (h₁ : IsClopenCyl U₁) (h₂ : IsClopenCyl U₂) :
    IsClopenCyl (U₁ \ U₂) :=
  h₁.inter h₂.compl

lemma mem_image_perm_iff {g : Equiv.Perm Cantor} {U : Set Cantor} {ξ : Cantor} :
    ξ ∈ g '' U ↔ g⁻¹ ξ ∈ U := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    rwa [perm_inv_apply_self]
  · intro h
    exact ⟨g⁻¹ ξ, h, perm_apply_inv_self g ξ⟩

lemma mem_image_V_iff {g : ↥V} {U : Set Cantor} {ξ : Cantor} :
    ξ ∈ g.1 '' U ↔ g⁻¹.1 ξ ∈ U :=
  mem_image_perm_iff

lemma IsClopenCyl.image_V (g : ↥V) {U : Set Cantor} (hU : IsClopenCyl U) :
    IsClopenCyl (g.1 '' U) := by
  obtain ⟨NU, hNU⟩ := hU
  obtain ⟨Ng, hNg⟩ := g⁻¹.2
  refine ⟨Ng + NU, fun ξ η h => ?_⟩
  rw [mem_image_V_iff, mem_image_V_iff]
  let u := takePrefix (Ng + NU) ξ
  have hu_len : u.length = Ng + NU := length_takePrefix _ _
  have hw_len : (u.take Ng).length = Ng := by simp [hu_len]
  obtain ⟨v, hv⟩ := hNg (u.take Ng) hw_len
  have hξ_eq : ξ = prepend (u.take Ng) (prepend (u.drop Ng) (dropPrefixN (Ng + NU) ξ)) := by
    rw [← prepend_append, List.take_append_drop, prepend_takePrefix_dropPrefixN]
  have hη_eq : η = prepend (u.take Ng) (prepend (u.drop Ng) (dropPrefixN (Ng + NU) η)) := by
    have hu_η : u = takePrefix (Ng + NU) η := h
    rw [← prepend_append, List.take_append_drop, hu_η, prepend_takePrefix_dropPrefixN]
  have hgξ : g⁻¹.1 ξ = prepend (v ++ u.drop Ng) (dropPrefixN (Ng + NU) ξ) := by
    conv_lhs => rw [hξ_eq]
    rw [hv, prepend_append]
  have hgη : g⁻¹.1 η = prepend (v ++ u.drop Ng) (dropPrefixN (Ng + NU) η) := by
    conv_lhs => rw [hη_eq]
    rw [hv, prepend_append]
  apply hNU
  have hv_ge : NU ≤ (v ++ u.drop Ng).length := by simp [hu_len]
  rw [hgξ, hgη, ← take_takePrefix NU _ hv_ge, ← take_takePrefix NU _ hv_ge,
    takePrefix_prepend, takePrefix_prepend]

/-! ### Part 2: Transitivity of `V` on Clopen Partitions (Lemma 3(1) & 3(2)) -/

/-- Distinct indices of a list have distinct entries. -/
def ListElemInj {α : Type*} (L : List α) : Prop :=
  ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j

lemma listElemInj_of_isCompleteCode {A : List (List Bool)} (hA : IsCompleteCode A) :
    ListElemInj A := by
  intro i j hi hj hij
  let fi : Fin A.length := ⟨i, hi⟩
  let fj : Fin A.length := ⟨j, hj⟩
  let ξ := prepend (A[fi.1]'fi.2) (fun _ => false)
  have hmi : matchPrefix (A[fi.1]'fi.2) ξ ≠ none := by simp [ξ]
  have hmj : matchPrefix (A[fj.1]'fj.2) ξ ≠ none := by
    change matchPrefix (A[j]'hj) ξ ≠ none
    rw [← hij]
    exact hmi
  exact congrArg Fin.val ((hA ξ).unique hmi hmj)

lemma listElemInj_cons_iff {α : Type*} {a : α} {tl : List α} :
    ListElemInj (a :: tl) ↔ a ∉ tl ∧ ListElemInj tl := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
      have h0k := h 0 (k + 1) (by simp) (by simp [hk_lt]) (by simp [hk_eq])
      omega
    · intro i j hi hj hij
      have hsucc := h (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by simpa using hij)
      omega
  · rintro ⟨hnot, htl⟩ i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ jm =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij
        exact hnot (hij ▸ List.getElem_mem _)
    | succ im =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hij
        exact hnot (hij.symm ▸ List.getElem_mem _)
      | succ jm =>
        simp only [List.getElem_cons_succ] at hij
        have heq := htl im jm (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hij
        omega

lemma listElemInj_filter {α : Type*} {L : List α} (hL : ListElemInj L) (P : α → Bool) :
    ListElemInj (L.filter P) := by
  induction L with
  | nil => intro i _ hi; simp at hi
  | cons a tl ih =>
    obtain ⟨hnot, htl⟩ := listElemInj_cons_iff.mp hL
    simp only [List.filter_cons]
    cases P a
    · exact ih htl
    · simp only [↓reduceIte, listElemInj_cons_iff]
      exact ⟨fun hm => hnot (List.mem_of_mem_filter hm), ih htl⟩

lemma listElemInj_append {α : Type*} {L₁ L₂ : List α} (h₁ : ListElemInj L₁) (h₂ : ListElemInj L₂)
    (hdisj : ∀ x, x ∈ L₁ → x ∉ L₂) :
    ListElemInj (L₁ ++ L₂) := by
  intro i j hi hj hij
  by_cases hi1 : i < L₁.length
  · by_cases hj1 : j < L₁.length
    · rw [List.getElem_append_left hi1, List.getElem_append_left hj1] at hij
      exact h₁ i j hi1 hj1 hij
    · exfalso
      have hj_ge : L₁.length ≤ j := Nat.le_of_not_lt hj1
      rw [List.getElem_append_left hi1, List.getElem_append_right hj_ge] at hij
      exact hdisj (L₁[i]'hi1) (List.getElem_mem hi1) (hij ▸ List.getElem_mem _)
  · have hi_ge : L₁.length ≤ i := Nat.le_of_not_lt hi1
    by_cases hj1 : j < L₁.length
    · exfalso
      rw [List.getElem_append_right hi_ge, List.getElem_append_left hj1] at hij
      exact hdisj (L₁[j]'hj1) (List.getElem_mem hj1) (hij.symm ▸ List.getElem_mem _)
    · have hj_ge : L₁.length ≤ j := Nat.le_of_not_lt hj1
      rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hij
      have hi_lt : i - L₁.length < L₂.length := by simp at hi; omega
      have hj_lt : j - L₁.length < L₂.length := by simp at hj; omega
      have := h₂ (i - L₁.length) (j - L₁.length) hi_lt hj_lt hij
      omega

lemma isCompleteCode_of_elemInj_iff {A B : List (List Bool)} (hA : IsCompleteCode A)
    (hBinj : ListElemInj B) (hmem : ∀ w, w ∈ B ↔ w ∈ A) :
    IsCompleteCode B := by
  intro ξ
  obtain ⟨iA, hiA, huniqA⟩ := hA ξ
  have hmemB : (A[iA.1]'iA.2) ∈ B := (hmem _).mpr (List.getElem_mem iA.2)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemB
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · change matchPrefix (B[k]'hk_lt) ξ ≠ none
    rwa [hk_eq]
  · intro j hj
    change matchPrefix (B[j.1]'j.2) ξ ≠ none at hj
    obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ :=
      List.getElem_of_mem ((hmem (B[j.1]'j.2)).mp (List.getElem_mem j.2))
    have hj' : matchPrefix (A[i₁]'hi₁_lt) ξ ≠ none := by rwa [hi₁_eq]
    have hi₁_A : (⟨i₁, hi₁_lt⟩ : Fin A.length) = iA := huniqA ⟨i₁, hi₁_lt⟩ hj'
    have hi₁_val : i₁ = iA.1 := congrArg Fin.val hi₁_A
    have hB_eq : B[j.1]'j.2 = B[k]'hk_lt := by
      rw [← hi₁_eq, hk_eq]
      exact getElem_congr_idx A hi₁_val hi₁_lt iA.2
    exact Fin.ext (hBinj j.1 k j.2 hk_lt hB_eq)

/-- Lemma 3(1): `V` acts transitively on proper nonempty clopen sets. -/
theorem exists_V_image_cyl_false {U : Set Cantor} (hU : IsClopenCyl U)
    (hne : U.Nonempty) (hproper : U ≠ Set.univ) :
    ∃ g : ↥V, g.1 '' cyl [false] = U := by
  obtain ⟨N, hN⟩ := hU
  classical
  let T := (fullTree N).leaves
  have hT_code : IsCompleteCode T := isCompleteCode_leaves (fullTree N)
  have hT_inj : ListElemInj T := listElemInj_of_isCompleteCode hT_code
  let inU : List Bool → Bool := fun w => decide (prepend w (fun _ => false) ∈ U)
  have hinU_iff : ∀ w ∈ T, ∀ η : Cantor, prepend w η ∈ U ↔ inU w = true := by
    intro w hw η
    have hw_len : w.length = N := fullTree_leaf_length N hw
    have hpref : takePrefix N (prepend w η) = takePrefix N (prepend w (fun _ => false)) := by
      rw [← hw_len, takePrefix_prepend, takePrefix_prepend]
    simp only [inU, decide_eq_true_eq]
    exact hN _ _ hpref
  let L₁ := T.filter (fun w => inU w)
  let L₂ := T.filter (fun w => !inU w)
  have hL₁_pos : 1 ≤ L₁.length := by
    obtain ⟨ξ, hξ⟩ := hne
    obtain ⟨i, hi, _⟩ := hT_code ξ
    obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    have hmem : (T[i.1]'i.2) ∈ L₁ :=
      List.mem_filter.mpr ⟨List.getElem_mem i.2, (hinU_iff _ (List.getElem_mem i.2) η).mp hξ⟩
    exact List.length_pos_of_mem hmem
  have hL₂_pos : 1 ≤ L₂.length := by
    have hcompl_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hproper
    obtain ⟨ξ, hξ⟩ := hcompl_ne
    obtain ⟨i, hi, _⟩ := hT_code ξ
    obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    have hfalse : inU (T[i.1]'i.2) = false := by
      cases hb : inU (T[i.1]'i.2)
      · rfl
      · exact False.elim (hξ ((hinU_iff _ (List.getElem_mem i.2) η).mpr hb))
    have hmem : (T[i.1]'i.2) ∈ L₂ :=
      List.mem_filter.mpr ⟨List.getElem_mem i.2, by simp [hfalse]⟩
    exact List.length_pos_of_mem hmem
  let B := L₁ ++ L₂
  have hB_inj : ListElemInj B := by
    apply listElemInj_append (listElemInj_filter hT_inj _) (listElemInj_filter hT_inj _)
    intro w hw₁ hw₂
    have h1 := (List.mem_filter.mp hw₁).2
    have h2 := (List.mem_filter.mp hw₂).2
    simp [h1] at h2
  have hB_mem : ∀ w, w ∈ B ↔ w ∈ T := by
    intro w
    simp only [B, L₁, L₂, List.mem_append, List.mem_filter]
    cases inU w <;> simp
  have hB_code : IsCompleteCode B := isCompleteCode_of_elemInj_iff hT_code hB_inj hB_mem
  let rc₁ := rightCombTree L₁.length
  let rc₂ := rightCombTree L₂.length
  have hrc₁ : rc₁.leaves.length = L₁.length := rightCombTree_leaves_length hL₁_pos
  have hrc₂ : rc₂.leaves.length = L₂.length := rightCombTree_leaves_length hL₂_pos
  let domTree := BinTree.node rc₁ rc₂
  have hdom_len : domTree.leaves.length = B.length := by
    simp [domTree, BinTree.leaves, B, hrc₁, hrc₂]
  have hex_g : ∃ g : ↥V, ∀ (k : ℕ) (hk : k < domTree.leaves.length) (η : Cantor),
      g.1 (prepend (domTree.leaves[k]'hk) η) = prepend (B[k]'(hdom_len ▸ hk)) η :=
    ⟨mkV domTree.leaves B (isCompleteCode_leaves domTree) hB_code hdom_len,
     mkV_prepend domTree.leaves B (isCompleteCode_leaves domTree) hB_code hdom_len⟩
  obtain ⟨g, hg⟩ := hex_g
  refine ⟨g, ?_⟩
  ext ζ
  constructor
  · rintro ⟨ξ, ⟨η, rfl⟩, rfl⟩
    obtain ⟨j, hj, _⟩ := isCompleteCode_leaves rc₁ η
    obtain ⟨θ, hθ⟩ := matchPrefix_ne_none_iff.mp hj
    have hj_lt_L₁ : j.1 < L₁.length := hrc₁ ▸ j.2
    have hj_dom : j.1 < domTree.leaves.length := by
      simp [domTree, BinTree.leaves, hrc₁]; omega
    have hdom_idx : domTree.leaves[j.1]'hj_dom = false :: (rc₁.leaves[j.1]'j.2) :=
      BinTree.getElem_leaves_node_left rc₁ rc₂ j.2 hj_dom
    have hB_idx : B[j.1]'(hdom_len ▸ hj_dom) = L₁[j.1]'hj_lt_L₁ :=
      List.getElem_append_left hj_lt_L₁
    have hpre : prepend [false] η = prepend (domTree.leaves[j.1]'hj_dom) θ := by
      rw [hdom_idx, ← hθ]; rfl
    rw [hpre, hg j.1 hj_dom θ, hB_idx]
    obtain ⟨hmem_T, hin⟩ := List.mem_filter.mp (List.getElem_mem hj_lt_L₁)
    exact (hinU_iff _ hmem_T θ).mpr hin
  · intro hζ
    obtain ⟨i, hi, _⟩ := hT_code ζ
    obtain ⟨θ, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    have hin : inU (T[i.1]'i.2) = true := (hinU_iff _ (List.getElem_mem i.2) θ).mp hζ
    have hmem_L₁ : (T[i.1]'i.2) ∈ L₁ := List.mem_filter.mpr ⟨List.getElem_mem i.2, hin⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem_L₁
    have hk_rc : k < rc₁.leaves.length := hrc₁.symm ▸ hk_lt
    have hk_dom : k < domTree.leaves.length := by
      simp [domTree, BinTree.leaves, hrc₁]; omega
    have hdom_idx : domTree.leaves[k]'hk_dom = false :: (rc₁.leaves[k]'hk_rc) :=
      BinTree.getElem_leaves_node_left rc₁ rc₂ hk_rc hk_dom
    have hB_idx : B[k]'(hdom_len ▸ hk_dom) = T[i.1]'i.2 := by
      rw [List.getElem_append_left hk_lt, hk_eq]
    refine ⟨prepend (domTree.leaves[k]'hk_dom) θ, ?_, ?_⟩
    · rw [hdom_idx]
      exact ⟨prepend (rc₁.leaves[k]'hk_rc) θ, rfl⟩
    · rw [hg k hk_dom θ, hB_idx]

/-- Lemma 3(2): `V` acts transitively on ordered proper 3-partitions of `Cantor`. -/
theorem exists_V_image_cyl_pair {U₁ U₂ : Set Cantor}
    (h₁ : IsClopenCyl U₁) (h₂ : IsClopenCyl U₂)
    (hne₁ : U₁.Nonempty) (hne₂ : U₂.Nonempty)
    (hdisj : Disjoint U₁ U₂) (hproper : U₁ ∪ U₂ ≠ Set.univ) :
    ∃ g : ↥V, g.1 '' cyl [false, false] = U₁ ∧ g.1 '' cyl [false, true] = U₂ := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  let N := max N₁ N₂
  have hN₁' := isClopenCyl_at_mono (Nat.le_max_left N₁ N₂) hN₁
  have hN₂' := isClopenCyl_at_mono (Nat.le_max_right N₁ N₂) hN₂
  classical
  let T := (fullTree N).leaves
  have hT_code : IsCompleteCode T := isCompleteCode_leaves (fullTree N)
  have hT_inj : ListElemInj T := listElemInj_of_isCompleteCode hT_code
  let in1 : List Bool → Bool := fun w => decide (prepend w (fun _ => false) ∈ U₁)
  let in2 : List Bool → Bool := fun w => decide (prepend w (fun _ => false) ∈ U₂)
  have hin1_iff : ∀ w ∈ T, ∀ η : Cantor, prepend w η ∈ U₁ ↔ in1 w = true := by
    intro w hw η
    have hw_len : w.length = N := fullTree_leaf_length N hw
    have hpref : takePrefix N (prepend w η) = takePrefix N (prepend w (fun _ => false)) := by
      rw [← hw_len, takePrefix_prepend, takePrefix_prepend]
    simp only [in1, decide_eq_true_eq]
    exact hN₁' _ _ hpref
  have hin2_iff : ∀ w ∈ T, ∀ η : Cantor, prepend w η ∈ U₂ ↔ in2 w = true := by
    intro w hw η
    have hw_len : w.length = N := fullTree_leaf_length N hw
    have hpref : takePrefix N (prepend w η) = takePrefix N (prepend w (fun _ => false)) := by
      rw [← hw_len, takePrefix_prepend, takePrefix_prepend]
    simp only [in2, decide_eq_true_eq]
    exact hN₂' _ _ hpref
  have hnot_both : ∀ w, ¬ (in1 w = true ∧ in2 w = true) := by
    rintro w ⟨h_a, h_b⟩
    simp only [in1, in2, decide_eq_true_eq] at h_a h_b
    exact Set.disjoint_left.mp hdisj h_a h_b
  let L₁ := T.filter (fun w => in1 w)
  let L₂ := T.filter (fun w => in2 w)
  let L₃ := T.filter (fun w => !in1 w && !in2 w)
  have hL₁_pos : 1 ≤ L₁.length := by
    obtain ⟨ξ, hξ⟩ := hne₁
    obtain ⟨i, hi, _⟩ := hT_code ξ
    obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨List.getElem_mem i.2, (hin1_iff _ (List.getElem_mem i.2) η).mp hξ⟩)
  have hL₂_pos : 1 ≤ L₂.length := by
    obtain ⟨ξ, hξ⟩ := hne₂
    obtain ⟨i, hi, _⟩ := hT_code ξ
    obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨List.getElem_mem i.2, (hin2_iff _ (List.getElem_mem i.2) η).mp hξ⟩)
  have hL₃_pos : 1 ≤ L₃.length := by
    obtain ⟨ξ, hξ⟩ := Set.nonempty_compl.mpr hproper
    obtain ⟨i, hi, _⟩ := hT_code ξ
    obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp hi
    have hf1 : in1 (T[i.1]'i.2) = false := by
      cases hb : in1 (T[i.1]'i.2)
      · rfl
      · exfalso; exact hξ (Or.inl ((hin1_iff _ (List.getElem_mem i.2) η).mpr hb))
    have hf2 : in2 (T[i.1]'i.2) = false := by
      cases hb : in2 (T[i.1]'i.2)
      · rfl
      · exfalso; exact hξ (Or.inr ((hin2_iff _ (List.getElem_mem i.2) η).mpr hb))
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨List.getElem_mem i.2, by simp [hf1, hf2]⟩)
  let B := (L₁ ++ L₂) ++ L₃
  have hL12_inj : ListElemInj (L₁ ++ L₂) := by
    apply listElemInj_append (listElemInj_filter hT_inj _) (listElemInj_filter hT_inj _)
    intro w hw₁ hw₂
    exact hnot_both w ⟨(List.mem_filter.mp hw₁).2, (List.mem_filter.mp hw₂).2⟩
  have hB_inj : ListElemInj B := by
    apply listElemInj_append hL12_inj (listElemInj_filter hT_inj _)
    intro w hw₁₂ hw₃
    have h3 := (List.mem_filter.mp hw₃).2
    rcases List.mem_append.mp hw₁₂ with hw₁ | hw₂
    · have h1 := (List.mem_filter.mp hw₁).2; simp [h1] at h3
    · have h2 := (List.mem_filter.mp hw₂).2; simp [h2] at h3
  have hB_mem : ∀ w, w ∈ B ↔ w ∈ T := by
    intro w
    simp only [B, L₁, L₂, L₃, List.mem_append, List.mem_filter]
    have hnb := hnot_both w
    cases h_a : in1 w <;> cases h_b : in2 w <;> simp_all
  have hB_code : IsCompleteCode B := isCompleteCode_of_elemInj_iff hT_code hB_inj hB_mem
  let rc₁ := rightCombTree L₁.length
  let rc₂ := rightCombTree L₂.length
  let rc₃ := rightCombTree L₃.length
  have hrc₁ : rc₁.leaves.length = L₁.length := rightCombTree_leaves_length hL₁_pos
  have hrc₂ : rc₂.leaves.length = L₂.length := rightCombTree_leaves_length hL₂_pos
  have hrc₃ : rc₃.leaves.length = L₃.length := rightCombTree_leaves_length hL₃_pos
  let sub12 := BinTree.node rc₁ rc₂
  let domTree := BinTree.node sub12 rc₃
  have hdom_len : domTree.leaves.length = B.length := by
    simp [domTree, sub12, BinTree.leaves, B, hrc₁, hrc₂, hrc₃]
  have hex_g : ∃ g : ↥V, ∀ (k : ℕ) (hk : k < domTree.leaves.length) (η : Cantor),
      g.1 (prepend (domTree.leaves[k]'hk) η) = prepend (B[k]'(hdom_len ▸ hk)) η :=
    ⟨mkV domTree.leaves B (isCompleteCode_leaves domTree) hB_code hdom_len,
     mkV_prepend domTree.leaves B (isCompleteCode_leaves domTree) hB_code hdom_len⟩
  obtain ⟨g, hg⟩ := hex_g
  refine ⟨g, ?_, ?_⟩
  · ext ζ
    constructor
    · rintro ⟨ξ, ⟨η, rfl⟩, rfl⟩
      obtain ⟨j, hj, _⟩ := isCompleteCode_leaves rc₁ η
      obtain ⟨θ, hθ⟩ := matchPrefix_ne_none_iff.mp hj
      have hj_lt_L₁ : j.1 < L₁.length := hrc₁ ▸ j.2
      have hj_sub12 : j.1 < sub12.leaves.length := by simp [sub12, BinTree.leaves, hrc₁]; omega
      have hj_dom : j.1 < domTree.leaves.length := by
        simp [domTree, sub12, BinTree.leaves, hrc₁]; omega
      have hdom_idx : domTree.leaves[j.1]'hj_dom = false :: false :: (rc₁.leaves[j.1]'j.2) := by
        rw [BinTree.getElem_leaves_node_left sub12 rc₃ hj_sub12 hj_dom,
          BinTree.getElem_leaves_node_left rc₁ rc₂ j.2 hj_sub12]
      have hj_L12 : j.1 < (L₁ ++ L₂).length := by simp; omega
      have hB_idx : B[j.1]'(hdom_len ▸ hj_dom) = L₁[j.1]'hj_lt_L₁ := by
        change ((L₁ ++ L₂) ++ L₃)[j.1]'(hdom_len ▸ hj_dom) = _
        rw [List.getElem_append_left hj_L12, List.getElem_append_left hj_lt_L₁]
      have hpre : prepend [false, false] η = prepend (domTree.leaves[j.1]'hj_dom) θ := by
        rw [hdom_idx, ← hθ]; rfl
      rw [hpre, hg j.1 hj_dom θ, hB_idx]
      obtain ⟨hmem_T, hin⟩ := List.mem_filter.mp (List.getElem_mem hj_lt_L₁)
      exact (hin1_iff _ hmem_T θ).mpr hin
    · intro hζ
      obtain ⟨i, hi, _⟩ := hT_code ζ
      obtain ⟨θ, rfl⟩ := matchPrefix_ne_none_iff.mp hi
      have hin : in1 (T[i.1]'i.2) = true := (hin1_iff _ (List.getElem_mem i.2) θ).mp hζ
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem
        (List.mem_filter.mpr ⟨List.getElem_mem i.2, hin⟩ : (T[i.1]'i.2) ∈ L₁)
      have hk_rc : k < rc₁.leaves.length := hrc₁.symm ▸ hk_lt
      have hk_sub12 : k < sub12.leaves.length := by simp [sub12, BinTree.leaves, hrc₁]; omega
      have hk_dom : k < domTree.leaves.length := by
        simp [domTree, sub12, BinTree.leaves, hrc₁]; omega
      have hdom_idx : domTree.leaves[k]'hk_dom = false :: false :: (rc₁.leaves[k]'hk_rc) := by
        rw [BinTree.getElem_leaves_node_left sub12 rc₃ hk_sub12 hk_dom,
          BinTree.getElem_leaves_node_left rc₁ rc₂ hk_rc hk_sub12]
      have hk_L12 : k < (L₁ ++ L₂).length := by simp; omega
      have hB_idx : B[k]'(hdom_len ▸ hk_dom) = T[i.1]'i.2 := by
        change ((L₁ ++ L₂) ++ L₃)[k]'(hdom_len ▸ hk_dom) = _
        rw [List.getElem_append_left hk_L12, List.getElem_append_left hk_lt, hk_eq]
      refine ⟨prepend (domTree.leaves[k]'hk_dom) θ, ?_, ?_⟩
      · rw [hdom_idx]; exact ⟨prepend (rc₁.leaves[k]'hk_rc) θ, rfl⟩
      · rw [hg k hk_dom θ, hB_idx]
  · ext ζ
    constructor
    · rintro ⟨ξ, ⟨η, rfl⟩, rfl⟩
      obtain ⟨j, hj, _⟩ := isCompleteCode_leaves rc₂ η
      obtain ⟨θ, hθ⟩ := matchPrefix_ne_none_iff.mp hj
      have hj_lt_L₂ : j.1 < L₂.length := hrc₂ ▸ j.2
      have hj_sub12 : L₁.length + j.1 < sub12.leaves.length := by
        simpa only [sub12, BinTree.leaves, List.length_append, List.length_map, hrc₁, hrc₂,
          Nat.add_lt_add_iff_left] using hj_lt_L₂
      have hj_dom : L₁.length + j.1 < domTree.leaves.length := by
        simp [domTree, sub12, BinTree.leaves, hrc₁, hrc₂]; omega
      have hge_rc1 : rc₁.leaves.length ≤ L₁.length + j.1 := by omega
      have hdom_idx : domTree.leaves[L₁.length + j.1]'hj_dom =
          false :: true :: (rc₂.leaves[j.1]'j.2) := by
        rw [BinTree.getElem_leaves_node_left sub12 rc₃ hj_sub12 hj_dom,
          BinTree.getElem_leaves_node_right rc₁ rc₂ hge_rc1 hj_sub12]
        congr 2
        exact getElem_congr_idx rc₂.leaves (by omega) _ j.2
      have hj_L12 : L₁.length + j.1 < (L₁ ++ L₂).length := by
        simpa only [List.length_append, Nat.add_lt_add_iff_left] using hj_lt_L₂
      have hB_idx : B[L₁.length + j.1]'(hdom_len ▸ hj_dom) = L₂[j.1]'hj_lt_L₂ := by
        change ((L₁ ++ L₂) ++ L₃)[L₁.length + j.1]'(hdom_len ▸ hj_dom) = _
        rw [List.getElem_append_left hj_L12, List.getElem_append_right (Nat.le_add_right _ _)]
        exact getElem_congr_idx L₂ (Nat.add_sub_cancel_left _ _) _ hj_lt_L₂
      have hpre : prepend [false, true] η = prepend (domTree.leaves[L₁.length + j.1]'hj_dom) θ := by
        rw [hdom_idx, ← hθ]; rfl
      rw [hpre, hg (L₁.length + j.1) hj_dom θ, hB_idx]
      obtain ⟨hmem_T, hin⟩ := List.mem_filter.mp (List.getElem_mem hj_lt_L₂)
      exact (hin2_iff _ hmem_T θ).mpr hin
    · intro hζ
      obtain ⟨i, hi, _⟩ := hT_code ζ
      obtain ⟨θ, rfl⟩ := matchPrefix_ne_none_iff.mp hi
      have hin : in2 (T[i.1]'i.2) = true := (hin2_iff _ (List.getElem_mem i.2) θ).mp hζ
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem
        (List.mem_filter.mpr ⟨List.getElem_mem i.2, hin⟩ : (T[i.1]'i.2) ∈ L₂)
      have hk_rc : k < rc₂.leaves.length := hrc₂.symm ▸ hk_lt
      have hk_sub12 : L₁.length + k < sub12.leaves.length := by
        simp [sub12, BinTree.leaves, hrc₁, hrc₂]; omega
      have hk_dom : L₁.length + k < domTree.leaves.length := by
        simp [domTree, sub12, BinTree.leaves, hrc₁, hrc₂]; omega
      have hge_rc1 : rc₁.leaves.length ≤ L₁.length + k := by omega
      have hdom_idx : domTree.leaves[L₁.length + k]'hk_dom =
          false :: true :: (rc₂.leaves[k]'hk_rc) := by
        rw [BinTree.getElem_leaves_node_left sub12 rc₃ hk_sub12 hk_dom,
          BinTree.getElem_leaves_node_right rc₁ rc₂ hge_rc1 hk_sub12]
        congr 2
        exact getElem_congr_idx rc₂.leaves (by omega) _ hk_rc
      have hk_L12 : L₁.length + k < (L₁ ++ L₂).length := by
        simpa only [List.length_append, Nat.add_lt_add_iff_left] using hk_lt
      have hB_idx : B[L₁.length + k]'(hdom_len ▸ hk_dom) = T[i.1]'i.2 := by
        change ((L₁ ++ L₂) ++ L₃)[L₁.length + k]'(hdom_len ▸ hk_dom) = _
        rw [List.getElem_append_left hk_L12, List.getElem_append_right (Nat.le_add_right _ _),
          ← hk_eq]
        exact getElem_congr_idx L₂ (Nat.add_sub_cancel_left _ _) _ hk_lt
      refine ⟨prepend (domTree.leaves[L₁.length + k]'hk_dom) θ, ?_, ?_⟩
      · rw [hdom_idx]; exact ⟨prepend (rc₂.leaves[k]'hk_rc) θ, rfl⟩
      · rw [hg (L₁.length + k) hk_dom θ, hB_idx]

/-! ### Part 3: Proposition 1 — `thompsonSubshift = Set.range Φ` Is a Non-Trivial `V`-SFT -/

lemma mem_sft_valid_iff {G A : Type*} [Group G] (F : Finset G) (Valid : (F → A) → Prop)
    (x : G → A) :
    (∀ (g : G) (p : F → A), ¬ Valid p → shiftLeft g x ∉ cylinder F p) ↔
      ∀ g : G, Valid (fun f : F => x (g * f.1)) := by
  constructor
  · intro hx g
    by_contra hnv
    refine hx g⁻¹ (fun f : F => x (g * f.1)) hnv ?_
    intro f
    simp [shiftLeft]
  · intro hv g p hnp hcyl
    apply hnp
    have hp_eq : p = fun f : F => x (g⁻¹ * f.1) := by
      funext f
      exact (hcyl f).symm
    rw [hp_eq]
    exact hv g⁻¹

/-- The orbit coding by whether a point lies in the translate of the left cylinder. -/
def Φ (ξ : Cantor) : ↥V → Bool :=
  fun g => !((g⁻¹.1 ξ) 0)

lemma Φ_injective : Function.Injective Φ := by
  intro ξ₁ ξ₂ heq
  by_contra hne
  have hex_n : ∃ n : ℕ, ξ₁ n ≠ ξ₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨n, hn⟩ := hex_n
  let U : Set Cantor := {η : Cantor | η n = ξ₁ n}
  have hU_ne : U.Nonempty := ⟨ξ₁, rfl⟩
  have hU_pr : U ≠ Set.univ := by
    intro huniv
    have : ξ₂ ∈ U := huniv ▸ Set.mem_univ ξ₂
    exact hn this.symm
  obtain ⟨g, hg⟩ := exists_V_image_cyl_false (isClopenCyl_coordEq n (ξ₁ n)) hU_ne hU_pr
  have hξ₁_in : ξ₁ ∈ g.1 '' cyl [false] := hg ▸ rfl
  have hξ₂_out : ξ₂ ∉ g.1 '' cyl [false] := by
    rw [hg]; intro h2; exact hn h2.symm
  have hb₁ : (g⁻¹.1 ξ₁) 0 = false := by
    obtain ⟨η, hη⟩ := mem_image_V_iff.mp hξ₁_in
    rw [← hη]; rfl
  have hb₂ : (g⁻¹.1 ξ₂) 0 = true := by
    cases hb : (g⁻¹.1 ξ₂) 0
    · exfalso
      apply hξ₂_out
      rw [mem_image_V_iff]
      refine ⟨btail (g⁻¹.1 ξ₂), ?_⟩
      change bcons false (btail (g⁻¹.1 ξ₂)) = g⁻¹.1 ξ₂
      rw [← hb, bcons_head_tail]
    · rfl
  have hval := congrFun heq g
  dsimp only [Φ] at hval
  rw [hb₁, hb₂] at hval
  exact Bool.false_ne_true hval.symm

/-- The finite window for the local rules of the Cantor action. -/
noncomputable def thompsonWindow : Finset ↥V :=
  open Classical in ({1, τ, α₀, α₁} : Finset ↥V) ∪ stabilizerGenerators.toFinset

lemma one_mem_FV : (1 : ↥V) ∈ thompsonWindow := by
  classical simp [thompsonWindow]
lemma tau_mem_FV : τ ∈ thompsonWindow := by
  classical simp [thompsonWindow]
lemma a0_mem_FV : α₀ ∈ thompsonWindow := by
  classical simp [thompsonWindow]
lemma a1_mem_FV : α₁ ∈ thompsonWindow := by
  classical simp [thompsonWindow]
lemma mem_FV_of_S_H0 {s : ↥V} (hs : s ∈ stabilizerGenerators) : s ∈ thompsonWindow := by
  classical
  simp only [thompsonWindow, Finset.mem_union, List.mem_toFinset]
  exact Or.inr hs

/-- The stabilizer, complement and disjoint-union rules for the local pattern. -/
def ThompsonPatternValid (p : thompsonWindow → Bool) : Prop :=
  (∀ (s : ↥V) (hs : s ∈ stabilizerGenerators), p ⟨s, mem_FV_of_S_H0 hs⟩ = p ⟨1, one_mem_FV⟩) ∧
  (p ⟨τ, tau_mem_FV⟩ = !(p ⟨1, one_mem_FV⟩)) ∧
  ¬ (p ⟨α₀, a0_mem_FV⟩ = true ∧ p ⟨α₁, a1_mem_FV⟩ = true) ∧
  (p ⟨1, one_mem_FV⟩ = (p ⟨α₀, a0_mem_FV⟩ || p ⟨α₁, a1_mem_FV⟩))

/-- The local patterns violating the rules for the Cantor action. -/
noncomputable def thompsonForbidden : Set (thompsonWindow → Bool) := {p | ¬ ThompsonPatternValid p}

/-- The subshift realizing the Cantor action of Thompson's group. -/
noncomputable def thompsonSubshift : Set (↥V → Bool) :=
  {x | ∀ (g : ↥V) (p : thompsonWindow → Bool), p ∈ thompsonForbidden →
      shiftLeft g x ∉ cylinder thompsonWindow p}

lemma tau_inv_bit0 (η : Cantor) : (τ⁻¹.1 η) 0 = !(η 0) := by
  rw [← bcons_head_tail η]
  cases η 0 <;> rfl

lemma tau_image_cyl_false : τ.1 '' cyl [false] = (cyl [false])ᶜ := by
  ext ξ
  rw [mem_image_V_iff]
  constructor
  · rintro ⟨η, hη⟩ ⟨ζ, rfl⟩
    have h0 : false = (τ⁻¹.1 (bcons false ζ)) 0 := congrFun hη 0
    rw [tau_inv_bit0 (bcons false ζ)] at h0
    exact Bool.false_ne_true h0
  · intro hnot
    have h0 : ξ 0 = true := by
      cases hb : ξ 0
      · exfalso; apply hnot; refine ⟨btail ξ, ?_⟩
        change bcons false (btail ξ) = ξ
        rw [← hb, bcons_head_tail]
      · rfl
    refine ⟨btail (τ⁻¹.1 ξ), ?_⟩
    have ht0 : (τ⁻¹.1 ξ) 0 = false := by rw [tau_inv_bit0, h0]; rfl
    change bcons false (btail (τ⁻¹.1 ξ)) = τ⁻¹.1 ξ
    rw [← ht0, bcons_head_tail]

lemma a0_inv_bit0 (η : Cantor) :
    (α₀⁻¹.1 η) 0 = false ↔ (η 0 = false ∧ η 1 = false) := by
  have hη : bcons (η 0) (bcons (btail η 0) (btail (btail η))) = η := by
    rw [bcons_head_tail (btail η), bcons_head_tail η]
  have hb1 : btail η 0 = η 1 := rfl
  rw [← hb1]
  conv_lhs => rw [← hη, a0_inv_apply]
  cases η 0 <;> cases btail η 0 <;>
    simp [alphaZeroTable, swapTable, evalTable, matchPrefix]

lemma a1_inv_bit0 (η : Cantor) :
    (α₁⁻¹.1 η) 0 = false ↔ (η 0 = false ∧ η 1 = true) := by
  have hη : bcons (η 0) (bcons (btail η 0) (btail (btail η))) = η := by
    rw [bcons_head_tail (btail η), bcons_head_tail η]
  have hb1 : btail η 0 = η 1 := rfl
  rw [← hb1]
  conv_lhs => rw [← hη, a1_inv_apply]
  cases η 0 <;> cases btail η 0 <;>
    simp [alphaOneTable, swapTable, evalTable, matchPrefix]

lemma a0_image_cyl_false : α₀.1 '' cyl [false] = cyl [false, false] := by
  ext ξ
  rw [mem_image_V_iff, mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix]
  simp only [List.length_cons, List.length_nil, takePrefix, List.cons.injEq, and_true, btail]
  exact a0_inv_bit0 ξ

lemma a1_image_cyl_false : α₁.1 '' cyl [false] = cyl [false, true] := by
  ext ξ
  rw [mem_image_V_iff, mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix]
  simp only [List.length_cons, List.length_nil, takePrefix, List.cons.injEq, and_true, btail]
  exact a1_inv_bit0 ξ

lemma cyl_false_eq_union : cyl [false] = cyl [false, false] ∪ cyl [false, true] := by
  ext ξ
  rw [Set.mem_union, mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix, mem_cyl_iff_takePrefix]
  simp only [List.length_cons, List.length_nil, takePrefix, List.cons.injEq, and_true]
  cases btail ξ 0 <;> simp

lemma phi_mem_X_V (ξ : Cantor) : Φ ξ ∈ thompsonSubshift := by
  change ∀ (g : ↥V) (p : thompsonWindow → Bool), ¬ ThompsonPatternValid p →
    shiftLeft g (Φ ξ) ∉ cylinder thompsonWindow p
  rw [mem_sft_valid_iff]
  intro g
  dsimp only [ThompsonPatternValid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsH0 : s ∈ H₀ := (mem_H0_iff_mem_closure_S_H0 s).mpr (Subgroup.subset_closure hs)
    have hsinv : s⁻¹ ∈ H₀ := H₀.inv_mem hsH0
    simp only [Φ, mul_one, mul_inv_rev, V_mul_apply]
    rw [hsinv (g⁻¹.1 ξ)]
  · simp only [Φ, mul_one, mul_inv_rev, V_mul_apply]
    rw [tau_inv_bit0 (g⁻¹.1 ξ)]
  · simp only [Φ, mul_inv_rev, V_mul_apply, Bool.not_eq_true']
    rw [a0_inv_bit0 (g⁻¹.1 ξ), a1_inv_bit0 (g⁻¹.1 ξ)]
    rintro ⟨⟨_, h1f⟩, ⟨_, h1t⟩⟩
    exact Bool.false_ne_true (h1f.symm.trans h1t)
  · simp only [Φ, mul_one, mul_inv_rev, V_mul_apply]
    have h0 := a0_inv_bit0 (g⁻¹.1 ξ)
    have h1 := a1_inv_bit0 (g⁻¹.1 ξ)
    cases hb0 : (α₀⁻¹.1 (g⁻¹.1 ξ)) 0 <;> cases hb1 : (α₁⁻¹.1 (g⁻¹.1 ξ)) 0 <;>
      cases he0 : (g⁻¹.1 ξ) 0 <;> cases he1 : (g⁻¹.1 ξ) 1 <;> simp_all

private lemma inv_mul_mem_H0_of_same_cylinder_image (g₀ g : ↥V)
    (hg₀ : g₀.1 '' cyl [false] = g.1 '' cyl [false]) :
    g₀⁻¹ * g ∈ H₀ := by
  intro η
  cases hb : η 0
  · have h_in : η ∈ cyl [false] := by
      refine ⟨btail η, ?_⟩
      change bcons false (btail η) = η
      rw [← hb, bcons_head_tail]
    have hg_in : g.1 η ∈ g₀.1 '' cyl [false] := hg₀ ▸ ⟨η, h_in, rfl⟩
    obtain ⟨ζ, hζ⟩ := mem_image_V_iff.mp hg_in
    change (g₀⁻¹.1 (g.1 η)) 0 = false
    rw [← hζ]; rfl
  · have h_out : η ∉ cyl [false] := by
      rintro ⟨ζ, hζ⟩
      have h0 : false = η 0 := congrFun hζ 0
      rw [hb] at h0
      exact Bool.false_ne_true h0
    have hg_out : g.1 η ∉ g₀.1 '' cyl [false] := by
      rw [hg₀]; rintro ⟨w, hw, hw_eq⟩; exact h_out (g.1.injective hw_eq ▸ hw)
    cases hb' : ((g₀⁻¹ * g).1 η) 0
    · exfalso; apply hg_out; rw [mem_image_V_iff]
      refine ⟨btail ((g₀⁻¹ * g).1 η), ?_⟩
      change bcons false (btail (g₀⁻¹.1 (g.1 η))) = g₀⁻¹.1 (g.1 η)
      have hb'' : (g₀⁻¹.1 (g.1 η)) 0 = false := hb'
      rw [← hb'', bcons_head_tail]
    · rfl

/-- Proposition 1: `x ∈ thompsonSubshift` if and only if `x = Φ ξ` for some `ξ : Cantor`. -/
theorem mem_X_V_iff (x : ↥V → Bool) : x ∈ thompsonSubshift ↔ ∃ ξ : Cantor, x = Φ ξ := by
  constructor
  · intro hx
    have hv : ∀ g : ↥V, ThompsonPatternValid (fun f : thompsonWindow => x (g * f.1)) :=
      (mem_sft_valid_iff thompsonWindow ThompsonPatternValid x).mp hx
    have hx_H0 : ∀ (g h : ↥V), h ∈ H₀ → x (g * h) = x g := by
      intro g h hh
      have hh_cl : h ∈ Subgroup.closure stabilizerGeneratorSet :=
        (mem_H0_iff_mem_closure_S_H0 h).mp hh
      revert g
      refine Subgroup.closure_induction
        (fun s hs g => by
          have := (hv g).1 s hs
          simpa using this)
        (fun g => by simp)
        (fun h₁ h₂ _ _ ih₁ ih₂ g => by rw [← mul_assoc, ih₂ (g * h₁), ih₁ g])
        (fun h _ ih g => by
          have := ih (g * h⁻¹)
          rw [inv_mul_cancel_right] at this
          exact this.symm)
        hh_cl
    classical
    let μ : Set Cantor → ℕ := fun U =>
      if U = ∅ then 0
      else if U = Set.univ then 1
      else if hex : ∃ g : ↥V, g.1 '' cyl [false] = U then (x (Classical.choose hex)).toNat
      else 0
    have hempty_ne_univ : (∅ : Set Cantor) ≠ Set.univ := by
      intro h
      have : (fun _ => false : Cantor) ∈ (∅ : Set Cantor) := h.symm ▸ Set.mem_univ _
      exact this
    have hμ_empty : μ ∅ = 0 := by simp [μ]
    have hμ_univ : μ Set.univ = 1 := by simp [μ, hempty_ne_univ.symm]
    have hμ_le_one : ∀ U : Set Cantor, μ U ≤ 1 := by
      intro U
      dsimp only [μ]
      split_ifs
      · omega
      · omega
      · exact Bool.toNat_le _
      · omega
    have hμ_img : ∀ g : ↥V, μ (g.1 '' cyl [false]) = (x g).toNat := by
      intro g
      let U := g.1 '' cyl [false]
      let p₀ : Cantor := bcons false (fun _ => false)
      have hU_ne : U ≠ ∅ := by
        apply Set.nonempty_iff_ne_empty.mp
        exact ⟨g.1 p₀, ⟨p₀, ⟨fun _ => false, rfl⟩, rfl⟩⟩
      have hU_pr : U ≠ Set.univ := by
        intro huniv
        have hmem : g.1 (fun _ => true) ∈ U := huniv ▸ Set.mem_univ _
        obtain ⟨η, ⟨ζ, hζ⟩, heq⟩ := hmem
        have hη : η = fun _ => true := g.1.injective heq
        rw [hη] at hζ
        exact Bool.false_ne_true (congrFun hζ 0)
      have hex : ∃ g' : ↥V, g'.1 '' cyl [false] = U := ⟨g, rfl⟩
      have hμ_eq : μ U = (x (Classical.choose hex)).toNat := by
        dsimp only [μ]
        split
        · next h1 => exact False.elim (hU_ne h1)
        · rfl
      rw [hμ_eq]
      let g₀ := Classical.choose hex
      have hg₀ : g₀.1 '' cyl [false] = g.1 '' cyl [false] := Classical.choose_spec hex
      have hstab := inv_mul_mem_H0_of_same_cylinder_image g₀ g hg₀
      have hxg : x g = x g₀ := by
        have := hx_H0 g₀ (g₀⁻¹ * g) hstab
        rwa [mul_inv_cancel_left] at this
      rw [hxg]
    have hμ_compl : ∀ {U : Set Cantor}, IsClopenCyl U → μ Uᶜ + μ U = 1 := by
      intro U hU
      by_cases h1 : U = ∅
      · rw [h1, Set.compl_empty, hμ_univ, hμ_empty]
      · by_cases h2 : U = Set.univ
        · rw [h2, Set.compl_univ, hμ_empty, hμ_univ]
        · obtain ⟨g, rfl⟩ := exists_V_image_cyl_false hU (Set.nonempty_iff_ne_empty.mpr h1) h2
          have hgtau : (g * τ).1 '' cyl [false] = (g.1 '' cyl [false])ᶜ := by
            change (g.1 ∘ τ.1) '' cyl [false] = _
            rw [Set.image_comp, tau_image_cyl_false, Set.image_compl_eq g.1.bijective]
          rw [← hgtau, hμ_img, hμ_img]
          have hr2 : x (g * τ) = !(x g) := (hv g).2.1
          rw [hr2]
          cases x g <;> rfl
    have hμ_add : ∀ {U₁ U₂ : Set Cantor}, IsClopenCyl U₁ → IsClopenCyl U₂ →
        Disjoint U₁ U₂ → μ (U₁ ∪ U₂) = μ U₁ + μ U₂ := by
      intro U₁ U₂ h₁ h₂ hdisj
      by_cases he₁ : U₁ = ∅
      · rw [he₁, Set.empty_union, hμ_empty, Nat.zero_add]
      · by_cases he₂ : U₂ = ∅
        · rw [he₂, Set.union_empty, hμ_empty, Nat.add_zero]
        · by_cases huniv : U₁ ∪ U₂ = Set.univ
          · have hU₂_eq : U₂ = U₁ᶜ := by
              ext ξ
              constructor
              · intro hξ₂ hξ₁
                exact Set.disjoint_left.mp hdisj hξ₁ hξ₂
              · intro hξ₁
                have : ξ ∈ U₁ ∪ U₂ := huniv ▸ Set.mem_univ ξ
                exact this.resolve_left hξ₁
            rw [huniv, hμ_univ, hU₂_eq, Nat.add_comm, hμ_compl h₁]
          · obtain ⟨g, hg₁, hg₂⟩ := exists_V_image_cyl_pair h₁ h₂
              (Set.nonempty_iff_ne_empty.mpr he₁) (Set.nonempty_iff_ne_empty.mpr he₂) hdisj huniv
            have hga0 : (g * α₀).1 '' cyl [false] = U₁ := by
              change (g.1 ∘ α₀.1) '' cyl [false] = U₁
              rw [Set.image_comp, a0_image_cyl_false, hg₁]
            have hga1 : (g * α₁).1 '' cyl [false] = U₂ := by
              change (g.1 ∘ α₁.1) '' cyl [false] = U₂
              rw [Set.image_comp, a1_image_cyl_false, hg₂]
            have hg12 : g.1 '' cyl [false] = U₁ ∪ U₂ := by
              rw [cyl_false_eq_union, Set.image_union, hg₁, hg₂]
            rw [← hg12, ← hga0, ← hga1, hμ_img, hμ_img, hμ_img]
            have hr3a := (hv g).2.2.1
            have hr3b := (hv g).2.2.2
            simp only at hr3a hr3b
            cases ha0 : x (g * α₀) <;> cases ha1 : x (g * α₁) <;> cases hg0 : x g <;> simp_all
    have hμ_mono : ∀ {A B : Set Cantor}, IsClopenCyl A → IsClopenCyl B → A ⊆ B → μ A ≤ μ B := by
      intro A B hA hB hAB
      have hB_eq : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
      rw [hB_eq, hμ_add hA (hB.sdiff hA) disjoint_sdiff_self_right]
      omega
    have hμ_inter : ∀ {A B : Set Cantor}, IsClopenCyl A → IsClopenCyl B →
        μ A = 1 → μ B = 1 → μ (A ∩ B) = 1 := by
      intro A B hA hB hmA hmB
      have hAc : μ Aᶜ = 0 := by have := hμ_compl hA; omega
      have hdiff_le : μ (B \ A) ≤ μ Aᶜ :=
        hμ_mono (hB.sdiff hA) hA.compl (fun _ h => h.2)
      have hB_eq : B = (A ∩ B) ∪ (B \ A) := by
        ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have hdisj : Disjoint (A ∩ B) (B \ A) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
      have hsum := hμ_add (hA.inter hB) (hB.sdiff hA) hdisj
      rw [← hB_eq] at hsum
      omega
    let ξ : Cantor := fun n => decide (μ {η : Cantor | η n = false} = 0)
    have hμ_coord : ∀ n : ℕ, μ {η : Cantor | η n = ξ n} = 1 := by
      intro n
      by_cases hz : μ {η : Cantor | η n = false} = 0
      · have hξn : ξ n = true := decide_eq_true hz
        have hc : ({η : Cantor | η n = false})ᶜ = {η : Cantor | η n = true} := by
          ext η; simp
        have hsum := hμ_compl (isClopenCyl_coordEq n false)
        rw [hξn, ← hc]
        omega
      · have hξn : ξ n = false := decide_eq_false hz
        have hle := hμ_le_one {η : Cantor | η n = false}
        rw [hξn]
        omega
    have hμ_pref : ∀ n : ℕ, μ (cyl (takePrefix n ξ)) = 1 := by
      intro n
      induction n with
      | zero => rw [cyl_takePrefix_zero, hμ_univ]
      | succ n ih =>
        rw [cyl_takePrefix_succ]
        exact hμ_inter (isClopenCyl_cyl _) (isClopenCyl_coordEq n (ξ n)) ih (hμ_coord n)
    refine ⟨ξ, ?_⟩
    funext g
    let U := g.1 '' cyl [false]
    have hU : IsClopenCyl U := (isClopenCyl_cyl [false]).image_V g
    obtain ⟨NU, hNU⟩ := id hU
    by_cases hξU : ξ ∈ U
    · have hsub : cyl (takePrefix NU ξ) ⊆ U := by
        intro ζ hζ
        rw [mem_cyl_iff_takePrefix, length_takePrefix] at hζ
        exact (hNU ζ ξ hζ).mpr hξU
      have h1 : 1 ≤ μ U := hμ_pref NU ▸ hμ_mono (isClopenCyl_cyl _) hU hsub
      rw [hμ_img g] at h1
      have hxg : x g = true := by cases h : x g <;> simp [h] at h1 ⊢
      have hb0 : (g⁻¹.1 ξ) 0 = false := by
        obtain ⟨η, hη⟩ := mem_image_V_iff.mp hξU
        rw [← hη]; rfl
      rw [hxg]
      dsimp only [Φ]
      rw [hb0]; rfl
    · have hsub : cyl (takePrefix NU ξ) ⊆ Uᶜ := by
        intro ζ hζ hζU
        rw [mem_cyl_iff_takePrefix, length_takePrefix] at hζ
        exact hξU ((hNU ζ ξ hζ).mp hζU)
      have h1 : 1 ≤ μ Uᶜ := hμ_pref NU ▸ hμ_mono (isClopenCyl_cyl _) hU.compl hsub
      have hsum := hμ_compl hU
      have h0 : μ U = 0 := by omega
      rw [hμ_img g] at h0
      have hxg : x g = false := by cases h : x g <;> simp [h] at h0 ⊢
      have hb0 : (g⁻¹.1 ξ) 0 = true := by
        cases hb : (g⁻¹.1 ξ) 0
        · exfalso; apply hξU; rw [mem_image_V_iff]
          refine ⟨btail (g⁻¹.1 ξ), ?_⟩
          change bcons false (btail (g⁻¹.1 ξ)) = g⁻¹.1 ξ
          rw [← hb, bcons_head_tail]
        · rfl
      rw [hxg]
      dsimp only [Φ]
      rw [hb0]; rfl
  · rintro ⟨ξ, rfl⟩
    exact phi_mem_X_V ξ

end MinimalSubshift
