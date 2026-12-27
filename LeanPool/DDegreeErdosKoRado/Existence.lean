/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.DDegreeErdosKoRado.LocalLemma
public import LeanPool.DDegreeErdosKoRado.CompositeFamily

/-! # Existence of the covering and colouring set systems -/

@[expose] public section

namespace HuangZhang240714091

/-! ### Observation 1: Forbidden supersets under bounded local multiplicity -/

/-- A set is forbidden when it is disjoint from a member of the covering family. -/
def Forbidden {n : ℕ} (G : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∃ B ∈ G, Disjoint B A

instance instDecidableForbidden {n : ℕ} (G : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : Decidable (Forbidden G A) := by
  unfold Forbidden
  infer_instance

lemma not_forbidden_iff {n : ℕ} {G : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    ¬ Forbidden G A ↔ ∀ B ∈ G, (B ∩ A).Nonempty := by
  unfold Forbidden
  simp only [not_exists, not_and, Finset.not_disjoint_iff_nonempty_inter]

lemma card_forbidden_supersets_le {m L : ℕ} (hm : 1 ≤ m)
    {G : Finset (Finset (Fin (2 * m)))} (hG_unif : IsUniform (m - 1) G)
    (hmult : ∀ P : Finset (Fin (2 * m)), P.card = m + 1 → (G.filter (· ⊆ P)).card ≤ L)
    (E : Finset (Fin (2 * m))) (hE : E.card = m - 1) :
    let P := Finset.univ \ E
    (P.filter (fun x ↦ Forbidden G (insert x E))).card ≤ 2 * L := by
  intro P
  have hP_card : P.card = m + 1 := by
    dsimp only [P]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hE]
    omega
  have hsub : P.filter (fun x ↦ Forbidden G (insert x E)) ⊆
      (G.filter (· ⊆ P)).biUnion (fun B ↦ P \ B) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxP, B, hBG, hdisj⟩
    refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBG, ?_⟩, ?_⟩
    · intro y hyB
      have hy_not : y ∉ insert x E := Finset.disjoint_left.mp hdisj hyB
      have hyE : y ∉ E := fun h ↦ hy_not (Finset.mem_insert_of_mem h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyE⟩
    · refine Finset.mem_sdiff.mpr ⟨hxP, fun hxB ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj hxB (Finset.mem_insert_self x E)
  calc
    (P.filter (fun x ↦ Forbidden G (insert x E))).card
        ≤ ((G.filter (· ⊆ P)).biUnion (fun B ↦ P \ B)).card := Finset.card_le_card hsub
    _ ≤ ∑ B ∈ G.filter (· ⊆ P), (P \ B).card := Finset.card_biUnion_le
    _ = ∑ _B ∈ G.filter (· ⊆ P), 2 := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [Finset.mem_filter] at hB
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.2, hP_card, hG_unif hB.1]
        omega
    _ = (G.filter (· ⊆ P)).card * 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ L * 2 := Nat.mul_le_mul_right 2 (hmult P hP_card)
    _ = 2 * L := Nat.mul_comm L 2

lemma card_nonforbidden_supersets_ge {m L : ℕ} (hm : 1 ≤ m)
    {G : Finset (Finset (Fin (2 * m)))} (hG_unif : IsUniform (m - 1) G)
    (hmult : ∀ P : Finset (Fin (2 * m)), P.card = m + 1 → (G.filter (· ⊆ P)).card ≤ L)
    (E : Finset (Fin (2 * m))) (hE : E.card = m - 1) :
    (m + 1) - 2 * L ≤ ((Finset.univ \ E).filter (fun x ↦ ¬ Forbidden G (insert x E))).card := by
  let P := Finset.univ \ E
  have hP_card : P.card = m + 1 := by
    dsimp only [P]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hE]
    omega
  have hforb := card_forbidden_supersets_le hm hG_unif hmult E hE
  have hdisj : Disjoint (P.filter (fun x ↦ Forbidden G (insert x E)))
      (P.filter (fun x ↦ ¬ Forbidden G (insert x E))) :=
    Finset.disjoint_filter_filter_not P P _
  have hunion : P.filter (fun x ↦ Forbidden G (insert x E)) ∪
      P.filter (fun x ↦ ¬ Forbidden G (insert x E)) = P :=
    Finset.filter_union_filter_not_eq _ P
  have hsum : (P.filter (fun x ↦ Forbidden G (insert x E))).card +
      (P.filter (fun x ↦ ¬ Forbidden G (insert x E))).card = P.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  dsimp only [P] at hsum hP_card
  omega

/-! ### Coordinate probability helpers on `V → Fin (Q + 1)` and `V → Bool` -/

lemma prob_forall_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (Q : ℕ) :
    prob (fun ω : V → Fin (Q + 1) ↦ ∀ v ∈ U, ω v ≠ 0) = ((Q : ℚ) / ((Q : ℚ) + 1)) ^ U.card := by
  have hdep : DependsOnlyOn U (fun ω : V → Fin (Q + 1) ↦ ∀ v ∈ U, ω v ≠ 0) := by
    intro ω₁ ω₂ hω
    exact forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [hω v hv]
  rw [prob_eq_subtype U _ hdep (fun _ ↦ 0), Fintype.card_fin]
  have hcnt :
      countPred (fun f : {v // v ∈ U} → Fin (Q + 1) ↦
        ∀ v ∈ U,
          (Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Fin (Q + 1))).symm
            (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Fin (Q + 1)))
              (fun _ ↦ 0)).2) v ≠ 0) = Q ^ U.card := by
    rw [countPred_eq_filter_card]
    have hflt :
        (Finset.univ.filter (fun f : {v // v ∈ U} → Fin (Q + 1) ↦
          ∀ v ∈ U,
            (Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Fin (Q + 1))).symm
              (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Fin (Q + 1)))
                (fun _ ↦ 0)).2) v ≠ 0)) =
          Fintype.piFinset
            (fun _ : {v // v ∈ U} ↦ (Finset.univ : Finset (Fin (Q + 1))).erase 0) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_erase, ne_eq, and_true]
      constructor
      · intro hf ⟨v, hv⟩
        have h := hf v hv
        simpa [Equiv.piEquivPiSubtypeProd_symm_apply, hv] using h
      · intro hf v hv
        have h := hf ⟨v, hv⟩
        simpa [Equiv.piEquivPiSubtypeProd_symm_apply, hv] using h
    rw [hflt, Fintype.card_piFinset]
    have herase : ((Finset.univ : Finset (Fin (Q + 1))).erase 0).card = Q := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
      omega
    simp [herase]
  rw [hcnt, Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_pow]

lemma prob_forall_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (Q : ℕ) :
    prob (fun ω : V → Fin (Q + 1) ↦ ∀ v ∈ T, ω v = 0) = 1 / ((Q : ℚ) + 1) ^ T.card := by
  have hdep : DependsOnlyOn T (fun ω : V → Fin (Q + 1) ↦ ∀ v ∈ T, ω v = 0) := by
    intro ω₁ ω₂ hω
    exact forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [hω v hv]
  rw [prob_eq_subtype T _ hdep (fun _ ↦ 0), Fintype.card_fin]
  have hcnt :
      countPred (fun f : {v // v ∈ T} → Fin (Q + 1) ↦
        ∀ v ∈ T,
          (Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ : V ↦ Fin (Q + 1))).symm
            (f, ((Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ : V ↦ Fin (Q + 1)))
              (fun _ ↦ 0)).2) v = 0) = 1 := by
    rw [countPred_eq_filter_card]
    have hflt :
        (Finset.univ.filter (fun f : {v // v ∈ T} → Fin (Q + 1) ↦
          ∀ v ∈ T,
            (Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ : V ↦ Fin (Q + 1))).symm
              (f, ((Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ : V ↦ Fin (Q + 1)))
                (fun _ ↦ 0)).2) v = 0)) = {fun _ ↦ 0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
      constructor
      · intro hf ⟨v, hv⟩
        have h := hf v hv
        simpa [Equiv.piEquivPiSubtypeProd_symm_apply, hv] using h
      · intro hf v hv
        have h := hf ⟨v, hv⟩
        simpa [Equiv.piEquivPiSubtypeProd_symm_apply, hv] using h
    rw [hflt, Finset.card_singleton]
  rw [hcnt, Nat.cast_one, Nat.cast_add, Nat.cast_one]

lemma prob_card_filter_eq_zero_ge {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (Q k : ℕ) :
    prob (fun ω : V → Fin (Q + 1) ↦ k ≤ (U.filter (fun v ↦ ω v = 0)).card) ≤
      (U.card.choose k : ℚ) / ((Q : ℚ) + 1) ^ k := by
  have himp : ∀ ω : V → Fin (Q + 1),
      k ≤ (U.filter (fun v ↦ ω v = 0)).card →
        ∃ T ∈ U.powersetCard k, ∀ v ∈ T, ω v = 0 := by
    intro ω hω
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hω
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨?_, hTcard⟩, ?_⟩
    · exact fun v hv ↦ (Finset.mem_filter.mp (hTU hv)).1
    · exact fun v hv ↦ (Finset.mem_filter.mp (hTU hv)).2
  calc
    prob (fun ω : V → Fin (Q + 1) ↦ k ≤ (U.filter (fun v ↦ ω v = 0)).card)
        ≤ prob (fun ω : V → Fin (Q + 1) ↦ ∃ T ∈ U.powersetCard k, ∀ v ∈ T, ω v = 0) :=
          prob_mono himp
    _ ≤ ∑ T ∈ U.powersetCard k, prob (fun ω : V → Fin (Q + 1) ↦ ∀ v ∈ T, ω v = 0) :=
        prob_exists_mem_le_sum (U.powersetCard k) _
    _ = ∑ _T ∈ U.powersetCard k, (1 / ((Q : ℚ) + 1) ^ k) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [prob_forall_eq_zero, (Finset.mem_powersetCard.mp hT).2]
    _ = (U.card.choose k : ℚ) / ((Q : ℚ) + 1) ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one_div]

/-- Return true exactly when the input equals the chosen Boolean value. -/
def flipBool (c x : Bool) : Bool :=
  if c then x else !x

lemma flipBool_involutive (c x : Bool) : flipBool c (flipBool c x) = x := by
  cases c <;> cases x <;> rfl

lemma flipBool_eq_true_iff (c x : Bool) : flipBool c x = true ↔ x = c := by
  cases c <;> cases x <;> decide

lemma prob_bool_hits_lt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (emb : W ↪ V) (b : W → Bool) (t : ℕ) :
    let U := Finset.univ.map emb
    let E : (V → Bool) → Prop :=
      fun ω ↦ (Finset.univ.filter (fun w : W ↦ ω (emb w) = b w)).card < t
    DependsOnlyOn U E ∧
      prob E =
        (∑ i ∈ Finset.range t, ((Fintype.card W).choose i : ℚ)) / (2 : ℚ) ^ Fintype.card W := by
  classical
  intro U E
  have hdep : DependsOnlyOn U E := by
    intro ω₁ ω₂ hω
    dsimp only [E]
    have hflt : Finset.univ.filter (fun w : W ↦ ω₁ (emb w) = b w) =
        Finset.univ.filter (fun w : W ↦ ω₂ (emb w) = b w) := by
      refine Finset.filter_congr fun w _ ↦ ?_
      rw [hω (emb w) (Finset.mem_map_of_mem emb (Finset.mem_univ w))]
    rw [hflt]
  refine ⟨hdep, ?_⟩
  have hU_card : U.card = Fintype.card W := by
    dsimp only [U]
    rw [Finset.card_map, Finset.card_univ]
  rw [prob_eq_subtype U E hdep (fun _ ↦ false), Fintype.card_bool, hU_card]
  congr 1
  rw [countPred_eq_filter_card]
  let eUW : W ≃ {v // v ∈ U} := Equiv.ofBijective
    (fun w ↦ ⟨emb w, Finset.mem_map_of_mem emb (Finset.mem_univ w)⟩)
    ⟨fun w₁ w₂ h ↦ emb.injective (Subtype.ext_iff.mp h), fun ⟨v, hv⟩ ↦ by
      rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩⟩
  let e1 : ({v // v ∈ U} → Bool) ≃ (W → Bool) := Equiv.arrowCongr eUW.symm (Equiv.refl Bool)
  let e2 : (W → Bool) ≃ (W → Bool) :=
    { toFun := fun g w ↦ flipBool (b w) (g w)
      invFun := fun g w ↦ flipBool (b w) (g w)
      left_inv := fun g ↦ funext fun w ↦ flipBool_involutive (b w) (g w)
      right_inv := fun g ↦ funext fun w ↦ flipBool_involutive (b w) (g w) }
  let e3 : (W → Bool) ≃ Finset W :=
    { toFun := fun h ↦ Finset.univ.filter (fun w ↦ h w = true)
      invFun := fun T w ↦ decide (w ∈ T)
      left_inv := fun h ↦ funext fun w ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases h w <;> rfl
      right_inv := fun T ↦ by ext w; simp }
  let ψ : ({v // v ∈ U} → Bool) ≃ Finset W := e1.trans (e2.trans e3)
  have hψ_apply : ∀ f : {v // v ∈ U} → Bool,
      ψ f = Finset.univ.filter (fun w : W ↦
        (Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool)).symm
          (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool))
            (fun _ ↦ false)).2) (emb w) = b w) := by
    intro f
    ext w
    have hmem : emb w ∈ U := Finset.mem_map_of_mem emb (Finset.mem_univ w)
    simp only [ψ, Equiv.trans_apply, e1, e2, e3, Equiv.arrowCongr_apply, Equiv.symm_symm,
      Equiv.coe_fn_mk, Function.comp_apply, Equiv.refl_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, flipBool_eq_true_iff,
      Equiv.piEquivPiSubtypeProd_symm_apply, hmem, ↓reduceDIte]
    rfl
  have hmap_eq :
      (Finset.univ.filter (fun f : {v // v ∈ U} → Bool ↦
        E ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool)).symm
          (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool))
            (fun _ ↦ false)).2)))).map ψ.toEmbedding =
        (Finset.range t).biUnion (fun i ↦ (Finset.univ : Finset W).powersetCard i) := by
    ext T
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, E]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [← hψ_apply f] at hf
      exact ⟨(ψ f).card, hf, rfl⟩
    · rintro ⟨i, hi, hTcard⟩
      refine ⟨ψ.symm T, ?_, ψ.apply_symm_apply T⟩
      rw [← hψ_apply (ψ.symm T), ψ.apply_symm_apply T, hTcard]
      exact hi
  have hcard_eq :
      (Finset.univ.filter (fun f : {v // v ∈ U} → Bool ↦
        E ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool)).symm
          (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ Bool))
            (fun _ ↦ false)).2)))).card =
        ∑ i ∈ Finset.range t, (Fintype.card W).choose i := by
    rw [← Finset.card_map ψ.toEmbedding, hmap_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hTi hTj
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hij (hTi.2.symm.trans hTj.2)
  exact_mod_cast hcard_eq

/-! ### Subtype cardinality helpers on `powersetCard` of `Fin n` -/

lemma card_subtype_subset_powersetCard {n r p : ℕ}
    (P : Finset (Fin n)) (hP : P.card = p) :
    (Finset.univ.filter
      (fun v : {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard r} ↦
        v.1 ⊆ P)).card = p.choose r := by
  rw [← hP, ← Finset.card_powersetCard r P]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_powersetCard.mpr ⟨hv.2, (Finset.mem_powersetCard.mp v.2).2⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hmem : B ∈ (Finset.univ : Finset (Fin n)).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB.2⟩
    exact ⟨⟨B, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1⟩, rfl⟩

lemma card_subtype_superset_powersetCard {n r e : ℕ} (her : e ≤ r)
    (E : Finset (Fin n)) (hE : E.card = e) :
    (Finset.univ.filter
      (fun v : {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard r} ↦
        E ⊆ v.1)).card = (n - e).choose (r - e) := by
  rw [← hE, ← setDegree_powersetCard_univ E (by omega)]
  unfold setDegree
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_filter.mpr ⟨v.2, hv.2⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro B hB
    rw [Finset.mem_filter] at hB
    exact ⟨⟨B, hB.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩, rfl⟩

/-! ### Numerical bounds (N1), (N2), (N4) at `(m, Q, L, t₀) = (2000, 60000, 150, 668)` -/

lemma numerical_N1 :
    let D₁ : ℕ := 2005003 * (Nat.choose 1999 2 + Nat.choose 2001 2)
    (3 : ℚ) * ((D₁ : ℚ) + 1) * ((59999 : ℚ) / 60000) ^ 2005003 ≤ 1 := by
  intro D₁
  have hbase_eq : ((59999 : ℚ) / 60000) = 1 - 1 / (60000 : ℚ) := by norm_num
  rw [hbase_eq]
  have h30000 := one_sub_inv_pow_mul_le_one (Q := 60000) (B := 30000) (by norm_num) (by norm_num)
  have hchoose30000 : Nat.choose 30000 2 = 449985000 := by
    simp only [Nat.choose_two_right]
  rw [hchoose30000] at h30000
  have hnonneg : (0 : ℚ) ≤ 1 - 1 / (60000 : ℚ) := by norm_num
  have hle1 : 1 - 1 / (60000 : ℚ) ≤ 1 := by norm_num
  have hstep1 : (1 - 1 / (60000 : ℚ)) ^ 30000 ≤ 5 / 8 := by
    have h85 : (8 / 5 : ℚ) ≤ 1 + (30000 : ℚ) / 60000 + (449985000 : ℚ) / (60000 : ℚ) ^ 2 := by
      norm_num
    have hm1 : (1 - 1 / (60000 : ℚ)) ^ 30000 * (8 / 5 : ℚ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h85 (pow_nonneg hnonneg 30000)).trans h30000
    have hm2 := mul_le_mul_of_nonneg_right hm1 (by norm_num : (0 : ℚ) ≤ 5 / 8)
    have hcancel : (1 - 1 / (60000 : ℚ)) ^ 30000 * (8 / 5 : ℚ) * (5 / 8 : ℚ) =
        (1 - 1 / (60000 : ℚ)) ^ 30000 := by
      rw [mul_assoc, (by norm_num : (8 / 5 : ℚ) * (5 / 8) = 1), mul_one]
    have hone_mul : (1 : ℚ) * (5 / 8) = 5 / 8 := one_mul _
    rwa [hcancel, hone_mul] at hm2
  have hpow1 : (1 - 1 / (60000 : ℚ)) ^ 2005003 ≤ (1 - 1 / (60000 : ℚ)) ^ (30000 * 66) :=
    pow_le_pow_of_le_one hnonneg hle1 (by norm_num)
  have hpow2 : (1 - 1 / (60000 : ℚ)) ^ (30000 * 66) ≤ (5 / 8 : ℚ) ^ 66 := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hnonneg 30000) hstep1 66
  have hD₁_val : D₁ = 8016003999003 := by
    dsimp only [D₁]
    simp only [Nat.choose_two_right]
  rw [hD₁_val]
  have hpow_comb : (1 - 1 / (60000 : ℚ)) ^ 2005003 ≤ (5 / 8 : ℚ) ^ 66 := hpow1.trans hpow2
  have hmul := mul_le_mul_of_nonneg_left hpow_comb
    (by norm_num : (0 : ℚ) ≤ 3 * ((8016003999003 : ℚ) + 1))
  have hfin : (3 : ℚ) * ((8016003999003 : ℚ) + 1) * (5 / 8 : ℚ) ^ 66 ≤ 1 := by norm_num
  exact hmul.trans hfin

lemma numerical_N2 :
    let D₁ : ℕ := 2005003 * (Nat.choose 1999 2 + Nat.choose 2001 2)
    (3 : ℚ) * ((D₁ : ℚ) + 1) * ((Nat.choose 2001000 151 : ℚ) / (60000 : ℚ) ^ 151) ≤ 1 := by
  intro D₁
  have hbin := binomial_single_le_pow (N := 2001000) (k := 151) (z := 1 / (15000 : ℚ))
    (by norm_num)
  have hpow_mono : (1 + 1 / (15000 : ℚ)) ^ 2001000 ≤ (1 + 1 / (15000 : ℚ)) ^ (15000 * 134) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 := one_add_inv_pow_le_three (D := 15000) (by norm_num)
  have hpow3 : (1 + 1 / (15000 : ℚ)) ^ (15000 * 134) ≤ (3 : ℚ) ^ 134 := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by norm_num) 15000) h3 134
  have hcomb : (Nat.choose 2001000 151 : ℚ) * (1 / (15000 : ℚ)) ^ 151 ≤ (3 : ℚ) ^ 134 :=
    hbin.trans (hpow_mono.trans hpow3)
  have hdiv : (Nat.choose 2001000 151 : ℚ) / (60000 : ℚ) ^ 151 ≤ (3 : ℚ) ^ 134 / (4 : ℚ) ^ 151 := by
    have hmul4 := mul_le_mul_of_nonneg_right hcomb
      (show (0 : ℚ) ≤ (1 / (4 : ℚ)) ^ 151 from pow_nonneg (by norm_num) 151)
    have hL : (Nat.choose 2001000 151 : ℚ) * (1 / (15000 : ℚ)) ^ 151 * (1 / (4 : ℚ)) ^ 151 =
        (Nat.choose 2001000 151 : ℚ) / (60000 : ℚ) ^ 151 := by
      rw [mul_assoc, ← mul_pow, (by norm_num : (1 / (15000 : ℚ)) * (1 / 4) = 1 / 60000),
        div_pow, one_pow, mul_one_div]
    have hR : (3 : ℚ) ^ 134 * (1 / (4 : ℚ)) ^ 151 = (3 : ℚ) ^ 134 / (4 : ℚ) ^ 151 := by
      rw [div_pow, one_pow, mul_one_div]
    rwa [hL, hR] at hmul4
  have hD₁_val : D₁ = 8016003999003 := by
    dsimp only [D₁]
    simp only [Nat.choose_two_right]
  rw [hD₁_val]
  have hmul := mul_le_mul_of_nonneg_left hdiv
    (by norm_num : (0 : ℚ) ≤ 3 * ((8016003999003 : ℚ) + 1))
  have hfin : (3 : ℚ) * ((8016003999003 : ℚ) + 1) * ((3 : ℚ) ^ 134 / (4 : ℚ) ^ 151) ≤ 1 := by
    norm_num
  exact hmul.trans hfin

lemma numerical_N4 :
    (3 : ℚ) * ((8004000 : ℚ) + 1) *
      ((∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) / (2 : ℚ) ^ 1701) ≤ 1 := by
  have htail_nat := binomial_tail_mul_le_pow (M := 1701) (t := 668) (a := 2) (b := 3)
    (by norm_num) (by norm_num)
  have hsub : 1701 - 668 = 1033 := by norm_num
  rw [hsub] at htail_nat
  have htail_q :
      (∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) * (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033 ≤
        (5 : ℚ) ^ 1701 := by
    have hcast := (Nat.cast_le (α := ℚ)).mpr htail_nat
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hcast
    rwa [show (2 + 3 : ℚ) = 5 by norm_num] at hcast
  have hp_le :
      (∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) / (2 : ℚ) ^ 1701 ≤
        (5 : ℚ) ^ 1701 / ((2 : ℚ) ^ 1701 * (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033) := by
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ 1701 := pow_pos (by norm_num) 1701
    have hdpos : (0 : ℚ) < (2 : ℚ) ^ 1701 * (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033 :=
      mul_pos (mul_pos h2pos (pow_pos (by norm_num) 668)) (pow_pos (by norm_num) 1033)
    rw [div_le_div_iff₀ h2pos hdpos]
    have rotate (w x y z : ℚ) : w * (x * y * z) = w * y * z * x := by ring
    calc
      (∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) *
          ((2 : ℚ) ^ 1701 * (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033)
          = ((∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) *
              (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033) * (2 : ℚ) ^ 1701 := rotate _ _ _ _
      _ ≤ (5 : ℚ) ^ 1701 * (2 : ℚ) ^ 1701 :=
          mul_le_mul_of_nonneg_right htail_q h2pos.le
  have hdecomp :
      (5 : ℚ) ^ 1701 / ((2 : ℚ) ^ 1701 * (2 : ℚ) ^ 668 * (3 : ℚ) ^ 1033) =
        ((5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3)) ^ 334 * (5 / 6 : ℚ) ^ 31 := by
    have h5 : (5 : ℚ) ^ 1701 = ((5 : ℚ) ^ 5) ^ 334 * (5 : ℚ) ^ 31 := by
      rw [(by norm_num : (1701 : ℕ) = 5 * 334 + 31), pow_add, pow_mul]
    have h2 : (2 : ℚ) ^ 1701 * (2 : ℚ) ^ 668 = ((2 : ℚ) ^ 7) ^ 334 * (2 : ℚ) ^ 31 := by
      rw [← pow_add, (by norm_num : 1701 + 668 = 7 * 334 + 31), pow_add, pow_mul]
    have h3 : (3 : ℚ) ^ 1033 = ((3 : ℚ) ^ 3) ^ 334 * (3 : ℚ) ^ 31 := by
      rw [(by norm_num : (1033 : ℕ) = 3 * 334 + 31), pow_add, pow_mul]
    have h6 : (6 : ℚ) ^ 31 = (2 : ℚ) ^ 31 * (3 : ℚ) ^ 31 := by
      rw [← mul_pow, (by norm_num : (2 : ℚ) * 3 = 6)]
    have hdiv56 : (5 / 6 : ℚ) ^ 31 = (5 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 * (3 : ℚ) ^ 31) := by
      rw [div_pow, h6]
    rw [h5, h2, h3, div_pow, mul_pow, hdiv56, div_mul_div_comm, mul_mul_mul_comm]
  have h56 : (5 / 6 : ℚ) ^ 31 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hblk : (5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3) ≤ 10 / 11 := by norm_num
  have hblk_nn : (0 : ℚ) ≤ (5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3) := by norm_num
  have hblk_pow :
      ((5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3)) ^ 334 ≤ (10 / 11 : ℚ) ^ 334 :=
    pow_le_pow_left₀ hblk_nn hblk 334
  have h10_11_mono : (10 / 11 : ℚ) ^ 334 ≤ (10 / 11 : ℚ) ^ (8 * 41) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have h10_11_8 : (10 / 11 : ℚ) ^ 8 ≤ 1 / 2 := by norm_num
  have h10_11_pow : (10 / 11 : ℚ) ^ (8 * 41) ≤ (1 / 2 : ℚ) ^ 41 := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by norm_num) 8) h10_11_8 41
  have hp_bound :
      (∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) / (2 : ℚ) ^ 1701 ≤ (1 / 2 : ℚ) ^ 41 := by
    calc
      (∑ i ∈ Finset.range 668, (Nat.choose 1701 i : ℚ)) / (2 : ℚ) ^ 1701
          ≤ ((5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3)) ^ 334 * (5 / 6 : ℚ) ^ 31 := by
              rw [← hdecomp]; exact hp_le
      _ ≤ ((5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3)) ^ 334 * 1 :=
          mul_le_mul_of_nonneg_left h56 (pow_nonneg hblk_nn 334)
      _ = ((5 : ℚ) ^ 5 / ((2 : ℚ) ^ 7 * (3 : ℚ) ^ 3)) ^ 334 := mul_one _
      _ ≤ (10 / 11 : ℚ) ^ 334 := hblk_pow
      _ ≤ (10 / 11 : ℚ) ^ (8 * 41) := h10_11_mono
      _ ≤ (1 / 2 : ℚ) ^ 41 := h10_11_pow
  have hmul := mul_le_mul_of_nonneg_left hp_bound
    (by norm_num : (0 : ℚ) ≤ 3 * ((8004000 : ℚ) + 1))
  have hfin : (3 : ℚ) * ((8004000 : ℚ) + 1) * (1 / 2 : ℚ) ^ 41 ≤ 1 := by norm_num
  exact hmul.trans hfin

/-! ### Lemma 1: Covering `𝒢` parameterized by symbolic `(m, Q, L)` to prevent WHNF enumeration -/

section SymbolicConstruction

/-- The candidate members of the covering family, each of cardinality m - 1. -/
abbrev V₁ (m : ℕ) :=
  {B : Finset (Fin (2 * m)) // B ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 1)}
/-- Index the events in which an (m - 3)-set is left uncovered. -/
abbrev I₁A (m : ℕ) :=
  {E₀ : Finset (Fin (2 * m)) // E₀ ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 3)}
/-- Index the events in which an (m + 1)-set contains too many selected members. -/
abbrev I₁B (m : ℕ) :=
  {P : Finset (Fin (2 * m)) // P ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (m + 1)}

/-- Select the candidate members whose coordinate has value zero. -/
def coveringFamily {m Q : ℕ} (ω : V₁ m → Fin (Q + 1)) : Finset (Finset (Fin (2 * m))) :=
  (Finset.univ.filter (fun v : V₁ m ↦ ω v = 0)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- List the coordinates on which a covering or multiplicity event depends. -/
def S₁ (m : ℕ) : I₁A m ⊕ I₁B m → Finset (V₁ m)
  | Sum.inl E₀ => Finset.univ.filter (fun v : V₁ m ↦ E₀.1 ⊆ v.1)
  | Sum.inr P => Finset.univ.filter (fun v : V₁ m ↦ v.1 ⊆ P.1)

/-- The failed covering or multiplicity condition in the first local-lemma application. -/
def bad₁ (m Q L : ℕ) : I₁A m ⊕ I₁B m → (V₁ m → Fin (Q + 1)) → Prop
  | Sum.inl E₀ => fun ω ↦ ∀ v ∈ S₁ m (Sum.inl E₀), ω v ≠ 0
  | Sum.inr P => fun ω ↦ (L + 1) ≤ ((S₁ m (Sum.inr P)).filter (fun v ↦ ω v = 0)).card

theorem exists_covering_G (m Q L : ℕ) (hm : m = 2000) (hQ : Q = 59999) (hL : L = 150) :
    ∃ G : Finset (Finset (Fin (2 * m))),
      IsUniform (m - 1) G ∧
        (∀ E₀ : Finset (Fin (2 * m)), E₀.card = m - 3 → ∃ B ∈ G, E₀ ⊆ B) ∧
          (∀ P : Finset (Fin (2 * m)), P.card = m + 1 → (G.filter (· ⊆ P)).card ≤ L) := by
  let D₁ : ℕ := 2005003 * (Nat.choose 1999 2 + Nat.choose 2001 2)
  have hdep : ∀ i : I₁A m ⊕ I₁B m, DependsOnlyOn (S₁ m i) (bad₁ m Q L i) := by
    rintro (E₀ | P) ω₁ ω₂ hω
    · exact forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [hω v hv]
    · dsimp only [bad₁]
      have hflt : (S₁ m (Sum.inr P)).filter (fun v ↦ ω₁ v = 0) =
          (S₁ m (Sum.inr P)).filter (fun v ↦ ω₂ v = 0) :=
        Finset.filter_congr fun v hv ↦ by rw [hω v hv]
      rw [hflt]
  have hS_A : ∀ E₀ : I₁A m, (S₁ m (Sum.inl E₀)).card = 2005003 := by
    intro E₀
    dsimp only [S₁]
    rw [card_subtype_superset_powersetCard (by omega) E₀.1 (Finset.mem_powersetCard.mp E₀.2).2, hm]
    have hsub1 : 2 * 2000 - (2000 - 3) = 2003 := by norm_num
    have hsub2 : 2000 - 1 - (2000 - 3) = 2 := by norm_num
    rw [hsub1, hsub2]
    simp only [Nat.choose_two_right]
  have hS_B : ∀ P : I₁B m, (S₁ m (Sum.inr P)).card = 2001000 := by
    intro P
    dsimp only [S₁]
    rw [card_subtype_subset_powersetCard P.1 (Finset.mem_powersetCard.mp P.2).2, hm]
    have h1 : 2000 - 1 = 1999 := by norm_num
    have h2 : 2000 + 1 = 2001 := by norm_num
    rw [h1, h2, ← Nat.choose_symm (by norm_num : 1999 ≤ 2001), (by norm_num : 2001 - 1999 = 2)]
    simp only [Nat.choose_two_right]
  have hdeg : ∀ i : I₁A m ⊕ I₁B m,
      countPred (fun j : I₁A m ⊕ I₁B m ↦ j ≠ i ∧ ¬ Disjoint (S₁ m i) (S₁ m j)) ≤ D₁ := by
    refine dependency_degree_le (S₁ m) 2005003 (Nat.choose 1999 2 + Nat.choose 2001 2) ?_ ?_
    · rintro (E₀ | P)
      · rw [hS_A E₀]
      · rw [hS_B P]; norm_num
    · intro v
      rw [countPred_eq_filter_card]
      have hsum_eq :
          (Finset.univ.filter (fun j : I₁A m ⊕ I₁B m ↦ v ∈ S₁ m j)) =
            (Finset.univ.filter (fun E₀ : I₁A m ↦ v ∈ S₁ m (Sum.inl E₀))).disjSum
              (Finset.univ.filter (fun P : I₁B m ↦ v ∈ S₁ m (Sum.inr P))) := by
        ext (E₀ | P) <;> simp
      rw [hsum_eq, Finset.card_disjSum]
      have hcA : (Finset.univ.filter (fun E₀ : I₁A m ↦ v ∈ S₁ m (Sum.inl E₀))).card =
          Nat.choose 1999 2 := by
        have h1 : (Finset.univ.filter (fun E₀ : I₁A m ↦ v ∈ S₁ m (Sum.inl E₀))) =
            Finset.univ.filter (fun E₀ : I₁A m ↦ E₀.1 ⊆ v.1) := by
          ext E₀; simp [S₁]
        rw [h1, card_subtype_subset_powersetCard v.1 (Finset.mem_powersetCard.mp v.2).2, hm]
        rw [(by norm_num : 2000 - 1 = 1999), (by norm_num : 2000 - 3 = 1997),
          ← Nat.choose_symm (by norm_num : 1997 ≤ 1999), (by norm_num : 1999 - 1997 = 2)]
      have hcB : (Finset.univ.filter (fun P : I₁B m ↦ v ∈ S₁ m (Sum.inr P))).card =
          Nat.choose 2001 2 := by
        have h1 : (Finset.univ.filter (fun P : I₁B m ↦ v ∈ S₁ m (Sum.inr P))) =
            Finset.univ.filter (fun P : I₁B m ↦ v.1 ⊆ P.1) := by
          ext P; simp [S₁]
        rw [h1, card_subtype_superset_powersetCard (by omega) v.1
          (Finset.mem_powersetCard.mp v.2).2]
        have hsub1 : 2 * m - (m - 1) = 2001 := by omega
        have hsub2 : m + 1 - (m - 1) = 2 := by omega
        rw [hsub1, hsub2]
      rw [hcA, hcB]
  have hprob : ∀ i : I₁A m ⊕ I₁B m, (3 : ℚ) * ((D₁ : ℚ) + 1) * prob (bad₁ m Q L i) ≤ 1 := by
    rintro (E₀ | P)
    · have hp : prob (bad₁ m Q L (Sum.inl E₀)) = ((59999 : ℚ) / 60000) ^ 2005003 := by
        dsimp only [bad₁]
        rw [prob_forall_ne_zero (S₁ m (Sum.inl E₀)) Q, hS_A E₀, hQ]
        congr 1
        norm_num
      rw [hp]
      exact numerical_N1
    · have hp : prob (bad₁ m Q L (Sum.inr P)) ≤
          (Nat.choose 2001000 151 : ℚ) / (60000 : ℚ) ^ 151 := by
        dsimp only [bad₁]
        refine (prob_card_filter_eq_zero_ge (S₁ m (Sum.inr P)) Q (L + 1)).trans_eq ?_
        rw [hS_B P, hQ, hL]
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℚ) ≤ 3 * ((D₁ : ℚ) + 1))
      exact hmul.trans numerical_N2
  obtain ⟨ω, hω⟩ := lovasz_local_lemma (S₁ m) (bad₁ m Q L) hdep D₁ hdeg hprob
  refine ⟨coveringFamily ω, ?_, ?_, ?_⟩
  · intro B hB
    unfold coveringFamily at hB
    rcases Finset.mem_map.mp hB with ⟨v, _, rfl⟩
    exact (Finset.mem_powersetCard.mp v.2).2
  · intro E₀ hE₀_card
    let e₀ : I₁A m := ⟨E₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E₀, hE₀_card⟩⟩
    have hgood := hω (Sum.inl e₀)
    dsimp only [bad₁] at hgood
    push Not at hgood
    rcases hgood with ⟨v, hvS, hv0⟩
    refine ⟨v.1, ?_, ?_⟩
    · unfold coveringFamily
      exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩, rfl⟩
    · exact (Finset.mem_filter.mp hvS).2
  · intro P hP_card
    let p₀ : I₁B m := ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hP_card⟩⟩
    have hgood := hω (Sum.inr p₀)
    dsimp only [bad₁] at hgood
    have hcard_eq : ((coveringFamily ω).filter (· ⊆ P)).card =
        ((S₁ m (Sum.inr p₀)).filter (fun v ↦ ω v = 0)).card := by
      refine Finset.card_bij
        (fun B hB ↦ ⟨B, by
          rcases Finset.mem_map.mp (Finset.mem_filter.mp hB).1 with ⟨v, _, rfl⟩
          exact v.2⟩) ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB
        rcases Finset.mem_map.mp hB.1 with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hB.2⟩, hv.2⟩
      · intro B₁ _ B₂ _ h
        exact congrArg Subtype.val h
      · intro v hv
        rw [Finset.mem_filter] at hv
        rcases hv with ⟨hvS, hv0⟩
        dsimp only [S₁] at hvS
        rw [Finset.mem_filter] at hvS
        refine ⟨v.1, Finset.mem_filter.mpr ⟨?_, hvS.2⟩, Subtype.ext rfl⟩
        unfold coveringFamily
        exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩, rfl⟩
    omega

/-! ### Lemma 2: Colouring `𝒟` parameterized by symbolic `(m, L, t₀)` -/

/-- Choose the representative containing the pivot from each complementary pair. -/
def pivotFamily (m : ℕ) (z₀ : Fin (2 * m)) : Finset (Finset (Fin (2 * m))) :=
  ((Finset.univ : Finset (Fin (2 * m))).powersetCard m).filter (fun A ↦ z₀ ∈ A)

/-- The complementary pairs used as coordinates of the colouring experiment. -/
abbrev V₂ (m : ℕ) (z₀ : Fin (2 * m)) := {A : Finset (Fin (2 * m)) // A ∈ pivotFamily m z₀}
/-- Index the (m - 1)-sets whose degrees the colouring must bound from below. -/
abbrev I₂ (m : ℕ) :=
  {E : Finset (Fin (2 * m)) // E ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard (m - 1)}

/-- Select an allowed member of a complementary pair, using the coin when both are allowed. -/
def pickSet {m : ℕ} {z₀ : Fin (2 * m)} (G : Finset (Finset (Fin (2 * m))))
    (ω : V₂ m z₀ → Bool) (v : V₂ m z₀) : Finset (Finset (Fin (2 * m))) :=
  if Forbidden G v.1 then
    if Forbidden G v.1ᶜ then ∅ else {v.1ᶜ}
  else
    if Forbidden G v.1ᶜ then {v.1} else (if ω v then {v.1} else {v.1ᶜ})

/-- Collect the chosen members of the complementary pairs. -/
def colouredFamily {m : ℕ} {z₀ : Fin (2 * m)} (G : Finset (Finset (Fin (2 * m))))
    (ω : V₂ m z₀ → Bool) : Finset (Finset (Fin (2 * m))) :=
  Finset.univ.biUnion (pickSet G ω)

lemma mem_pickSet_cases {m : ℕ} {z₀ : Fin (2 * m)} {G : Finset (Finset (Fin (2 * m)))}
    {ω : V₂ m z₀ → Bool} {v : V₂ m z₀} {A : Finset (Fin (2 * m))} (hA : A ∈ pickSet G ω v) :
    (A = v.1 ∨ A = v.1ᶜ) ∧ ¬ Forbidden G A := by
  unfold pickSet at hA
  split_ifs at hA with h1 h2 h3 h4
  · simp at hA
  · rw [Finset.mem_singleton.mp hA]; exact ⟨Or.inr rfl, h2⟩
  · rw [Finset.mem_singleton.mp hA]; exact ⟨Or.inl rfl, h1⟩
  · rw [Finset.mem_singleton.mp hA]; exact ⟨Or.inl rfl, h1⟩
  · rw [Finset.mem_singleton.mp hA]; exact ⟨Or.inr rfl, h3⟩

lemma card_pickSet_le_one {m : ℕ} {z₀ : Fin (2 * m)} (G : Finset (Finset (Fin (2 * m))))
    (ω : V₂ m z₀ → Bool) (v : V₂ m z₀) : (pickSet G ω v).card ≤ 1 := by
  unfold pickSet
  split_ifs <;> simp

/-- Represent an m-element set by the member of its complementary pair containing the pivot. -/
def toV₂ {m : ℕ} (z₀ : Fin (2 * m)) (A : Finset (Fin (2 * m))) (hA : A.card = m) : V₂ m z₀ :=
  if h0 : z₀ ∈ A then
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩, h0⟩⟩
  else
    ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Aᶜ, by
      rw [Finset.card_compl, Fintype.card_fin, hA]; omega⟩, Finset.mem_compl.mpr h0⟩⟩

lemma toV₂_cases {m : ℕ} (z₀ : Fin (2 * m)) (A : Finset (Fin (2 * m))) (hA : A.card = m) :
    (toV₂ z₀ A hA).1 = A ∨ (toV₂ z₀ A hA).1 = Aᶜ := by
  unfold toV₂
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mem_D_of_coin {m : ℕ} {z₀ : Fin (2 * m)} {G : Finset (Finset (Fin (2 * m)))}
    {ω : V₂ m z₀ → Bool} (A : Finset (Fin (2 * m))) (hA : A.card = m) (hnot : ¬ Forbidden G A)
    (hcoin : ω (toV₂ z₀ A hA) = decide (z₀ ∈ A)) :
    A ∈ colouredFamily G ω := by
  unfold colouredFamily
  refine Finset.mem_biUnion.mpr ⟨toV₂ z₀ A hA, Finset.mem_univ _, ?_⟩
  by_cases h0 : z₀ ∈ A
  · have hv : (toV₂ z₀ A hA).1 = A := by simp [toV₂, h0]
    have hω : ω (toV₂ z₀ A hA) = true := by simpa [h0] using hcoin
    simp only [pickSet, hv, hω, hnot, ↓reduceIte]
    split_ifs <;> exact Finset.mem_singleton_self A
  · have hv : (toV₂ z₀ A hA).1 = Aᶜ := by simp [toV₂, h0]
    have hv_compl : (toV₂ z₀ A hA).1ᶜ = A := by rw [hv, compl_compl]
    have hω : ω (toV₂ z₀ A hA) = false := by simpa [h0] using hcoin
    simp only [pickSet, hv_compl, hω, hnot, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact Finset.mem_singleton_self A

theorem exists_colouring_D (m L t₀ : ℕ) (hm : m = 2000) (hL : L = 150) (ht₀ : t₀ = 668)
    (G : Finset (Finset (Fin (2 * m))))
    (hG_unif : IsUniform (m - 1) G)
    (hG_mult : ∀ P : Finset (Fin (2 * m)), P.card = m + 1 → (G.filter (· ⊆ P)).card ≤ L) :
    ∃ D : Finset (Finset (Fin (2 * m))),
      IsUniform m D ∧
        (∀ B ∈ G, ∀ A ∈ D, (B ∩ A).Nonempty) ∧
          (∀ A ∈ D, Aᶜ ∉ D) ∧
            (∀ E : Finset (Fin (2 * m)), E.card = m - 1 → t₀ ≤ setDegree D E) := by
  let z₀ : Fin (2 * m) := ⟨0, by omega⟩
  let Mp : ℕ := (m + 1) - 2 * L
  have hMp_val : Mp = 1701 := by dsimp only [Mp]; omega
  have hW_exists : ∀ e : I₂ m,
      ∃ W : Finset (Fin (2 * m)),
        W ⊆ (Finset.univ \ e.1).filter (fun x ↦ ¬ Forbidden G (insert x e.1)) ∧ W.card = Mp := by
    intro e
    have hge := card_nonforbidden_supersets_ge (m := m) (L := L) (by omega) hG_unif hG_mult
      e.1 (Finset.mem_powersetCard.mp e.2).2
    exact Finset.exists_subset_card_eq hge
  let W_E : I₂ m → Finset (Fin (2 * m)) := fun e ↦ Classical.choose (hW_exists e)
  have hW_sub : ∀ e : I₂ m,
      W_E e ⊆ (Finset.univ \ e.1).filter (fun x ↦ ¬ Forbidden G (insert x e.1)) :=
    fun e ↦ (Classical.choose_spec (hW_exists e)).1
  have hW_card : ∀ e : I₂ m, (W_E e).card = Mp :=
    fun e ↦ (Classical.choose_spec (hW_exists e)).2
  have hins_card : ∀ (e : I₂ m) (x : {x // x ∈ W_E e}), (insert x.1 e.1).card = m := by
    intro e x
    have hx_not : x.1 ∉ e.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_sub e x.2)).1).2
    rw [Finset.card_insert_of_notMem hx_not, (Finset.mem_powersetCard.mp e.2).2]
    omega
  let emb_E : ∀ e : I₂ m, {x // x ∈ W_E e} ↪ V₂ m z₀ := fun e ↦
    { toFun := fun x ↦ toV₂ z₀ (insert x.1 e.1) (hins_card e x)
      inj' := by
        intro x₁ x₂ heq
        have hx₁_not : x₁.1 ∉ e.1 :=
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_sub e x₁.2)).1).2
        have he_pos : 0 < e.1.card := by
          have hc := (Finset.mem_powersetCard.mp e.2).2
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp he_pos
        have hv_eq : (toV₂ z₀ (insert x₁.1 e.1) (hins_card e x₁)).1 =
            (toV₂ z₀ (insert x₂.1 e.1) (hins_card e x₂)).1 := congrArg Subtype.val heq
        have h_ins_eq : insert x₁.1 e.1 = insert x₂.1 e.1 := by
          rcases toV₂_cases z₀ (insert x₁.1 e.1) (hins_card e x₁) with h1 | h1 <;>
            rcases toV₂_cases z₀ (insert x₂.1 e.1) (hins_card e x₂) with h2 | h2
          · rw [← h1, hv_eq, h2]
          · exfalso
            have hz1 : z ∈ insert x₁.1 e.1 := Finset.mem_insert_of_mem hz
            have hz2 : z ∈ (insert x₂.1 e.1)ᶜ := by rw [← h2, ← hv_eq, h1]; exact hz1
            exact Finset.mem_compl.mp hz2 (Finset.mem_insert_of_mem hz)
          · exfalso
            have hz2 : z ∈ insert x₂.1 e.1 := Finset.mem_insert_of_mem hz
            have hz1 : z ∈ (insert x₁.1 e.1)ᶜ := by rw [← h1, hv_eq, h2]; exact hz2
            exact Finset.mem_compl.mp hz1 (Finset.mem_insert_of_mem hz)
          · exact compl_injective (by rw [← h1, hv_eq, h2])
        have hx₁_mem : x₁.1 ∈ insert x₂.1 e.1 := h_ins_eq ▸ Finset.mem_insert_self x₁.1 e.1
        rcases Finset.mem_insert.mp hx₁_mem with hxeq | hxe
        · exact Subtype.ext hxeq
        · exact absurd hxe hx₁_not }
  let S₂ : I₂ m → Finset (V₂ m z₀) := fun e ↦ Finset.univ.map (emb_E e)
  let bad₂ : I₂ m → (V₂ m z₀ → Bool) → Prop := fun e ω ↦
    (Finset.univ.filter (fun x : {x // x ∈ W_E e} ↦
      ω (emb_E e x) = decide (z₀ ∈ insert x.1 e.1))).card < t₀
  have hdep_prob := fun e : I₂ m ↦
    prob_bool_hits_lt (emb_E e) (fun x ↦ decide (z₀ ∈ insert x.1 e.1)) t₀
  have hdep : ∀ e : I₂ m, DependsOnlyOn (S₂ e) (bad₂ e) := fun e ↦ (hdep_prob e).1
  have hdeg : ∀ e : I₂ m,
      countPred (fun e' : I₂ m ↦ e' ≠ e ∧ ¬ Disjoint (S₂ e) (S₂ e')) ≤ 8004000 := by
    intro e
    have hbound := dependency_degree_le S₂ Mp (2 * m)
      (fun e' ↦ by
        dsimp only [S₂]
        rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, hW_card e'])
      (fun v ↦ ?_) e
    · refine hbound.trans ?_
      rw [hMp_val, hm]
      norm_num
    · rw [countPred_eq_filter_card]
      have hv_card : v.1.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp v.2).1).2
      have hvc_card : v.1ᶜ.card = m := by
        rw [Finset.card_compl, Fintype.card_fin, hv_card]
        omega
      have himg :
          (Finset.univ.filter (fun e' : I₂ m ↦ v ∈ S₂ e')).map
            ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            v.1.image (fun x ↦ v.1.erase x) ∪ v.1ᶜ.image (fun x ↦ v.1ᶜ.erase x) := by
        intro E hE
        rcases Finset.mem_map.mp hE with ⟨e', he', rfl⟩
        rw [Finset.mem_filter] at he'
        rcases Finset.mem_map.mp he'.2 with ⟨x, _, hxv⟩
        have hx_not : x.1 ∉ e'.1 :=
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_sub e' x.2)).1).2
        have herase : (insert x.1 e'.1).erase x.1 = e'.1 := Finset.erase_insert hx_not
        have hv_val : (toV₂ z₀ (insert x.1 e'.1) (hins_card e' x)).1 = v.1 :=
          congrArg Subtype.val hxv
        rcases toV₂_cases z₀ (insert x.1 e'.1) (hins_card e' x) with h1 | h1
        · have hins_v : insert x.1 e'.1 = v.1 := h1.symm.trans hv_val
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
          · rw [← hins_v]; exact Finset.mem_insert_self x.1 e'.1
          · rw [← hins_v, herase]; rfl
        · have hins_vc : insert x.1 e'.1 = v.1ᶜ :=
            compl_injective (by rw [compl_compl, ← h1, hv_val])
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
          · rw [← hins_vc]; exact Finset.mem_insert_self x.1 e'.1
          · rw [← hins_vc, herase]; rfl
      calc
        (Finset.univ.filter (fun e' : I₂ m ↦ v ∈ S₂ e')).card
            = ((Finset.univ.filter (fun e' : I₂ m ↦ v ∈ S₂ e')).map
                ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ (v.1.image (fun x ↦ v.1.erase x) ∪ v.1ᶜ.image (fun x ↦ v.1ᶜ.erase x)).card :=
            Finset.card_le_card himg
        _ ≤ (v.1.image (fun x ↦ v.1.erase x)).card + (v.1ᶜ.image (fun x ↦ v.1ᶜ.erase x)).card :=
            Finset.card_union_le _ _
        _ ≤ v.1.card + v.1ᶜ.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * m := by omega
  have hprob : ∀ e : I₂ m, (3 : ℚ) * ((8004000 : ℚ) + 1) * prob (bad₂ e) ≤ 1 := by
    intro e
    dsimp only [bad₂]
    rw [(hdep_prob e).2, Fintype.card_coe, hW_card e, hMp_val, ht₀]
    exact numerical_N4
  obtain ⟨ω, hω⟩ := lovasz_local_lemma S₂ bad₂ hdep 8004000 hdeg hprob
  refine ⟨colouredFamily G ω, ?_, ?_, ?_, ?_⟩
  · intro A hA
    unfold colouredFamily at hA
    rcases Finset.mem_biUnion.mp hA with ⟨v, _, hvA⟩
    have hv_card : v.1.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp v.2).1).2
    rcases (mem_pickSet_cases hvA).1 with rfl | rfl
    · exact hv_card
    · rw [Finset.card_compl, Fintype.card_fin, hv_card]
      omega
  · intro B hBG A hAD
    unfold colouredFamily at hAD
    rcases Finset.mem_biUnion.mp hAD with ⟨v, _, hvA⟩
    exact not_forbidden_iff.mp (mem_pickSet_cases hvA).2 B hBG
  · intro A hAD hAcD
    unfold colouredFamily at hAD hAcD
    rcases Finset.mem_biUnion.mp hAD with ⟨v₁, _, hv₁⟩
    rcases Finset.mem_biUnion.mp hAcD with ⟨v₂, _, hv₂⟩
    have hv₁_0 : z₀ ∈ v₁.1 := (Finset.mem_filter.mp v₁.2).2
    have hv₂_0 : z₀ ∈ v₂.1 := (Finset.mem_filter.mp v₂.2).2
    have hcan₁ : (if z₀ ∈ A then A else Aᶜ) = v₁.1 := by
      rcases (mem_pickSet_cases hv₁).1 with rfl | rfl
      · simp [hv₁_0]
      · have hnot : z₀ ∉ v₁.1ᶜ := by rw [Finset.mem_compl]; exact not_not.mpr hv₁_0
        simp [hnot]
    have hcan₂ : (if z₀ ∈ A then A else Aᶜ) = v₂.1 := by
      rcases (mem_pickSet_cases hv₂).1 with h | h
      · have hA : A = v₂.1ᶜ := compl_injective (by rw [compl_compl, h])
        have hnot : z₀ ∉ v₂.1ᶜ := by rw [Finset.mem_compl]; exact not_not.mpr hv₂_0
        rw [hA]; simp [hnot]
      · have hA : A = v₂.1 := compl_injective h
        rw [hA]; simp [hv₂_0]
    have hv_eq : v₁ = v₂ := Subtype.ext (hcan₁.symm.trans hcan₂)
    rw [← hv_eq] at hv₂
    have heq_Ac : A = Aᶜ := Finset.card_le_one.mp (card_pickSet_le_one G ω v₁) A hv₁ Aᶜ hv₂
    by_cases h0 : z₀ ∈ A
    · have h0c : z₀ ∈ Aᶜ := heq_Ac ▸ h0
      exact Finset.mem_compl.mp h0c h0
    · have h0c : z₀ ∈ Aᶜ := Finset.mem_compl.mpr h0
      exact h0 (heq_Ac.symm ▸ h0c)
  · intro E hE_card
    let e : I₂ m := ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hE_card⟩⟩
    have hgood := hω e
    dsimp only [bad₂] at hgood
    let hits := Finset.univ.filter (fun x : {x // x ∈ W_E e} ↦
      ω (emb_E e x) = decide (z₀ ∈ insert x.1 e.1))
    have hge : t₀ ≤ hits.card := by
      dsimp only [hits]
      omega
    have hinj_ins : Function.Injective (fun x : {x // x ∈ W_E e} ↦ insert x.1 e.1) := by
      intro x₁ x₂ heq
      dsimp only at heq
      have hx₁_not : x₁.1 ∉ e.1 :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_sub e x₁.2)).1).2
      have hx₁_mem : x₁.1 ∈ insert x₂.1 e.1 := heq ▸ Finset.mem_insert_self x₁.1 e.1
      rcases Finset.mem_insert.mp hx₁_mem with hxeq | hxe
      · exact Subtype.ext hxeq
      · exact absurd hxe hx₁_not
    have hsub_deg :
        hits.map ⟨fun x : {x // x ∈ W_E e} ↦ insert x.1 e.1, hinj_ins⟩ ⊆
          (colouredFamily G ω).filter (fun A ↦ E ⊆ A) := by
      intro A hA
      rcases Finset.mem_map.mp hA with ⟨x, hx_hits, rfl⟩
      rw [Finset.mem_filter] at hx_hits ⊢
      have hnot_forb : ¬ Forbidden G (insert x.1 e.1) :=
        (Finset.mem_filter.mp (hW_sub e x.2)).2
      refine ⟨mem_D_of_coin (insert x.1 e.1) (hins_card e x) hnot_forb hx_hits.2,
        Finset.subset_insert x.1 E⟩
    unfold setDegree
    calc
      t₀ ≤ hits.card := hge
      _ = (hits.map ⟨fun x : {x // x ∈ W_E e} ↦ insert x.1 e.1, hinj_ins⟩).card :=
          (Finset.card_map _).symm
      _ ≤ ((colouredFamily G ω).filter (fun A ↦ E ⊆ A)).card := Finset.card_le_card hsub_deg

end SymbolicConstruction

end HuangZhang240714091
