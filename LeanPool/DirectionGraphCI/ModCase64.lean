/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModQuadratic

/-! # The direction-graph CI property over the field of order 64 -/

@[expose] public section

namespace MPY2612Sec1

section Case64Helpers

/-- Over a field `F` of cardinality `64`, every proper subfield `K` with `2 < Nat.card K < 64`
has cardinality `4` or `8`. -/
private theorem proper_subfield_card_64 {F : Type*} [Field F] [Fintype F]
    (hq64 : Fintype.card F = 64) (K : Subfield F)
    (hgt2 : 2 < Nat.card K) (hlt64 : Nat.card K < 64) :
    Nat.card K = 4 ∨ Nat.card K = 8 := by
  let _ : Fintype K := Fintype.ofFinite K
  set s := Nat.card K
  set k := Module.finrank K F
  have hpow : 64 = s ^ k := by
    rw [← hq64, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := K) (V := F)
  have hk_lt6 : k < 6 := by
    by_contra hge6
    have h1 : 3 ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left (by omega : 3 ≤ s) 6
    have h2 : s ^ 6 ≤ s ^ k := Nat.pow_le_pow_right (by omega : 0 < s) (by omega : 6 ≤ k)
    omega
  interval_cases k
  · simp at hpow
  · rw [pow_one] at hpow; omega
  · right
    exact Nat.pow_left_injective (n := 2) (by decide) hpow.symm
  · left
    exact Nat.pow_left_injective (n := 3) (by decide) hpow.symm
  · have h4 : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega : 3 ≤ s) 4
    omega
  · have h5 : 3 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left (by omega : 3 ≤ s) 5
    omega

/-- In a field `K₈` of cardinality `8`, any additive equivalence `u : (K₈ × K₈) ≃+ (K₈ × K₈)`
commuting with scalar multiplication by an element `α ∈ K₈ \ {0, 1}` commutes with all of `K₈`. -/
private theorem k8_linear_of_comm_nonbinary {K₈ : Type*} [Field K₈] [Finite K₈]
    (hc8 : Nat.card K₈ = 8) {α : K₈} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (u : (K₈ × K₈) ≃+ (K₈ × K₈))
    (hα_comm : ∀ w : K₈ × K₈, u (α * w.1, α * w.2) = (α * (u w).1, α * (u w).2)) :
    ∀ (r : K₈) (w : K₈ × K₈), u (r * w.1, r * w.2) = (r * (u w).1, r * (u w).2) := by
  classical
  let _ : Fintype K₈ := Fintype.ofFinite K₈
  let R : Subring K₈ :=
    { carrier := { r : K₈ | ∀ w : K₈ × K₈, u (r * w.1, r * w.2) = (r * (u w).1, r * (u w).2) }
      mul_mem' := @fun r₁ r₂ hr₁ hr₂ w => by
        have h1 : (r₁ * r₂ * w.1, r₁ * r₂ * w.2) = (r₁ * (r₂ * w.1), r₁ * (r₂ * w.2)) := by
          ext <;> dsimp <;> ring
        rw [h1, hr₁ (r₂ * w.1, r₂ * w.2), hr₂ w]
        ext <;> dsimp <;> ring
      one_mem' := fun w => by simp
      add_mem' := @fun r₁ r₂ hr₁ hr₂ w => by
        have hsplit : ((r₁ + r₂) * w.1, (r₁ + r₂) * w.2) =
            (r₁ * w.1, r₁ * w.2) + (r₂ * w.1, r₂ * w.2) := by
          ext <;> dsimp <;> ring
        rw [hsplit, u.map_add, hr₁ w, hr₂ w]
        ext <;> dsimp <;> ring
      zero_mem' := fun w => by
        have h0 : (0 * w.1, 0 * w.2) = (0 : K₈ × K₈) := by ext <;> simp
        rw [h0, u.map_zero]
        ext <;> simp
      neg_mem' := @fun r hr w => by
        have hneg : (-r * w.1, -r * w.2) = -(r * w.1, r * w.2) := by ext <;> dsimp <;> ring
        rw [hneg, u.map_neg, hr w]
        ext <;> dsimp <;> ring }
  let L : Subfield K₈ := subfieldOfSubring R
  let _ : Fintype L := Fintype.ofFinite L
  have hαL : α ∈ L := hα_comm
  have h3_le : 3 ≤ Nat.card L := by
    have hsub : ({0, 1, α} : Set K₈) ⊆ (L : Set K₈) := by
      rintro x (rfl | rfl | rfl)
      · exact L.zero_mem
      · exact L.one_mem
      · exact hαL
    have h3_card : ({0, 1, α} : Set K₈).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [Ne.symm hα1]
      · simp [zero_ne_one, Ne.symm hα0]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [h3_card] at hle
    exact hle
  set t := Nat.card L
  set m := Module.finrank L K₈
  have hpow : 8 = t ^ m := by
    rw [← hc8]
    exact Module.natCard_eq_pow_finrank (K := L) (V := K₈)
  have hm_lt2 : m < 2 := by
    by_contra hge2
    have h1 : 3 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h3_le 2
    have h2 : t ^ 2 ≤ t ^ m := Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 2 ≤ m)
    omega
  interval_cases m
  · simp at hpow
  · rw [pow_one] at hpow
    have hL_top : L = ⊤ := by
      apply subfield_eq_of_natCard_eq
      change t = _
      rw [← hpow, ← hc8]
      exact (Nat.card_congr (Equiv.Set.univ K₈)).symm
    intro r w
    have hrL : r ∈ L := by rw [hL_top]; trivial
    exact hrL w

/-- If for every `c ∈ K` there exists `β : F` such that `M.symm (c • M w) = β • w` for all `w`,
then composing `M` on the right with a Frobenius power `ringEquivProd τ` produces a `K`-linear
equivalence `M_K : (F × F) ≃ₗ[K] (F × F)` mapping `connSet F D_tilde` (`D_tilde.ncard = D.ncard`)
to `connSet F D'`. -/
private theorem reduce_to_KLinear_of_conj_scalars {F : Type*} [Field F] [Finite F]
    {D D' : Set (PG1 F)} {d : ℕ} (hd1 : 1 ≤ d) (hq_p : Nat.card F = ringChar F ^ d)
    (K : Subfield F) (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D')
    (hK_sc : ∀ c ∈ K, ∃ β : F, ∀ w : F × F, M.symm (c • M w) = β • w)
    (hsolve : ∀ (D_tilde : Set (PG1 F)) (M_K : (F × F) ≃ₗ[K] (F × F)),
      D_tilde.ncard = D.ncard →
      (∀ u : F × F, u ∈ connSet F D_tilde ↔ M_K u ∈ connSet F D') →
      ∃ g_tilde : (F × F) ≃+ (F × F),
        IsSemilinearPerm g_tilde ∧ ∀ u : F × F, u ∈ connSet F D_tilde ↔ g_tilde u ∈ connSet F D') :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w : F × F, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  classical
  let _ := Fintype.ofFinite F
  have hsc' : ∀ x : K, ∃ β : F, ∀ w : F × F, M.symm ((x : F) • M w) = β • w :=
    fun x => hK_sc x.1 x.2
  choose σ_fn hσ_fn using hsc'
  have heq10 : ∀ {a b : F}, a • ((1 : F), (0 : F)) = b • ((1 : F), (0 : F)) → a = b := by
    intro a b h
    simpa using congrArg Prod.fst h
  let σ : K →+* F :=
    { toFun := σ_fn
      map_one' := heq10 (by
        rw [← hσ_fn 1 (1, 0), Subfield.coe_one, one_smul, M.symm_apply_apply, one_smul])
      map_zero' := heq10 (by
        rw [← hσ_fn 0 (1, 0), Subfield.coe_zero, zero_smul, M.symm.map_zero, zero_smul])
      map_add' := fun x y => heq10 (by
        rw [← hσ_fn (x + y) (1, 0), Subfield.coe_add, add_smul, M.symm.map_add,
          hσ_fn x (1, 0), hσ_fn y (1, 0), add_smul])
      map_mul' := fun x y => heq10 (by
        rw [← hσ_fn (x * y) (1, 0), Subfield.coe_mul, mul_smul]
        have hy : (y : F) • M (1, 0) = M (σ_fn y • (1, 0)) := by
          rw [← hσ_fn y (1, 0), M.apply_symm_apply]
        rw [hy, hσ_fn x (σ_fn y • (1, 0)), smul_smul]) }
  obtain ⟨k, _, hk_eq⟩ := exists_frobenius_pow_eq_of_ringHom hd1 hq_p K σ
  let τ : F ≃+* F := frobPowEquiv F k
  have hM_frob : ∀ (x : K) (u : F × F),
      M (ringEquivProd τ ((x : F) • u)) = (x : F) • M (ringEquivProd τ u) := by
    intro x u
    have hτ_smul : ringEquivProd τ ((x : F) • u) = (σ x) • ringEquivProd τ u := by
      change (τ ((x : F) * u.1), τ ((x : F) * u.2)) = (σ x * τ u.1, σ x * τ u.2)
      rw [map_mul, map_mul]
      have hτx : τ (x : F) = σ x := (hk_eq x).symm
      rw [hτx]
    rw [hτ_smul]
    have h := congrArg M (hσ_fn x (ringEquivProd τ u))
    rw [M.apply_symm_apply] at h
    exact h.symm
  let M_K : (F × F) ≃ₗ[K] (F × F) :=
    { toAddEquiv := (ringEquivProd τ).trans M
      map_smul' := fun x u => hM_frob x u }
  let D_tilde : Set (PG1 F) :=
    { d : PG1 F | ∃ (u : F × F) (hu : u ≠ 0),
      Projectivization.mk F u hu = d ∧ ringEquivProd τ u ∈ connSet F D }
  have hconn_tilde : ∀ u : F × F, u ∈ connSet F D_tilde ↔ ringEquivProd τ u ∈ connSet F D := by
    intro u
    constructor
    · rintro ⟨hu, v, hv, heq, hτv⟩
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F v u hv hu).mp heq
      rw [Units.smul_def] at ha
      have hτ_eq : ringEquivProd τ v =
          ((Units.map τ.toMonoidHom a : Fˣ) : F) • ringEquivProd τ u := by
        rw [← ha]
        ext <;> simp [ringEquivProd]
      rw [hτ_eq] at hτv
      exact (smul_mem_connSet_iff (Units.map τ.toMonoidHom a) (ringEquivProd τ u)).mp hτv
    · intro hτu
      have hu : u ≠ 0 := fun h0 => by
        rw [h0, (ringEquivProd τ).map_zero] at hτu
        exact zero_not_mem_connSet D hτu
      exact ⟨hu, u, hu, rfl, hτu⟩
  have hcard_tilde : D_tilde.ncard = D.ncard := by
    have hbij : Set.BijOn (ringEquivProd τ) (connSet F D_tilde) (connSet F D) :=
      ⟨fun u hu => (hconn_tilde u).mp hu, (ringEquivProd τ).injective.injOn,
       fun w hw => ⟨(ringEquivProd τ).symm w,
         (hconn_tilde _).mpr (by rw [(ringEquivProd τ).apply_symm_apply]; exact hw),
         (ringEquivProd τ).apply_symm_apply w⟩⟩
    have hnc := hbij.ncard_eq
    rw [ncard_connSet, ncard_connSet] at hnc
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) hnc
  have hMK_conn : ∀ u : F × F, u ∈ connSet F D_tilde ↔ M_K u ∈ connSet F D' :=
    fun u => (hconn_tilde u).trans (hM (ringEquivProd τ u))
  obtain ⟨g_tilde, hg_semi, hg_conn⟩ := hsolve D_tilde M_K hcard_tilde hMK_conn
  have hτ_symm_eq : (ringEquivProd τ).symm = ringEquivProd τ.symm := rfl
  refine ⟨(ringEquivProd τ.symm).trans g_tilde,
    (ringEquivProd_isSemilinearPerm τ.symm).trans hg_semi, fun w => ?_⟩
  simp only [AddEquiv.trans_apply]
  rw [← hg_conn (ringEquivProd τ.symm w), hconn_tilde (ringEquivProd τ.symm w),
    ← hτ_symm_eq, (ringEquivProd τ).apply_symm_apply]

/-- **`K`-linearity bound (`PROOF.md` Lemma 5 Claim)**: over a field `F` of cardinality `64`,
for any subfield `K : Subfield F` and any subset `S_K ⊆ PG1 F` of lines invariant under
`v ↦ M.symm (c • M v)` for all `c ∈ K`, either every `v ↦ M.symm (c • M v)` (`c ∈ K`) is an
`F`-scalar
multiplication `v ↦ β • v`, or `S_K.ncard ≤ 9`. -/
private theorem k_linearity_dichotomy_64 {F : Type*} [Field F] [Fintype F]
    (hq64 : Fintype.card F = 64) (M : (F × F) ≃+ (F × F))
    (K : Subfield F) (S_K : Set (PG1 F))
    (hS_inv : ∀ d ∈ S_K, ∀ c ∈ K, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule) :
    (∀ c ∈ K, ∃ β : F, ∀ w : F × F, M.symm (c • M w) = β • w) ∨ S_K.ncard ≤ 9 := by
  classical
  by_cases hlt3 : S_K.ncard < 3
  · right; omega
  · obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq (by omega : 3 ≤ S_K.ncard)
    obtain ⟨d₁, d₂, d₃, h12, h13, h23, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
    have hd₁ : d₁ ∈ S_K := hS₃_sub (by rw [hS₃_eq]; simp)
    have hd₂ : d₂ ∈ S_K := hS₃_sub (by rw [hS₃_eq]; simp)
    have hd₃ : d₃ ∈ S_K := hS₃_sub (by rw [hS₃_eq]; simp)
    obtain ⟨L, hL_inf, hL_0, hL_1⟩ := exists_linearEquiv_pg1_three h12 h13 h23
    let S_map (x : K) : (F × F) →+ (F × F) :=
      { toFun := fun p => L.symm (M.symm ((x : F) • M (L p)))
        map_zero' := by simp
        map_add' := fun p q => by
          rw [L.map_add, M.map_add, smul_add, M.symm.map_add, L.symm.map_add] }
    have hS_std : ∀ (x : K) {d₀ d : PG1 F}, pg1Map L d₀ = d → d ∈ S_K →
        ∀ p ∈ d₀.submodule, S_map x p ∈ d₀.submodule := by
      intro x d₀ d hLd hdS p hp
      have hLp : L p ∈ d.submodule := by
        change L p ∈ (d.submodule : Set (F × F))
        rw [← hLd, ← linearEquiv_image_dir_submodule L d₀]
        exact ⟨p, hp, rfl⟩
      have hT := hS_inv d hdS x.1 x.2 (L p) hLp
      change L.symm (M.symm ((x : F) • M (L p))) ∈ (d₀.submodule : Set (F × F))
      have hsymm : pg1Map L.symm d = d₀ := by
        rw [← hLd]; induction d₀ using Projectivization.ind with | h v hv => simp [pg1Map_mk]
      rw [← hsymm, ← linearEquiv_image_dir_submodule L.symm d]
      exact ⟨M.symm ((x : F) • M (L p)), hT, rfl⟩
    have hex_u : ∀ x : K, ∃ u : F →+ F, ∀ a b : F, S_map x (a, b) = (u a, u b) := by
      intro x
      refine addMonoidHom_stabilizing_three_lines (S_map x)
        (fun a => (mem_pZero_submodule _).mp
          (hS_std x hL_0 hd₂ (a, 0) ((mem_pZero_submodule (a, 0)).mpr rfl)))
        (fun b => (mem_pInfty_submodule _).mp
          (hS_std x hL_inf hd₁ (0, b) ((mem_pInfty_submodule (0, b)).mpr rfl)))
        (fun w => (mem_pOne_submodule _).mp
          (hS_std x hL_1 hd₃ (w, w) ((mem_pOne_submodule (w, w)).mpr rfl)))
    choose u hu using hex_u
    let R_sub : Subring F :=
      { carrier := { t : F | ∀ (x : K) (a : F), u x (t * a) = t * u x a }
        mul_mem' := @fun t₁ t₂ ht₁ ht₂ x a => by
          rw [mul_assoc, ht₁ x (t₂ * a), ht₂ x a, mul_assoc]
        one_mem' := fun x a => by simp
        add_mem' := @fun t₁ t₂ ht₁ ht₂ x a => by
          rw [add_mul, (u x).map_add, ht₁ x a, ht₂ x a, add_mul]
        zero_mem' := fun x a => by simp
        neg_mem' := @fun t ht x a => by
          rw [neg_mul, (u x).map_neg, ht x a, neg_mul] }
    let L_K : Subfield F := subfieldOfSubring R_sub
    have hpre_sub : (pg1Map L).symm '' S_K ⊆ pg1Subfield L_K := by
      rintro _ ⟨d, hdS, rfl⟩
      set d₀ := (pg1Map L).symm d
      have hLd₀ : pg1Map L d₀ = d := (pg1Map L).apply_symm_apply d
      rcases eq_pInfty_or_exists_slopeDir d₀ with hinf | ⟨t, ht⟩
      · rw [hinf]; exact pInfty_mem_pg1Subfield L_K
      · rw [ht]
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        intro x a
        have hmem := hS_std x hLd₀ hdS (a, t * a) (by rw [ht, mem_slopeDir_submodule])
        rw [ht, hu x a (t * a), mem_slopeDir_submodule] at hmem
        exact hmem
    have hcard_le : S_K.ncard ≤ Nat.card L_K + 1 := by
      have h1 := Set.ncard_le_ncard hpre_sub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (pg1Map L).symm.injective, ncard_pg1Subfield] at h1
      exact h1
    have hLK_le64 : Nat.card L_K ≤ 64 := by
      rw [← hq64, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective L_K.subtype Subtype.coe_injective
    by_cases hLK64 : Nat.card L_K = 64
    · left
      have hLK_top : L_K = ⊤ := by
        apply subfield_eq_of_natCard_eq
        rw [hLK64, ← hq64, ← Nat.card_eq_fintype_card]
        exact (Nat.card_congr (Equiv.Set.univ F)).symm
      intro c hc
      let x : K := ⟨c, hc⟩
      refine ⟨u x 1, fun w => ?_⟩
      have hu_lin : ∀ a : F, u x a = u x 1 * a := by
        intro a
        have haL : a ∈ L_K := by rw [hLK_top]; trivial
        have h1 := haL x 1
        rw [mul_one, mul_comm] at h1
        exact h1
      have hS_sc : ∀ p : F × F, S_map x p = (u x 1) • p := by
        rintro ⟨a, b⟩
        rw [hu x a b, hu_lin a, hu_lin b]
        rfl
      have hLw := congrArg L (hS_sc (L.symm w))
      change L (L.symm (M.symm (c • M (L (L.symm w))))) = L ((u x 1) • L.symm w) at hLw
      rw [L.apply_symm_apply, L.apply_symm_apply, L.map_smul, L.apply_symm_apply] at hLw
      exact hLw
    · right
      by_cases hgt2 : 2 < Nat.card L_K
      · rcases proper_subfield_card_64 hq64 L_K hgt2 (by omega) with hc4 | hc8 <;> omega
      · omega

/-- Every non-line `K₈`-invariant image `M '' d.submodule` (`d ∈ F_bad`) determines a Baer subline
`pg1Map L '' pg1Subfield K₈` of size `9` contained in `E`. -/
private theorem baer_subline_of_bad_K8 {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} (hq64 : Fintype.card F = 64)
    (K₈ : Subfield F) (hc8 : Nat.card K₈ = 8)
    (hcard_eq : D'.ncard = D.ncard) (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D')
    {d : PG1 F} (hdD : d ∈ D)
    (hd_bad : ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F)))
    (hd_K8 : ∀ c ∈ K₈, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule) :
    ({ y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule }).ncard = 9 ∧
      ∃ L : (F × F) ≃ₗ[F] (F × F),
        { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } =
          pg1Map L '' pg1Subfield K₈ := by
  classical
  let S : Set (F × F) := M '' (d.submodule : Set (F × F))
  have h0S : (0 : F × F) ∈ S := ⟨0, d.submodule.zero_mem, M.map_zero⟩
  have hcardS : S.ncard = Fintype.card F := by
    rw [Set.ncard_image_of_injective _ M.injective, ncard_dir_submodule]
  have hclq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (directionGraph F D').Adj x y := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr (fun heq => hne (congrArg M heq))
    have huv_sub : u - v ∈ d.submodule := d.submodule.sub_mem hu hv
    have huv_conn : u - v ∈ connSet F D := ⟨huv0, ((mem_submodule_iff_mk_eq huv0).mp huv_sub) ▸ hdD⟩
    rw [directionGraph_adj_iff_mem_connSet, ← M.map_sub]
    exact (hM (u - v)).mp huv_conn
  obtain ⟨_, hstruct⟩ := q_clique_zero_structure (hcard_eq ▸ h2D) h0S hcardS hclq
  have hdir_eq : dirOfSet S =
      { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } := by
    ext y
    constructor
    · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, hne, rfl⟩
      have huv0 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr (fun heq => hne (by rw [heq, sub_self]))
      have hM_sub : M u₁ - M u₂ = M (u₁ - u₂) := (M.map_sub u₁ u₂).symm
      have hMv0 : M (u₁ - u₂) ≠ 0 := hM_sub ▸ hne
      refine ⟨u₁ - u₂, huv0, d.submodule.sub_mem hu₁ hu₂, ?_⟩
      apply (mem_submodule_iff_mk_eq hMv0).mpr
      congr 1
      exact hM_sub.symm
    · rintro ⟨v, hv0, hvd, hMvy⟩
      have hMv0 : M v ≠ 0 := fun hz => hv0 (M.injective (hz.trans M.map_zero.symm))
      refine ⟨M v, ⟨v, hvd, rfl⟩, 0, h0S, by simpa using hMv0, ?_⟩
      have hmk := (mem_submodule_iff_mk_eq hMv0).mp hMvy
      simpa using hmk
  have h3_dir :
      3 ≤ ({y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule}).ncard := by
    rcases hstruct with ⟨y, _, hy_eq⟩ | ⟨K, hgt2, hlt64, _, hdir_ge⟩
    · exact absurd ⟨y, hy_eq⟩ hd_bad
    · rw [← hdir_eq]
      rw [hq64] at hlt64 hdir_ge
      rcases proper_subfield_card_64 hq64 K hgt2 hlt64 with hc4 | hc8'
      · rw [hc4] at hdir_ge; omega
      · rw [hc8'] at hdir_ge; omega
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq h3_dir
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
  have hy₁ : y₁ ∈ { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  have hy₂ : y₂ ∈ { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  have hy₃ : y₃ ∈ { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  obtain ⟨L, hL_inf, hL_0, hL_1⟩ := exists_linearEquiv_pg1_three hy12 hy13 hy23
  let U : Submodule K₈ (F × F) :=
    { carrier := L.symm '' S
      zero_mem' := ⟨0, h0S, L.symm.map_zero⟩
      add_mem' := by
        intro a b ha hb
        rcases ha with ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩
        rcases hb with ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨M (u₁ + u₂), ⟨u₁ + u₂, d.submodule.add_mem hu₁ hu₂, rfl⟩,
          by rw [M.map_add, L.symm.map_add]⟩
      smul_mem' := by
        intro c a ha
        rcases ha with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨(c : F) • M u,
          ⟨M.symm ((c : F) • M u), hd_K8 c.1 c.2 u hu, M.apply_symm_apply _⟩, ?_⟩
        exact L.symm.map_smul (c : F) (M u) }
  have hU_card : (U : Set (F × F)).ncard = Nat.card K₈ ^ 2 := by
    change (L.symm '' S).ncard = _
    rw [Set.ncard_image_of_injective _ L.symm.injective, hcardS, hq64, hc8]
    decide
  have hU_meets : ∀ {d₀ y : PG1 F}, pg1Map L d₀ = y →
      (∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule) →
      ∃ w ∈ U, w ≠ 0 ∧ w ∈ d₀.submodule := by
    rintro d₀ y hLy ⟨v, hv0, hvd, hMvy⟩
    have hMv0 : M v ≠ 0 := fun hz => hv0 (M.injective (hz.trans M.map_zero.symm))
    refine ⟨L.symm (M v), ⟨M v, ⟨v, hvd, rfl⟩, rfl⟩,
      fun hz => hMv0 (L.symm.injective (hz.trans L.symm.map_zero.symm)), ?_⟩
    have hsymm : pg1Map L.symm y = d₀ := by
      rw [← hLy]; induction d₀ using Projectivization.ind with | h w hw => simp [pg1Map_mk]
    change L.symm (M v) ∈ (d₀.submodule : Set (F × F))
    rw [← hsymm, ← linearEquiv_image_dir_submodule L.symm y]
    exact ⟨M v, hMvy, rfl⟩
  obtain ⟨z, hz_eq⟩ := subspace_eq_baerSet_of_meets_std_three K₈ U hU_card
    (hU_meets hL_inf hy₁) (hU_meets hL_0 hy₂) (hU_meets hL_1 hy₃)
  have heq_subline :
      { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } =
        pg1Map L '' pg1Subfield K₈ := by
    ext y
    constructor
    · intro hy
      have hLy : pg1Map L ((pg1Map L).symm y) = y := (pg1Map L).apply_symm_apply y
      obtain ⟨w, hwU, hw0, hwd₀⟩ := hU_meets hLy hy
      have hw_baer : w ∈ baerSet K₈ z := hz_eq ▸ hwU
      have hd₀_K8 : (pg1Map L).symm y ∈ pg1Subfield K₈ :=
        (baerSet_inter_dir_nonempty_iff K₈ z _).mp ⟨w, hw_baer, hw0, hwd₀⟩
      exact ⟨(pg1Map L).symm y, hd₀_K8, hLy⟩
    · rintro ⟨d₀, hd₀_K8, rfl⟩
      obtain ⟨w, hw_baer, hw0, hwd₀⟩ := (baerSet_inter_dir_nonempty_iff K₈ z d₀).mpr hd₀_K8
      have hwU : w ∈ (U : Set (F × F)) := hz_eq.symm ▸ hw_baer
      obtain ⟨_, ⟨v, hvd, rfl⟩, rfl⟩ := hwU
      have hv0 : v ≠ 0 := fun hz => hw0 (by rw [hz, M.map_zero, L.symm.map_zero])
      refine ⟨v, hv0, hvd, ?_⟩
      change M v ∈ ((pg1Map L d₀).submodule : Set (F × F))
      rw [← linearEquiv_image_dir_submodule L d₀]
      exact ⟨L.symm (M v), hwd₀, L.apply_symm_apply _⟩
  refine ⟨?_, L, heq_subline⟩
  rw [heq_subline, Set.ncard_image_of_injective _ (pg1Map L).injective, ncard_pg1Subfield, hc8]

private theorem normalized_line_image_eq_baerSet {F : Type*} [Field F] [Fintype F]
    (K₈ : Subfield F) (hq8 : Fintype.card F = Nat.card K₈ ^ 2)
    (M : (F × F) ≃+ (F × F)) (L₀ : (F × F) ≃ₗ[F] (F × F)) (d : PG1 F)
    (hK8 : ∀ c ∈ K₈, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule)
    (hdir : {y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule} =
      pg1Map L₀ '' pg1Subfield K₈) :
    ∃ z : Fˣ, L₀.symm '' (M '' (d.submodule : Set (F × F))) = baerSet K₈ z := by
  classical
  let V_d : Submodule K₈ (F × F) :=
    { carrier := L₀.symm '' (M '' (d.submodule : Set (F × F)))
      zero_mem' := ⟨0, ⟨0, d.submodule.zero_mem, M.map_zero⟩, L₀.symm.map_zero⟩
      add_mem' := by
        intro a b ha hb
        rcases ha with ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩
        rcases hb with ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨M (u₁ + u₂), ⟨u₁ + u₂, d.submodule.add_mem hu₁ hu₂, rfl⟩,
          by rw [M.map_add, L₀.symm.map_add]⟩
      smul_mem' := by
        intro c a ha
        rcases ha with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨(c : F) • M u,
          ⟨M.symm ((c : F) • M u), hK8 c.1 c.2 u hu, M.apply_symm_apply _⟩,
          L₀.symm.map_smul (c : F) (M u)⟩ }
  have hV_card : (V_d : Set (F × F)).ncard = Nat.card K₈ ^ 2 := by
    change (L₀.symm '' (M '' (d.submodule : Set (F × F)))).ncard = _
    rw [Set.ncard_image_of_injective _ L₀.symm.injective,
      Set.ncard_image_of_injective _ M.injective, ncard_dir_submodule, hq8]
  have hmeet : ∀ d₀ ∈ pg1Subfield K₈, ∃ w ∈ V_d, w ≠ 0 ∧ w ∈ d₀.submodule := by
    intro d₀ hd₀
    have hmem : pg1Map L₀ d₀ ∈
        { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } := by
      rw [hdir]; exact ⟨d₀, hd₀, rfl⟩
    obtain ⟨v, hv0, hvd, hMvy⟩ := hmem
    have hMv0 : M v ≠ 0 := fun hz => hv0 (M.injective (hz.trans M.map_zero.symm))
    refine ⟨L₀.symm (M v), ⟨M v, ⟨v, hvd, rfl⟩, rfl⟩,
      fun hz => hMv0 (L₀.symm.injective (hz.trans L₀.symm.map_zero.symm)), ?_⟩
    have hsymm : pg1Map L₀.symm (pg1Map L₀ d₀) = d₀ := by
      induction d₀ using Projectivization.ind with | h w hw => simp [pg1Map_mk]
    change L₀.symm (M v) ∈ (d₀.submodule : Set (F × F))
    rw [← hsymm, ← linearEquiv_image_dir_submodule L₀.symm (pg1Map L₀ d₀)]
    exact ⟨M v, hMvy, rfl⟩
  exact subspace_eq_baerSet_of_meets_std_three K₈ V_d hV_card
    (hmeet (pInfty F) (pInfty_mem_pg1Subfield K₈))
    (hmeet (pZero F) (pZero_mem_pg1Subfield K₈))
    (hmeet (pOne F) (pOne_mem_pg1Subfield K₈))

/-- **4-Line Stabilizer in `R^{opp}` (`PROOF.md` Lemma 5, Case 3)**: if `4` distinct directions
`d₁, d₂, d₃, d₄ ∈ PG1 F` have `K₈`-invariant `M`-images all sharing the same Baer subline
`pg1Map L₀ '' pg1Subfield K₈`, then every `M`-conjugate scalar map `v ↦ M (c • M.symm v)` is
`F`-linear! -/
private theorem four_in_opposite_regulus_implies_conj_FLinear {F : Type*} [Field F] [Fintype F]
    (hq64 : Fintype.card F = 64) (K₈ : Subfield F) (hc8 : Nat.card K₈ = 8)
    (M : (F × F) ≃+ (F × F)) (L₀ : (F × F) ≃ₗ[F] (F × F))
    {d₁ d₂ d₃ d₄ : PG1 F}
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h14 : d₁ ≠ d₄)
    (h23 : d₂ ≠ d₃) (h24 : d₂ ≠ d₄) (h34 : d₃ ≠ d₄)
    (hK8_all : ∀ d ∈ ({d₁, d₂, d₃, d₄} : Set (PG1 F)),
      ∀ c ∈ K₈, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule)
    (hdir_all : ∀ d ∈ ({d₁, d₂, d₃, d₄} : Set (PG1 F)),
      { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule } =
        pg1Map L₀ '' pg1Subfield K₈) :
    ∀ (c : Fˣ) (lam : F) (v : F × F),
      M ((c : F) • M.symm (lam • v)) = lam • M ((c : F) • M.symm v) := by
  classical
  have hq8 : Fintype.card F = Nat.card K₈ ^ 2 := by rw [hq64, hc8]; decide
  -- Step 1: Each `L₀.symm '' (M '' dᵢ.submodule)` equals `baerSet K₈ zᵢ`
  have hex_baer : ∀ d ∈ ({d₁, d₂, d₃, d₄} : Set (PG1 F)),
      ∃ z : Fˣ, L₀.symm '' (M '' (d.submodule : Set (F × F))) = baerSet K₈ z :=
    fun d hd => normalized_line_image_eq_baerSet K₈ hq8 M L₀ d (hK8_all d hd) (hdir_all d hd)
  obtain ⟨z₁, hz₁⟩ := hex_baer d₁ (by simp)
  obtain ⟨z₂, hz₂⟩ := hex_baer d₂ (by simp)
  obtain ⟨z₃, hz₃⟩ := hex_baer d₃ (by simp)
  obtain ⟨z₄, hz₄⟩ := hex_baer d₄ (by simp)
  have hbaer_ne : ∀ {a b : PG1 F} {za zb : Fˣ}, a ≠ b →
      L₀.symm '' (M '' (a.submodule : Set (F × F))) = baerSet K₈ za →
      L₀.symm '' (M '' (b.submodule : Set (F × F))) = baerSet K₈ zb →
      baerSet K₈ za ≠ baerSet K₈ zb := by
    intro a b za zb hab ha hb heq
    have h1 := Set.image_injective.mpr L₀.symm.injective (ha.trans (heq.trans hb.symm))
    have h2 := Set.image_injective.mpr M.injective h1
    exact hab (dir_submodule_injective (SetLike.coe_injective h2))
  have hb12 := hbaer_ne h12 hz₁ hz₂
  have hb13 := hbaer_ne h13 hz₁ hz₃
  have hb14 := hbaer_ne h14 hz₁ hz₄
  have hb23 := hbaer_ne h23 hz₂ hz₃
  have hb24 := hbaer_ne h24 hz₂ hz₄
  have hb34 := hbaer_ne h34 hz₃ hz₄
  -- Step 2: Rescale `z₁, z₂, z₃, z₄` to `e₁, e₂, e₁₂, e₄` with `e₁₂ = e₁ + e₂`, `e₄ = e₁ + e₂ * α`
  have hnotK_12 : (z₂ : F) * (z₁ : F)⁻¹ ∉ K₈ :=
    fun hm => hb12 ((baerSet_eq_iff K₈ z₂ z₁).mpr hm).symm
  obtain ⟨⟨⟨a₃, _⟩, ⟨b₃, _⟩⟩, hz₃_coord⟩ :=
    (baerCoordEquiv K₈ hq8 z₁ z₂ hnotK_12).surjective ((z₃ : F), 0)
  have hz₃_eq : (z₁ : F) * (a₃ : F) + (z₂ : F) * (b₃ : F) = (z₃ : F) :=
    congrArg Prod.fst hz₃_coord
  have ha₃_ne0 : (a₃ : F) ≠ 0 := by
    intro ha0
    rw [ha0, mul_zero, zero_add] at hz₃_eq
    have hrat : (z₃ : F) * (z₂ : F)⁻¹ ∈ K₈ := by
      rw [← hz₃_eq, mul_comm (z₂ : F) (b₃ : F), mul_inv_cancel_right₀ (Units.ne_zero z₂)]
      exact b₃.2
    exact hb23 ((baerSet_eq_iff K₈ z₃ z₂).mpr hrat).symm
  have hb₃_ne0 : (b₃ : F) ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, add_zero] at hz₃_eq
    have hrat : (z₃ : F) * (z₁ : F)⁻¹ ∈ K₈ := by
      rw [← hz₃_eq, mul_comm (z₁ : F) (a₃ : F), mul_inv_cancel_right₀ (Units.ne_zero z₁)]
      exact a₃.2
    exact hb13 ((baerSet_eq_iff K₈ z₃ z₁).mpr hrat).symm
  let e₁ : Fˣ := z₁ * Units.mk0 (a₃ : F) ha₃_ne0
  let e₂ : Fˣ := z₂ * Units.mk0 (b₃ : F) hb₃_ne0
  let e₁₂ : Fˣ := z₃
  have he₁_baer : baerSet K₈ e₁ = baerSet K₈ z₁ := by
    rw [baerSet_eq_iff]
    change ((z₁ : F) * (a₃ : F)) * (z₁ : F)⁻¹ ∈ K₈
    rw [mul_comm (z₁ : F) (a₃ : F), mul_inv_cancel_right₀ (Units.ne_zero z₁)]
    exact a₃.2
  have he₂_baer : baerSet K₈ e₂ = baerSet K₈ z₂ := by
    rw [baerSet_eq_iff]
    change ((z₂ : F) * (b₃ : F)) * (z₂ : F)⁻¹ ∈ K₈
    rw [mul_comm (z₂ : F) (b₃ : F), mul_inv_cancel_right₀ (Units.ne_zero z₂)]
    exact b₃.2
  have he₁₂_sum : (e₁₂ : F) = (e₁ : F) + (e₂ : F) := hz₃_eq.symm
  have hnotK_e : (e₂ : F) * (e₁ : F)⁻¹ ∉ K₈ := by
    intro hm
    have heq := (baerSet_eq_iff K₈ e₂ e₁).mpr hm
    rw [he₁_baer, he₂_baer] at heq
    exact hb12 heq.symm
  obtain ⟨⟨⟨a₄, _⟩, ⟨b₄, _⟩⟩, hz₄_coord⟩ :=
    (baerCoordEquiv K₈ hq8 e₁ e₂ hnotK_e).surjective ((z₄ : F), 0)
  have hz₄_eq : (e₁ : F) * (a₄ : F) + (e₂ : F) * (b₄ : F) = (z₄ : F) :=
    congrArg Prod.fst hz₄_coord
  have ha₄_ne0 : (a₄ : F) ≠ 0 := by
    intro ha0
    rw [ha0, mul_zero, zero_add] at hz₄_eq
    have hrat : (z₄ : F) * (e₂ : F)⁻¹ ∈ K₈ := by
      rw [← hz₄_eq, mul_comm (e₂ : F) (b₄ : F), mul_inv_cancel_right₀ (Units.ne_zero e₂)]
      exact b₄.2
    have heq := (baerSet_eq_iff K₈ z₄ e₂).mpr hrat
    rw [he₂_baer] at heq
    exact hb24 heq.symm
  have hb₄_ne0 : (b₄ : F) ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, add_zero] at hz₄_eq
    have hrat : (z₄ : F) * (e₁ : F)⁻¹ ∈ K₈ := by
      rw [← hz₄_eq, mul_comm (e₁ : F) (a₄ : F), mul_inv_cancel_right₀ (Units.ne_zero e₁)]
      exact a₄.2
    have heq := (baerSet_eq_iff K₈ z₄ e₁).mpr hrat
    rw [he₁_baer] at heq
    exact hb14 heq.symm
  let α : K₈ := b₄ * a₄⁻¹
  have hα0 : α ≠ 0 := mul_ne_zero (fun h => hb₄_ne0 (congrArg Subtype.val h))
    (inv_ne_zero (fun h => ha₄_ne0 (congrArg Subtype.val h)))
  have hα1 : α ≠ 1 := by
    intro h1
    have hba : (b₄ : F) = (a₄ : F) := by
      have hval : (b₄ : F) * (a₄ : F)⁻¹ = 1 := congrArg Subtype.val h1
      calc (b₄ : F) = ((b₄ : F) * (a₄ : F)⁻¹) * (a₄ : F) := (inv_mul_cancel_right₀ ha₄_ne0 _).symm
        _ = (a₄ : F) := by rw [hval, one_mul]
    have hz₄_sum : (z₄ : F) = (e₁₂ : F) * (a₄ : F) := by
      rw [← hz₄_eq, hba, he₁₂_sum]; ring
    have hrat : (z₄ : F) * (e₁₂ : F)⁻¹ ∈ K₈ := by
      rw [hz₄_sum, mul_comm (e₁₂ : F) (a₄ : F), mul_inv_cancel_right₀ (Units.ne_zero e₁₂)]
      exact a₄.2
    exact hb34 ((baerSet_eq_iff K₈ z₄ e₁₂).mpr hrat).symm
  let e₄ : Fˣ := z₄ * (Units.mk0 (a₄ : F) ha₄_ne0)⁻¹
  have he₄_baer : baerSet K₈ e₄ = baerSet K₈ z₄ := by
    rw [baerSet_eq_iff]
    change ((z₄ : F) * (a₄ : F)⁻¹) * (z₄ : F)⁻¹ ∈ K₈
    rw [mul_comm (z₄ : F) (a₄ : F)⁻¹, mul_inv_cancel_right₀ (Units.ne_zero z₄)]
    exact K₈.inv_mem a₄.2
  have he₄_expr : (e₄ : F) = (e₁ : F) + (e₂ : F) * (α : F) := by
    change (z₄ : F) * (a₄ : F)⁻¹ = (e₁ : F) + (e₂ : F) * ((b₄ : F) * (a₄ : F)⁻¹)
    rw [← hz₄_eq, add_mul, mul_inv_cancel_right₀ ha₄_ne0, mul_assoc]
  -- The conjugate scalar preserves the four normalized Baer sets.
  let Ψ := baerCoordEquiv K₈ hq8 e₁ e₂ hnotK_e
  have hΨ_e4 : ∀ w₁ w₂ : K₈ × K₈,
      Ψ (w₁, w₂) ∈ baerSet K₈ e₄ ↔ w₂ = (α * w₁.1, α * w₁.2) := by
    intro w₁ w₂
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxK, hyK⟩, heq⟩
      have heq' : Ψ (w₁, w₂) = Ψ ((⟨x, hxK⟩, ⟨y, hyK⟩), (α * ⟨x, hxK⟩, α * ⟨y, hyK⟩)) := by
        rw [← heq]
        ext <;> dsimp [Ψ] <;> rw [he₄_expr] <;> ring
      have hinj := Ψ.injective heq'
      have h1 : w₁ = (⟨x, hxK⟩, ⟨y, hyK⟩) := congrArg Prod.fst hinj
      have h2 : w₂ = (α * ⟨x, hxK⟩, α * ⟨y, hyK⟩) := congrArg Prod.snd hinj
      rw [h1, h2]
    · intro hw₂
      rw [hw₂]
      refine ⟨((w₁.1 : F), (w₁.2 : F)), ⟨w₁.1.2, w₁.2.2⟩, ?_⟩
      ext <;> dsimp [Ψ] <;> rw [he₄_expr] <;> ring
  intro c
  let T_c : (F × F) ≃+ (F × F) :=
    { toFun := fun v => L₀.symm (M ((c : F) • M.symm (L₀ v)))
      invFun := fun v => L₀.symm (M ((↑c⁻¹ : F) • M.symm (L₀ v)))
      left_inv := fun v => by
        dsimp
        rw [L₀.apply_symm_apply, M.symm_apply_apply, smul_smul, Units.inv_mul, one_smul,
          M.apply_symm_apply, L₀.symm_apply_apply]
      right_inv := fun v => by
        dsimp
        rw [L₀.apply_symm_apply, M.symm_apply_apply, smul_smul, Units.mul_inv, one_smul,
          M.apply_symm_apply, L₀.symm_apply_apply]
      map_add' := fun p q => by
        rw [L₀.map_add, M.symm.map_add, smul_add, M.map_add, L₀.symm.map_add] }
  have hTc_stab_dir : ∀ (d : PG1 F) (e : Fˣ),
      L₀.symm '' (M '' (d.submodule : Set (F × F))) = baerSet K₈ e →
      ∀ v ∈ baerSet K₈ e, T_c v ∈ baerSet K₈ e := by
    intro d e heq v hv
    rw [← heq] at hv ⊢
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hv
    refine ⟨M ((c : F) • u), ⟨(c : F) • u, d.submodule.smul_mem (c : F) hu, rfl⟩, ?_⟩
    change L₀.symm (M ((c : F) • u)) = L₀.symm (M ((c : F) • M.symm (L₀ (L₀.symm (M u)))))
    rw [L₀.apply_symm_apply, M.symm_apply_apply]
  obtain ⟨u, hu, hu_to_mat⟩ := baerCoord_stabilizing_three K₈ hq8 e₁ e₂ e₁₂ hnotK_e he₁₂_sum T_c
    (hTc_stab_dir d₁ e₁ (hz₁.trans he₁_baer.symm))
    (hTc_stab_dir d₂ e₂ (hz₂.trans he₂_baer.symm))
    (hTc_stab_dir d₃ e₁₂ hz₃)
  have hu_α : ∀ w : K₈ × K₈, u (α * w.1, α * w.2) = (α * (u w).1, α * (u w).2) := by
    intro w
    have hmem_in : Ψ (w, (α * w.1, α * w.2)) ∈ baerSet K₈ e₄ :=
      (hΨ_e4 w (α * w.1, α * w.2)).mpr rfl
    have hmem_out : T_c (Ψ (w, (α * w.1, α * w.2))) ∈ baerSet K₈ e₄ :=
      hTc_stab_dir d₄ e₄ (hz₄.trans he₄_baer.symm) _ hmem_in
    have hTΨ : T_c (Ψ (w, (α * w.1, α * w.2))) = Ψ (u w, u (α * w.1, α * w.2)) := by
      have := congrArg Ψ (hu w (α * w.1, α * w.2))
      change Ψ (Ψ.symm (T_c (Ψ (w, (α * w.1, α * w.2))))) = _ at this
      rwa [Ψ.apply_symm_apply] at this
    rw [hTΨ, hΨ_e4] at hmem_out
    exact hmem_out
  have hu_K8lin := k8_linear_of_comm_nonbinary hc8 hα0 hα1 u hu_α
  obtain ⟨a, _, b, _, c₁, _, d_mat, _, hTc_mat⟩ := hu_to_mat hu_K8lin
  have hTc_Flin : ∀ (lam : F) (p : F × F), T_c (lam • p) = lam • T_c p := by
    intro lam p
    rw [hTc_mat (lam • p), hTc_mat p]
    ext <;> dsimp <;> ring
  intro lam v
  have hrel1 : M ((c : F) • M.symm (lam • v)) = L₀ (T_c (L₀.symm (lam • v))) := by
    change _ = L₀ (L₀.symm (M ((c : F) • M.symm (L₀ (L₀.symm (lam • v))))))
    rw [L₀.apply_symm_apply, L₀.apply_symm_apply]
  have hrel2 : M ((c : F) • M.symm v) = L₀ (T_c (L₀.symm v)) := by
    change _ = L₀ (L₀.symm (M ((c : F) • M.symm (L₀ (L₀.symm v)))))
    rw [L₀.apply_symm_apply, L₀.apply_symm_apply]
  rw [hrel1, hrel2, L₀.symm.map_smul, hTc_Flin, L₀.map_smul]

private theorem ncard_non_affine_directions_eq {F : Type*} [Field F] [Finite F]
    {D D' : Set (PG1 F)} (hcard_eq : D'.ncard = D.ncard)
    (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D') :
    let F_bad : Set (PG1 F) :=
      {d ∈ D | ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
    let E : Set (PG1 F) :=
      {y ∈ D' | ¬ ∃ d : PG1 F, (y.submodule : Set (F × F)) = M '' (d.submodule : Set (F × F))}
    E.ncard = F_bad.ncard := by
  classical
  dsimp only
  let F_bad : Set (PG1 F) :=
    {d ∈ D | ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
  let E : Set (PG1 F) :=
    {y ∈ D' | ¬ ∃ d : PG1 F, (y.submodule : Set (F × F)) = M '' (d.submodule : Set (F × F))}
  have hex_y : ∀ d : {d // d ∈ D \ F_bad},
      ∃ y : PG1 F, M '' (d.1.submodule : Set (F × F)) = (y.submodule : Set (F × F)) := by
    rintro ⟨d, hdD, hdnot⟩
    by_contra hno
    exact hdnot ⟨hdD, hno⟩
  choose fy hfy using hex_y
  let fn : PG1 F → PG1 F := fun d => if h : d ∈ D \ F_bad then fy ⟨d, h⟩ else pInfty F
  have hfn_pos : ∀ {d : PG1 F} (hd : d ∈ D \ F_bad), fn d = fy ⟨d, hd⟩ := fun hd => by
    dsimp [fn]; split_ifs; rfl
  have hbij : Set.BijOn fn (D \ F_bad) (D' \ E) := by
    refine ⟨fun d hd => ?_, fun d₁ hd₁ d₂ hd₂ heq => ?_, fun y hy => ?_⟩
    · rw [hfn_pos hd]
      have hyD' : fy ⟨d, hd⟩ ∈ D' := by
        induction d using Projectivization.ind with
        | h v hv =>
          obtain ⟨hMv0, hMvD'⟩ := (hM v).mp ⟨hv, hd.1⟩
          have hMv_y : M v ∈ ((fy ⟨_, hd⟩).submodule : Set (F × F)) := by
            rw [← hfy ⟨_, hd⟩]; exact ⟨v, (mem_submodule_iff_mk_eq hv).mpr rfl, rfl⟩
          exact ((mem_submodule_iff_mk_eq hMv0).mp hMv_y) ▸ hMvD'
      exact ⟨hyD', fun hE => hE.2 ⟨d, (hfy ⟨d, hd⟩).symm⟩⟩
    · rw [hfn_pos hd₁, hfn_pos hd₂] at heq
      have himg := (hfy ⟨d₁, hd₁⟩).trans (heq ▸ (hfy ⟨d₂, hd₂⟩).symm)
      exact dir_submodule_injective
        (SetLike.coe_injective (Set.image_injective.mpr M.injective himg))
    · have hex_d : ∃ d : PG1 F, (y.submodule : Set (F × F)) = M '' (d.submodule : Set (F × F)) := by
        by_contra hno
        exact hy.2 ⟨hy.1, hno⟩
      obtain ⟨d, hd_eq⟩ := hex_d
      have hdD : d ∈ D := by
        induction y using Projectivization.ind with
        | h w hw =>
          have hw_im : w ∈ M '' (d.submodule : Set (F × F)) := by
            rw [← hd_eq]; exact (mem_submodule_iff_mk_eq hw).mpr rfl
          obtain ⟨v, hvd, rfl⟩ := hw_im
          have hv_conn := (hM v).mpr ⟨hw, hy.1⟩
          exact ((mem_submodule_iff_mk_eq hv_conn.1).mp hvd) ▸ hv_conn.2
      have hd_diff : d ∈ D \ F_bad := ⟨hdD, fun hF => hF.2 ⟨y, hd_eq.symm⟩⟩
      refine ⟨d, hd_diff, ?_⟩
      rw [hfn_pos hd_diff]
      exact dir_submodule_injective (SetLike.coe_injective
        ((hfy ⟨d, hd_diff⟩).symm.trans hd_eq.symm))
  have hcomp := hbij.ncard_eq
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (show F_bad ⊆ D from fun _ h => h.1)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (show E ⊆ D' from fun _ h => h.1)
  change E.ncard = F_bad.ncard
  omega

/-- A direction with a nonlinear image has many intersections over a proper subfield. -/
private theorem non_affine_direction_cases {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} (hq64 : Fintype.card F = 64)
    (hcard_eq : D'.ncard = D.ncard) (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (K₄ K₈ : Subfield F) (hc4 : Nat.card K₄ = 4) (hc8 : Nat.card K₈ = 8)
    (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D') :
    let F_bad : Set (PG1 F) :=
      {d ∈ D | ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
    let F_K (K : Subfield F) : Set (PG1 F) :=
      {d ∈ F_bad | ∀ c ∈ K, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule}
    let meetsM (d : PG1 F) : Set (PG1 F) :=
      {y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule}
    ∀ d ∈ F_bad,
      (d ∈ F_K K₄ ∧ 17 ≤ (meetsM d).ncard) ∨ (d ∈ F_K K₈ ∧ 9 ≤ (meetsM d).ncard) := by
  classical
  dsimp only
  let F_bad : Set (PG1 F) :=
    {d ∈ D | ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
  let F_K (K : Subfield F) : Set (PG1 F) :=
    {d ∈ F_bad | ∀ c ∈ K, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule}
  let meetsM (d : PG1 F) : Set (PG1 F) :=
    {y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule}
  intro d hd
  let S : Set (F × F) := M '' (d.submodule : Set (F × F))
  have h0S : (0 : F × F) ∈ S := ⟨0, d.submodule.zero_mem, M.map_zero⟩
  have hcardS : S.ncard = Fintype.card F := by
    rw [Set.ncard_image_of_injective _ M.injective, ncard_dir_submodule]
  have hclq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (directionGraph F D').Adj x y := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr (fun heq => hne (congrArg M heq))
    have huv_conn : u - v ∈ connSet F D :=
      ⟨huv0, ((mem_submodule_iff_mk_eq huv0).mp (d.submodule.sub_mem hu hv)) ▸ hd.1⟩
    rw [directionGraph_adj_iff_mem_connSet, ← M.map_sub]
    exact (hM (u - v)).mp huv_conn
  obtain ⟨_, hst⟩ := q_clique_zero_structure (hcard_eq ▸ h2D) h0S hcardS hclq
  rcases hst with ⟨y, _, hy_eq⟩ | ⟨K, hgt2, hlt64, hK_inv, hdir_ge⟩
  · exact absurd ⟨y, hy_eq⟩ hd.2
  · have hdir_sub : dirOfSet S ⊆ meetsM d := by
      rintro y ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, hne, rfl⟩
      have huv0 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr (fun heq => hne (by rw [heq, sub_self]))
      have hM_sub : M u₁ - M u₂ = M (u₁ - u₂) := (M.map_sub u₁ u₂).symm
      have hMv0 : M (u₁ - u₂) ≠ 0 := hM_sub ▸ hne
      refine ⟨u₁ - u₂, huv0, d.submodule.sub_mem hu₁ hu₂, ?_⟩
      apply (mem_submodule_iff_mk_eq hMv0).mpr
      congr 1; exact hM_sub.symm
    have hle_meets : (dirOfSet S).ncard ≤ (meetsM d).ncard :=
      Set.ncard_le_ncard hdir_sub (Set.toFinite _)
    have hd_FK : d ∈ F_K K := by
      refine ⟨hd, fun c hc v hv => ?_⟩
      obtain ⟨u, hu, heq⟩ := hK_inv c hc (M v) ⟨v, hv, rfl⟩
      have : M.symm (c • M v) = u := by rw [← heq, M.symm_apply_apply]
      exact this ▸ hu
    rw [hq64] at hlt64 hdir_ge
    rcases proper_subfield_card_64 hq64 K hgt2 hlt64 with hcK4 | hcK8
    · left
      rw [hcK4] at hdir_ge
      have hKK4 : K = K₄ := subfield_eq_of_natCard_eq (hcK4.trans hc4.symm)
      exact ⟨hKK4 ▸ hd_FK, by change 17 ≤ (meetsM d).ncard; omega⟩
    · right
      rw [hcK8] at hdir_ge
      have hKK8 : K = K₈ := subfield_eq_of_natCard_eq (hcK8.trans hc8.symm)
      exact ⟨hKK8 ▸ hd_FK, by change 9 ≤ (meetsM d).ncard; omega⟩

/-- Three distinct Baer sublines of order eight require more than eighteen ambient points. -/
private theorem no_three_baer_sublines {F : Type*} [Field F] [Finite F]
    (K₈ : Subfield F) (hc8 : Nat.card K₈ = 8) (E : Set (PG1 F)) (hE_le18 : E.ncard ≤ 18) :
  ∀ (L₁ L₂ L₃ : (F × F) ≃ₗ[F] (F × F)),
    pg1Map L₁ '' pg1Subfield K₈ ⊆ E →
    pg1Map L₂ '' pg1Subfield K₈ ⊆ E →
    pg1Map L₃ '' pg1Subfield K₈ ⊆ E →
    pg1Map L₁ '' pg1Subfield K₈ ≠ pg1Map L₂ '' pg1Subfield K₈ →
    pg1Map L₁ '' pg1Subfield K₈ ≠ pg1Map L₃ '' pg1Subfield K₈ →
    pg1Map L₂ '' pg1Subfield K₈ ≠ pg1Map L₃ '' pg1Subfield K₈ → False := by
  classical
  intro L₁ L₂ L₃ h1E h2E h3E hne12 hne13 hne23
  set R₁ := pg1Map L₁ '' pg1Subfield K₈
  set R₂ := pg1Map L₂ '' pg1Subfield K₈
  set R₃ := pg1Map L₃ '' pg1Subfield K₈
  have hcR : ∀ (L : (F × F) ≃ₗ[F] (F × F)),
      (pg1Map L '' pg1Subfield K₈).ncard = 9 := fun L => by
    rw [Set.ncard_image_of_injective _ (pg1Map L).injective, ncard_pg1Subfield, hc8]
  have hc1 : R₁.ncard = 9 := hcR L₁
  have hc2 : R₂.ncard = 9 := hcR L₂
  have hc3 : R₃.ncard = 9 := hcR L₃
  have hi12 : (R₁ ∩ R₂).ncard ≤ 2 := by
    by_contra hgt
    exact hne12 (baer_subline_eq_of_three_inter K₈ L₁ L₂ (by change 3 ≤ (R₁ ∩ R₂).ncard; omega))
  have hi13 : (R₁ ∩ R₃).ncard ≤ 2 := by
    by_contra hgt
    exact hne13 (baer_subline_eq_of_three_inter K₈ L₁ L₃ (by change 3 ≤ (R₁ ∩ R₃).ncard; omega))
  have hi23 : (R₂ ∩ R₃).ncard ≤ 2 := by
    by_contra hgt
    exact hne23 (baer_subline_eq_of_three_inter K₈ L₂ L₃ (by change 3 ≤ (R₂ ∩ R₃).ncard; omega))
  have hu12 := Set.ncard_union_add_ncard_inter R₁ R₂ (Set.toFinite _) (Set.toFinite _)
  have hi_12_3 : ((R₁ ∪ R₂) ∩ R₃).ncard ≤ 4 := by
    rw [Set.union_inter_distrib_right]
    have := Set.ncard_union_le (R₁ ∩ R₃) (R₂ ∩ R₃)
    omega
  have hu123 :=
    Set.ncard_union_add_ncard_inter (R₁ ∪ R₂) R₃ (Set.toFinite _) (Set.toFinite _)
  have hsubE : (R₁ ∪ R₂) ∪ R₃ ⊆ E :=
    Set.union_subset (Set.union_subset h1E h2E) h3E
  have hleE := Set.ncard_le_ncard hsubE (Set.toFinite _)
  omega

/-- **Lemma 5 (`PROOF.md` Section 4, Remaining Exception `q = 64 = 2 ^ 6`)**:
every direction graph `X(F, D)` over a field `F` of characteristic `2` and cardinality `64`
is `AΓL(2, F)`-equivalent to any isomorphic direction graph `X(F, D')`. -/
theorem case64_semilinear {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)}
    (hp2 : ringChar F = 2) (hq64 : Fintype.card F = 64)
    (hD4 : 4 ≤ D.ncard) (hcard_eq : D'.ncard = D.ncard)
    (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D') :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w : F × F, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  classical
  have hq_p : Nat.card F = ringChar F ^ 6 := by
    rw [Nat.card_eq_fintype_card, hq64, hp2]
    decide
  let K₄ : Subfield F := subfieldOfPow F 2
  let K₈ : Subfield F := subfieldOfPow F 3
  have subfield_card (i : ℕ) (hi : 1 ≤ i) (hdiv : i ∣ 6) :
      Nat.card (subfieldOfPow F i) = 2 ^ i := by
    simpa only [hp2] using natCard_subfieldOfPow hi hq_p hdiv
  have hc4 : Nat.card K₄ = 4 := subfield_card 2 (by decide) (by decide)
  have hc8 : Nat.card K₈ = 8 := subfield_card 3 (by decide) (by decide)
  let F_bad : Set (PG1 F) :=
    { d ∈ D | ¬ ∃ y : PG1 F, M '' (d.submodule : Set (F × F)) = (y.submodule : Set (F × F)) }
  by_cases hF_empty : F_bad = ∅
  · -- All lines in `D` map to lines in `D'`: Lemma 1(2) (`net_iso_implies_semilinear`) finishes!
    refine net_iso_implies_semilinear (by omega : 3 ≤ D.ncard) M hM (fun d hd => ?_)
    by_contra hno
    have hm : d ∈ F_bad := ⟨hd, hno⟩
    rw [hF_empty] at hm
    exact hm
  · -- `F_bad ≠ ∅`: set up `E ⊆ D'`, `F_K K₄`, `F_K K₈`
    let E : Set (PG1 F) :=
      { y ∈ D' | ¬ ∃ d : PG1 F, (y.submodule : Set (F × F)) = M '' (d.submodule : Set (F × F)) }
    have hEF_card : E.ncard = F_bad.ncard := ncard_non_affine_directions_eq hcard_eq M hM
    let F_K (K : Subfield F) : Set (PG1 F) :=
      { d ∈ F_bad | ∀ c ∈ K, ∀ v ∈ d.submodule, M.symm (c • M v) ∈ d.submodule }
    let meetsM (d : PG1 F) : Set (PG1 F) :=
      { y : PG1 F | ∃ v : F × F, v ≠ 0 ∧ v ∈ d.submodule ∧ M v ∈ y.submodule }
    have hmeets_sub_E : ∀ d ∈ F_bad, meetsM d ⊆ E := by
      rintro d hd y ⟨v, hv0, hvd, hMvy⟩
      have hMv0 : M v ≠ 0 := fun hz => hv0 (M.injective (hz.trans M.map_zero.symm))
      have hv_conn : v ∈ connSet F D := ⟨hv0, ((mem_submodule_iff_mk_eq hv0).mp hvd) ▸ hd.1⟩
      have hMv_conn : M v ∈ connSet F D' := (hM v).mp hv_conn
      have hyD' : y ∈ D' := ((mem_submodule_iff_mk_eq hMv0).mp hMvy) ▸ hMv_conn.2
      refine ⟨hyD', ?_⟩
      rintro ⟨d₁, hd₁_eq⟩
      have hMv_im : M v ∈ M '' (d₁.submodule : Set (F × F)) := hd₁_eq ▸ hMvy
      obtain ⟨u, hud₁, hu_eq⟩ := hMv_im
      have huv : u = v := M.injective hu_eq
      have hd_eq : d₁ = d :=
        Eq.trans ((mem_submodule_iff_mk_eq hv0).mp (huv ▸ hud₁)).symm
          ((mem_submodule_iff_mk_eq hv0).mp hvd)
      exact hd.2 ⟨y, hd_eq ▸ hd₁_eq.symm⟩
    have hbad_struct : ∀ d ∈ F_bad,
        (d ∈ F_K K₄ ∧ 17 ≤ (meetsM d).ncard) ∨ (d ∈ F_K K₈ ∧ 9 ≤ (meetsM d).ncard) :=
      non_affine_direction_cases hq64 hcard_eq h2D K₄ K₈ hc4 hc8 M hM
    -- Case 1 vs Case 2 vs Case 3 via `k_linearity_dichotomy_64`!
    rcases k_linearity_dichotomy_64 hq64 M K₈ (F_K K₈) (fun _ hd => hd.2) with hK8_sc | hFK8_le9
    · -- Case 1: `K₈ ⊆ E₁` -> Frobenius-untwist to `GL(4, 8)` and apply `quadratic_semilinear`!
      refine reduce_to_KLinear_of_conj_scalars (by decide : 1 ≤ 6) hq_p K₈ M hM hK8_sc
        (fun D_tilde M_K8 hcard_tilde hMK8 => ?_)
      have hq8 : Fintype.card F = Nat.card K₈ ^ 2 := by rw [hq64, hc8]; decide
      exact quadratic_semilinear (by decide : 1 ≤ 6) hq_p K₈ hq8
        (by omega : 3 ≤ D_tilde.ncard) (hcard_eq.trans hcard_tilde.symm)
        (hcard_tilde ▸ h2D) M_K8 hMK8
    · rcases k_linearity_dichotomy_64 hq64 M K₄ (F_K K₄) (fun _ hd => hd.2) with hK4_sc | hFK4_le9
      · -- Untwist the scalar action and apply Sylow rigidity over the field of size four.
        refine reduce_to_KLinear_of_conj_scalars (by decide : 1 ≤ 6) hq_p K₄ M hM hK4_sc
          (fun D_tilde M_K4 hcard_tilde hMK4 => ?_)
        let _ : Fintype K₄ := Fintype.ofFinite K₄
        have hdim_K4 : Module.finrank K₄ F = 3 := by
          have hpow := Module.natCard_eq_pow_finrank (K := K₄) (V := F)
          rw [Nat.card_eq_fintype_card, hq64, hc4] at hpow
          exact (Nat.pow_right_injective (by decide : 2 ≤ 4)) (by simpa using hpow.symm)
        have hz7 : Zsigmondy.IsZsigmondyPrime 4 3 7 :=
          ⟨by decide, by decide, by decide, by decide, fun i hi0 hi3 => by
            interval_cases i <;> decide⟩
        exact sylow_rigidity_semilinear (by decide : 1 ≤ 6) hq_p K₄ hc4 hdim_K4
          (by decide : 2 ≤ 4) (by decide : 2 ≤ 3) (by rw [hq64]; decide)
          hz7 M_K4 hMK4 (Or.inr ⟨hp2, rfl, rfl, rfl, rfl, rfl⟩)
      · -- Case 3: Both `(F_K K₈).ncard ≤ 9` and `(F_K K₄).ncard ≤ 9`
        have hF_union : F_bad = F_K K₄ ∪ F_K K₈ := by
          ext d
          exact ⟨fun hd => (hbad_struct d hd).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
            fun h => h.elim (fun h4 => h4.1) (fun h8 => h8.1)⟩
        have hE_le18 : E.ncard ≤ 18 := by
          have hun := Set.ncard_union_le (F_K K₄) (F_K K₈)
          rw [← hF_union] at hun
          omega
        -- Four distinct directions have the same image Baer subline.
        have hex_four : ∃ (L₀ : (F × F) ≃ₗ[F] (F × F)),
            4 ≤ { d ∈ F_K K₈ | meetsM d = pg1Map L₀ '' pg1Subfield K₈ }.ncard := by
          by_cases hsub8 : F_bad ⊆ F_K K₈
          · -- Subcase 3a: `F_bad = F_K K₈`, `|E| = |F_K K₈| = 9`, all share `E`
            obtain ⟨d₀, hd₀_bad⟩ := Set.nonempty_iff_ne_empty.mpr hF_empty
            have hd₀_8 : d₀ ∈ F_K K₈ := hsub8 hd₀_bad
            obtain ⟨hc9_0, L₀, hL₀_eq⟩ :=
              baer_subline_of_bad_K8 hq64 K₈ hc8 hcard_eq h2D M hM hd₀_bad.1 hd₀_bad.2 hd₀_8.2
            have hE_ge9 : 9 ≤ E.ncard := by
              have hle := Set.ncard_le_ncard (hmeets_sub_E d₀ hd₀_bad) (Set.toFinite _)
              dsimp only [meetsM] at hle
              omega
            have hFK8_ge : F_bad.ncard ≤ (F_K K₈).ncard :=
              Set.ncard_le_ncard hsub8 (Set.toFinite _)
            have hE_eq9 : E.ncard = 9 := by omega
            have hFK8_eq9 : (F_K K₈).ncard = 9 := by omega
            have hL₀_E : pg1Map L₀ '' pg1Subfield K₈ = E := by
              rw [← hL₀_eq]
              exact Set.eq_of_subset_of_ncard_le (hmeets_sub_E d₀ hd₀_bad)
                (by omega) (Set.toFinite _)
            have hall_eq : { d ∈ F_K K₈ | meetsM d = pg1Map L₀ '' pg1Subfield K₈ } = F_K K₈ := by
              ext d
              refine ⟨fun h => h.1, fun hd => ⟨hd, ?_⟩⟩
              obtain ⟨hc9, _, _⟩ :=
                baer_subline_of_bad_K8 hq64 K₈ hc8 hcard_eq h2D M hM hd.1.1 hd.1.2 hd.2
              rw [hL₀_E]
              exact Set.eq_of_subset_of_ncard_le (hmeets_sub_E d hd.1)
                (by dsimp only [meetsM]; omega) (Set.toFinite _)
            refine ⟨L₀, ?_⟩
            rw [hall_eq]; omega
          · -- A direction outside the size-eight class gives the remaining cardinality bounds.
            obtain ⟨d_non, hd_non_bad, hd_non_not8⟩ : ∃ d ∈ F_bad, d ∉ F_K K₈ := by
              by_contra hall
              push Not at hall
              exact hsub8 hall
            have hE_ge17 : 17 ≤ E.ncard := by
              rcases hbad_struct d_non hd_non_bad with ⟨_, h17⟩ | ⟨h8, _⟩
              · have := Set.ncard_le_ncard (hmeets_sub_E d_non hd_non_bad) (Set.toFinite _)
                omega
              · exact absurd h8 hd_non_not8
            have hFK8_ge8 : 8 ≤ (F_K K₈).ncard := by
              have hun := Set.ncard_union_le (F_K K₄) (F_K K₈)
              rw [← hF_union] at hun
              omega
            -- Union bound: no 3 pairwise distinct `K₈`-Baer sublines can fit inside `E` (`21 > 18`)
            have hno_three_sublines := no_three_baer_sublines K₈ hc8 E hE_le18
            -- 2-bucket pigeonhole on `F_K K₈` (`8 ≤ (F_K K₈).ncard`)
            obtain ⟨a₁, ha₁⟩ : (F_K K₈).Nonempty :=
              (Set.ncard_pos (Set.toFinite _)).mp (by omega)
            obtain ⟨_, L₁, hL₁⟩ :=
              baer_subline_of_bad_K8 hq64 K₈ hc8 hcard_eq h2D M hM ha₁.1.1 ha₁.1.2 ha₁.2
            let B₁ := { d ∈ F_K K₈ | meetsM d = pg1Map L₁ '' pg1Subfield K₈ }
            by_cases hB₁ : 4 ≤ B₁.ncard
            · exact ⟨L₁, hB₁⟩
            · let Rest := F_K K₈ \ B₁
              have hRest_ge5 : 5 ≤ Rest.ncard := by
                have := Set.ncard_sdiff_add_ncard_of_subset (show B₁ ⊆ F_K K₈ from fun _ h => h.1)
                dsimp only [Rest]
                omega
              obtain ⟨a₂, ha₂⟩ : Rest.Nonempty :=
                (Set.ncard_pos (Set.toFinite _)).mp (by omega)
              obtain ⟨_, L₂, hL₂⟩ :=
                baer_subline_of_bad_K8 hq64 K₈ hc8 hcard_eq h2D M hM ha₂.1.1.1 ha₂.1.1.2 ha₂.1.2
              have hne12 : pg1Map L₁ '' pg1Subfield K₈ ≠ pg1Map L₂ '' pg1Subfield K₈ := by
                intro heq
                exact ha₂.2 ⟨ha₂.1, hL₂.trans heq.symm⟩
              let B₂ := { d ∈ F_K K₈ | meetsM d = pg1Map L₂ '' pg1Subfield K₈ }
              have hRest_sub_B₂ : Rest ⊆ B₂ := by
                intro d hd
                refine ⟨hd.1, ?_⟩
                obtain ⟨_, L₃, hL₃⟩ :=
                  baer_subline_of_bad_K8 hq64 K₈ hc8 hcard_eq h2D M hM hd.1.1.1 hd.1.1.2 hd.1.2
                by_contra hne23'
                have hne13 : pg1Map L₁ '' pg1Subfield K₈ ≠ pg1Map L₃ '' pg1Subfield K₈ := by
                  intro heq
                  exact hd.2 ⟨hd.1, hL₃.trans heq.symm⟩
                have hne23 : pg1Map L₂ '' pg1Subfield K₈ ≠ pg1Map L₃ '' pg1Subfield K₈ :=
                  fun heq => hne23' (hL₃.trans heq.symm)
                exact hno_three_sublines L₁ L₂ L₃
                  (hL₁ ▸ hmeets_sub_E a₁ ha₁.1)
                  (hL₂ ▸ hmeets_sub_E a₂ ha₂.1.1)
                  (hL₃ ▸ hmeets_sub_E d hd.1.1)
                  hne12 hne13 hne23
              have hB₂_ge5 : 5 ≤ B₂.ncard :=
                hRest_ge5.trans (Set.ncard_le_ncard hRest_sub_B₂ (Set.toFinite _))
              exact ⟨L₂, by dsimp only [B₂] at hB₂_ge5; omega⟩
        obtain ⟨L₀, h4_card⟩ := hex_four
        set B₀ := { d ∈ F_K K₈ | meetsM d = pg1Map L₀ '' pg1Subfield K₈ }
        obtain ⟨d₁, hd₁B⟩ : B₀.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        have hc3 : 3 ≤ (B₀ \ {d₁}).ncard := by
          have := Set.ncard_sdiff_singleton_add_one hd₁B
          omega
        obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq hc3
        obtain ⟨d₂, d₃, d₄, h23, h24, h34, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
        have hd₂_s : d₂ ∈ B₀ \ {d₁} := hS₃_sub (by rw [hS₃_eq]; simp)
        have hd₃_s : d₃ ∈ B₀ \ {d₁} := hS₃_sub (by rw [hS₃_eq]; simp)
        have hd₄_s : d₄ ∈ B₀ \ {d₁} := hS₃_sub (by rw [hS₃_eq]; simp)
        have h12 : d₁ ≠ d₂ := Ne.symm (Set.mem_singleton_iff.not.mp hd₂_s.2)
        have h13 : d₁ ≠ d₃ := Ne.symm (Set.mem_singleton_iff.not.mp hd₃_s.2)
        have h14 : d₁ ≠ d₄ := Ne.symm (Set.mem_singleton_iff.not.mp hd₄_s.2)
        have hFlin := four_in_opposite_regulus_implies_conj_FLinear hq64 K₈ hc8 M L₀
          h12 h13 h14 h23 h24 h34
          (by
            rintro d (rfl | rfl | rfl | rfl)
            · exact hd₁B.1.2
            · exact hd₂_s.1.1.2
            · exact hd₃_s.1.1.2
            · exact hd₄_s.1.1.2)
          (by
            rintro d (rfl | rfl | rfl | rfl)
            · exact hd₁B.2
            · exact hd₂_s.1.2
            · exact hd₃_s.1.2
            · exact hd₄_s.1.2)
        have hsymm_conn : ∀ w : F × F, w ∈ connSet F D' ↔ M.symm w ∈ connSet F D := fun w => by
          have := (hM (M.symm w)).symm
          rwa [M.apply_symm_apply] at this
        obtain ⟨g', hg'_semi, hg'_conn⟩ :=
          semilinear_of_conj_scalar_isFLinear (by decide : 1 ≤ 6) hq_p M.symm hsymm_conn hFlin
        refine ⟨g'.symm, hg'_semi.symm, fun w => ?_⟩
        have := (hg'_conn (g'.symm w)).symm
        rwa [g'.apply_symm_apply] at this

end Case64Helpers

end MPY2612Sec1
