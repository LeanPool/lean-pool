/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModSylowRigidity

/-! # Direction-graph rigidity for quadratic field extensions -/

@[expose] public section

namespace MPY2612Sec1

section BaerSublinesAndReguli

/-- The standard Baer subline `PG(1, K) = {∞} ∪ {[1 : t] | t ∈ K} ⊆ PG1 F`. -/
def pg1Subfield {F : Type*} [Field F] (K : Subfield F) : Set (PG1 F) :=
  insert (pInfty F) (slopeDir '' (K : Set F))

theorem pInfty_mem_pg1Subfield {F : Type*} [Field F] (K : Subfield F) :
    pInfty F ∈ pg1Subfield K :=
  Set.mem_insert _ _

theorem pZero_mem_pg1Subfield {F : Type*} [Field F] (K : Subfield F) :
    pZero F ∈ pg1Subfield K :=
  Set.mem_insert_of_mem _ ⟨0, K.zero_mem, rfl⟩

theorem pOne_mem_pg1Subfield {F : Type*} [Field F] (K : Subfield F) :
    pOne F ∈ pg1Subfield K :=
  Set.mem_insert_of_mem _ ⟨1, K.one_mem, rfl⟩

theorem ncard_pg1Subfield {F : Type*} [Field F] [Finite F] (K : Subfield F) :
    (pg1Subfield K).ncard = Nat.card K + 1 := by
  unfold pg1Subfield
  have hnot : pInfty F ∉ slopeDir '' (K : Set F) := by
    rintro ⟨t, _, heq⟩
    exact slopeDir_ne_pInfty t heq
  rw [Set.ncard_insert_of_notMem hnot, Set.ncard_image_of_injective _ slopeDir_injective]
  rfl

theorem mem_pg1Subfield_iff {F : Type*} [Field F] (K : Subfield F) {v : F × F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ pg1Subfield K ↔
      ∃ w : Fˣ, (w : F) * v.1 ∈ K ∧ (w : F) * v.2 ∈ K := by
  unfold pg1Subfield
  rw [Set.mem_insert_iff]
  constructor
  · rintro (hinf | ⟨t, htK, ht_eq⟩)
    · have hv1 : v.1 = 0 := (mem_pInfty_submodule v).mp ((mem_submodule_iff_mk_eq hv).mpr hinf)
      have hv2 : v.2 ≠ 0 := fun hv2 => hv (Prod.ext hv1 hv2)
      refine ⟨(Units.mk0 v.2 hv2)⁻¹, ?_, ?_⟩
      · rw [hv1, mul_zero]; exact K.zero_mem
      · change v.2⁻¹ * v.2 ∈ K
        rw [inv_mul_cancel₀ hv2]; exact K.one_mem
    · have hv_mem : v ∈ (slopeDir t).submodule := (mem_submodule_iff_mk_eq hv).mpr ht_eq.symm
      have hv2 : v.2 = t * v.1 := (mem_slopeDir_submodule t v).mp hv_mem
      have hv1 : v.1 ≠ 0 := fun hv1 => hv (Prod.ext hv1 (by simp [hv2, hv1]))
      refine ⟨(Units.mk0 v.1 hv1)⁻¹, ?_, ?_⟩
      · change v.1⁻¹ * v.1 ∈ K
        rw [inv_mul_cancel₀ hv1]; exact K.one_mem
      · change v.1⁻¹ * v.2 ∈ K
        rw [hv2, mul_comm t v.1, inv_mul_cancel_left₀ hv1]
        exact htK
  · rintro ⟨w, hxK, hyK⟩
    by_cases hx0 : (w : F) * v.1 = 0
    · left
      have hv1 : v.1 = 0 := (mul_eq_zero.mp hx0).resolve_left (Units.ne_zero w)
      exact (mem_submodule_iff_mk_eq hv).mp ((mem_pInfty_submodule v).mpr hv1)
    · right
      refine ⟨((w : F) * v.2) * ((w : F) * v.1)⁻¹, K.mul_mem hyK (K.inv_mem hxK), ?_⟩
      symm
      apply (mem_submodule_iff_mk_eq hv).mp
      rw [mem_slopeDir_submodule]
      have hcalc : ((w : F) * v.2) * ((w : F) * v.1)⁻¹ * v.1 =
          v.2 * (((w : F) * v.1) * ((w : F) * v.1)⁻¹) := by ring
      rw [hcalc, mul_inv_cancel₀ hx0, mul_one]

/-- The `K`-plane `z • (K × K) = {(z * x, z * y) | x ∈ K, y ∈ K} ⊆ F × F`. -/
def baerSet {F : Type*} [Field F] (K : Subfield F) (z : Fˣ) : Set (F × F) :=
  (fun p : F × F => (z : F) • p) '' {p : F × F | p.1 ∈ K ∧ p.2 ∈ K}

theorem zero_mem_baerSet {F : Type*} [Field F] (K : Subfield F) (z : Fˣ) :
    (0 : F × F) ∈ baerSet K z :=
  ⟨0, ⟨K.zero_mem, K.zero_mem⟩, smul_zero (z : F)⟩

theorem ncard_baerSet {F : Type*} [Field F] (K : Subfield F) (z : Fˣ) :
    (baerSet K z).ncard = Nat.card K ^ 2 := by
  have hinj : Function.Injective (fun p : F × F => (z : F) • p) :=
    fun p q heq => by
      have := congrArg (fun r : F × F => (↑z⁻¹ : F) • r) heq
      simpa [smul_smul] using this
  rw [baerSet, Set.ncard_image_of_injective _ hinj]
  have hprod : {p : F × F | p.1 ∈ K ∧ p.2 ∈ K} = (K : Set F) ×ˢ (K : Set F) := rfl
  rw [hprod, Set.ncard_prod, sq]
  rfl

theorem smul_mem_baerSet {F : Type*} [Field F] (K : Subfield F) (z : Fˣ)
    {c : F} (hc : c ∈ K) {v : F × F} (hv : v ∈ baerSet K z) :
    c • v ∈ baerSet K z := by
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hv
  refine ⟨c • p, ⟨K.mul_mem hc hp1, K.mul_mem hc hp2⟩, ?_⟩
  dsimp only
  rw [smul_smul, mul_comm, ← smul_smul]

theorem baerSet_inter_dir_nonempty_iff {F : Type*} [Field F] (K : Subfield F) (z : Fˣ)
    (d : PG1 F) :
    (∃ v ∈ baerSet K z, v ≠ 0 ∧ v ∈ d.submodule) ↔ d ∈ pg1Subfield K := by
  constructor
  · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hv_ne, hv_sub⟩
    have hmk : Projectivization.mk F ((z : F) • p) hv_ne = d :=
      (mem_submodule_iff_mk_eq hv_ne).mp hv_sub
    rw [← hmk, mem_pg1Subfield_iff K hv_ne]
    refine ⟨z⁻¹, ?_, ?_⟩
    · change (↑z⁻¹ : F) * ((z : F) * p.1) ∈ K
      rw [Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (Units.ne_zero z)]
      exact hp1
    · change (↑z⁻¹ : F) * ((z : F) * p.2) ∈ K
      rw [Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (Units.ne_zero z)]
      exact hp2
  · intro hd
    rcases hd with rfl | ⟨t, htK, rfl⟩
    · refine ⟨(0, (z : F)), ⟨(0, 1), ⟨K.zero_mem, K.one_mem⟩, ?_⟩, ?_, ?_⟩
      · ext <;> simp
      · simp [Units.ne_zero z]
      · simp
    · refine ⟨((z : F), (z : F) * t), ⟨(1, t), ⟨K.one_mem, htK⟩, ?_⟩, ?_, ?_⟩
      · ext <;> simp
      · simp [Units.ne_zero z]
      · rw [mem_slopeDir_submodule]; ring

/-- Any `B = linearEquivOfBasis2 e₁ e₂ hdet` with `e₁, e₂ ∈ K × K` preserves `pg1Subfield K`
and every `baerSet K z`. -/
theorem basis2_K_preserves_pg1Subfield_and_baerSet {F : Type*} [Field F] (K : Subfield F)
    {e₁ e₂ : F × F} (he₁ : e₁.1 ∈ K ∧ e₁.2 ∈ K) (he₂ : e₂.1 ∈ K ∧ e₂.2 ∈ K)
    (hdet : det2 e₁ e₂ ≠ 0) :
    pg1Map (linearEquivOfBasis2 e₁ e₂ hdet) '' pg1Subfield K = pg1Subfield K ∧
      ∀ z : Fˣ, (linearEquivOfBasis2 e₁ e₂ hdet) '' baerSet K z = baerSet K z := by
  let B := linearEquivOfBasis2 e₁ e₂ hdet
  have hBK : ∀ p : F × F, p.1 ∈ K ∧ p.2 ∈ K → (B p).1 ∈ K ∧ (B p).2 ∈ K := by
    rintro p ⟨hp1, hp2⟩
    dsimp [B, linearEquivOfBasis2]
    exact ⟨K.add_mem (K.mul_mem hp1 he₁.1) (K.mul_mem hp2 he₂.1),
      K.add_mem (K.mul_mem hp1 he₁.2) (K.mul_mem hp2 he₂.2)⟩
  have hdetK : det2 e₁ e₂ ∈ K :=
    K.sub_mem (K.mul_mem he₁.1 he₂.2) (K.mul_mem he₁.2 he₂.1)
  have hBsymmK : ∀ q : F × F, q.1 ∈ K ∧ q.2 ∈ K → (B.symm q).1 ∈ K ∧ (B.symm q).2 ∈ K := by
    rintro q ⟨hq1, hq2⟩
    dsimp [B, linearEquivOfBasis2]
    exact ⟨K.mul_mem (K.sub_mem (K.mul_mem hq1 he₂.2) (K.mul_mem hq2 he₂.1)) (K.inv_mem hdetK),
      K.mul_mem (K.sub_mem (K.mul_mem he₁.1 hq2) (K.mul_mem he₁.2 hq1)) (K.inv_mem hdetK)⟩
  refine ⟨?_, ?_⟩
  · ext d
    constructor
    · rintro ⟨d₀, hd₀, rfl⟩
      induction d₀ using Projectivization.ind with
      | h v hv =>
        rw [pg1Map_mk]
        obtain ⟨w, hw1, hw2⟩ := (mem_pg1Subfield_iff K hv).mp hd₀
        rw [mem_pg1Subfield_iff K]
        refine ⟨w, ?_⟩
        have hBw : (w : F) • B v = B ((w : F) • v) := (B.map_smul (w : F) v).symm
        have hmem := hBK ((w : F) • v) ⟨hw1, hw2⟩
        rwa [← hBw] at hmem
    · intro hd
      refine ⟨(pg1Map B).symm d, ?_, (pg1Map B).apply_symm_apply d⟩
      induction d using Projectivization.ind with
      | h v hv =>
        change pg1Map B.symm (Projectivization.mk F v hv) ∈ pg1Subfield K
        rw [pg1Map_mk]
        obtain ⟨w, hw1, hw2⟩ := (mem_pg1Subfield_iff K hv).mp hd
        rw [mem_pg1Subfield_iff K]
        refine ⟨w, ?_⟩
        have hBw : (w : F) • B.symm v = B.symm ((w : F) • v) := (B.symm.map_smul (w : F) v).symm
        have hmem := hBsymmK ((w : F) • v) ⟨hw1, hw2⟩
        rwa [← hBw] at hmem
  · intro z
    ext v
    constructor
    · rintro ⟨_, ⟨p, hpK, rfl⟩, rfl⟩
      dsimp only
      rw [B.map_smul]
      exact ⟨B p, hBK p hpK, rfl⟩
    · rintro ⟨q, hqK, rfl⟩
      refine ⟨(z : F) • B.symm q, ⟨B.symm q, hBsymmK q hqK, rfl⟩, ?_⟩
      dsimp only
      rw [B.map_smul, B.apply_symm_apply]

/-- `3`-transitivity of `GL(2, K)` on `pg1Subfield K`. -/
theorem exists_linearEquiv_pg1Subfield_three {F : Type*} [Field F] (K : Subfield F)
    {d₁ d₂ d₃ : PG1 F}
    (hd₁ : d₁ ∈ pg1Subfield K) (hd₂ : d₂ ∈ pg1Subfield K) (hd₃ : d₃ ∈ pg1Subfield K)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃) :
    ∃ B : (F × F) ≃ₗ[F] (F × F),
      pg1Map B (pInfty F) = d₁ ∧
      pg1Map B (pZero F) = d₂ ∧
      pg1Map B (pOne F) = d₃ ∧
      pg1Map B '' pg1Subfield K = pg1Subfield K ∧
      (∀ z : Fˣ, B '' baerSet K z = baerSet K z) := by
  have hex_rep : ∀ d ∈ pg1Subfield K, ∃ (v : F × F) (hv : v ≠ 0),
      v.1 ∈ K ∧ v.2 ∈ K ∧ Projectivization.mk F v hv = d := by
    intro d hd
    induction d using Projectivization.ind with
    | h u hu =>
      obtain ⟨w, hw1, hw2⟩ := (mem_pg1Subfield_iff K hu).mp hd
      have hwu : (w : F) • u ≠ 0 := smul_ne_zero (Units.ne_zero w) hu
      refine ⟨(w : F) • u, hwu, hw1, hw2, ?_⟩
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨w, Units.smul_def w u⟩
  obtain ⟨v₁, hv₁, hv₁1, hv₁2, rfl⟩ := hex_rep d₁ hd₁
  obtain ⟨v₂, hv₂, hv₂1, hv₂2, rfl⟩ := hex_rep d₂ hd₂
  obtain ⟨v₃, hv₃, hv₃1, hv₃2, rfl⟩ := hex_rep d₃ hd₃
  have hdet12 : det2 v₁ v₂ ≠ 0 := mt (mk_eq_mk_iff_det2_eq_zero hv₁ hv₂).mpr h12
  have hdet32 : det2 v₃ v₂ ≠ 0 := mt (mk_eq_mk_iff_det2_eq_zero hv₃ hv₂).mpr h23.symm
  have hdet13 : det2 v₁ v₃ ≠ 0 := mt (mk_eq_mk_iff_det2_eq_zero hv₁ hv₃).mpr h13
  let a : F := det2 v₃ v₂ * (det2 v₁ v₂)⁻¹
  let b : F := det2 v₁ v₃ * (det2 v₁ v₂)⁻¹
  have ha : a ≠ 0 := mul_ne_zero hdet32 (inv_ne_zero hdet12)
  have hb : b ≠ 0 := mul_ne_zero hdet13 (inv_ne_zero hdet12)
  have hdetK : ∀ u w : F × F, u.1 ∈ K → u.2 ∈ K → w.1 ∈ K → w.2 ∈ K → det2 u w ∈ K :=
    fun u w hu1 hu2 hw1 hw2 => K.sub_mem (K.mul_mem hu1 hw2) (K.mul_mem hu2 hw1)
  have haK : a ∈ K := K.mul_mem (hdetK v₃ v₂ hv₃1 hv₃2 hv₂1 hv₂2)
    (K.inv_mem (hdetK v₁ v₂ hv₁1 hv₁2 hv₂1 hv₂2))
  have hbK : b ∈ K := K.mul_mem (hdetK v₁ v₃ hv₁1 hv₁2 hv₃1 hv₃2)
    (K.inv_mem (hdetK v₁ v₂ hv₁1 hv₁2 hv₂1 hv₂2))
  let e₁ : F × F := b • v₂
  let e₂ : F × F := a • v₁
  have he₁K : e₁.1 ∈ K ∧ e₁.2 ∈ K := ⟨K.mul_mem hbK hv₂1, K.mul_mem hbK hv₂2⟩
  have he₂K : e₂.1 ∈ K ∧ e₂.2 ∈ K := ⟨K.mul_mem haK hv₁1, K.mul_mem haK hv₁2⟩
  have hsum : e₁ + e₂ = v₃ := by
    ext <;> dsimp [e₁, e₂, a, b]
    · have h : det2 v₁ v₃ * (det2 v₁ v₂)⁻¹ * v₂.1 + det2 v₃ v₂ * (det2 v₁ v₂)⁻¹ * v₁.1 =
          (v₃.1 * det2 v₁ v₂) * (det2 v₁ v₂)⁻¹ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet12]
    · have h : det2 v₁ v₃ * (det2 v₁ v₂)⁻¹ * v₂.2 + det2 v₃ v₂ * (det2 v₁ v₂)⁻¹ * v₁.2 =
          (v₃.2 * det2 v₁ v₂) * (det2 v₁ v₂)⁻¹ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet12]
  have hdet_e : det2 e₁ e₂ ≠ 0 := by
    have heq : det2 e₁ e₂ = -(a * b * det2 v₁ v₂) := by dsimp [e₁, e₂, det2]; ring
    rw [heq, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero ha hb) hdet12
  let B := linearEquivOfBasis2 e₁ e₂ hdet_e
  obtain ⟨hB_pg1, hB_baer⟩ := basis2_K_preserves_pg1Subfield_and_baerSet K he₁K he₂K hdet_e
  refine ⟨B, ?_, ?_, ?_, hB_pg1, hB_baer⟩
  · change pg1Map B (Projectivization.mk F (0, 1) (by simp)) = _
    rw [pg1Map_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 a ha, ?_⟩
    rw [Units.smul_def]
    change (a * v₁.1, a * v₁.2) = (0 * e₁.1 + 1 * e₂.1, 0 * e₁.2 + 1 * e₂.2)
    simp [e₂]
  · change pg1Map B (Projectivization.mk F (1, 0) (by simp)) = _
    rw [pg1Map_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 b hb, ?_⟩
    rw [Units.smul_def]
    change (b * v₂.1, b * v₂.2) = (1 * e₁.1 + 0 * e₂.1, 1 * e₁.2 + 0 * e₂.2)
    simp [e₁]
  · change pg1Map B (Projectivization.mk F (1, 1) (by simp)) = _
    rw [pg1Map_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    have hB11 : B (1, 1) = e₁ + e₂ := by
      change (1 * e₁.1 + 1 * e₂.1, 1 * e₁.2 + 1 * e₂.2) = e₁ + e₂
      ext <;> simp
    rw [hB11, hsum, one_smul]

/-- Any two Baer sublines `pg1Map L₁ '' pg1Subfield K` and `pg1Map L₂ '' pg1Subfield K`
sharing at least `3` points are equal! -/
theorem baer_subline_eq_of_three_inter {F : Type*} [Field F] (K : Subfield F)
    (L₁ L₂ : (F × F) ≃ₗ[F] (F × F))
    (h3 : 3 ≤ (pg1Map L₁ '' pg1Subfield K ∩ pg1Map L₂ '' pg1Subfield K).ncard) :
    pg1Map L₁ '' pg1Subfield K = pg1Map L₂ '' pg1Subfield K := by
  classical
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq h3
  obtain ⟨d₁, d₂, d₃, h12, h13, h23, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
  have hd₁ : d₁ ∈ pg1Map L₁ '' pg1Subfield K ∩ pg1Map L₂ '' pg1Subfield K :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₂ : d₂ ∈ pg1Map L₁ '' pg1Subfield K ∩ pg1Map L₂ '' pg1Subfield K :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₃ : d₃ ∈ pg1Map L₁ '' pg1Subfield K ∩ pg1Map L₂ '' pg1Subfield K :=
    hS₃_sub (by rw [hS₃_eq]; simp)
  have hpre : ∀ (L : (F × F) ≃ₗ[F] (F × F)) {d : PG1 F},
      d ∈ pg1Map L '' pg1Subfield K → (pg1Map L).symm d ∈ pg1Subfield K := by
    intro L d ⟨x, hx, heq⟩
    subst heq
    rwa [(pg1Map L).symm_apply_apply]
  obtain ⟨B₁, hB1_inf, hB1_0, hB1_1, hB1_im, _⟩ :=
    exists_linearEquiv_pg1Subfield_three K
      (hpre L₁ hd₁.1) (hpre L₁ hd₂.1) (hpre L₁ hd₃.1)
      ((pg1Map L₁).symm.injective.ne h12)
      ((pg1Map L₁).symm.injective.ne h13)
      ((pg1Map L₁).symm.injective.ne h23)
  obtain ⟨B₂, hB2_inf, hB2_0, hB2_1, hB2_im, _⟩ :=
    exists_linearEquiv_pg1Subfield_three K
      (hpre L₂ hd₁.2) (hpre L₂ hd₂.2) (hpre L₂ hd₃.2)
      ((pg1Map L₂).symm.injective.ne h12)
      ((pg1Map L₂).symm.injective.ne h13)
      ((pg1Map L₂).symm.injective.ne h23)
  let N₁ : (F × F) ≃ₗ[F] (F × F) := B₁.trans L₁
  let N₂ : (F × F) ≃ₗ[F] (F × F) := B₂.trans L₂
  let A : (F × F) ≃ₗ[F] (F × F) := N₂.trans N₁.symm
  have hpg1_comp : ∀ (U V : (F × F) ≃ₗ[F] (F × F)) (d : PG1 F),
      pg1Map (U.trans V) d = pg1Map V (pg1Map U d) := fun U V d => by
    induction d using Projectivization.ind with | h v hv => simp [pg1Map_mk]
  have hN1_pts :
      pg1Map N₁ (pInfty F) = d₁ ∧ pg1Map N₁ (pZero F) = d₂ ∧ pg1Map N₁ (pOne F) = d₃ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpg1_comp, hB1_inf, (pg1Map L₁).apply_symm_apply]
    · rw [hpg1_comp, hB1_0, (pg1Map L₁).apply_symm_apply]
    · rw [hpg1_comp, hB1_1, (pg1Map L₁).apply_symm_apply]
  have hN2_pts :
      pg1Map N₂ (pInfty F) = d₁ ∧ pg1Map N₂ (pZero F) = d₂ ∧ pg1Map N₂ (pOne F) = d₃ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpg1_comp, hB2_inf, (pg1Map L₂).apply_symm_apply]
    · rw [hpg1_comp, hB2_0, (pg1Map L₂).apply_symm_apply]
    · rw [hpg1_comp, hB2_1, (pg1Map L₂).apply_symm_apply]
  have hA_fix : pg1Map A (pInfty F) = pInfty F ∧ pg1Map A (pZero F) = pZero F ∧
      pg1Map A (pOne F) = pOne F := by
    have hsymm_eq : ∀ d, pg1Map N₁.symm d = (pg1Map N₁).symm d := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hpg1_comp, hN2_pts.1, hsymm_eq, ← hN1_pts.1, (pg1Map N₁).symm_apply_apply]
    · rw [hpg1_comp, hN2_pts.2.1, hsymm_eq, ← hN1_pts.2.1, (pg1Map N₁).symm_apply_apply]
    · rw [hpg1_comp, hN2_pts.2.2, hsymm_eq, ← hN1_pts.2.2, (pg1Map N₁).symm_apply_apply]
  obtain ⟨uA, huA⟩ := addEquiv_stabilizing_three_lines A.toAddEquiv
    (fun x => by
      by_cases hx : x = 0
      · subst hx; change (A 0).2 = 0; rw [A.map_zero]; rfl
      · have hne : A (x, 0) ≠ 0 := fun hz =>
          hx (congrArg Prod.fst (A.injective (hz.trans A.map_zero.symm)))
        have hmk : Projectivization.mk F (A (x, 0)) hne = pZero F := by
          have : Projectivization.mk F (x, 0) (by simp [hx]) = pZero F := by
            change Projectivization.mk F (x, 0) (by simp [hx]) =
              Projectivization.mk F (1, 0) (by simp)
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 x hx, by rw [Units.smul_def]; ext <;> simp⟩
          rw [← hA_fix.2.1, ← this, pg1Map_mk]
        exact (mem_pZero_submodule _).mp ((mem_submodule_iff_mk_eq hne).mpr hmk))
    (fun y => by
      by_cases hy : y = 0
      · subst hy; change (A 0).1 = 0; rw [A.map_zero]; rfl
      · have hne : A (0, y) ≠ 0 := fun hz =>
          hy (congrArg Prod.snd (A.injective (hz.trans A.map_zero.symm)))
        have hmk : Projectivization.mk F (A (0, y)) hne = pInfty F := by
          have : Projectivization.mk F (0, y) (by simp [hy]) = pInfty F := by
            change Projectivization.mk F (0, y) (by simp [hy]) =
              Projectivization.mk F (0, 1) (by simp)
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 y hy, by rw [Units.smul_def]; ext <;> simp⟩
          rw [← hA_fix.1, ← this, pg1Map_mk]
        exact (mem_pInfty_submodule _).mp ((mem_submodule_iff_mk_eq hne).mpr hmk))
    (fun w => by
      by_cases hw : w = 0
      · subst hw; change (A 0).1 = (A 0).2; rw [A.map_zero]; rfl
      · have hne : A (w, w) ≠ 0 := fun hz =>
          hw (congrArg Prod.fst (A.injective (hz.trans A.map_zero.symm)))
        have hmk : Projectivization.mk F (A (w, w)) hne = pOne F := by
          have : Projectivization.mk F (w, w) (by simp [hw]) = pOne F := by
            change Projectivization.mk F (w, w) (by simp [hw]) =
              Projectivization.mk F (1, 1) (by simp)
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 w hw, by rw [Units.smul_def]; ext <;> simp⟩
          rw [← hA_fix.2.2, ← this, pg1Map_mk]
        exact (mem_pOne_submodule _).mp ((mem_submodule_iff_mk_eq hne).mpr hmk))
  have huA' : ∀ x y : F, A (x, y) = (uA x, uA y) := huA
  have hA_scalar : ∀ p : F × F, A p = (uA 1) • p := by
    intro p
    have hlin : ∀ x : F, uA x = x * uA 1 := fun x => by
      have h1 := congrArg Prod.fst (A.map_smul x (1, 0))
      change (A (x * 1, x * 0)).1 = x * (A (1, 0)).1 at h1
      rw [mul_one, mul_zero, huA', huA'] at h1
      exact h1
    change A (p.1, p.2) = _
    rw [huA', hlin p.1, hlin p.2]
    ext <;> dsimp <;> ring
  have huA1_ne : uA 1 ≠ 0 := fun hz => one_ne_zero (uA.injective (hz.trans uA.map_zero.symm))
  have hpg1A_id : ∀ d : PG1 F, pg1Map A d = d := fun d => by
    induction d using Projectivization.ind with
    | h v hv =>
      rw [pg1Map_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (uA 1) huA1_ne, ?_⟩
      rw [Units.smul_def]
      exact (hA_scalar v).symm
  have hN_eq : ∀ d : PG1 F, pg1Map N₂ d = pg1Map N₁ d := fun d => by
    have h1 := hpg1A_id d
    change pg1Map (N₂.trans N₁.symm) d = d at h1
    rw [hpg1_comp] at h1
    have h2 : (pg1Map N₁).symm (pg1Map N₂ d) = d := h1
    calc pg1Map N₂ d = pg1Map N₁ ((pg1Map N₁).symm (pg1Map N₂ d)) :=
          ((pg1Map N₁).apply_symm_apply _).symm
      _ = pg1Map N₁ d := congrArg (pg1Map N₁) h2
  calc pg1Map L₁ '' pg1Subfield K
      = pg1Map L₁ '' (pg1Map B₁ '' pg1Subfield K) := by rw [hB1_im]
    _ = pg1Map N₁ '' pg1Subfield K := by
          rw [Set.image_image]; exact Set.image_congr fun d _ => (hpg1_comp B₁ L₁ d).symm
    _ = pg1Map N₂ '' pg1Subfield K := Set.image_congr fun d _ => (hN_eq d).symm
    _ = pg1Map L₂ '' (pg1Map B₂ '' pg1Subfield K) := by
          rw [Set.image_image]; exact Set.image_congr fun d _ => hpg1_comp B₂ L₂ d
    _ = pg1Map L₂ '' pg1Subfield K := by rw [hB2_im]

/-- **Elementary Regulus Lemma**: if `U : Submodule K (F × F)` has cardinality `Nat.card K ^ 2`
and meets `pInfty F`, `pZero F`, and `pOne F` nontrivially, then `(U : Set (F × F)) = baerSet K z`
for some `z : Fˣ`. -/
theorem subspace_eq_baerSet_of_meets_std_three {F : Type*} [Field F] [Finite F]
    (K : Subfield F) (U : Submodule K (F × F))
    (hcard : (U : Set (F × F)).ncard = Nat.card K ^ 2)
    (hinf : ∃ v ∈ U, v ≠ 0 ∧ v ∈ (pInfty F).submodule)
    (h0 : ∃ v ∈ U, v ≠ 0 ∧ v ∈ (pZero F).submodule)
    (h1 : ∃ v ∈ U, v ≠ 0 ∧ v ∈ (pOne F).submodule) :
    ∃ z : Fˣ, (U : Set (F × F)) = baerSet K z := by
  classical
  obtain ⟨v_inf, hv_inf_U, hv_inf_ne, hv_inf_sub⟩ := hinf
  obtain ⟨v_0, hv_0_U, hv_0_ne, hv_0_sub⟩ := h0
  obtain ⟨v_1, hv_1_U, hv_1_ne, hv_1_sub⟩ := h1
  have hv_inf1 : v_inf.1 = 0 := (mem_pInfty_submodule v_inf).mp hv_inf_sub
  have hb_ne : v_inf.2 ≠ 0 := fun h2 => hv_inf_ne (Prod.ext hv_inf1 h2)
  have hv_02 : v_0.2 = 0 := (mem_pZero_submodule v_0).mp hv_0_sub
  have ha_ne : v_0.1 ≠ 0 := fun h1' => hv_0_ne (Prod.ext h1' hv_02)
  have hv_1_eq : v_1.1 = v_1.2 := (mem_pOne_submodule v_1).mp hv_1_sub
  have hz_ne : v_1.1 ≠ 0 := fun hz0 => hv_1_ne (Prod.ext hz0 (hv_1_eq.symm.trans hz0))
  set a := v_0.1
  set b := v_inf.2
  set z := v_1.1
  have ha0_U : (a, (0 : F)) ∈ U := by
    have : v_0 = (a, 0) := Prod.ext rfl hv_02
    rwa [← this]
  have h0b_U : ((0 : F), b) ∈ U := by
    have : v_inf = (0, b) := Prod.ext hv_inf1 rfl
    rwa [← this]
  let rectSet : Set (F × F) :=
    (fun p : F × F => (p.1 * a, p.2 * b)) '' {p : F × F | p.1 ∈ K ∧ p.2 ∈ K}
  have hrect_sub : rectSet ⊆ (U : Set (F × F)) := by
    rintro _ ⟨⟨x, y⟩, ⟨hxK, hyK⟩, rfl⟩
    dsimp only
    have hlin : (x * a, y * b) = (⟨x, hxK⟩ : K) • (a, (0 : F)) + (⟨y, hyK⟩ : K) • ((0 : F), b) := by
      ext
      · change x * a = x * a + y * 0; ring
      · change y * b = x * 0 + y * b; ring
    rw [hlin]
    exact U.add_mem (U.smul_mem _ ha0_U) (U.smul_mem _ h0b_U)
  have hrect_inj : Function.Injective (fun p : F × F => (p.1 * a, p.2 * b)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    exact Prod.ext (mul_right_cancel₀ ha_ne (congrArg Prod.fst heq))
      (mul_right_cancel₀ hb_ne (congrArg Prod.snd heq))
  have hrect_card : rectSet.ncard = Nat.card K ^ 2 := by
    rw [Set.ncard_image_of_injective _ hrect_inj]
    have hprod : {p : F × F | p.1 ∈ K ∧ p.2 ∈ K} = (K : Set F) ×ˢ (K : Set F) := rfl
    rw [hprod, Set.ncard_prod, sq]; rfl
  have hU_eq_rect : (U : Set (F × F)) = rectSet :=
    (Set.eq_of_subset_of_ncard_le hrect_sub (hcard ▸ hrect_card ▸ le_rfl)).symm
  have hzz_mem : (z, z) ∈ rectSet := by
    rw [← hU_eq_rect]
    have : v_1 = (z, z) := Prod.ext rfl hv_1_eq.symm
    rwa [← this]
  obtain ⟨⟨lam, mu⟩, ⟨hlamK, hmuK⟩, hzz_eq⟩ := hzz_mem
  have hlam_eq : lam * a = z := congrArg Prod.fst hzz_eq
  have hmu_eq : mu * b = z := congrArg Prod.snd hzz_eq
  have hlam_ne : lam ≠ 0 := fun h0' => hz_ne (by rw [← hlam_eq, h0', zero_mul])
  have hmu_ne : mu ≠ 0 := fun h0' => hz_ne (by rw [← hmu_eq, h0', zero_mul])
  let zu : Fˣ := Units.mk0 z hz_ne
  refine ⟨zu, Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)⟩
  · rw [hU_eq_rect]
    rintro _ ⟨⟨x, y⟩, ⟨hxK, hyK⟩, rfl⟩
    refine ⟨(x * lam⁻¹, y * mu⁻¹),
      ⟨K.mul_mem hxK (K.inv_mem hlamK), K.mul_mem hyK (K.inv_mem hmuK)⟩, ?_⟩
    ext
    · change z * (x * lam⁻¹) = x * a
      rw [← hlam_eq]; calc (lam * a) * (x * lam⁻¹) = x * a * (lam * lam⁻¹) := by ring
        _ = x * a := by rw [mul_inv_cancel₀ hlam_ne, mul_one]
    · change z * (y * mu⁻¹) = y * b
      rw [← hmu_eq]; calc (mu * b) * (y * mu⁻¹) = y * b * (mu * mu⁻¹) := by ring
        _ = y * b := by rw [mul_inv_cancel₀ hmu_ne, mul_one]
  · rw [ncard_baerSet, hcard]

/-- Corollary: if `U : Submodule K (F × F)` of size `Nat.card K ^ 2` meets any 3 distinct
directions in `pg1Subfield K`, then `(U : Set (F × F)) = baerSet K z` for some `z : Fˣ`. -/
theorem subspace_eq_baerSet_of_meets_pg1Subfield_three {F : Type*} [Field F] [Finite F]
    (K : Subfield F) (U : Submodule K (F × F))
    (hcard : (U : Set (F × F)).ncard = Nat.card K ^ 2)
    {d₁ d₂ d₃ : PG1 F}
    (hd₁ : d₁ ∈ pg1Subfield K) (hd₂ : d₂ ∈ pg1Subfield K) (hd₃ : d₃ ∈ pg1Subfield K)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (hm₁ : ∃ v ∈ U, v ≠ 0 ∧ v ∈ d₁.submodule)
    (hm₂ : ∃ v ∈ U, v ≠ 0 ∧ v ∈ d₂.submodule)
    (hm₃ : ∃ v ∈ U, v ≠ 0 ∧ v ∈ d₃.submodule) :
    ∃ z : Fˣ, (U : Set (F × F)) = baerSet K z := by
  obtain ⟨B, hB1, hB0, hB11, _, hB_baer⟩ :=
    exists_linearEquiv_pg1Subfield_three K hd₁ hd₂ hd₃ h12 h13 h23
  let B_K : (F × F) ≃ₗ[K] (F × F) := B.restrictScalars K
  let U' : Submodule K (F × F) := U.map B_K.symm.toLinearMap
  have hU'_set : (U' : Set (F × F)) = B.symm '' (U : Set (F × F)) := rfl
  have hU'_card : (U' : Set (F × F)).ncard = Nat.card K ^ 2 := by
    rw [hU'_set, Set.ncard_image_of_injective _ B.symm.injective, hcard]
  have hmeet : ∀ {d₀ d : PG1 F}, pg1Map B d₀ = d → (∃ v ∈ U, v ≠ 0 ∧ v ∈ d.submodule) →
      ∃ w ∈ U', w ≠ 0 ∧ w ∈ d₀.submodule := by
    rintro d₀ d hBd ⟨v, hvU, hv0, hvd⟩
    refine ⟨B.symm v, ⟨v, hvU, rfl⟩,
      fun hz => hv0 (B.symm.injective (hz.trans B.symm.map_zero.symm)), ?_⟩
    have hmem : B.symm v ∈ ((pg1Map B.symm d).submodule : Set (F × F)) := by
      rw [← linearEquiv_image_dir_submodule B.symm d]
      exact ⟨v, hvd, rfl⟩
    have hsymm : pg1Map B.symm d = d₀ := by
      rw [← hBd]
      induction d₀ using Projectivization.ind with | h u hu => simp [pg1Map_mk]
    rwa [hsymm] at hmem
  obtain ⟨z, hz_eq⟩ := subspace_eq_baerSet_of_meets_std_three K U' hU'_card
    (hmeet hB1 hm₁) (hmeet hB0 hm₂) (hmeet hB11 hm₃)
  refine ⟨z, ?_⟩
  have him : B '' (U' : Set (F × F)) = B '' baerSet K z := congrArg (fun S => B '' S) hz_eq
  rw [hU'_set, ← Set.image_comp] at him
  have hcomp : (B : F × F → F × F) ∘ B.symm = id := funext B.apply_symm_apply
  rw [hcomp, Set.image_id, hB_baer z] at him
  exact him

theorem baerSet_eq_iff {F : Type*} [Field F] (K : Subfield F) (z₁ z₂ : Fˣ) :
    baerSet K z₁ = baerSet K z₂ ↔ (z₁ : F) * (z₂ : F)⁻¹ ∈ K := by
  constructor
  · intro heq
    have hmem : ((z₁ : F), (0 : F)) ∈ baerSet K z₂ := by
      rw [← heq]
      exact ⟨(1, 0), ⟨K.one_mem, K.zero_mem⟩, by ext <;> simp⟩
    obtain ⟨⟨x, _⟩, ⟨hxK, _⟩, hp_eq⟩ := hmem
    have hx : (z₂ : F) * x = (z₁ : F) := congrArg Prod.fst hp_eq
    have hx' : x = (z₁ : F) * (z₂ : F)⁻¹ := by
      rw [← hx, mul_comm (z₂ : F) x, mul_inv_cancel_right₀ (Units.ne_zero z₂)]
    exact hx' ▸ hxK
  · intro hmem
    have hsub : ∀ {a b : Fˣ}, (a : F) * (b : F)⁻¹ ∈ K → baerSet K a ⊆ baerSet K b := by
      intro a b hab v ⟨⟨x, y⟩, ⟨hxK, hyK⟩, hv_eq⟩
      subst hv_eq
      refine ⟨(((a : F) * (b : F)⁻¹) * x, ((a : F) * (b : F)⁻¹) * y),
        ⟨K.mul_mem hab hxK, K.mul_mem hab hyK⟩, ?_⟩
      ext <;> change (b : F) * (((a : F) * (b : F)⁻¹) * _) = (a : F) * _
      · calc (b : F) * (((a : F) * (b : F)⁻¹) * x)
            = (a : F) * x * ((b : F) * (b : F)⁻¹) := by ring
          _ = (a : F) * x := by rw [mul_inv_cancel₀ (Units.ne_zero b), mul_one]
      · calc (b : F) * (((a : F) * (b : F)⁻¹) * y)
            = (a : F) * y * ((b : F) * (b : F)⁻¹) := by ring
          _ = (a : F) * y := by rw [mul_inv_cancel₀ (Units.ne_zero b), mul_one]
    have hinv : (z₂ : F) * (z₁ : F)⁻¹ ∈ K := by
      have : (z₂ : F) * (z₁ : F)⁻¹ = ((z₁ : F) * (z₂ : F)⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [this]
      exact K.inv_mem hmem
    exact Set.Subset.antisymm (hsub hmem) (hsub hinv)

/-- In a quadratic extension `Fintype.card F = (Nat.card K) ^ 2`, `{baerSet K z | z : Fˣ}` has
at most `Nat.card K + 1` elements. -/
theorem ncard_range_baerSet_le {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    (hq : Fintype.card F = Nat.card K ^ 2) :
    (Set.range (baerSet K)).ncard ≤ Nat.card K + 1 := by
  classical
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  let R_fin : Finset (Set (F × F)) := (Set.range (baerSet K)).toFinset
  have hcard_R : (Set.range (baerSet K)).ncard = R_fin.card := Set.ncard_eq_toFinset_card' _
  rw [hcard_R]
  let fiber : Set (F × F) → Finset Fˣ :=
    fun S => Finset.univ.filter (fun z : Fˣ => baerSet K z = S)
  have hfib_card : ∀ S ∈ R_fin, s - 1 ≤ (fiber S).card := by
    intro S hS
    rw [Set.mem_toFinset] at hS
    obtain ⟨z₀, rfl⟩ := hS
    let K_units : Finset F := (Finset.univ.filter (fun x : F => x ∈ K)).erase 0
    have hK_card : K_units.card = s - 1 := by
      have h0mem : (0 : F) ∈ Finset.univ.filter (fun x : F => x ∈ K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, K.zero_mem⟩
      have hfil : (Finset.univ.filter (fun x : F => x ∈ K)).card = s := by
        dsimp [s]
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
      have := Finset.card_erase_add_one h0mem
      dsimp [K_units]
      omega
    let emb : {x : F // x ∈ K_units} → Fˣ := fun x =>
      Units.mk0 ((z₀ : F) * x.val)
        (mul_ne_zero (Units.ne_zero z₀) (Finset.ne_of_mem_erase x.property))
    have hinj : Function.Injective emb := by
      intro x₁ x₂ heq
      apply Subtype.ext
      exact mul_left_cancel₀ (Units.ne_zero z₀) (congrArg Units.val heq)
    have himg_sub : Finset.univ.image emb ⊆ fiber (baerSet K z₀) := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨x, _, rfl⟩ := hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (baerSet_eq_iff K _ z₀).mpr ?_⟩
      change ((z₀ : F) * x.val) * (z₀ : F)⁻¹ ∈ K
      have : ((z₀ : F) * x.val) * (z₀ : F)⁻¹ = x.val * ((z₀ : F) * (z₀ : F)⁻¹) := by ring
      rw [this, mul_inv_cancel₀ (Units.ne_zero z₀), mul_one]
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase x.property)).2
    calc s - 1 = K_units.card := hK_card.symm
      _ = Fintype.card {x : F // x ∈ K_units} := (Fintype.card_coe K_units).symm
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (fiber (baerSet K z₀)).card := Finset.card_le_card himg_sub
  have hdisj : (R_fin : Set (Set (F × F))).PairwiseDisjoint fiber := by
    intro S₁ _ S₂ _ hne
    change Disjoint (fiber S₁) (fiber S₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_filter] at hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have hsum_le : ∑ S ∈ R_fin, (fiber S).card ≤ Fintype.card Fˣ := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hlow : R_fin.card * (s - 1) ≤ ∑ S ∈ R_fin, (fiber S).card := by
    calc R_fin.card * (s - 1) = ∑ _ ∈ R_fin, (s - 1) := by simp
      _ ≤ ∑ S ∈ R_fin, (fiber S).card := Finset.sum_le_sum hfib_card
  have hunits : Fintype.card Fˣ = (s + 1) * (s - 1) := by
    rw [Fintype.card_units, hq]
    have hsq := Nat.sq_sub_sq s 1
    rw [one_pow] at hsq
    omega
  have hmul_le : R_fin.card * (s - 1) ≤ (s + 1) * (s - 1) :=
    hlow.trans (hsum_le.trans (le_of_eq hunits))
  exact (Nat.mul_le_mul_right_iff (by omega : 0 < s - 1)).mp hmul_le

end BaerSublinesAndReguli

section ThreeBaerPlanesStabilizer

/-- Coordinate identification `((K × K) × (K × K)) ≃+ (F × F)` sending
`((x₁, y₁), (x₂, y₂)) ↦ (e₁ * x₁ + e₂ * x₂, e₁ * y₁ + e₂ * y₂)` whenever `Fintype.card F = s ^ 2`
and `(e₂ : F) * (e₁ : F)⁻¹ ∉ K`. -/
noncomputable def baerCoordEquiv {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    (hq : Fintype.card F = Nat.card K ^ 2)
    (e₁ e₂ : Fˣ) (hnotK : (e₂ : F) * (e₁ : F)⁻¹ ∉ K) :
    ((K × K) × (K × K)) ≃+ (F × F) := by
  let _ : Fintype K := Fintype.ofFinite K
  let φ : ((K × K) × (K × K)) →+ (F × F) :=
    { toFun := fun p =>
        ((e₁ : F) * (p.1.1 : F) + (e₂ : F) * (p.2.1 : F),
         (e₁ : F) * (p.1.2 : F) + (e₂ : F) * (p.2.2 : F))
      map_zero' := by simp
      map_add' := fun p q => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Subfield.coe_add] <;> ring }
  have hlin_ind : ∀ a b : K, (e₁ : F) * (a : F) + (e₂ : F) * (b : F) = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb0 : (b : F) = 0
    · have hb_eq : b = 0 := Subtype.ext hb0
      rw [hb0, mul_zero, add_zero] at hab
      have ha0 : (a : F) = 0 := (mul_eq_zero.mp hab).resolve_left (Units.ne_zero e₁)
      exact ⟨Subtype.ext ha0, hb_eq⟩
    · exfalso
      have hrat : (e₂ : F) * (e₁ : F)⁻¹ = -((a : F) * (b : F)⁻¹) := by
        have h1 : (e₂ : F) * (b : F) = -((e₁ : F) * (a : F)) := eq_neg_of_add_eq_zero_right hab
        calc (e₂ : F) * (e₁ : F)⁻¹
            = ((e₂ : F) * (b : F)) * (b : F)⁻¹ * (e₁ : F)⁻¹ := by
                rw [mul_inv_cancel_right₀ hb0]
          _ = -((e₁ : F) * (a : F)) * (b : F)⁻¹ * (e₁ : F)⁻¹ := by rw [h1]
          _ = -((a : F) * (b : F)⁻¹ * ((e₁ : F) * (e₁ : F)⁻¹)) := by ring
          _ = -((a : F) * (b : F)⁻¹) := by rw [mul_inv_cancel₀ (Units.ne_zero e₁), mul_one]
      exact hnotK (hrat ▸ K.neg_mem (K.mul_mem a.property (K.inv_mem b.property)))
  have hinj : Function.Injective φ := by
    rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ heq
    have h1 : (e₁ : F) * ((x₁ - x₁' : K) : F) + (e₂ : F) * ((x₂ - x₂' : K) : F) = 0 := by
      have hf := congrArg Prod.fst heq
      dsimp [φ] at hf
      push_cast
      linear_combination hf
    have h2 : (e₁ : F) * ((y₁ - y₁' : K) : F) + (e₂ : F) * ((y₂ - y₂' : K) : F) = 0 := by
      have hs := congrArg Prod.snd heq
      dsimp [φ] at hs
      push_cast
      linear_combination hs
    obtain ⟨hx1, hx2⟩ := hlin_ind _ _ h1
    obtain ⟨hy1, hy2⟩ := hlin_ind _ _ h2
    exact Prod.ext (Prod.ext (sub_eq_zero.mp hx1) (sub_eq_zero.mp hy1))
      (Prod.ext (sub_eq_zero.mp hx2) (sub_eq_zero.mp hy2))
  have hcard_eq : Fintype.card ((K × K) × (K × K)) = Fintype.card (F × F) := by
    have hcK : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hq, hcK]
    ring
  exact AddEquiv.ofBijective φ
    ⟨hinj, (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩ |>.2⟩

@[simp]
theorem baerCoordEquiv_apply {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    (hq : Fintype.card F = Nat.card K ^ 2)
    (e₁ e₂ : Fˣ) (hnotK : (e₂ : F) * (e₁ : F)⁻¹ ∉ K)
    (w₁ w₂ : K × K) :
    baerCoordEquiv K hq e₁ e₂ hnotK (w₁, w₂) =
      ((e₁ : F) * (w₁.1 : F) + (e₂ : F) * (w₂.1 : F),
       (e₁ : F) * (w₁.2 : F) + (e₂ : F) * (w₂.2 : F)) :=
  rfl

/-- Any additive equivalence `T : (F × F) ≃+ (F × F)` stabilizing `baerSet K e₁`,
`baerSet K e₂`, and `baerSet K e₁₂` (`(e₁₂ : F) = (e₁ : F) + (e₂ : F)`) acts diagonally as
`(w₁, w₂) ↦ (u w₁, u w₂)` in `baerCoordEquiv` coordinates; if `u` is `K`-linear, then `T` is given
by a `2 × 2` matrix over `K`. -/
theorem baerCoord_stabilizing_three {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    (hq : Fintype.card F = Nat.card K ^ 2)
    (e₁ e₂ e₁₂ : Fˣ) (hnotK : (e₂ : F) * (e₁ : F)⁻¹ ∉ K)
    (he₁₂ : (e₁₂ : F) = (e₁ : F) + (e₂ : F))
    (T : (F × F) ≃+ (F × F))
    (hT1 : ∀ v ∈ baerSet K e₁, T v ∈ baerSet K e₁)
    (hT2 : ∀ v ∈ baerSet K e₂, T v ∈ baerSet K e₂)
    (hT12 : ∀ v ∈ baerSet K e₁₂, T v ∈ baerSet K e₁₂) :
    ∃ u : (K × K) ≃+ (K × K),
      (∀ w₁ w₂ : K × K,
        (baerCoordEquiv K hq e₁ e₂ hnotK).symm
          (T (baerCoordEquiv K hq e₁ e₂ hnotK (w₁, w₂))) = (u w₁, u w₂)) ∧
      ((∀ (c : K) (w : K × K), u ((c * w.1, c * w.2)) = (c * (u w).1, c * (u w).2)) →
        ∃ a ∈ K, ∃ b ∈ K, ∃ c₁ ∈ K, ∃ d₁ ∈ K,
          ∀ p : F × F, T p = (a * p.1 + b * p.2, c₁ * p.1 + d₁ * p.2)) := by
  let Ψ := baerCoordEquiv K hq e₁ e₂ hnotK
  let f : ((K × K) × (K × K)) ≃+ ((K × K) × (K × K)) := Ψ.trans (T.trans Ψ.symm)
  have hΨ_1 : ∀ q : (K × K) × (K × K), Ψ q ∈ baerSet K e₁ ↔ q.2 = 0 := by
    intro ⟨w₁, w₂⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxK, hyK⟩, heq⟩
      have heq' : Ψ (w₁, w₂) = Ψ ((⟨x, hxK⟩, ⟨y, hyK⟩), (0, 0)) := by
        rw [← heq]; ext <;> simp [Ψ]
      exact (congrArg Prod.snd (Ψ.injective heq'))
    · intro h0
      dsimp only at h0
      rw [h0]
      refine ⟨(w₁.1, w₁.2), ⟨w₁.1.property, w₁.2.property⟩, ?_⟩
      ext <;> simp [Ψ]
  have hΨ_2 : ∀ q : (K × K) × (K × K), Ψ q ∈ baerSet K e₂ ↔ q.1 = 0 := by
    intro ⟨w₁, w₂⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxK, hyK⟩, heq⟩
      have heq' : Ψ (w₁, w₂) = Ψ ((0, 0), (⟨x, hxK⟩, ⟨y, hyK⟩)) := by
        rw [← heq]; ext <;> simp [Ψ]
      exact (congrArg Prod.fst (Ψ.injective heq'))
    · intro h0
      dsimp only at h0
      rw [h0]
      refine ⟨(w₂.1, w₂.2), ⟨w₂.1.property, w₂.2.property⟩, ?_⟩
      ext <;> simp [Ψ]
  have hΨ_12 : ∀ q : (K × K) × (K × K), Ψ q ∈ baerSet K e₁₂ ↔ q.1 = q.2 := by
    intro ⟨w₁, w₂⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxK, hyK⟩, heq⟩
      have heq' : Ψ (w₁, w₂) = Ψ ((⟨x, hxK⟩, ⟨y, hyK⟩), (⟨x, hxK⟩, ⟨y, hyK⟩)) := by
        rw [← heq]
        ext <;> dsimp [Ψ] <;> rw [he₁₂] <;> ring
      have hinj := Ψ.injective heq'
      exact (congrArg Prod.fst hinj).trans (congrArg Prod.snd hinj).symm
    · intro hdiag
      dsimp only at hdiag
      rw [hdiag]
      refine ⟨(w₂.1, w₂.2), ⟨w₂.1.property, w₂.2.property⟩, ?_⟩
      ext <;> dsimp [Ψ] <;> rw [he₁₂] <;> ring
  obtain ⟨u, hu⟩ := addEquiv_stabilizing_three_lines f
    (fun w => (hΨ_1 (f (w, 0))).mp (by
      change Ψ (Ψ.symm (T (Ψ (w, 0)))) ∈ baerSet K e₁
      rw [Ψ.apply_symm_apply]
      exact hT1 _ ((hΨ_1 (w, 0)).mpr rfl)))
    (fun w => (hΨ_2 (f (0, w))).mp (by
      change Ψ (Ψ.symm (T (Ψ (0, w)))) ∈ baerSet K e₂
      rw [Ψ.apply_symm_apply]
      exact hT2 _ ((hΨ_2 (0, w)).mpr rfl)))
    (fun w => (hΨ_12 (f (w, w))).mp (by
      change Ψ (Ψ.symm (T (Ψ (w, w)))) ∈ baerSet K e₁₂
      rw [Ψ.apply_symm_apply]
      exact hT12 _ ((hΨ_12 (w, w)).mpr rfl)))
  refine ⟨u, hu, fun hu_lin => ?_⟩
  let aK : K := (u (1, 0)).1
  let cK : K := (u (1, 0)).2
  let bK : K := (u (0, 1)).1
  let dK : K := (u (0, 1)).2
  have hu_mat : ∀ w : K × K, u w = (aK * w.1 + bK * w.2, cK * w.1 + dK * w.2) := by
    intro ⟨x, y⟩
    have hsplit : ((x, y) : K × K) = (x * 1, x * 0) + (y * 0, y * 1) := by ext <;> simp
    conv_lhs => rw [hsplit]
    rw [u.map_add, hu_lin x (1, 0), hu_lin y (0, 1)]
    ext
    · dsimp [aK, bK]; ring
    · dsimp [cK, dK]; ring
  refine ⟨(aK : F), aK.property, (bK : F), bK.property, (cK : F), cK.property, (dK : F),
      dK.property, fun p => ?_⟩
  obtain ⟨⟨w₁, w₂⟩, rfl⟩ := Ψ.surjective p
  have hTΨ : T (Ψ (w₁, w₂)) = Ψ (u w₁, u w₂) := by
    have := congrArg Ψ (hu w₁ w₂)
    change Ψ (Ψ.symm (T (Ψ (w₁, w₂)))) = Ψ (u w₁, u w₂) at this
    rwa [Ψ.apply_symm_apply] at this
  rw [hTΨ, hu_mat w₁, hu_mat w₂]
  ext <;> dsimp [Ψ] <;> ring

end ThreeBaerPlanesStabilizer

section QuadraticSemilinear

/-- Helper: if `M : (F × F) ≃+ (F × F)` maps `connSet F D` to `connSet F D'` and every
`M⁻¹`-conjugate scalar map `v ↦ M.symm ((c : F) • M v)` (`c : Fˣ`) is `F`-linear, then there exists
`g` semilinear mapping `connSet F D` to `connSet F D'`. -/
theorem semilinear_of_conj_scalar_isFLinear {F : Type*} [Field F] [Finite F]
    {D D' : Set (PG1 F)} {d : ℕ} (hd1 : 1 ≤ d) (hq_p : Nat.card F = ringChar F ^ d)
    (M : (F × F) ≃+ (F × F))
    (hM : ∀ w : F × F, w ∈ connSet F D ↔ M w ∈ connSet F D')
    (hFlin : ∀ (c : Fˣ) (lam : F) (v : F × F),
      M.symm ((c : F) • M (lam • v)) = lam • M.symm ((c : F) • M v)) :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨c, hc_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hord_c : orderOf c = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc_gen, Nat.card_eq_fintype_card, Fintype.card_units]
  let z_hom : Fˣ →* ((F × F) ≃ₗ[F] (F × F)) :=
    { toFun := fun u =>
        { toFun := fun v => M.symm ((u : F) • M v)
          invFun := fun v => M.symm ((↑u⁻¹ : F) • M v)
          map_add' := fun p q => by rw [M.map_add, smul_add, M.symm.map_add]
          map_smul' := fun lam v => hFlin u lam v
          left_inv := fun v => by
            dsimp; rw [M.apply_symm_apply, smul_smul, Units.inv_mul, one_smul, M.symm_apply_apply]
          right_inv := fun v => by
            dsimp; rw [M.apply_symm_apply, smul_smul, Units.mul_inv, one_smul, M.symm_apply_apply] }
      map_one' := LinearEquiv.ext fun v => by simp
      map_mul' := fun u₁ u₂ => LinearEquiv.ext fun v => by
        rw [mul_apply_eq_comp]
        change M.symm (((u₁ * u₂ : Fˣ) : F) • M v) = M.symm ((u₁ : F) • M (M.symm ((u₂ : F) • M v)))
        rw [M.apply_symm_apply, smul_smul, Units.val_mul] }
  let T : (F × F) ≃ₗ[F] (F × F) := z_hom c
  obtain ⟨h, u_exp, v_exp, hu_lt, hv_lt, hh_diag⟩ :=
    exists_diag_frobenius_of_addConj hd1 hq_p M.symm (c : F) T
      (fun p => by change M.symm ((c : F) • M p) = M.symm ((c : F) • M.symm.symm p); rfl)
  let j := (v_exp + d - u_exp) % d
  let c_u : Fˣ := Units.map (frobPowEquiv F u_exp).toMonoidHom c
  have hc_u_j : (c_u : F) ^ (ringChar F ^ j) = (c : F) ^ (ringChar F ^ v_exp) := by
    have hpow_d : ∀ (x : F) (q_div : ℕ), x ^ (ringChar F ^ (q_div * d)) = x := by
      intro x q_div
      induction q_div with
      | zero => simp
      | succ q_div ih =>
        rw [Nat.succ_mul, pow_add, pow_mul, ih]
        have hcard : Fintype.card F = ringChar F ^ d := Nat.card_eq_fintype_card.symm.trans hq_p
        rw [← hcard]
        exact FiniteField.pow_card x
    change ((c : F) ^ (ringChar F ^ u_exp)) ^ (ringChar F ^ j) = _
    rw [← pow_mul, ← pow_add]
    have hmod : (u_exp + j) % d = v_exp := by
      dsimp [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show u_exp + (v_exp + d - u_exp) = v_exp + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
    have hdiv : u_exp + j = ((u_exp + j) / d) * d + v_exp := by
      have := Nat.div_add_mod (u_exp + j) d
      rw [mul_comm, hmod] at this
      exact this.symm
    rw [hdiv, pow_add, pow_mul, hpow_d (c : F)]
  have hh_pow : ∀ (t : ℕ) (p : F × F),
      h.symm (z_hom (c ^ t) (h p)) =
        (((c_u ^ t : Fˣ) : F) * p.1, ((c_u ^ t : Fˣ) : F) ^ (ringChar F ^ j) * p.2) := by
    intro t
    induction t with
    | zero =>
      intro p
      rw [pow_zero, map_one]
      change h.symm (h p) = _
      rw [h.symm_apply_apply]
      ext <;> simp
    | succ t ih =>
      intro p
      rw [pow_succ', map_mul, mul_apply_eq_comp]
      have heq := ih p
      have hzh : z_hom (c ^ t) (h p) =
          h ((((c_u ^ t : Fˣ) : F) * p.1, ((c_u ^ t : Fˣ) : F) ^ (ringChar F ^ j) * p.2)) := by
        rw [← heq, h.apply_symm_apply]
      rw [hzh]
      change h.symm (T (h _)) = _
      rw [hh_diag, ← hc_u_j]
      ext
      · change (c_u : F) * (((c_u ^ t : Fˣ) : F) * p.1) = ((c_u ^ (t + 1) : Fˣ) : F) * p.1
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_succ']; ring
      · change (c_u : F) ^ (ringChar F ^ j) * (((c_u ^ t : Fˣ) : F) ^ (ringChar F ^ j) * p.2) =
          ((c_u ^ (t + 1) : Fˣ) : F) ^ (ringChar F ^ j) * p.2
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_succ', mul_pow]; ring
  have hsurj_pow : ∀ u : Fˣ, ∃ t : ℕ, c_u ^ t = u := by
    intro u
    let eqvU : Fˣ ≃* Fˣ := Units.mapEquiv (frobPowEquiv F u_exp).toMulEquiv
    obtain ⟨z_int, hz_int⟩ := hc_gen (eqvU.symm u)
    have hord_pos : 0 < orderOf c := by rw [hord_c]; omega
    let ordZ : ℤ := (orderOf c : ℤ)
    have hordZ_ne : ordZ ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
    let t : ℕ := (z_int % ordZ).toNat
    have ht_eq : c ^ t = eqvU.symm u := by
      have hnonneg : 0 ≤ z_int % ordZ := Int.emod_nonneg z_int hordZ_ne
      have hdiv := (Int.mul_ediv_add_emod z_int ordZ).symm
      have hc_ordZ : c ^ ordZ = 1 := by dsimp [ordZ]; rw [zpow_natCast, pow_orderOf_eq_one]
      have hz_int' : c ^ z_int = eqvU.symm u := hz_int
      rw [← hz_int', hdiv, zpow_add, zpow_mul, hc_ordZ, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    refine ⟨t, ?_⟩
    have := congrArg eqvU ht_eq
    rw [map_pow, eqvU.apply_symm_apply] at this
    exact this
  have hZ1_stab : ∀ u : Fˣ, ∀ w : F × F,
      w ∈ connSet F D →
        h ((u : F) * (h.symm w).1, (u : F) ^ (ringChar F ^ j) * (h.symm w).2) ∈ connSet F D := by
    intro u w hw
    obtain ⟨t, rfl⟩ := hsurj_pow u
    have hzw : h (((c_u ^ t : Fˣ) : F) * (h.symm w).1,
        ((c_u ^ t : Fˣ) : F) ^ (ringChar F ^ j) * (h.symm w).2) = z_hom (c ^ t) w := by
      have := congrArg h (hh_pow t (h.symm w))
      rw [h.apply_symm_apply, h.apply_symm_apply] at this
      exact this.symm
    rw [hzw, hM]
    change M (M.symm (((c ^ t : Fˣ) : F) • M w)) ∈ connSet F D'
    rw [M.apply_symm_apply]
    exact (smul_mem_connSet_iff (c ^ t) (M w)).mpr ((hM w).mp hw)
  let b : (F × F) ≃+ (F × F) := h.symm.toAddEquiv.trans ((twistY F j).trans h.toAddEquiv)
  have hb_stab : ∀ w : F × F, w ∈ connSet F D ↔ b w ∈ connSet F D :=
    twist_conj_stabilizes_connSet h j hZ1_stab
  refine babai_criterion M b.symm hM
    (fun w => by
      have := (hb_stab (b.symm w)).symm
      rwa [b.apply_symm_apply] at this)
    (fun u => ?_)
  obtain ⟨t, rfl⟩ := hsurj_pow u
  refine ⟨c ^ t, fun y => ?_⟩
  change b (((c_u ^ t : Fˣ) : F) • b.symm y) = z_hom (c ^ t) y
  have hzw : z_hom (c ^ t) y = h (((c_u ^ t : Fˣ) : F) * (h.symm y).1,
      ((c_u ^ t : Fˣ) : F) ^ (ringChar F ^ j) * (h.symm y).2) := by
    have := congrArg h (hh_pow t (h.symm y))
    rw [h.apply_symm_apply, h.apply_symm_apply] at this
    exact this
  rw [hzw]
  change h (twistY F j (h.symm (((c_u ^ t : Fˣ) : F) • h ((twistY F j).symm (h.symm y))))) = _
  rw [h.symm.map_smul, h.symm_apply_apply]
  congr 1
  change (((c_u ^ t : Fˣ) : F) * ((twistY F j).symm (h.symm y)).1,
    (((c_u ^ t : Fˣ) : F) * ((twistY F j).symm (h.symm y)).2) ^ (ringChar F ^ j)) = _
  rw [twistY_symm_fst, twistY_symm_snd, mul_pow,
    ← frobPowEquiv_apply j ((frobPowEquiv F j).symm (h.symm y).2), RingEquiv.apply_symm_apply]

/-- Finite-set double counting in the proof of Le’s Lemma 4.2.
If `Fx_fin` has size `s + 1` (`s ≥ 2`),
`Ex_fin` has size `e - 1` with `2 * e ≤ s ^ 2 + 1`, and every `m ∈ Fx_fin` meets `s` elements of
`Ex_fin`, then there exist two distinct `y₁ ≠ y₂` in `Ex_fin` each meeting at least `3` elements
of `Fx_fin`. -/
private theorem finset_double_count_two_heavy {α : Type*}
    (Fx_fin Ex_fin : Finset α) (R : α → α → Prop) [DecidableRel R]
    {s e : ℕ} (hs2 : 2 ≤ s) (hFx : Fx_fin.card = s + 1)
    (hEx : Ex_fin.card + 1 = e) (he_le : 2 * e ≤ s ^ 2 + 1)
    (hrow : ∀ m ∈ Fx_fin, (Ex_fin.filter (fun y => R m y)).card = s) :
    ∃ y₁ ∈ Ex_fin, ∃ y₂ ∈ Ex_fin, y₁ ≠ y₂ ∧
      3 ≤ (Fx_fin.filter (fun m => R m y₁)).card ∧
      3 ≤ (Fx_fin.filter (fun m => R m y₂)).card := by
  classical
  have hsum_double :
      ∑ y ∈ Ex_fin, (Fx_fin.filter (fun m => R m y)).card = s ^ 2 + s := by
    have hcomm : ∑ y ∈ Ex_fin, (Fx_fin.filter (fun m => R m y)).card =
        ∑ m ∈ Fx_fin, (Ex_fin.filter (fun y => R m y)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm, Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hFx,
      mul_comm (s + 1) s, Nat.mul_add, mul_one, pow_two]
  let Heavy : Finset α :=
    Ex_fin.filter (fun y => 3 ≤ (Fx_fin.filter (fun m => R m y)).card)
  have hHeavy_ge2 : 2 ≤ Heavy.card := by
    by_contra hlt2
    by_cases h1 : Heavy.card = 1
    · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp h1
      have hy₀_Ex : y₀ ∈ Ex_fin := (Finset.mem_filter.mp (hy₀_eq ▸ Finset.mem_singleton_self y₀)).1
      have hbound : ∀ y ∈ Ex_fin.erase y₀, (Fx_fin.filter (fun m => R m y)).card ≤ 2 := by
        intro y hy
        have hy_ne : y ≠ y₀ := Finset.ne_of_mem_erase hy
        have hy_not : y ∉ Heavy := by rw [hy₀_eq, Finset.mem_singleton]; exact hy_ne
        rw [Finset.mem_filter, not_and] at hy_not
        have hlt := hy_not (Finset.mem_of_mem_erase hy)
        omega
      have hy₀_le : (Fx_fin.filter (fun m => R m y₀)).card ≤ s + 1 :=
        (Finset.card_filter_le _ _).trans (le_of_eq hFx)
      have hsplit := (Finset.add_sum_erase Ex_fin
        (fun y => (Fx_fin.filter (fun m => R m y)).card) hy₀_Ex).symm
      have hsum_er : ∑ y ∈ Ex_fin.erase y₀, (Fx_fin.filter (fun m => R m y)).card ≤
          (Ex_fin.erase y₀).card * 2 := by
        calc ∑ y ∈ Ex_fin.erase y₀, (Fx_fin.filter (fun m => R m y)).card
            ≤ ∑ _ ∈ Ex_fin.erase y₀, 2 := Finset.sum_le_sum hbound
          _ = (Ex_fin.erase y₀).card * 2 := by simp
      have her_card := Finset.card_erase_add_one hy₀_Ex
      rw [hsum_double] at hsplit
      omega
    · have h0' : Heavy.card = 0 := by omega
      have hbound : ∀ y ∈ Ex_fin, (Fx_fin.filter (fun m => R m y)).card ≤ 2 := by
        intro y hy
        have hnot : y ∉ Heavy := by
          rw [Finset.card_eq_zero.mp h0']; exact Finset.notMem_empty y
        rw [Finset.mem_filter, not_and] at hnot
        have hlt := hnot hy
        omega
      have hsum_le : s ^ 2 + s ≤ Ex_fin.card * 2 := by
        rw [← hsum_double]
        calc ∑ y ∈ Ex_fin, (Fx_fin.filter (fun m => R m y)).card
            ≤ ∑ _ ∈ Ex_fin, 2 := Finset.sum_le_sum hbound
          _ = Ex_fin.card * 2 := by simp
      omega
  obtain ⟨y₁, y₂, hy₁H, hy₂H, hy12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < Heavy.card)
  rw [Finset.mem_filter] at hy₁H hy₂H
  exact ⟨y₁, hy₁H.1, y₂, hy₂H.1, hy12, hy₁H.2, hy₂H.2⟩

/-- A linear equivalence preserving every Baer set in a quadratic extension is field-linear. -/
private theorem map_smul_of_preserves_baerSets {F : Type*} [Field F] [Fintype F]
    {K : Subfield F} (hq : Fintype.card F = Nat.card K ^ 2)
    (T_c : (F × F) ≃ₗ[K] (F × F))
    (hTc_baer : ∀ z : Fˣ, ∀ v ∈ baerSet K z, T_c v ∈ baerSet K z) :
    ∀ (lam : F) (v : F × F), T_c (lam • v) = lam • T_c v := by
  classical
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  have hex_omega : ∃ ω : F, ω ∉ K := by
    by_contra hall
    push Not at hall
    have htop : K = ⊤ := by ext a; simp [hall a]
    have hcard_top : Nat.card K = Fintype.card F := by
      rw [htop, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.Set.univ F)
    have hs_lt_square : s < s ^ 2 := by
      rw [pow_two]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    exact hs_lt_square.ne (hcard_top.trans hq)
  obtain ⟨ω, hω_notK⟩ := hex_omega
  have hω_ne0 : ω ≠ 0 := fun h0 => hω_notK (h0 ▸ K.zero_mem)
  have h1ω_notK : 1 + ω ∉ K := fun hmem =>
    hω_notK (by simpa using K.sub_mem hmem K.one_mem)
  have h1ω_ne0 : (1 : F) + ω ≠ 0 := fun h0 => h1ω_notK (h0 ▸ K.zero_mem)
  let e₂ : Fˣ := Units.mk0 ω hω_ne0
  let e₁₂ : Fˣ := Units.mk0 (1 + ω) h1ω_ne0
  have hnotK_ratio : (e₂ : F) * ((1 : Fˣ) : F)⁻¹ ∉ K := by simpa [e₂] using hω_notK
  obtain ⟨u, hu, hu_to_mat⟩ := baerCoord_stabilizing_three K hq 1 e₂ e₁₂ hnotK_ratio rfl
    T_c.toAddEquiv (hTc_baer 1) (hTc_baer e₂) (hTc_baer e₁₂)
  have hu_Klin : ∀ (r : K) (w : K × K), u (r * w.1, r * w.2) = (r * (u w).1, r * (u w).2) := by
    intro r w
    let Ψ := baerCoordEquiv K hq 1 e₂ hnotK_ratio
    have hΨ_smul : ∀ w₀ : K × K, Ψ ((r * w₀.1, r * w₀.2), (0, 0)) = (r : K) • Ψ (w₀, (0, 0)) := by
      intro w₀
      ext <;> dsimp [Ψ] <;> change _ = (r : F) * _ <;> ring
    have h1 := hu (r * w.1, r * w.2) (0, 0)
    change Ψ.symm (T_c (Ψ ((r * w.1, r * w.2), (0, 0)))) = _ at h1
    rw [hΨ_smul w, T_c.map_smul] at h1
    have h2 := congrArg Ψ (hu w (0, 0))
    change Ψ (Ψ.symm (T_c (Ψ (w, (0, 0))))) = Ψ (u w, u (0, 0)) at h2
    have hu0 : u (0, 0) = (0, 0) := u.map_zero
    rw [Ψ.apply_symm_apply, hu0] at h2
    rw [h2, ← hΨ_smul (u w), Ψ.symm_apply_apply] at h1
    exact (congrArg Prod.fst h1).symm
  obtain ⟨a, _, b, _, c₁, _, d₁, _, hTc_mat⟩ := hu_to_mat hu_Klin
  have hTc_Flin : ∀ (lam : F) (q : F × F), T_c (lam • q) = lam • T_c q := by
    intro lam q
    change T_c.toAddEquiv (lam • q) = lam • T_c.toAddEquiv q
    rw [hTc_mat (lam • q), hTc_mat q]
    ext <;> dsimp <;> ring
  exact hTc_Flin

/-- Regulus geometry in the proof of Le’s Lemma 4.2: once `F_x ⊆ PG1 F` has size `s + 1` and
`x, y₁, y₂` are three pairwise distinct points of `PG1 F` such that `x` meets every `m ∈ F_x` and
each of `y₁, y₂` meets at least `3` points of `F_x` under `N_K`, every `N_K`-conjugate scalar map
is `F`-linear! -/
private theorem quadratic_fLinear_of_three_heavy {F : Type*} [Field F] [Fintype F]
    {K : Subfield F} (hq : Fintype.card F = Nat.card K ^ 2)
    (N_K : (F × F) ≃ₗ[K] (F × F))
    (F_x : Set (PG1 F)) (hFx_card : F_x.ncard = Nat.card K + 1)
    {x y₁ y₂ : PG1 F} (hx_y1 : x ≠ y₁) (hx_y2 : x ≠ y₂) (hy12 : y₁ ≠ y₂)
    (hmx : ∀ m ∈ F_x, ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ x.submodule)
    (h3_y1 : 3 ≤ ({m ∈ F_x | ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y₁.submodule}).ncard)
    (h3_y2 : 3 ≤ ({m ∈ F_x | ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y₂.submodule}).ncard) :
    ∀ (c : Fˣ) (lam : F) (v : F × F),
      N_K ((c : F) • N_K.symm (lam • v)) = lam • N_K ((c : F) • N_K.symm v) := by
  classical
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  let Meets : PG1 F → PG1 F → Prop :=
    fun m y => ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule
  obtain ⟨S_m3, hSm3_sub, hSm3_card⟩ := Set.exists_subset_card_eq h3_y1
  obtain ⟨m₁, m₂, m₃, hm12, hm13, hm23, hSm3_eq⟩ := Set.ncard_eq_three.mp hSm3_card
  have hm₁_in : m₁ ∈ {m ∈ F_x | Meets m y₁} := hSm3_sub (by rw [hSm3_eq]; simp)
  have hm₂_in : m₂ ∈ {m ∈ F_x | Meets m y₁} := hSm3_sub (by rw [hSm3_eq]; simp)
  have hm₃_in : m₃ ∈ {m ∈ F_x | Meets m y₁} := hSm3_sub (by rw [hSm3_eq]; simp)
  obtain ⟨L₁, hL1_inf, hL1_0, hL1_1⟩ := exists_linearEquiv_pg1_three hm12 hm13 hm23
  let pullSub : PG1 F → Submodule K (F × F) :=
    fun y => ((y.submodule.restrictScalars K).comap N_K.toLinearMap).map
      (L₁.symm.restrictScalars K).toLinearMap
  have hpull_set : ∀ y : PG1 F, (pullSub y : Set (F × F)) =
      L₁.symm '' (N_K.symm '' (y.submodule : Set (F × F))) := by
    intro y
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨N_K v, hv, N_K.symm_apply_apply v⟩, rfl⟩
    · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨N_K.symm w, ?_, rfl⟩
      change N_K (N_K.symm w) ∈ y.submodule
      rwa [N_K.apply_symm_apply]
  have hpull_card : ∀ y : PG1 F, (pullSub y : Set (F × F)).ncard = s ^ 2 := by
    intro y
    rw [hpull_set, Set.ncard_image_of_injective _ L₁.symm.injective,
      Set.ncard_image_of_injective _ N_K.symm.injective, ncard_dir_submodule, hq]
  have hpull_meets : ∀ {d m y : PG1 F}, pg1Map L₁ d = m → Meets m y →
      ∃ u ∈ pullSub y, u ≠ 0 ∧ u ∈ d.submodule := by
    intro d m y hLd ⟨v, hv0, hvm, hNy⟩
    refine ⟨L₁.symm v, ⟨v, hNy, rfl⟩,
      fun hz => hv0 (L₁.symm.injective (hz.trans L₁.symm.map_zero.symm)), ?_⟩
    have hmem : L₁.symm v ∈ ((pg1Map L₁.symm m).submodule : Set (F × F)) := by
      rw [← linearEquiv_image_dir_submodule L₁.symm m]
      exact ⟨v, hvm, rfl⟩
    have hsymm : pg1Map L₁.symm m = d := by
      rw [← hLd]; induction d using Projectivization.ind with | h w hw => simp [pg1Map_mk]
    rwa [hsymm] at hmem
  obtain ⟨z₀, hz₀_eq⟩ := subspace_eq_baerSet_of_meets_std_three K (pullSub x) (hpull_card x)
    (hpull_meets hL1_inf (hmx m₁ hm₁_in.1))
    (hpull_meets hL1_0 (hmx m₂ hm₂_in.1))
    (hpull_meets hL1_1 (hmx m₃ hm₃_in.1))
  obtain ⟨z₁, hz₁_eq⟩ := subspace_eq_baerSet_of_meets_std_three K (pullSub y₁) (hpull_card y₁)
    (hpull_meets hL1_inf hm₁_in.2)
    (hpull_meets hL1_0 hm₂_in.2)
    (hpull_meets hL1_1 hm₃_in.2)
  have hFx_sub_pg1K : pg1Map L₁.symm '' F_x ⊆ pg1Subfield K := by
    rintro _ ⟨m, hmFx, rfl⟩
    rw [← baerSet_inter_dir_nonempty_iff K z₀, ← hz₀_eq]
    refine hpull_meets ?_ (hmx m hmFx)
    induction m using Projectivization.ind with | h w hw => simp [pg1Map_mk]
  have hFx_eq_pg1K : pg1Map L₁.symm '' F_x = pg1Subfield K := by
    refine Set.eq_of_subset_of_ncard_le hFx_sub_pg1K ?_ (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ (pg1Map L₁.symm).injective, hFx_card, ncard_pg1Subfield]
  obtain ⟨T_m3, hTm3_sub, hTm3_card⟩ := Set.exists_subset_card_eq h3_y2
  obtain ⟨n₁, n₂, n₃, hn12, hn13, hn23, hTm3_eq⟩ := Set.ncard_eq_three.mp hTm3_card
  have hn₁_in : n₁ ∈ {m ∈ F_x | Meets m y₂} := hTm3_sub (by rw [hTm3_eq]; simp)
  have hn₂_in : n₂ ∈ {m ∈ F_x | Meets m y₂} := hTm3_sub (by rw [hTm3_eq]; simp)
  have hn₃_in : n₃ ∈ {m ∈ F_x | Meets m y₂} := hTm3_sub (by rw [hTm3_eq]; simp)
  have hLinv_L : ∀ m : PG1 F, pg1Map L₁ (pg1Map L₁.symm m) = m := fun m => by
    induction m using Projectivization.ind with | h w hw => simp [pg1Map_mk]
  obtain ⟨z₂, hz₂_eq⟩ := subspace_eq_baerSet_of_meets_pg1Subfield_three K (pullSub y₂)
    (hpull_card y₂)
    (hFx_eq_pg1K ▸ ⟨n₁, hn₁_in.1, rfl⟩)
    (hFx_eq_pg1K ▸ ⟨n₂, hn₂_in.1, rfl⟩)
    (hFx_eq_pg1K ▸ ⟨n₃, hn₃_in.1, rfl⟩)
    ((pg1Map L₁.symm).injective.ne hn12)
    ((pg1Map L₁.symm).injective.ne hn13)
    ((pg1Map L₁.symm).injective.ne hn23)
    (hpull_meets (hLinv_L n₁) hn₁_in.2)
    (hpull_meets (hLinv_L n₂) hn₂_in.2)
    (hpull_meets (hLinv_L n₃) hn₃_in.2)
  have hmeets_all_Fx : ∀ m ∈ F_x, Meets m x ∧ Meets m y₁ ∧ Meets m y₂ := by
    intro m hmFx
    refine ⟨hmx m hmFx, ?_, ?_⟩
    · have hdK : pg1Map L₁.symm m ∈ pg1Subfield K := hFx_eq_pg1K ▸ ⟨m, hmFx, rfl⟩
      obtain ⟨u, hu_baer, hu_ne, hu_sub⟩ := (baerSet_inter_dir_nonempty_iff K z₁ _).mpr hdK
      rw [← hz₁_eq, hpull_set] at hu_baer
      obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hu_baer
      have hv_ne : N_K.symm w ≠ 0 := fun hz => hu_ne (by rw [hz, L₁.symm.map_zero])
      refine ⟨N_K.symm w, hv_ne, ?_, by rwa [N_K.apply_symm_apply]⟩
      have himg := linearEquiv_image_dir_submodule L₁ (pg1Map L₁.symm m)
      rw [hLinv_L m] at himg
      change N_K.symm w ∈ (m.submodule : Set (F × F))
      rw [← himg]
      exact ⟨L₁.symm (N_K.symm w), hu_sub, L₁.apply_symm_apply _⟩
    · have hdK : pg1Map L₁.symm m ∈ pg1Subfield K := hFx_eq_pg1K ▸ ⟨m, hmFx, rfl⟩
      obtain ⟨u, hu_baer, hu_ne, hu_sub⟩ := (baerSet_inter_dir_nonempty_iff K z₂ _).mpr hdK
      rw [← hz₂_eq, hpull_set] at hu_baer
      obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hu_baer
      have hv_ne : N_K.symm w ≠ 0 := fun hz => hu_ne (by rw [hz, L₁.symm.map_zero])
      refine ⟨N_K.symm w, hv_ne, ?_, by rwa [N_K.apply_symm_apply]⟩
      have himg := linearEquiv_image_dir_submodule L₁ (pg1Map L₁.symm m)
      rw [hLinv_L m] at himg
      change N_K.symm w ∈ (m.submodule : Set (F × F))
      rw [← himg]
      exact ⟨L₁.symm (N_K.symm w), hu_sub, L₁.apply_symm_apply _⟩
  obtain ⟨L₂, hL2_inf, hL2_0, hL2_1⟩ := exists_linearEquiv_pg1_three hx_y1 hx_y2 hy12
  let pushSub : PG1 F → Submodule K (F × F) :=
    fun m => (m.submodule.restrictScalars K).map
      (N_K.trans (L₂.symm.restrictScalars K)).toLinearMap
  have hpush_set : ∀ m : PG1 F, (pushSub m : Set (F × F)) =
      L₂.symm '' (N_K '' (m.submodule : Set (F × F))) := by
    intro m
    ext u
    rw [SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun ⟨v, hv, heq⟩ => ⟨N_K v, ⟨v, hv, rfl⟩, heq⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, heq⟩ => ⟨v, hv, heq⟩⟩
  have hpush_card : ∀ m : PG1 F, (pushSub m : Set (F × F)).ncard = s ^ 2 := by
    intro m
    rw [hpush_set, Set.ncard_image_of_injective _ L₂.symm.injective,
      Set.ncard_image_of_injective _ N_K.injective, ncard_dir_submodule, hq]
  have hpush_baer : ∀ m ∈ F_x, ∃ z : Fˣ, (pushSub m : Set (F × F)) = baerSet K z := by
    intro m hmFx
    obtain ⟨hm_x, hmy1, hmy2⟩ := hmeets_all_Fx m hmFx
    have hm_std : ∀ {d y : PG1 F}, pg1Map L₂ d = y → Meets m y →
        ∃ u ∈ pushSub m, u ≠ 0 ∧ u ∈ d.submodule := by
      intro d y hL2d ⟨v, hv0, hvm, hNy⟩
      have hNv0 : N_K v ≠ 0 := fun hz => hv0 (N_K.injective (hz.trans N_K.map_zero.symm))
      refine ⟨L₂.symm (N_K v), ⟨v, hvm, rfl⟩,
        fun hz => hNv0 (L₂.symm.injective (hz.trans L₂.symm.map_zero.symm)), ?_⟩
      have himg := linearEquiv_image_dir_submodule L₂.symm y
      have hsymm : pg1Map L₂.symm y = d := by
        rw [← hL2d]; induction d using Projectivization.ind with | h w hw => simp [pg1Map_mk]
      rw [hsymm] at himg
      change L₂.symm (N_K v) ∈ (d.submodule : Set (F × F))
      rw [← himg]
      exact ⟨N_K v, hNy, rfl⟩
    exact subspace_eq_baerSet_of_meets_std_three K (pushSub m) (hpush_card m)
      (hm_std hL2_inf hm_x) (hm_std hL2_0 hmy1) (hm_std hL2_1 hmy2)
  have hpush_inj : Function.Injective (fun m : PG1 F => (pushSub m : Set (F × F))) := by
    intro m₁ m₂ heq
    dsimp only at heq
    rw [hpush_set, hpush_set] at heq
    have h1 := Set.image_injective.mpr L₂.symm.injective heq
    have h2 := Set.image_injective.mpr N_K.injective h1
    exact dir_submodule_injective (SetLike.coe_injective h2)
  have hpush_eq_range : (fun m => (pushSub m : Set (F × F))) '' F_x = Set.range (baerSet K) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨m, hmFx, rfl⟩
      obtain ⟨z, hz⟩ := hpush_baer m hmFx
      exact ⟨z, hz.symm⟩
    · rw [Set.ncard_image_of_injective _ hpush_inj, hFx_card]
      exact ncard_range_baerSet_le K hq
  intro c
  let T_c : (F × F) ≃ₗ[K] (F × F) :=
    { toFun := fun v => L₂.symm (N_K ((c : F) • N_K.symm (L₂ v)))
      invFun := fun v => L₂.symm (N_K ((↑c⁻¹ : F) • N_K.symm (L₂ v)))
      map_add' := fun p q => by
        rw [L₂.map_add, N_K.symm.map_add, smul_add, N_K.map_add, L₂.symm.map_add]
      map_smul' := fun r v => by
        change L₂.symm (N_K ((c : F) • N_K.symm (L₂ ((r : F) • v)))) =
          (r : K) • L₂.symm (N_K ((c : F) • N_K.symm (L₂ v)))
        have hr_eq : ∀ q : F × F, (r : F) • q = (r : K) • q := fun _ => rfl
        rw [L₂.map_smul, hr_eq, N_K.symm.map_smul]
        have hcomm : (c : F) • ((r : K) • N_K.symm (L₂ v)) =
            (r : K) • ((c : F) • N_K.symm (L₂ v)) := by
          rw [← hr_eq, ← hr_eq, smul_smul, mul_comm, ← smul_smul]
        rw [hcomm, N_K.map_smul, ← hr_eq, L₂.symm.map_smul, hr_eq]
      left_inv := fun v => by
        dsimp
        rw [L₂.apply_symm_apply, N_K.symm_apply_apply, smul_smul, Units.inv_mul, one_smul,
          N_K.apply_symm_apply, L₂.symm_apply_apply]
      right_inv := fun v => by
        dsimp
        rw [L₂.apply_symm_apply, N_K.symm_apply_apply, smul_smul, Units.mul_inv, one_smul,
          N_K.apply_symm_apply, L₂.symm_apply_apply] }
  have hTc_baer : ∀ z : Fˣ, ∀ v ∈ baerSet K z, T_c v ∈ baerSet K z := by
    intro z v hv
    have hbaer_mem : baerSet K z ∈ (fun m => (pushSub m : Set (F × F))) '' F_x := by
      rw [hpush_eq_range]; exact ⟨z, rfl⟩
    obtain ⟨m, _, hm_eq⟩ := hbaer_mem
    dsimp only at hm_eq
    rw [← hm_eq, hpush_set] at hv ⊢
    obtain ⟨w, ⟨u, hu, rfl⟩, rfl⟩ := hv
    refine ⟨N_K ((c : F) • u), ⟨(c : F) • u, m.submodule.smul_mem (c : F) hu, rfl⟩, ?_⟩
    change L₂.symm (N_K ((c : F) • u)) = L₂.symm (N_K ((c : F) • N_K.symm (L₂ (L₂.symm (N_K u)))))
    rw [L₂.apply_symm_apply, N_K.symm_apply_apply]
  have hTc_Flin := map_smul_of_preserves_baerSets hq T_c hTc_baer
  intro lam v
  have hrel : N_K ((c : F) • N_K.symm (lam • v)) = L₂ (T_c (L₂.symm (lam • v))) := by
    change _ = L₂ (L₂.symm (N_K ((c : F) • N_K.symm (L₂ (L₂.symm (lam • v))))))
    rw [L₂.apply_symm_apply, L₂.apply_symm_apply]
  have hrel2 : N_K ((c : F) • N_K.symm v) = L₂ (T_c (L₂.symm v)) := by
    change _ = L₂ (L₂.symm (N_K ((c : F) • N_K.symm (L₂ (L₂.symm v)))))
    rw [L₂.apply_symm_apply, L₂.apply_symm_apply]
  rw [hrel, hrel2, L₂.symm.map_smul, hTc_Flin, L₂.map_smul]

/-- A nontrivial intersection of distinct two-dimensional K-subspaces has s − 1 nonzero points. -/
private theorem ncard_nonzero_direction_intersection {F : Type*} [Field F] [Fintype F]
    {K : Subfield F} (hq : Fintype.card F = Nat.card K ^ 2)
    (N_K : (F × F) ≃ₗ[K] (F × F)) (m y : PG1 F)
    (hne : N_K '' (m.submodule : Set (F × F)) ≠ (y.submodule : Set (F × F)))
    (hmeet : ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule) :
    ({v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule}).ncard = Nat.card K - 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  obtain ⟨v₀, hv₀_ne, hv₀_m, hv₀_y⟩ := hmeet
  let Sub₁ : Submodule K (F × F) := m.submodule.restrictScalars K
  let Sub₂ : Submodule K (F × F) :=
    (y.submodule.restrictScalars K).comap N_K.toLinearMap
  let I_sub : Submodule K (F × F) := Sub₁ ⊓ Sub₂
  have hSub₁_card : Nat.card Sub₁ = s ^ 2 := by
    change (m.submodule : Set (F × F)).ncard = s ^ 2
    rw [ncard_dir_submodule, hq]
  have hdim_Sub₁ : Module.finrank K Sub₁ = 2 := by
    have hpow := Module.natCard_eq_pow_finrank (K := K) (V := Sub₁)
    rw [hSub₁_card] at hpow
    exact (Nat.pow_right_injective (by omega : 2 ≤ s)) hpow.symm
  let I_in_1 : Submodule K Sub₁ := I_sub.comap Sub₁.subtype
  have hv₀_I1 : (⟨v₀, hv₀_m⟩ : Sub₁) ∈ I_in_1 := ⟨hv₀_m, hv₀_y⟩
  have hdim_ge1 : 1 ≤ Module.finrank K I_in_1 := by
    by_contra h0
    have hbot : I_in_1 = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega : Module.finrank K I_in_1 = 0)
    rw [hbot, Submodule.mem_bot] at hv₀_I1
    exact hv₀_ne (congrArg Subtype.val hv₀_I1)
  have hdim_le2 : Module.finrank K I_in_1 ≤ 2 :=
    hdim_Sub₁ ▸ Submodule.finrank_le I_in_1
  have hdim_ne2 : Module.finrank K I_in_1 ≠ 2 := by
    intro h2
    have htop : I_in_1 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h2.trans hdim_Sub₁.symm)
    have hsub12 : (m.submodule : Set (F × F)) ⊆ N_K.symm '' (y.submodule : Set (F × F)) := by
      intro v hv
      have hvI : (⟨v, hv⟩ : Sub₁) ∈ I_in_1 := by rw [htop]; trivial
      exact ⟨N_K v, hvI.2, N_K.symm_apply_apply v⟩
    have himg_sub : N_K '' (m.submodule : Set (F × F)) ⊆ (y.submodule : Set (F × F)) := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, heq⟩ := hsub12 hv
      have : N_K v = w := by rw [← N_K.apply_symm_apply w, ← heq]
      exact this ▸ hw
    have himg_eq : N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F)) := by
      refine Set.eq_of_subset_of_ncard_le himg_sub ?_ (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ N_K.injective, ncard_dir_submodule, ncard_dir_submodule]
    exact hne himg_eq
  have hdim_eq1 : Module.finrank K I_in_1 = 1 := by omega
  have hcard_I1 : Nat.card I_in_1 = s := by
    have hpow := Module.natCard_eq_pow_finrank (K := K) (V := I_in_1)
    rw [hdim_eq1, pow_one] at hpow
    exact hpow
  have hcard_Iset : (I_sub : Set (F × F)).ncard = s := by
    have heqv : I_in_1 ≃ I_sub :=
      { toFun := fun u => ⟨u.val.val, u.property⟩
        invFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := Nat.card_congr heqv
    rw [hcard_I1] at this
    exact this.symm
  have hins : (I_sub : Set (F × F)) =
      insert (0 : F × F) {v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule} := by
    ext v
    by_cases hv : v = 0
    · subst hv; simp
    · simp [I_sub, Sub₁, Sub₂, hv]
  have h0not : (0 : F × F) ∉ {v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule} :=
    fun h => h.1 rfl
  rw [hins, Set.ncard_insert_of_notMem h0not] at hcard_Iset
  omega

private theorem degrees_of_quadratic_incidence {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} {K : Subfield F}
    (hq : Fintype.card F = Nat.card K ^ 2)
    (N_K : (F × F) ≃ₗ[K] (F × F))
    (hN_K : ∀ w : F × F, w ∈ connSet F D ↔ N_K w ∈ connSet F D') :
    let F_idx : Set (PG1 F) :=
      {m ∈ D | ¬ ∃ y : PG1 F, N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
    let E : Set (PG1 F) :=
      {y ∈ D' | ¬ ∃ m : PG1 F, (y.submodule : Set (F × F)) = N_K '' (m.submodule : Set (F × F))}
    let Meets : PG1 F → PG1 F → Prop :=
      fun m y ↦ ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule
    (∀ y ∈ E, ({m ∈ F_idx | Meets m y}).ncard = Nat.card K + 1) ∧
      (∀ m ∈ F_idx, ({y ∈ E | Meets m y}).ncard = Nat.card K + 1) := by
  classical
  let _ : Fintype (PG1 F) := Fintype.ofFinite (PG1 F)
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  dsimp only
  let F_idx : Set (PG1 F) :=
    {m ∈ D | ¬ ∃ y : PG1 F, N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F))}
  let E : Set (PG1 F) :=
    {y ∈ D' | ¬ ∃ m : PG1 F, (y.submodule : Set (F × F)) = N_K '' (m.submodule : Set (F × F))}
  let Meets : PG1 F → PG1 F → Prop :=
    fun m y ↦ ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule
  have hinter_card : ∀ {m y : PG1 F},
      (m ∈ F_idx ∨ y ∈ E) → Meets m y →
      ({v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule}).ncard = s - 1 := by
    intro m y hmy hmeet
    refine ncard_nonzero_direction_intersection hq N_K m y ?_ hmeet
    intro himg_eq
    rcases hmy with hmF | hyE
    · exact hmF.2 ⟨y, himg_eq⟩
    · exact hyE.2 ⟨m, himg_eq.symm⟩
  have hdeg_E : ∀ y ∈ E, ({m ∈ F_idx | Meets m y}).ncard = s + 1 := by
    intro y hyE
    let S_m : Finset (PG1 F) := ({m ∈ F_idx | Meets m y}).toFinset
    let fib : PG1 F → Finset (F × F) :=
      fun m => ({v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule}).toFinset
    have hdisj : (S_m : Set (PG1 F)).PairwiseDisjoint fib := by
      intro m₁ _ m₂ _ hne
      change Disjoint (fib m₁) (fib m₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Set.mem_toFinset] at hv₁ hv₂
      have hmem : v ∈ m₁.submodule ⊓ m₂.submodule := ⟨hv₁.2.1, hv₂.2.1⟩
      rw [dir_submodule_inf_eq_bot hne, Submodule.mem_bot] at hmem
      exact hv₁.1 hmem
    have hbiU : S_m.biUnion fib =
        ({v : F × F | v ≠ 0 ∧ N_K v ∈ y.submodule}).toFinset := by
      ext v
      simp only [Finset.mem_biUnion, S_m, fib, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hv, _, hNy⟩; exact ⟨hv, hNy⟩
      · rintro ⟨hv, hNy⟩
        have hNv0 : N_K v ≠ 0 := fun hz => hv (N_K.injective (hz.trans N_K.map_zero.symm))
        have hNv_conn : N_K v ∈ connSet F D' :=
          ⟨hNv0, ((mem_submodule_iff_mk_eq hNv0).mp hNy) ▸ hyE.1⟩
        have hv_conn : v ∈ connSet F D := (hN_K v).mpr hNv_conn
        let m := Projectivization.mk F v hv
        have hmD : m ∈ D := hv_conn.2
        have hvm : v ∈ m.submodule := (mem_submodule_iff_mk_eq hv).mpr rfl
        have hmF : m ∈ F_idx := by
          refine ⟨hmD, ?_⟩
          rintro ⟨y', hy'_eq⟩
          have hNv_y' : N_K v ∈ (y'.submodule : Set (F × F)) := by
            rw [← hy'_eq]; exact ⟨v, hvm, rfl⟩
          have hy_eq : y' = y :=
            ((mem_submodule_iff_mk_eq hNv0).mp hNv_y').symm.trans
              ((mem_submodule_iff_mk_eq hNv0).mp hNy)
          exact hyE.2 ⟨m, hy_eq ▸ hy'_eq.symm⟩
        exact ⟨m, ⟨hmF, ⟨v, hv, hvm, hNy⟩⟩, hv, hvm, hNy⟩
    have hcard_tot : ({v : F × F | v ≠ 0 ∧ N_K v ∈ y.submodule}).toFinset.card =
        (s + 1) * (s - 1) := by
      rw [← Set.ncard_eq_toFinset_card']
      have hbij_N : Set.BijOn N_K {v : F × F | v ≠ 0 ∧ N_K v ∈ y.submodule}
          (connSet F {y}) := by
        refine ⟨fun v ⟨hv, hNy⟩ => ?_, N_K.injective.injOn, fun w ⟨hw, hwy⟩ => ?_⟩
        · have hNv0 : N_K v ≠ 0 := fun hz => hv (N_K.injective (hz.trans N_K.map_zero.symm))
          exact ⟨hNv0, Set.mem_singleton_iff.mpr ((mem_submodule_iff_mk_eq hNv0).mp hNy)⟩
        · rw [Set.mem_singleton_iff] at hwy
          refine ⟨N_K.symm w,
            ⟨fun hz => hw (N_K.symm.injective (hz.trans N_K.symm.map_zero.symm)), ?_⟩,
            N_K.apply_symm_apply w⟩
          rw [N_K.apply_symm_apply]
          exact (mem_submodule_iff_mk_eq hw).mpr hwy
      rw [hbij_N.ncard_eq, ncard_connSet_singleton, hq]
      have hsq := Nat.sq_sub_sq s 1
      rw [one_pow] at hsq
      omega
    have hsum_eq := Finset.card_biUnion hdisj
    rw [hbiU, hcard_tot] at hsum_eq
    have hterm : ∀ m ∈ S_m, (fib m).card = s - 1 := by
      intro m hm
      rw [Set.mem_toFinset] at hm
      rw [← Set.ncard_eq_toFinset_card']
      exact hinter_card (Or.inl hm.1) hm.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hsum_eq
    rw [Set.ncard_eq_toFinset_card']
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < s - 1) hsum_eq.symm
  have hdeg_F : ∀ m ∈ F_idx, ({y ∈ E | Meets m y}).ncard = s + 1 := by
    intro m hmF
    let S_y : Finset (PG1 F) := ({y ∈ E | Meets m y}).toFinset
    let fib : PG1 F → Finset (F × F) :=
      fun y => ({v : F × F | v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule}).toFinset
    have hdisj : (S_y : Set (PG1 F)).PairwiseDisjoint fib := by
      intro y₁ _ y₂ _ hne
      change Disjoint (fib y₁) (fib y₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Set.mem_toFinset] at hv₁ hv₂
      have hmem : N_K v ∈ y₁.submodule ⊓ y₂.submodule := ⟨hv₁.2.2, hv₂.2.2⟩
      rw [dir_submodule_inf_eq_bot hne, Submodule.mem_bot] at hmem
      exact hv₁.1 (N_K.injective (hmem.trans N_K.map_zero.symm))
    have hbiU : S_y.biUnion fib = (connSet F {m}).toFinset := by
      ext v
      simp only [Finset.mem_biUnion, S_y, fib, Set.mem_toFinset, Set.mem_ofPred_eq,
        mem_connSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, hv, hvm, _⟩
        exact ⟨hv, (mem_submodule_iff_mk_eq hv).mp hvm⟩
      · rintro ⟨hv, hvm_eq⟩
        have hvm : v ∈ m.submodule := (mem_submodule_iff_mk_eq hv).mpr hvm_eq
        have hv_conn : v ∈ connSet F D := ⟨hv, hvm_eq ▸ hmF.1⟩
        obtain ⟨hNv0, hNvD'⟩ := (hN_K v).mp hv_conn
        let y := Projectivization.mk F (N_K v) hNv0
        have hNy : N_K v ∈ y.submodule := (mem_submodule_iff_mk_eq hNv0).mpr rfl
        have hyE : y ∈ E := by
          refine ⟨hNvD', ?_⟩
          rintro ⟨m', hm'_eq⟩
          have hNv_m' : N_K v ∈ N_K '' (m'.submodule : Set (F × F)) := hm'_eq ▸ hNy
          obtain ⟨u, hum', hu_eq⟩ := hNv_m'
          have huv : u = v := N_K.injective hu_eq
          have hm_eq : m' = m :=
            ((mem_submodule_iff_mk_eq hv).mp (huv ▸ hum')).symm.trans hvm_eq
          exact hmF.2 ⟨y, hm_eq ▸ hm'_eq.symm⟩
        exact ⟨y, ⟨hyE, ⟨v, hv, hvm, hNy⟩⟩, hv, hvm, hNy⟩
    have hcard_tot : (connSet F {m}).toFinset.card = (s + 1) * (s - 1) := by
      rw [← Set.ncard_eq_toFinset_card', ncard_connSet_singleton, hq]
      have hsq := Nat.sq_sub_sq s 1
      rw [one_pow] at hsq
      omega
    have hsum_eq := Finset.card_biUnion hdisj
    rw [hbiU, hcard_tot] at hsum_eq
    have hterm : ∀ y ∈ S_y, (fib y).card = s - 1 := by
      intro y hy
      rw [Set.mem_toFinset] at hy
      rw [← Set.ncard_eq_toFinset_card']
      exact hinter_card (Or.inl hmF) hy.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hsum_eq
    rw [Set.ncard_eq_toFinset_card']
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < s - 1) hsum_eq.symm
  exact ⟨hdeg_E, hdeg_F⟩

/-- Dichotomy in the proof of Le’s Lemma 4.2.
Either `N_K` maps every `1`-dimensional `F`-subspace in `D`
onto a `1`-dimensional `F`-subspace, OR every `N_K`-conjugate scalar map is `F`-linear! -/
private theorem quadratic_conj_isFLinear_or_lines {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} {K : Subfield F}
    (hq : Fintype.card F = Nat.card K ^ 2)
    (hcard_eq : D'.ncard = D.ncard)
    (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (N_K : (F × F) ≃ₗ[K] (F × F))
    (hN_K : ∀ w : F × F, w ∈ connSet F D ↔ N_K w ∈ connSet F D') :
    (∀ m ∈ D, ∃ y : PG1 F, N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F))) ∨
      (∀ (c : Fˣ) (lam : F) (v : F × F),
        N_K ((c : F) • N_K.symm (lam • v)) = lam • N_K ((c : F) • N_K.symm v)) := by
  classical
  let _ : Fintype (PG1 F) := Fintype.ofFinite (PG1 F)
  let _ : Fintype K := Fintype.ofFinite K
  set s := Nat.card K
  have hs2 : 2 ≤ s := two_le_natCard_subfield K
  let F_idx : Set (PG1 F) :=
    { m ∈ D | ¬ ∃ y : PG1 F, N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F)) }
  by_cases hF_empty : F_idx = ∅
  · left
    intro m hm
    by_contra hno
    have hmF : m ∈ F_idx := ⟨hm, hno⟩
    rw [hF_empty] at hmF
    exact hmF
  · right
    let E : Set (PG1 F) :=
      { y ∈ D' | ¬ ∃ m : PG1 F, (y.submodule : Set (F × F)) = N_K '' (m.submodule : Set (F × F)) }
    have hline_in_D' : ∀ {m y : PG1 F}, m ∈ D →
        N_K '' (m.submodule : Set (F × F)) = (y.submodule : Set (F × F)) → y ∈ D' := by
      intro m y hm heq
      induction m using Projectivization.ind with
      | h v hv =>
        have hv_conn : v ∈ connSet F D := ⟨hv, hm⟩
        obtain ⟨hNv0, hNvD'⟩ := (hN_K v).mp hv_conn
        have hNv_y : N_K v ∈ (y.submodule : Set (F × F)) := by
          rw [← heq]; exact ⟨v, (mem_submodule_iff_mk_eq hv).mpr rfl, rfl⟩
        exact ((mem_submodule_iff_mk_eq hNv0).mp hNv_y) ▸ hNvD'
    have hline_in_D : ∀ {m y : PG1 F}, y ∈ D' →
        (y.submodule : Set (F × F)) = N_K '' (m.submodule : Set (F × F)) → m ∈ D := by
      intro m y hy heq
      induction y using Projectivization.ind with
      | h w hw =>
        have hw_conn : w ∈ connSet F D' := ⟨hw, hy⟩
        have hw_im : w ∈ N_K '' (m.submodule : Set (F × F)) := by
          rw [← heq]; exact (mem_submodule_iff_mk_eq hw).mpr rfl
        obtain ⟨v, hvm, rfl⟩ := hw_im
        have hv_conn : v ∈ connSet F D := (hN_K v).mpr hw_conn
        exact ((mem_submodule_iff_mk_eq hv_conn.1).mp hvm) ▸ hv_conn.2
    have hcomp_eq : (D \ F_idx).ncard = (D' \ E).ncard := by
      have hex_y : ∀ m : {m // m ∈ D \ F_idx},
          ∃ y : PG1 F, N_K '' (m.val.submodule : Set (F × F)) = (y.submodule : Set (F × F)) := by
        rintro ⟨m, hmD, hmnot⟩
        by_contra hno
        exact hmnot ⟨hmD, hno⟩
      choose fy hfy using hex_y
      let fn : PG1 F → PG1 F := fun m => if h : m ∈ D \ F_idx then fy ⟨m, h⟩ else pInfty F
      have hfn_pos : ∀ {m : PG1 F} (hm : m ∈ D \ F_idx), fn m = fy ⟨m, hm⟩ := fun hm => by
        dsimp [fn]; split_ifs; rfl
      have hbij : Set.BijOn fn (D \ F_idx) (D' \ E) := by
        refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ heq => ?_, fun y hy => ?_⟩
        · rw [hfn_pos hm]
          have hyD' := hline_in_D' hm.1 (hfy ⟨m, hm⟩)
          exact ⟨hyD', fun hE => hE.2 ⟨m, (hfy ⟨m, hm⟩).symm⟩⟩
        · rw [hfn_pos hm₁, hfn_pos hm₂] at heq
          have himg := (hfy ⟨m₁, hm₁⟩).trans (heq ▸ (hfy ⟨m₂, hm₂⟩).symm)
          have hset := Set.image_injective.mpr N_K.injective himg
          exact dir_submodule_injective (SetLike.coe_injective hset)
        · have hex_m :
              ∃ m : PG1 F, (y.submodule : Set (F × F)) = N_K '' (m.submodule : Set (F × F)) := by
            by_contra hno
            exact hy.2 ⟨hy.1, hno⟩
          obtain ⟨m, hm_eq⟩ := hex_m
          have hmD : m ∈ D := hline_in_D hy.1 hm_eq
          have hm_diff : m ∈ D \ F_idx := ⟨hmD, fun hF => hF.2 ⟨y, hm_eq.symm⟩⟩
          refine ⟨m, hm_diff, ?_⟩
          rw [hfn_pos hm_diff]
          exact dir_submodule_injective
            (SetLike.coe_injective ((hfy ⟨m, hm_diff⟩).symm.trans hm_eq.symm))
      exact hbij.ncard_eq
    have hEF_card : E.ncard = F_idx.ncard := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset (show F_idx ⊆ D from fun _ h => h.1)
      have h2 := Set.ncard_sdiff_add_ncard_of_subset (show E ⊆ D' from fun _ h => h.1)
      omega
    obtain ⟨m₀_F, hm₀_F⟩ := Set.ne_empty_iff_nonempty.mp hF_empty
    have hE_pos : 0 < E.ncard := by
      rw [hEF_card]
      exact (Set.ncard_pos (Set.toFinite F_idx)).mpr ⟨m₀_F, hm₀_F⟩
    obtain ⟨x, hxE⟩ : E.Nonempty := (Set.ncard_pos (Set.toFinite E)).mp hE_pos
    let Meets : PG1 F → PG1 F → Prop :=
      fun m y => ∃ v : F × F, v ≠ 0 ∧ v ∈ m.submodule ∧ N_K v ∈ y.submodule
    obtain ⟨hdeg_E, hdeg_F⟩ := degrees_of_quadratic_incidence hq N_K hN_K
    change ∀ y ∈ E, ({m ∈ F_idx | Meets m y}).ncard = s + 1 at hdeg_E
    change ∀ m ∈ F_idx, ({y ∈ E | Meets m y}).ncard = s + 1 at hdeg_F
    let F_x : Set (PG1 F) := {m ∈ F_idx | Meets m x}
    have hFx_card : F_x.ncard = s + 1 := hdeg_E x hxE
    have hset_card : ∀ (p : PG1 F → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = {z : PG1 F | p z}.ncard := by
      intro p _
      have hcoe : ((Finset.univ.filter p : Finset (PG1 F)) : Set (PG1 F)) = {z : PG1 F | p z} := by
        ext z; simp
      rw [← Set.ncard_coe_finset, hcoe]
    let Fx_fin : Finset (PG1 F) := Finset.univ.filter (fun m => m ∈ F_x)
    let Ex_fin : Finset (PG1 F) := Finset.univ.filter (fun y => y ∈ E \ {x})
    have hFx_fin_card : Fx_fin.card = s + 1 := by
      dsimp only [Fx_fin]
      rw [hset_card]
      exact hFx_card
    have hEx_fin_card : Ex_fin.card + 1 = E.ncard := by
      dsimp only [Ex_fin]
      rw [hset_card]
      exact Set.ncard_sdiff_singleton_add_one hxE
    have hE_le : 2 * E.ncard ≤ s ^ 2 + 1 := by
      have hle : E.ncard ≤ D'.ncard := Set.ncard_le_ncard (fun _ h => h.1)
      omega
    have hrow : ∀ m ∈ Fx_fin, (Ex_fin.filter (fun y => Meets m y)).card = s := by
      intro m hm
      have hm_Fx : m ∈ F_x := (Finset.mem_filter.mp hm).2
      let All_m : Finset (PG1 F) := Finset.univ.filter (fun y => y ∈ E ∧ Meets m y)
      have hall : All_m.card = s + 1 := by
        dsimp only [All_m]
        rw [hset_card]
        exact hdeg_F m hm_Fx.1
      have hx_in : x ∈ All_m := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxE, hm_Fx.2⟩
      have heq_erase : Ex_fin.filter (fun y => Meets m y) = All_m.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          Ex_fin, All_m, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [heq_erase]
      have := Finset.card_erase_add_one hx_in
      omega
    obtain ⟨y₁, hy₁_fin, y₂, hy₂_fin, hy12, h3_1, h3_2⟩ :=
      finset_double_count_two_heavy Fx_fin Ex_fin Meets hs2 hFx_fin_card hEx_fin_card hE_le hrow
    have hy₁Ex : y₁ ∈ E \ {x} := (Finset.mem_filter.mp hy₁_fin).2
    have hy₂Ex : y₂ ∈ E \ {x} := (Finset.mem_filter.mp hy₂_fin).2
    have hconv : ∀ y, (Fx_fin.filter (fun m => Meets m y)).card =
        ({m ∈ F_x | Meets m y}).ncard := by
      intro y
      have hflt : Fx_fin.filter (fun m => Meets m y) =
          Finset.univ.filter (fun m => m ∈ F_x ∧ Meets m y) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fx_fin]
      rw [hflt, hset_card]
    exact quadratic_fLinear_of_three_heavy hq N_K F_x hFx_card
      (Ne.symm (Set.mem_singleton_iff.not.mp hy₁Ex.2))
      (Ne.symm (Set.mem_singleton_iff.not.mp hy₂Ex.2))
      hy12 (fun m hm => hm.2) (hconv y₁ ▸ h3_1) (hconv y₂ ▸ h3_2)

/-- **Quadratic case `q = s ^ 2` (Le, Lemma 4.2)**:
whenever `Fintype.card F = (Nat.card K) ^ 2`, `3 ≤ D.ncard`, `D'.ncard = D.ncard`,
`2 * D.ncard ≤ Fintype.card F + 1`, and `M_K : (F × F) ≃ₗ[K] (F × F)` maps `connSet F D` to
`connSet F D'`, there exists a semilinear permutation `g` mapping `connSet F D` to `connSet F D'`.
-/
theorem quadratic_semilinear {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} {d : ℕ} (hd1 : 1 ≤ d) (hq_p : Nat.card F = ringChar F ^ d)
    (K : Subfield F) (hq : Fintype.card F = Nat.card K ^ 2)
    (hD3 : 3 ≤ D.ncard) (hcard_eq : D'.ncard = D.ncard)
    (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (M_K : (F × F) ≃ₗ[K] (F × F))
    (hM_K : ∀ w : F × F, w ∈ connSet F D ↔ M_K w ∈ connSet F D') :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  have hsymm_conn : ∀ w : F × F, w ∈ connSet F D' ↔ M_K.symm w ∈ connSet F D := fun w => by
    have := (hM_K (M_K.symm w)).symm
    rwa [M_K.apply_symm_apply] at this
  rcases quadratic_conj_isFLinear_or_lines hq hcard_eq.symm (hcard_eq ▸ h2D) M_K.symm hsymm_conn
    with hlines' | hFlin
  · obtain ⟨g', hg'_semi, hg'_conn⟩ :=
      net_iso_implies_semilinear (hcard_eq ▸ hD3) M_K.symm.toAddEquiv hsymm_conn hlines'
    refine ⟨g'.symm, hg'_semi.symm, fun w => ?_⟩
    have := (hg'_conn (g'.symm w)).symm
    rwa [g'.apply_symm_apply] at this
  · exact semilinear_of_conj_scalar_isFLinear hd1 hq_p M_K.toAddEquiv hM_K
      (fun c lam v => hFlin c lam v)

end QuadraticSemilinear

end MPY2612Sec1
