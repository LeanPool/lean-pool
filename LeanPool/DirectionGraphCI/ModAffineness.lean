/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModBasics
public import LeanPool.DirectionGraphCI.ModDirTheorem

/-! # Prime-subfield affine maps and direction-graph isomorphisms -/

@[expose] public section

namespace MPY2612Sec1

section SubmoduleOfDir

theorem mem_submodule_iff_mk_eq {F : Type*} [Field F] {d : PG1 F} {w : F × F} (hw : w ≠ 0) :
    w ∈ d.submodule ↔ Projectivization.mk F w hw = d := by
  induction d using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton,
      Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨a, rfl⟩
      have ha : a ≠ 0 := fun ha0 => hw (by simp [ha0])
      exact ⟨Units.mk0 a ha, rfl⟩
    · rintro ⟨c, hc⟩
      exact ⟨(c : F), by simpa [Units.smul_def] using hc⟩

theorem submodule_eq_insert_connSet {F : Type*} [Field F] (d : PG1 F) :
    (d.submodule : Set (F × F)) = insert 0 (connSet F {d}) := by
  ext w
  by_cases hw : w = 0
  · subst hw
    simp
  · simp only [SetLike.mem_coe, Set.mem_insert_iff, hw, false_or, mem_connSet,
      Set.mem_singleton_iff]
    rw [mem_submodule_iff_mk_eq hw]
    exact ⟨fun h => ⟨hw, h⟩, fun ⟨_, h⟩ => h⟩

theorem ncard_dir_submodule {F : Type*} [Field F] [Fintype F] (d : PG1 F) :
    (d.submodule : Set (F × F)).ncard = Fintype.card F := by
  rw [submodule_eq_insert_connSet,
    Set.ncard_insert_of_notMem (zero_not_mem_connSet {d}),
    ncard_connSet_singleton]
  have := Fintype.one_lt_card (α := F)
  omega

theorem dir_submodule_injective {F : Type*} [Field F] :
    Function.Injective (Projectivization.submodule : PG1 F → Submodule F (F × F)) := by
  intro d₁ d₂ heq
  induction d₁ using Projectivization.ind with
  | h v hv =>
    have hmem : v ∈ d₂.submodule := by
      rw [← heq]
      exact (mem_submodule_iff_mk_eq hv).mpr rfl
    exact (mem_submodule_iff_mk_eq hv).mp hmem

theorem dir_submodule_inf_eq_bot {F : Type*} [Field F] {d₁ d₂ : PG1 F} (hne : d₁ ≠ d₂) :
    d₁.submodule ⊓ d₂.submodule = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf] at hw
  by_contra hw0
  have h1 := (mem_submodule_iff_mk_eq hw0).mp hw.1
  have h2 := (mem_submodule_iff_mk_eq hw0).mp hw.2
  exact hne (h1.symm.trans h2)

theorem dir_submodule_sup_eq_top {F : Type*} [Field F] {d₁ d₂ : PG1 F} (hne : d₁ ≠ d₂) :
    d₁.submodule ⊔ d₂.submodule = ⊤ := by
  rw [eq_top_iff]
  intro w _
  induction d₁ using Projectivization.ind with
  | h v₁ hv₁ =>
    induction d₂ using Projectivization.ind with
    | h v₂ hv₂ =>
      have hdet : det2 v₁ v₂ ≠ 0 := mt (mk_eq_mk_iff_det2_eq_zero hv₁ hv₂).mpr hne
      let L := linearEquivOfBasis2 v₁ v₂ hdet
      let p := L.symm w
      have hw_eq : w = p.1 • v₁ + p.2 • v₂ := by
        have hLw : L p = w := L.apply_symm_apply w
        rw [← hLw]
        change (p.1 * v₁.1 + p.2 * v₂.1, p.1 * v₁.2 + p.2 * v₂.2) = _
        rfl
      rw [hw_eq]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
        exact ⟨p.1, rfl⟩
      · rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
        exact ⟨p.2, rfl⟩

theorem linearEquiv_image_dir_submodule {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    (d : PG1 F) :
    L '' (d.submodule : Set (F × F)) = ((pg1Map L d).submodule : Set (F × F)) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hLu0 : L u ≠ 0 := fun hz => hu0 (L.injective (hz.trans L.map_zero.symm))
      rw [SetLike.mem_coe, mem_submodule_iff_mk_eq hLu0]
      have hud : Projectivization.mk F u hu0 = d := (mem_submodule_iff_mk_eq hu0).mp hu
      rw [← hud, pg1Map_mk]
  · intro hw
    refine ⟨L.symm w, ?_, L.apply_symm_apply w⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hLw0 : L.symm w ≠ 0 := fun hz => hw0 (L.symm.injective (hz.trans L.symm.map_zero.symm))
      rw [SetLike.mem_coe, mem_submodule_iff_mk_eq hLw0]
      have hwd : Projectivization.mk F w hw0 = pg1Map L d :=
        (mem_submodule_iff_mk_eq hw0).mp hw
      apply (pg1Map L).injective
      rw [pg1Map_mk, ← hwd]
      congr 1
      exact L.apply_symm_apply w

@[simp]
theorem mem_pInfty_submodule {F : Type*} [Field F] (p : F × F) :
    p ∈ (pInfty F).submodule ↔ p.1 = 0 := by
  change p ∈ (Projectivization.mk F (0, 1) (by simp)).submodule ↔ p.1 = 0
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.2, by ext <;> simp [h]⟩

@[simp]
theorem mem_pZero_submodule {F : Type*} [Field F] (p : F × F) :
    p ∈ (pZero F).submodule ↔ p.2 = 0 := by
  change p ∈ (Projectivization.mk F (1, 0) (by simp)).submodule ↔ p.2 = 0
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.1, by ext <;> simp [h]⟩

@[simp]
theorem mem_pOne_submodule {F : Type*} [Field F] (p : F × F) :
    p ∈ (pOne F).submodule ↔ p.1 = p.2 := by
  change p ∈ (Projectivization.mk F (1, 1) (by simp)).submodule ↔ p.1 = p.2
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.1, by ext <;> simp [h]⟩

/-- Slope embedding `t ↦ [(1, t)]` into `PG1 F \ {pInfty F}`. -/
def slopeDir {F : Type*} [Field F] (t : F) : PG1 F :=
  Projectivization.mk F (1, t) (by simp)

theorem slopeDir_injective {F : Type*} [Field F] : Function.Injective (slopeDir (F := F)) := by
  intro t₁ t₂ h
  have hd := (mk_eq_mk_iff_det2_eq_zero (by simp) (by simp)).mp h
  unfold det2 at hd
  dsimp at hd
  linear_combination -hd

theorem slopeDir_ne_pInfty {F : Type*} [Field F] (t : F) : slopeDir t ≠ pInfty F := by
  intro h
  have hd := (mk_eq_mk_iff_det2_eq_zero (by simp) (by simp)).mp h
  simp [det2] at hd

theorem eq_pInfty_or_exists_slopeDir {F : Type*} [Field F] (d : PG1 F) :
    d = pInfty F ∨ ∃ t : F, d = slopeDir t := by
  induction d using Projectivization.ind with
  | h v hv =>
    by_cases hv1 : v.1 = 0
    · left
      have hv2 : v.2 ≠ 0 := fun hv2 => hv (Prod.ext hv1 hv2)
      change Projectivization.mk F v hv = Projectivization.mk F (0, 1) (by simp)
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 v.2 hv2, ?_⟩
      rw [Units.smul_def]
      ext <;> simp [hv1]
    · right
      refine ⟨v.2 * v.1⁻¹, ?_⟩
      rw [slopeDir, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 v.1 hv1, ?_⟩
      rw [Units.smul_def]
      ext
      · dsimp; exact mul_one v.1
      · dsimp; rw [mul_comm, inv_mul_cancel_right₀ hv1 v.2]

@[simp]
theorem mem_slopeDir_submodule {F : Type*} [Field F] (t : F) (p : F × F) :
    p ∈ (slopeDir t).submodule ↔ p.2 = t * p.1 := by
  rw [slopeDir, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; dsimp; ring
  · intro h
    refine ⟨p.1, ?_⟩
    ext
    · dsimp; exact mul_one p.1
    · dsimp; rw [h, mul_comm]

end SubmoduleOfDir

section ThreeCosetsLemmas

/-- **Additive three-line stabilizer** (used in the proof of Le’s Lemma 2.2).
Any additive endomorphism `f : (W × W) →+ (W × W)` preserving the two coordinate axes and
the diagonal has the form
`f (x, y) = (u x, u y)` for an additive endomorphism `u : W →+ W`. -/
theorem addMonoidHom_stabilizing_three_lines {W : Type*} [AddCommGroup W]
    (f : (W × W) →+ (W × W))
    (h1 : ∀ x : W, (f (x, 0)).2 = 0)
    (h2 : ∀ y : W, (f (0, y)).1 = 0)
    (h3 : ∀ w : W, (f (w, w)).1 = (f (w, w)).2) :
    ∃ u : W →+ W, ∀ x y : W, f (x, y) = (u x, u y) := by
  let u : W →+ W :=
    { toFun := fun x => (f (x, 0)).1
      map_zero' := by change (f 0).1 = 0; rw [f.map_zero]; rfl
      map_add' := fun x y => by
        have := congrArg Prod.fst (f.map_add (x, 0) (y, 0))
        simpa using this }
  have hv_eq : ∀ w : W, (f (0, w)).2 = u w := by
    intro w
    have hsplit : (w, w) = (w, (0 : W)) + (0, w) := by ext <;> simp
    have hf := f.map_add (w, 0) (0, w)
    rw [← hsplit] at hf
    have hfst := congrArg Prod.fst hf
    have hsnd := congrArg Prod.snd hf
    dsimp at hfst hsnd
    rw [h2 w, add_zero] at hfst
    rw [h1 w, zero_add] at hsnd
    have hdiag := h3 w
    rw [hfst, hsnd] at hdiag
    exact hdiag.symm
  refine ⟨u, fun x y => ?_⟩
  have hsplit : (x, y) = (x, (0 : W)) + (0, y) := by ext <;> simp
  rw [hsplit, f.map_add]
  ext <;> dsimp
  · rw [h2 y, add_zero]; rfl
  · rw [h1 x, zero_add, hv_eq y]

/-- Equivalence form of the additive three-line stabilizer. An additive equivalence
`f : (W × W) ≃+ (W × W)` stabilizing the two coordinate axes and the diagonal acts
coordinatewise via an `u : W ≃+ W`. -/
theorem addEquiv_stabilizing_three_lines {W : Type*} [AddCommGroup W]
    (f : (W × W) ≃+ (W × W))
    (h1 : ∀ x : W, (f (x, 0)).2 = 0)
    (h2 : ∀ y : W, (f (0, y)).1 = 0)
    (h3 : ∀ w : W, (f (w, w)).1 = (f (w, w)).2) :
    ∃ u : W ≃+ W, ∀ x y : W, f (x, y) = (u x, u y) := by
  obtain ⟨u, hu⟩ := addMonoidHom_stabilizing_three_lines f.toAddMonoidHom h1 h2 h3
  have hfx : ∀ x y : W, f (x, y) = (u x, u y) := hu
  have hinj : Function.Injective u := fun x₁ x₂ heq => by
    have := f.injective (by rw [hfx, hfx, heq] : f (x₁, 0) = f (x₂, 0))
    exact congrArg Prod.fst this
  have hsurj : Function.Surjective u := fun y => by
    obtain ⟨p, hp⟩ := f.surjective (y, 0)
    refine ⟨p.1, ?_⟩
    rw [← Prod.eta p, hfx] at hp
    exact congrArg Prod.fst hp
  exact ⟨AddEquiv.ofBijective u ⟨hinj, hsurj⟩, hfx⟩

/-- Coordinate identification for three pairwise complementary additive subgroups `U₁, U₂, U₃ ≤ V`:
gives `Φ : (U₃ × U₃) ≃+ V` identifying `U₃ × {0}` with `U₁`, `{0} × U₃` with `U₂`, and
`Δ_{U₃}` with `U₃`. -/
private theorem exists_threeAddSubgroupsCoord {V : Type*} [AddCommGroup V]
    (U₁ U₂ U₃ : AddSubgroup V)
    (h12_inf : U₁ ⊓ U₂ = ⊥) (h12_sup : U₁ ⊔ U₂ = ⊤)
    (h13_inf : U₁ ⊓ U₃ = ⊥) (h13_sup : U₁ ⊔ U₃ = ⊤)
    (h23_inf : U₂ ⊓ U₃ = ⊥) (h23_sup : U₂ ⊔ U₃ = ⊤) :
    ∃ Φ : (U₃ × U₃) ≃+ V,
      (∀ v : V, v ∈ U₁ ↔ (Φ.symm v).2 = 0) ∧
      (∀ v : V, v ∈ U₂ ↔ (Φ.symm v).1 = 0) ∧
      (∀ v : V, v ∈ U₃ ↔ (Φ.symm v).1 = (Φ.symm v).2) := by
  classical
  have hex12 : ∀ v : V, ∃ u₁ : U₁, ∃ u₂ : U₂, (u₁ : V) + (u₂ : V) = v := by
    intro v
    have hv : v ∈ U₁ ⊔ U₂ := by rw [h12_sup]; trivial
    rw [AddSubgroup.mem_sup] at hv
    obtain ⟨a, ha, b, hb, hab⟩ := hv
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  choose p₁ p₂ hp12 using hex12
  have hunq12 : ∀ {a₁ a₁' : U₁} {a₂ a₂' : U₂},
      (a₁ : V) + (a₂ : V) = (a₁' : V) + (a₂' : V) → a₁ = a₁' ∧ a₂ = a₂' := by
    intro a₁ a₁' a₂ a₂' heq
    have hsub : (a₁ : V) - (a₁' : V) = (a₂' : V) - (a₂ : V) :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [heq, add_comm])
    have hmem : (a₁ : V) - (a₁' : V) ∈ U₁ ⊓ U₂ :=
      ⟨U₁.sub_mem a₁.property a₁'.property, hsub ▸ U₂.sub_mem a₂'.property a₂.property⟩
    rw [h12_inf, AddSubgroup.mem_bot] at hmem
    have ha1_eq : (a₁ : V) = (a₁' : V) := sub_eq_zero.mp hmem
    have ha2_eq : (a₂ : V) = (a₂' : V) := by
      have : (a₂' : V) - (a₂ : V) = 0 := hsub ▸ hmem
      exact (sub_eq_zero.mp this).symm
    exact ⟨Subtype.ext ha1_eq, Subtype.ext ha2_eq⟩
  have hp1_0 : p₁ 0 = 0 :=
    (hunq12 (a₁ := p₁ 0) (a₁' := 0) (a₂ := p₂ 0) (a₂' := 0) (by simp [hp12 0])).1
  have hp2_0 : p₂ 0 = 0 :=
    (hunq12 (a₁ := p₁ 0) (a₁' := 0) (a₂ := p₂ 0) (a₂' := 0) (by simp [hp12 0])).2
  have hp1_add : ∀ x y : V, p₁ (x + y) = p₁ x + p₁ y := fun x y =>
    (hunq12 (a₁ := p₁ (x + y)) (a₁' := p₁ x + p₁ y) (a₂ := p₂ (x + y)) (a₂' := p₂ x + p₂ y) (by
      rw [hp12 (x + y), AddSubgroup.coe_add, AddSubgroup.coe_add]
      calc x + y = ((p₁ x : V) + (p₂ x : V)) + ((p₁ y : V) + (p₂ y : V)) := by rw [hp12 x, hp12 y]
        _ = ((p₁ x : V) + (p₁ y : V)) + ((p₂ x : V) + (p₂ y : V)) := add_add_add_comm _ _ _ _)).1
  have hp2_add : ∀ x y : V, p₂ (x + y) = p₂ x + p₂ y := fun x y =>
    (hunq12 (a₁ := p₁ (x + y)) (a₁' := p₁ x + p₁ y) (a₂ := p₂ (x + y)) (a₂' := p₂ x + p₂ y) (by
      rw [hp12 (x + y), AddSubgroup.coe_add, AddSubgroup.coe_add]
      calc x + y = ((p₁ x : V) + (p₂ x : V)) + ((p₁ y : V) + (p₂ y : V)) := by rw [hp12 x, hp12 y]
        _ = ((p₁ x : V) + (p₁ y : V)) + ((p₂ x : V) + (p₂ y : V)) := add_add_add_comm _ _ _ _)).2
  have hbij1 : Function.Bijective (fun w : U₃ => p₁ (w : V)) := by
    refine ⟨fun w₁ w₂ heq => ?_, fun u₁ => ?_⟩
    · have hsub : ((w₁ - w₂ : U₃) : V) = (p₁ (w₁ - w₂ : V) : V) + (p₂ (w₁ - w₂ : V) : V) :=
        (hp12 _).symm
      have hp1_sub0 : p₁ ((w₁ : V) - (w₂ : V)) = 0 := by
        dsimp at heq
        have hneg : p₁ (-(w₂ : V)) = -p₁ (w₂ : V) :=
          eq_neg_of_add_eq_zero_left (by rw [← hp1_add, neg_add_cancel, hp1_0])
        rw [sub_eq_add_neg, hp1_add, hneg, heq, add_neg_cancel]
      rw [AddSubgroup.coe_sub, hp1_sub0, AddSubgroup.coe_zero, zero_add] at hsub
      have hmem : ((w₁ : V) - (w₂ : V)) ∈ U₂ ⊓ U₃ := ⟨hsub ▸ (p₂ _).property,
          U₃.sub_mem w₁.property w₂.property⟩
      rw [h23_inf, AddSubgroup.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · have hv : (u₁ : V) ∈ U₂ ⊔ U₃ := by rw [h23_sup]; trivial
      rw [AddSubgroup.mem_sup] at hv
      obtain ⟨b, hb, c, hc, hbc⟩ := hv
      refine ⟨⟨c, hc⟩, ?_⟩
      have heq : (p₁ c : V) + ((p₂ c : V) + b) = (u₁ : V) + 0 := by
        rw [← add_assoc, hp12 c, add_comm c b, hbc, add_zero]
      exact (hunq12 (a₁ := p₁ c) (a₁' := u₁) (a₂ := ⟨(p₂ c : V) + b, U₂.add_mem (p₂ c).property hb⟩)
        (a₂' := 0) heq).1
  have hbij2 : Function.Bijective (fun w : U₃ => p₂ (w : V)) := by
    refine ⟨fun w₁ w₂ heq => ?_, fun u₂ => ?_⟩
    · have hsub : ((w₁ - w₂ : U₃) : V) = (p₁ (w₁ - w₂ : V) : V) + (p₂ (w₁ - w₂ : V) : V) :=
        (hp12 _).symm
      have hp2_sub0 : p₂ ((w₁ : V) - (w₂ : V)) = 0 := by
        dsimp at heq
        have hneg : p₂ (-(w₂ : V)) = -p₂ (w₂ : V) :=
          eq_neg_of_add_eq_zero_left (by rw [← hp2_add, neg_add_cancel, hp2_0])
        rw [sub_eq_add_neg, hp2_add, hneg, heq, add_neg_cancel]
      rw [AddSubgroup.coe_sub, hp2_sub0, AddSubgroup.coe_zero, add_zero] at hsub
      have hmem : ((w₁ : V) - (w₂ : V)) ∈ U₁ ⊓ U₃ := ⟨hsub ▸ (p₁ _).property,
          U₃.sub_mem w₁.property w₂.property⟩
      rw [h13_inf, AddSubgroup.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · have hv : (u₂ : V) ∈ U₁ ⊔ U₃ := by rw [h13_sup]; trivial
      rw [AddSubgroup.mem_sup] at hv
      obtain ⟨a, ha, c, hc, hac⟩ := hv
      refine ⟨⟨c, hc⟩, ?_⟩
      have heq : (a + (p₁ c : V)) + (p₂ c : V) = 0 + (u₂ : V) := by
        rw [add_assoc, hp12 c, hac, zero_add]
      exact (hunq12 (a₁ := ⟨a + (p₁ c : V), U₁.add_mem ha (p₁ c).property⟩) (a₁' := 0)
        (a₂ := p₂ c) (a₂' := u₂) heq).2
  let e₁ : U₃ ≃ U₁ := Equiv.ofBijective _ hbij1
  let e₂ : U₃ ≃ U₂ := Equiv.ofBijective _ hbij2
  have he1_0 : e₁ 0 = 0 := by change p₁ 0 = 0; exact hp1_0
  have he2_0 : e₂ 0 = 0 := by change p₂ 0 = 0; exact hp2_0
  let Φ : (U₃ × U₃) ≃+ V :=
    { toFun := fun q => (e₁ q.1 : V) + (e₂ q.2 : V)
      invFun := fun v => (e₁.symm (p₁ v), e₂.symm (p₂ v))
      left_inv := fun q => by
        have h := hunq12 (a₁ := p₁ ((e₁ q.1 : V) + (e₂ q.2 : V))) (a₁' := e₁ q.1)
          (a₂ := p₂ ((e₁ q.1 : V) + (e₂ q.2 : V))) (a₂' := e₂ q.2) (hp12 _)
        ext <;> dsimp
        · rw [h.1, e₁.symm_apply_apply]
        · rw [h.2, e₂.symm_apply_apply]
      right_inv := fun v => by
        change (e₁ (e₁.symm (p₁ v)) : V) + (e₂ (e₂.symm (p₂ v)) : V) = v
        rw [e₁.apply_symm_apply, e₂.apply_symm_apply, hp12 v]
      map_add' := fun q r => by
        change (p₁ ((q.1 : V) + (r.1 : V)) : V) + (p₂ ((q.2 : V) + (r.2 : V)) : V) =
          ((p₁ (q.1 : V) : V) + (p₂ (q.2 : V) : V)) + ((p₁ (r.1 : V) : V) + (p₂ (r.2 : V) : V))
        rw [hp1_add, hp2_add, AddSubgroup.coe_add, AddSubgroup.coe_add]
        exact add_add_add_comm _ _ _ _ }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro v
    change v ∈ U₁ ↔ e₂.symm (p₂ v) = 0
    constructor
    · intro hv
      have h := (hunq12 (a₁ := p₁ v) (a₁' := ⟨v, hv⟩) (a₂ := p₂ v) (a₂' := 0)
        (by simpa using hp12 v)).2
      rw [h, ← he2_0, e₂.symm_apply_apply]
    · intro h0
      have hp2v : p₂ v = 0 := by
        have := congrArg e₂ h0
        rwa [e₂.apply_symm_apply, he2_0] at this
      have hv_eq := hp12 v
      rw [hp2v, AddSubgroup.coe_zero, add_zero] at hv_eq
      rw [← hv_eq]
      exact (p₁ v).property
  · intro v
    change v ∈ U₂ ↔ e₁.symm (p₁ v) = 0
    constructor
    · intro hv
      have h := (hunq12 (a₁ := p₁ v) (a₁' := 0) (a₂ := p₂ v) (a₂' := ⟨v, hv⟩)
        (by simpa using hp12 v)).1
      rw [h, ← he1_0, e₁.symm_apply_apply]
    · intro h0
      have hp1v : p₁ v = 0 := by
        have := congrArg e₁ h0
        rwa [e₁.apply_symm_apply, he1_0] at this
      have hv_eq := hp12 v
      rw [hp1v, AddSubgroup.coe_zero, zero_add] at hv_eq
      rw [← hv_eq]
      exact (p₂ v).property
  · intro v
    change v ∈ U₃ ↔ e₁.symm (p₁ v) = e₂.symm (p₂ v)
    constructor
    · intro hv
      let w : U₃ := ⟨v, hv⟩
      have he1w : e₁.symm (p₁ v) = w := e₁.symm_apply_apply w
      have he2w : e₂.symm (p₂ v) = w := e₂.symm_apply_apply w
      rw [he1w, he2w]
    · intro heq
      let w : U₃ := e₁.symm (p₁ v)
      have hp1w : e₁ w = p₁ v := e₁.apply_symm_apply (p₁ v)
      have hp2w : e₂ w = p₂ v := by rw [show w = e₂.symm (p₂ v) from heq, e₂.apply_symm_apply]
      have hv_eq : v = (w : V) := by
        calc v = (p₁ v : V) + (p₂ v : V) := (hp12 v).symm
          _ = (e₁ w : V) + (e₂ w : V) := by rw [hp1w, hp2w]
          _ = (p₁ (w : V) : V) + (p₂ (w : V) : V) := rfl
          _ = (w : V) := hp12 (w : V)
      rw [hv_eq]
      exact w.property

/-- **Additive-group generalization of the claim in MPY (2026), Section 3.**
The source uses a bijection of finite prime-field vector spaces mapping cosets onto cosets.
Here each triple consists of pairwise complementary additive subgroups. An origin-preserving
map taking each source coset into a corresponding target coset is additive. -/
theorem map_add_of_three_cosets {V V' : Type*} [AddCommGroup V] [AddCommGroup V']
    (U₁ U₂ U₃ : AddSubgroup V) (L₁ L₂ L₃ : AddSubgroup V')
    (hU12i : U₁ ⊓ U₂ = ⊥) (hU12s : U₁ ⊔ U₂ = ⊤)
    (hU13i : U₁ ⊓ U₃ = ⊥) (hU13s : U₁ ⊔ U₃ = ⊤)
    (hU23i : U₂ ⊓ U₃ = ⊥) (hU23s : U₂ ⊔ U₃ = ⊤)
    (hL12i : L₁ ⊓ L₂ = ⊥) (hL12s : L₁ ⊔ L₂ = ⊤)
    (hL13i : L₁ ⊓ L₃ = ⊥) (hL13s : L₁ ⊔ L₃ = ⊤)
    (hL23i : L₂ ⊓ L₃ = ⊥) (hL23s : L₂ ⊔ L₃ = ⊤)
    (f : V → V') (hf0 : f 0 = 0)
    (hcos1 : ∀ x : V, ∀ u ∈ U₁, f (x + u) - f x ∈ L₁)
    (hcos2 : ∀ x : V, ∀ u ∈ U₂, f (x + u) - f x ∈ L₂)
    (hcos3 : ∀ x : V, ∀ u ∈ U₃, f (x + u) - f x ∈ L₃) :
    ∀ x y : V, f (x + y) = f x + f y := by
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3⟩ :=
    exists_threeAddSubgroupsCoord U₁ U₂ U₃ hU12i hU12s hU13i hU13s hU23i hU23s
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ :=
    exists_threeAddSubgroupsCoord L₁ L₂ L₃ hL12i hL12s hL13i hL13s hL23i hL23s
  let g : U₃ × U₃ → L₃ × L₃ := fun p => Ψ.symm (f (Φ p))
  have hg0 : g (0, 0) = (0, 0) := by
    change Ψ.symm (f (Φ 0)) = 0
    rw [Φ.map_zero, hf0, Ψ.symm.map_zero]
  have hg1 : ∀ p : U₃ × U₃, ∀ a : U₃, (g (p + (a, 0)) - g p).2 = 0 := by
    intro p a
    have ha : Φ (a, 0) ∈ U₁ := (hΦ1 _).mpr (by rw [Φ.symm_apply_apply])
    have hL : f (Φ p + Φ (a, 0)) - f (Φ p) ∈ L₁ := hcos1 (Φ p) _ ha
    rw [← Φ.map_add, hΨ1] at hL
    simpa [g, map_sub] using hL
  have hg2 : ∀ p : U₃ × U₃, ∀ b : U₃, (g (p + (0, b)) - g p).1 = 0 := by
    intro p b
    have hb : Φ (0, b) ∈ U₂ := (hΦ2 _).mpr (by rw [Φ.symm_apply_apply])
    have hL : f (Φ p + Φ (0, b)) - f (Φ p) ∈ L₂ := hcos2 (Φ p) _ hb
    rw [← Φ.map_add, hΨ2] at hL
    simpa [g, map_sub] using hL
  have hg3 : ∀ p : U₃ × U₃, ∀ w : U₃, (g (p + (w, w)) - g p).1 = (g (p + (w, w)) - g p).2 := by
    intro p w
    have hw : Φ (w, w) ∈ U₃ := (hΦ3 _).mpr (by rw [Φ.symm_apply_apply])
    have hL : f (Φ p + Φ (w, w)) - f (Φ p) ∈ L₃ := hcos3 (Φ p) _ hw
    rw [← Φ.map_add, hΨ3] at hL
    simpa [g, map_sub] using hL
  let u : U₃ → L₃ := fun a => (g (a, 0)).1
  let v : U₃ → L₃ := fun b => (g (0, b)).2
  have hg_pair : ∀ a b : U₃, g (a, b) = (u a, v b) := by
    intro a b
    have hfst : (g (a, b)).1 = u a := by
      have h := hg2 (a, 0) b
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.fst_sub, sub_eq_zero] at h
      exact h
    have hsnd : (g (a, b)).2 = v b := by
      have h := hg1 (0, b) a
      simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.snd_sub, sub_eq_zero] at h
      exact h
    exact Prod.ext hfst hsnd
  have huv : ∀ a : U₃, v a = u a := by
    intro a
    have h := hg3 (0, 0) a
    simp only [Prod.mk_add_mk, zero_add, hg0, Prod.fst_sub, Prod.snd_sub, sub_zero, hg_pair] at h
    exact h.symm
  have hu_add : ∀ a b : U₃, u (a + b) = u a + u b := by
    intro a b
    have h := hg3 (0, b) a
    have hsum : ((0 : U₃), b) + (a, a) = (a, a + b) := by
      ext <;> simp [add_comm]
    rw [hsum, hg_pair a (a + b), hg_pair 0 b, huv (a + b), huv b] at h
    have h0 : u 0 = 0 := by
      have := congrArg Prod.fst hg0
      exact this
    simp only [h0, Prod.fst_sub, Prod.snd_sub, sub_zero] at h
    exact eq_add_of_sub_eq h.symm
  have hg_add : ∀ p q : U₃ × U₃, g (p + q) = g p + g q := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Prod.mk_add_mk, hg_pair, huv, hu_add]
  intro x y
  have hf_eq : ∀ z : V, f z = Ψ (g (Φ.symm z)) := fun z => by
    simp [g]
  rw [hf_eq (x + y), hf_eq x, hf_eq y, Φ.symm.map_add, hg_add, Ψ.map_add]

end ThreeCosetsLemmas

section NetIsoWithoutG2

/-- Normalized helper for `net_iso_implies_semilinear`: once `N₀` fixes the three standard
subspaces `pInfty F`, `pZero F`, `pOne F` and maps every `1`-dimensional `F`-subspace in `D₀`
onto a `1`-dimensional `F`-subspace, some field automorphism `τ : F ≃+* F` acts coordinatewise
to map `connSet F D₀` onto `connSet F D₀'`. -/
private theorem exists_ringEquivProd_of_norm_net_iso {F : Type*} [Field F] [Finite F]
    {D₀ D₀' : Set (PG1 F)}
    (N₀ : (F × F) ≃+ (F × F))
    (hN0_conn : ∀ w, w ∈ connSet F D₀ ↔ N₀ w ∈ connSet F D₀')
    (hN0_sub : ∀ d ∈ D₀, ∃ d' : PG1 F,
      N₀ '' (d.submodule : Set (F × F)) = (d'.submodule : Set (F × F)))
    (hfix_inf : N₀ '' ((pInfty F).submodule : Set (F × F)) = ((pInfty F).submodule : Set (F × F)))
    (hfix_0 : N₀ '' ((pZero F).submodule : Set (F × F)) = ((pZero F).submodule : Set (F × F)))
    (hfix_1 : N₀ '' ((pOne F).submodule : Set (F × F)) = ((pOne F).submodule : Set (F × F))) :
    ∃ τ : F ≃+* F, ∀ w, w ∈ connSet F D₀ ↔ ringEquivProd τ w ∈ connSet F D₀' := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨u₀, hu₀⟩ := addEquiv_stabilizing_three_lines N₀
    (fun x => by
      have : N₀ (x, 0) ∈ ((pZero F).submodule : Set (F × F)) := by
        rw [← hfix_0]; exact ⟨(x, 0), by simp, rfl⟩
      exact (mem_pZero_submodule _).mp this)
    (fun y => by
      have : N₀ (0, y) ∈ ((pInfty F).submodule : Set (F × F)) := by
        rw [← hfix_inf]; exact ⟨(0, y), by simp, rfl⟩
      exact (mem_pInfty_submodule _).mp this)
    (fun w => by
      have : N₀ (w, w) ∈ ((pOne F).submodule : Set (F × F)) := by
        rw [← hfix_1]; exact ⟨(w, w), by simp, rfl⟩
      exact (mem_pOne_submodule _).mp this)
  have hu0_1_ne : u₀ 1 ≠ 0 := fun h => one_ne_zero (u₀.injective (h.trans u₀.map_zero.symm))
  let c₀ : Fˣ := Units.mk0 (u₀ 1)⁻¹ (inv_ne_zero hu0_1_ne)
  let u₁ : F ≃+ F :=
    { toFun := fun x => (c₀ : F) * u₀ x
      invFun := fun y => u₀.symm ((↑c₀⁻¹ : F) * y)
      left_inv := fun x => by
        dsimp
        have : (↑c₀⁻¹ : F) * ((c₀ : F) * u₀ x) = u₀ x := inv_mul_cancel_left₀ (Units.ne_zero c₀) _
        rw [this, u₀.symm_apply_apply]
      right_inv := fun y => by
        dsimp
        rw [u₀.apply_symm_apply]
        exact mul_inv_cancel_left₀ (Units.ne_zero c₀) y
      map_add' := fun x y => by rw [u₀.map_add, mul_add] }
  have hu1_1 : u₁ 1 = 1 := inv_mul_cancel₀ hu0_1_ne
  let scaleC₀ : (F × F) ≃ₗ[F] (F × F) :=
    { toFun := fun p => (c₀ : F) • p
      invFun := fun q => (↑c₀⁻¹ : F) • q
      map_add' := fun p q => smul_add _ p q
      map_smul' := fun r p => by ext <;> dsimp <;> ring
      left_inv := fun p => by
        dsimp; rw [smul_smul, Units.inv_mul, one_smul]
      right_inv := fun q => by
        dsimp; rw [smul_smul, Units.mul_inv, one_smul] }
  let N₁ : (F × F) ≃+ (F × F) := N₀.trans scaleC₀.toAddEquiv
  have hN1_apply : ∀ x y : F, N₁ (x, y) = (u₁ x, u₁ y) := fun x y => by
    simp [N₁, hu₀, scaleC₀, u₁]
  have hN1_conn : ∀ w, w ∈ connSet F D₀ ↔ N₁ w ∈ connSet F D₀' := fun w => by
    rw [hN0_conn w]
    exact (smul_mem_connSet_iff c₀ (N₀ w)).symm
  have hN1_sub : ∀ t : F, slopeDir t ∈ D₀ → ∀ x : F, u₁ (t * x) = u₁ t * u₁ x := by
    intro t ht
    obtain ⟨e, he⟩ := hN0_sub (slopeDir t) ht
    have he' : N₁ '' ((slopeDir t).submodule : Set (F × F)) =
        ((pg1Map scaleC₀ e).submodule : Set (F × F)) := by
      calc N₁ '' ((slopeDir t).submodule : Set (F × F))
          = (scaleC₀ ∘ N₀) '' ((slopeDir t).submodule : Set (F × F)) := rfl
        _ = scaleC₀ '' (N₀ '' ((slopeDir t).submodule : Set (F × F))) := Set.image_comp _ _ _
        _ = ((pg1Map scaleC₀ e).submodule : Set (F × F)) := by
              rw [he, linearEquiv_image_dir_submodule]
    have hmem1 : (1, u₁ t) ∈ ((pg1Map scaleC₀ e).submodule : Set (F × F)) := by
      rw [← he']
      refine ⟨(1, t), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_slopeDir_submodule]; ring
      · rw [hN1_apply, hu1_1]
    have he_eq : pg1Map scaleC₀ e = slopeDir (u₁ t) :=
      ((mem_submodule_iff_mk_eq (by simp : ((1 : F), u₁ t) ≠ 0)).mp hmem1).symm
    rw [he_eq] at he'
    intro x
    have hmemx : (u₁ x, u₁ (t * x)) ∈ ((slopeDir (u₁ t)).submodule : Set (F × F)) := by
      rw [← he']
      exact ⟨(x, t * x), (mem_slopeDir_submodule t (x, t * x)).mpr rfl, hN1_apply x (t * x)⟩
    exact (mem_slopeDir_submodule (u₁ t) _).mp hmemx
  let R : Subring F :=
    { carrier := {t : F | ∀ x : F, u₁ (t * x) = u₁ t * u₁ x}
      mul_mem' := @fun s t hs ht => by
        have hst1 : u₁ (s * t) = u₁ s * u₁ t := by simpa using hs t
        intro x
        rw [mul_assoc, hs (t * x), ht x, ← mul_assoc, hst1]
      one_mem' := fun x => by rw [one_mul, hu1_1, one_mul]
      add_mem' := @fun s t hs ht x => by
        rw [add_mul, u₁.map_add, u₁.map_add, hs x, ht x, add_mul]
      zero_mem' := fun x => by simp
      neg_mem' := @fun t ht x => by
        rw [neg_mul, u₁.map_neg, u₁.map_neg, ht x, neg_mul] }
  let K : Subfield F := subfieldOfSubring R
  let σ : K →+* F :=
    { toFun := fun t => u₁ t.val
      map_one' := hu1_1
      map_mul' := fun s t => by simpa using s.property t.val
      map_zero' := u₁.map_zero
      map_add' := fun s t => u₁.map_add s.val t.val }
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨deg, hq_pow⟩ : ∃ deg : ℕ, Nat.card F = ringChar F ^ deg :=
    ⟨Module.finrank (ZMod (ringChar F)) F, natCard_eq_ringChar_pow_finrank F⟩
  have hdeg1 : 1 ≤ deg := by
    by_contra h0
    have hd0 : deg = 0 := by omega
    rw [hd0, pow_zero, Nat.card_eq_fintype_card] at hq_pow
    exact absurd hq_pow (ne_of_gt Fintype.one_lt_card)
  obtain ⟨k, _, hk_eq⟩ := exists_frobenius_pow_eq_of_ringHom hdeg1 hq_pow K σ
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let τ_hom : F →+* F :=
    { toFun := fun x => x ^ (ringChar F ^ k)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (pow_ne_zero k hp.out.ne_zero)
      map_add' := fun x y => by
        have _ : CharP F (ringChar F) := ringChar.charP F
        exact add_pow_char_pow x y (ringChar F) k }
  have hτ_apply : ∀ x : F, τ_hom x = x ^ (ringChar F ^ k) := fun _ => rfl
  have hτ_inj : Function.Injective τ_hom := RingHom.injective τ_hom
  let τ : F ≃+* F := RingEquiv.ofBijective τ_hom ⟨hτ_inj, Finite.surjective_of_injective hτ_inj⟩
  have hτ_K : ∀ t : F, t ∈ K → τ t = u₁ t := fun t ht => by
    change τ_hom t = σ ⟨t, ht⟩
    rw [hτ_apply, hk_eq ⟨t, ht⟩]
  refine ⟨τ, ?_⟩
  have hsub : ∀ w, w ∈ connSet F D₀ → ringEquivProd τ w ∈ connSet F D₀' := by
    rintro w ⟨hw, hwd⟩
    rcases eq_pInfty_or_exists_slopeDir (Projectivization.mk F w hw) with hinf | ⟨t, ht⟩
    · have hw1 : w.1 = 0 := (mem_pInfty_submodule w).mp ((mem_submodule_iff_mk_eq hw).mpr hinf)
      have hw2 : w.2 ≠ 0 := fun hw2 => hw (Prod.ext hw1 hw2)
      have h01_mem : ((0 : F), (1 : F)) ∈ connSet F D₀ := by
        refine ⟨by simp, ?_⟩
        change pInfty F ∈ D₀
        rwa [← hinf]
      have hN1_01 : N₁ (0, 1) ∈ connSet F D₀' := (hN1_conn (0, 1)).mp h01_mem
      rw [hN1_apply, u₁.map_zero, hu1_1] at hN1_01
      have hτw : ringEquivProd τ w = (τ w.2) • ((0 : F), (1 : F)) := by
        ext
        · change τ w.1 = τ w.2 * 0
          rw [hw1, map_zero, mul_zero]
        · change τ w.2 = τ w.2 * 1
          rw [mul_one]
      have hτw2 : τ w.2 ≠ 0 := fun hz => hw2 (τ.injective (hz.trans τ.map_zero.symm))
      rw [hτw]
      exact (smul_mem_connSet_iff (Units.mk0 (τ w.2) hτw2) (0, 1)).mpr hN1_01
    · have htD₀ : slopeDir t ∈ D₀ := ht ▸ hwd
      have htK : t ∈ K := hN1_sub t htD₀
      have hw_mem : w ∈ (slopeDir t).submodule := (mem_submodule_iff_mk_eq hw).mpr ht
      have hw2 : w.2 = t * w.1 := (mem_slopeDir_submodule t w).mp hw_mem
      have hw1 : w.1 ≠ 0 := fun hw1 => hw (Prod.ext hw1 (by simp [hw2, hw1]))
      have h1t_mem : ((1 : F), t) ∈ connSet F D₀ := ⟨by simp, htD₀⟩
      have hN1_1t : N₁ (1, t) ∈ connSet F D₀' := (hN1_conn (1, t)).mp h1t_mem
      rw [hN1_apply, hu1_1, ← hτ_K t htK] at hN1_1t
      have hτw : ringEquivProd τ w = (τ w.1) • ((1 : F), τ t) := by
        ext
        · change τ w.1 = τ w.1 * 1
          rw [mul_one]
        · change τ w.2 = τ w.1 * τ t
          rw [hw2, map_mul, mul_comm]
      have hτw1 : τ w.1 ≠ 0 := fun hz => hw1 (τ.injective (hz.trans τ.map_zero.symm))
      rw [hτw]
      exact (smul_mem_connSet_iff (Units.mk0 (τ w.1) hτw1) (1, τ t)).mpr hN1_1t
  have hcard_eq : (connSet F D₀).ncard = (connSet F D₀').ncard := by
    have hbij : Set.BijOn N₁ (connSet F D₀) (connSet F D₀') :=
      ⟨fun w hw => (hN1_conn w).mp hw, N₁.injective.injOn,
       fun y hy =>
         ⟨N₁.symm y, (hN1_conn (N₁.symm y)).mpr (by simpa using hy), N₁.apply_symm_apply y⟩⟩
    exact hbij.ncard_eq
  have himg_sub : (ringEquivProd τ) '' (connSet F D₀) ⊆ connSet F D₀' := by
    rintro _ ⟨w, hw, rfl⟩; exact hsub w hw
  have himg_card : ((ringEquivProd τ) '' (connSet F D₀)).ncard = (connSet F D₀').ncard := by
    rw [Set.ncard_image_of_injective _ (ringEquivProd τ).injective, hcard_eq]
  have himg_eq : (ringEquivProd τ) '' (connSet F D₀) = connSet F D₀' :=
    Set.eq_of_subset_of_ncard_le himg_sub (himg_card ▸ le_rfl)
  intro w
  rw [← himg_eq]
  exact ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨u, hu, heq⟩ => (ringEquivProd τ).injective heq ▸ hu⟩

/-- **Net isomorphism without `(G2)` (Le, Lemma 2.2).**
If `3 ≤ D.ncard` and `M : (F × F) ≃+ (F × F)` maps `connSet F D` to `connSet F D'`
while mapping every `1`-dimensional `F`-subspace in `D`
onto a `1`-dimensional `F`-subspace, then there exists `g : (F × F) ≃+ (F × F)` with
`IsSemilinearPerm g` mapping `connSet F D` to `connSet F D'`. -/
theorem net_iso_implies_semilinear {F : Type*} [Field F] [Finite F]
    {D D' : Set (PG1 F)} (hD3 : 3 ≤ D.ncard)
    (M : (F × F) ≃+ (F × F))
    (hM_conn : ∀ w, w ∈ connSet F D ↔ M w ∈ connSet F D')
    (hM_lines : ∀ d ∈ D, ∃ d' : PG1 F,
      M '' (d.submodule : Set (F × F)) = (d'.submodule : Set (F × F))) :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  classical
  let _ := Fintype.ofFinite F
  have hM_lines' : ∀ d ∈ D, ∃ d' ∈ D',
      M '' (d.submodule : Set (F × F)) = (d'.submodule : Set (F × F)) := by
    intro d hd
    obtain ⟨d', hd'_eq⟩ := hM_lines d hd
    refine ⟨d', ?_, hd'_eq⟩
    induction d using Projectivization.ind with
    | h v hv =>
      have hv_conn : v ∈ connSet F D := ⟨hv, hd⟩
      have hMv_conn : M v ∈ connSet F D' := (hM_conn v).mp hv_conn
      obtain ⟨hMv0, hMvD'⟩ := hMv_conn
      have hMv_sub : M v ∈ (d'.submodule : Set (F × F)) := by
        rw [← hd'_eq]
        exact ⟨v, (mem_submodule_iff_mk_eq hv).mpr rfl, rfl⟩
      have hmk : Projectivization.mk F (M v) hMv0 = d' :=
        (mem_submodule_iff_mk_eq hMv0).mp hMv_sub
      exact hmk ▸ hMvD'
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq hD3
  obtain ⟨d₁, d₂, d₃, h12, h13, h23, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
  have hd₁ : d₁ ∈ D := hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₂ : d₂ ∈ D := hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₃ : d₃ ∈ D := hS₃_sub (by rw [hS₃_eq]; simp)
  obtain ⟨d₁', hd₁', heq₁⟩ := hM_lines' d₁ hd₁
  obtain ⟨d₂', hd₂', heq₂⟩ := hM_lines' d₂ hd₂
  obtain ⟨d₃', hd₃', heq₃⟩ := hM_lines' d₃ hd₃
  have hne' : ∀ {a b : PG1 F} {a' b' : PG1 F},
      a ≠ b →
      M '' (a.submodule : Set (F × F)) = (a'.submodule : Set (F × F)) →
      M '' (b.submodule : Set (F × F)) = (b'.submodule : Set (F × F)) →
      a' ≠ b' := by
    intro a b a' b' hab ha hb h_eq
    subst h_eq
    have heq_set : (a.submodule : Set (F × F)) = (b.submodule : Set (F × F)) :=
      Set.image_injective.mpr M.injective (ha.trans hb.symm)
    exact hab (dir_submodule_injective (SetLike.coe_injective heq_set))
  have h12' : d₁' ≠ d₂' := hne' h12 heq₁ heq₂
  have h13' : d₁' ≠ d₃' := hne' h13 heq₁ heq₃
  have h23' : d₂' ≠ d₃' := hne' h23 heq₂ heq₃
  obtain ⟨L₁, hL1_inf, hL1_0, hL1_1⟩ := exists_linearEquiv_pg1_three h12 h13 h23
  obtain ⟨L₂, hL2_inf, hL2_0, hL2_1⟩ := exists_linearEquiv_pg1_three h12' h13' h23'
  let D₀ : Set (PG1 F) := (pg1Map L₁).symm '' D
  let D₀' : Set (PG1 F) := (pg1Map L₂).symm '' D'
  have hL1_im : pg1Map L₁ '' D₀ = D := Equiv.image_symm_image (pg1Map L₁) D
  have hL2_im : pg1Map L₂ '' D₀' = D' := Equiv.image_symm_image (pg1Map L₂) D'
  let N₀ : (F × F) ≃+ (F × F) := L₁.toAddEquiv.trans (M.trans L₂.symm.toAddEquiv)
  have hN0_conn : ∀ w, w ∈ connSet F D₀ ↔ N₀ w ∈ connSet F D₀' := by
    intro w
    have h1 : w ∈ connSet F D₀ ↔ L₁ w ∈ connSet F D :=
      (mem_connSet_pg1Map_iff L₁ D₀ w).symm.trans (by rw [hL1_im])
    have h2 : M (L₁ w) ∈ connSet F D' ↔ L₂.symm (M (L₁ w)) ∈ connSet F D₀' := by
      have := mem_connSet_pg1Map_iff L₂ D₀' (L₂.symm (M (L₁ w)))
      rw [L₂.apply_symm_apply, hL2_im] at this
      exact this
    exact h1.trans ((hM_conn (L₁ w)).trans h2)
  have hN0_sub : ∀ d ∈ D₀, ∃ d' : PG1 F,
      N₀ '' (d.submodule : Set (F × F)) = (d'.submodule : Set (F × F)) := by
    intro d hd
    have hLd : pg1Map L₁ d ∈ D := by rw [← hL1_im]; exact ⟨d, hd, rfl⟩
    obtain ⟨e', _, he'⟩ := hM_lines' (pg1Map L₁ d) hLd
    refine ⟨pg1Map L₂.symm e', ?_⟩
    have himg1 : L₁ '' (d.submodule : Set (F × F)) = ((pg1Map L₁ d).submodule : Set (F × F)) :=
      linearEquiv_image_dir_submodule L₁ d
    have himg2 : L₂.symm '' (e'.submodule : Set (F × F)) =
        ((pg1Map L₂.symm e').submodule : Set (F × F)) :=
      linearEquiv_image_dir_submodule L₂.symm e'
    calc N₀ '' (d.submodule : Set (F × F))
        = (L₂.symm ∘ M ∘ L₁) '' (d.submodule : Set (F × F)) := rfl
      _ = L₂.symm '' (M '' (L₁ '' (d.submodule : Set (F × F)))) := by
            rw [Set.image_comp, Set.image_comp]
      _ = ((pg1Map L₂.symm e').submodule : Set (F × F)) := by rw [himg1, he', himg2]
  have hN0_fix : ∀ (d : PG1 F) (e : PG1 F) (e' : PG1 F),
      pg1Map L₁ d = e → pg1Map L₂ d = e' →
      M '' (e.submodule : Set (F × F)) = (e'.submodule : Set (F × F)) →
      N₀ '' (d.submodule : Set (F × F)) = (d.submodule : Set (F × F)) := by
    intro d e e' h1e h2e hMe
    have himg1 := linearEquiv_image_dir_submodule L₁ d
    rw [h1e] at himg1
    have himg2 := linearEquiv_image_dir_submodule L₂.symm e'
    have hsymm : pg1Map L₂.symm e' = d := by
      rw [← h2e]; induction d using Projectivization.ind with | h v hv => simp [pg1Map_mk]
    rw [hsymm] at himg2
    calc N₀ '' (d.submodule : Set (F × F))
        = (L₂.symm ∘ M ∘ L₁) '' (d.submodule : Set (F × F)) := rfl
      _ = L₂.symm '' (M '' (L₁ '' (d.submodule : Set (F × F)))) := by
            rw [Set.image_comp, Set.image_comp]
      _ = (d.submodule : Set (F × F)) := by rw [himg1, hMe, himg2]
  obtain ⟨τ, hτ_conn⟩ := exists_ringEquivProd_of_norm_net_iso N₀ hN0_conn hN0_sub
    (hN0_fix (pInfty F) d₁ d₁' hL1_inf hL2_inf heq₁)
    (hN0_fix (pZero F) d₂ d₂' hL1_0 hL2_0 heq₂)
    (hN0_fix (pOne F) d₃ d₃' hL1_1 hL2_1 heq₃)
  let g : (F × F) ≃+ (F × F) :=
    L₁.symm.toAddEquiv.trans ((ringEquivProd τ).trans L₂.toAddEquiv)
  refine ⟨g, ?_, ?_⟩
  · exact (linearEquiv_isSemilinearPerm L₁.symm).trans
      ((ringEquivProd_isSemilinearPerm τ).trans (linearEquiv_isSemilinearPerm L₂))
  · intro w
    have h1 : w ∈ connSet F D ↔ L₁.symm w ∈ connSet F D₀ := by
      have := mem_connSet_pg1Map_iff L₁ D₀ (L₁.symm w)
      rw [L₁.apply_symm_apply, hL1_im] at this
      exact this
    have h2 : ringEquivProd τ (L₁.symm w) ∈ connSet F D₀' ↔ g w ∈ connSet F D' := by
      have := (mem_connSet_pg1Map_iff L₂ D₀' (ringEquivProd τ (L₁.symm w))).symm
      rw [hL2_im] at this
      exact this
    exact h1.trans ((hτ_conn (L₁.symm w)).trans h2)

end NetIsoWithoutG2

section CliqueSubfieldLinearity

/-- Set of projective directions determined by distinct pairs in `S ⊆ F × F`. -/
def dirOfSet {F : Type*} [Field F] (S : Set (F × F)) : Set (PG1 F) :=
  {d : PG1 F | ∃ x ∈ S, ∃ y ∈ S, ∃ hne : x - y ≠ 0, Projectivization.mk F (x - y) hne = d}

theorem dirOfSet_subset_of_clique {F : Type*} [Field F] {D : Set (PG1 F)} {S : Set (F × F)}
    (hclq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (directionGraph F D).Adj x y) :
    dirOfSet S ⊆ D := by
  rintro d ⟨x, hx, y, hy, hne, rfl⟩
  obtain ⟨hne', hd⟩ := hclq x hx y hy (sub_ne_zero.mp hne)
  exact hd

theorem dirOfSet_linearEquiv_image {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    (S : Set (F × F)) :
    dirOfSet (L '' S) = pg1Map L '' dirOfSet S := by
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    have hxy : x - y ≠ 0 := fun h0 => hne (by rw [← map_sub, h0, map_zero])
    refine ⟨Projectivization.mk F (x - y) hxy, ⟨x, hx, y, hy, hxy, rfl⟩, ?_⟩
    rw [pg1Map_mk]
    congr 1
    exact map_sub L x y
  · rintro ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    have hne : L x - L y ≠ 0 := by
      rw [← map_sub]
      exact fun hz => hxy (L.injective (hz.trans L.map_zero.symm))
    refine ⟨L x, ⟨x, hx, rfl⟩, L y, ⟨y, hy, rfl⟩, hne, ?_⟩
    rw [pg1Map_mk]
    congr 1
    exact (map_sub L x y).symm

private theorem exists_linearEquiv_infty_eq {F : Type*} [Field F] [Finite F] (d : PG1 F) :
    ∃ L : (F × F) ≃ₗ[F] (F × F), pg1Map L (pInfty F) = d := by
  classical
  let _ : Fintype (PG1 F) := Fintype.ofFinite (PG1 F)
  let rem : Finset (PG1 F) := ({pInfty F, pZero F, pOne F} : Finset (PG1 F)).erase d
  have h3 : ({pInfty F, pZero F, pOne F} : Finset (PG1 F)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [pZero_ne_pOne F]
    · simp [pInfty_ne_pZero F, pInfty_ne_pOne F]
  have hrem : 2 ≤ rem.card := by
    by_cases hm : d ∈ ({pInfty F, pZero F, pOne F} : Finset (PG1 F))
    · have := Finset.card_erase_add_one hm; dsimp only [rem]; omega
    · have := Finset.erase_eq_of_notMem hm; dsimp only [rem]; rw [this]; omega
  obtain ⟨d₂, hd₂⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
  obtain ⟨d₃, hd₃⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hd₂]; omega : 0 < (rem.erase d₂).card)
  obtain ⟨L, h1, _, _⟩ := exists_linearEquiv_pg1_three
    (Finset.ne_of_mem_erase hd₂).symm
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd₃)).symm
    (Finset.ne_of_mem_erase hd₃).symm
  exact ⟨L, h1⟩

/-- **Origin-containing form of MPY (2026), Lemma 2.2.**
The source treats affine cliques. This form fixes the origin and records the stronger
subfield-dependent direction bound obtained using Ball’s theorem in `ModDirTheorem`.
If `2 * D.ncard ≤ Fintype.card F + 1` and `S` is a `q`-clique containing `0`, then:
1. `S` is closed under subtraction (`∀ u ∈ S, ∀ v ∈ S, u - v ∈ S`, hence an `AddSubgroup`), and
2. either `S = (d.submodule : Set (F × F))` for some `d ∈ D` (an `F`-line), OR there exists a
   proper subfield `K : Subfield F` (`2 < Nat.card K` and `Nat.card K < Fintype.card F`) such that
   `∀ c ∈ K, ∀ u ∈ S, c • u ∈ S` AND `Fintype.card F / Nat.card K + 1 ≤ (dirOfSet S).ncard`. -/
theorem q_clique_zero_structure {F : Type*} [Field F] [Fintype F] {D : Set (PG1 F)} (h2D : 2 *
    D.ncard ≤ Fintype.card F + 1) {S : Set (F × F)} (h0S : (0 : F × F) ∈ S) (hcardS : S.ncard =
    Fintype.card F) (hclq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (directionGraph F D).Adj x y) : (∀ u ∈ S, ∀
    v ∈ S, u - v ∈ S) ∧ ((∃ d ∈ D, S = (d.submodule : Set (F × F))) ∨ ∃ K : Subfield F, 2 <
    Nat.card K ∧ Nat.card K < Fintype.card F ∧ (∀ c ∈ K, ∀ u ∈ S, c • u ∈ S) ∧ Fintype.card F /
    Nat.card K + 1 ≤ (dirOfSet S).ncard) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hdir_sub : dirOfSet S ⊆ D := dirOfSet_subset_of_clique hclq
  have hdir_le : (dirOfSet S).ncard ≤ D.ncard := Set.ncard_le_ncard hdir_sub
  -- At least one projective direction is missing.
  have hex_miss : ∃ d_miss : PG1 F, d_miss ∉ dirOfSet S := by
    by_contra hall
    push Not at hall
    have huniv : dirOfSet S = Set.univ := Set.eq_univ_of_forall hall
    have hcard_univ : (dirOfSet S).ncard = q + 1 := by
      rw [huniv, Set.ncard_univ, natCard_pg1]
    omega
  obtain ⟨d_miss, hd_miss⟩ := hex_miss
  -- Map `pInfty F ↦ d_miss` via `L ∈ GL(2, F)`
  obtain ⟨L, hL_inf⟩ := exists_linearEquiv_infty_eq d_miss
  let S' : Set (F × F) := L.symm '' S
  have hS_im : L '' S' = S := by
    dsimp [S']
    rw [← Set.image_comp]
    have hcomp : (L : F × F → F × F) ∘ L.symm = id := funext L.apply_symm_apply
    rw [hcomp, Set.image_id]
  have h0S' : (0 : F × F) ∈ S' := ⟨0, h0S, L.symm.map_zero⟩
  have hcardS' : S'.ncard = q := by
    rw [Set.ncard_image_of_injective S L.symm.injective, hcardS]
  have hinf_not_dir : pInfty F ∉ dirOfSet S' := by
    intro hmem
    rw [dirOfSet_linearEquiv_image L.symm S] at hmem
    obtain ⟨d, hdS, heq⟩ := hmem
    have hd_eq : d = d_miss := by
      rw [← hL_inf]
      have : pg1Map L (pg1Map L.symm d) = d := by
        induction d using Projectivization.ind with | h v hv => simp [pg1Map_mk]
      rw [← this, heq]
    exact hd_miss (hd_eq ▸ hdS)
  -- `Prod.fst` is injective on `S'`, hence bijective onto `F`!
  have hfst_inj : Set.InjOn Prod.fst S' := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
    have hinf_eq : Projectivization.mk F (p₁ - p₂) hsub_ne = pInfty F := by
      apply (mem_submodule_iff_mk_eq hsub_ne).mp
      rw [mem_pInfty_submodule]
      exact sub_eq_zero.mpr heq
    exact hinf_not_dir ⟨p₁, hp₁, p₂, hp₂, hsub_ne, hinf_eq⟩
  have hfst_surj : Prod.fst '' S' = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    have hbij_img : Set.BijOn Prod.fst S' (Prod.fst '' S') :=
      ⟨Set.mapsTo_image _ _, hfst_inj, Set.surjOn_image _ _⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← hbij_img.ncard_eq, hcardS']
  have hex_f : ∀ x : F, ∃ y : F, (x, y) ∈ S' := by
    intro x
    have hx : x ∈ Prod.fst '' S' := by rw [hfst_surj]; trivial
    obtain ⟨⟨x', y⟩, hmem, rfl⟩ := hx
    exact ⟨y, hmem⟩
  choose f hf using hex_f
  have hS'_eq : S' = {p : F × F | p.2 = f p.1} := by
    ext ⟨x, y⟩
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · have heq : ((x, y) : F × F) = (x, f x) := hfst_inj hxy (hf x) rfl
      exact congrArg Prod.snd heq
    · dsimp at hxy; rw [hxy]; exact hf x
  have hf0 : f 0 = 0 := by
    have h0_mem : ((0 : F), (0 : F)) ∈ {p : F × F | p.2 = f p.1} := hS'_eq ▸ h0S'
    exact h0_mem.symm
  -- Identify `dirOfSet S'` with `slopeDir '' FiniteField.directionSet f`
  have hdir_eq : dirOfSet S' = slopeDir '' FiniteField.directionSet f := by
    ext d
    constructor
    · rintro ⟨⟨x₁, y₁⟩, hp₁, ⟨x₂, y₂⟩, hp₂, hne, rfl⟩
      rw [hS'_eq] at hp₁ hp₂
      dsimp at hp₁ hp₂
      subst hp₁; subst hp₂
      have hx_ne : x₁ ≠ x₂ := fun h => hne (by simp [h])
      refine ⟨(f x₁ - f x₂) / (x₁ - x₂), ⟨x₁, x₂, hx_ne, rfl⟩, ?_⟩
      rw [slopeDir, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (x₁ - x₂)⁻¹ (inv_ne_zero (sub_ne_zero.mpr hx_ne)), ?_⟩
      rw [Units.smul_def]
      ext <;> dsimp
      · exact inv_mul_cancel₀ (sub_ne_zero.mpr hx_ne)
      · rw [div_eq_mul_inv, mul_comm]
    · rintro ⟨m, ⟨x₁, x₂, hx_ne, rfl⟩, rfl⟩
      have hne : ((x₁, f x₁) : F × F) - (x₂, f x₂) ≠ 0 := by
        intro h
        exact hx_ne (sub_eq_zero.mp (congrArg Prod.fst h))
      refine ⟨(x₁, f x₁), hf x₁, (x₂, f x₂), hf x₂, hne, ?_⟩
      rw [slopeDir, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (x₁ - x₂) (sub_ne_zero.mpr hx_ne), ?_⟩
      rw [Units.smul_def]
      ext <;> dsimp
      · exact mul_one _
      · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hx_ne)
  have hN_eq : (FiniteField.directionSet f).ncard = (dirOfSet S).ncard := by
    have h1 : (dirOfSet S').ncard = (FiniteField.directionSet f).ncard := by
      rw [hdir_eq, Set.ncard_image_of_injective _ slopeDir_injective]
    have h2 : (dirOfSet S').ncard = (dirOfSet S).ncard := by
      rw [dirOfSet_linearEquiv_image L.symm S,
        Set.ncard_image_of_injective _ (pg1Map L.symm).injective]
    exact h1.symm.trans h2
  -- Apply Ball's direction theorem (`ModDirTheorem`)
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨e, hmax, -⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow f
  have htri := FiniteField.directionSet_trichotomy hmax
  have hq_nat : Nat.card F = q := Nat.card_eq_fintype_card
  rw [hq_nat, hN_eq] at htri
  rcases htri with ⟨_, hgt, _⟩ | ⟨he_dvd, hs_gt1, hs_lt_q, hlow, _⟩ | ⟨_, hN1⟩
  · -- Impossible: `q + 3 ≤ 2 * (dirOfSet S).ncard ≤ 2 * D.ncard ≤ q + 1`
    omega
  · -- Subfield case: check `2 < ringChar F ^ e`
    have hs2 : 2 < ringChar F ^ e := by
      by_contra hs_le2
      have hs_eq2 : ringChar F ^ e = 2 := by omega
      obtain ⟨hdeg, hq_pow⟩ : ∃ hdeg : ℕ, q = ringChar F ^ hdeg := ⟨Module.finrank (ZMod (ringChar
        F)) F, hq_nat.symm.trans (natCard_eq_ringChar_pow_finrank F)⟩
      have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
      have he1 : e = 1 := by
        by_contra hne1
        rcases eq_or_ne e 0 with rfl | hne0
        · simp at hs_eq2
        · have : 4 ≤ ringChar F ^ e :=
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ ringChar F ^ 2 := Nat.pow_le_pow_left hp.two_le 2
              _ ≤ ringChar F ^ e := Nat.pow_le_pow_right hp.pos (by omega)
          omega
      have hchar2 : ringChar F = 2 := by rwa [he1, pow_one] at hs_eq2
      have h2_dvd_q : 2 ∣ q := by
        rw [hchar2] at hq_pow
        rw [hq_pow]
        refine dvd_pow_self 2 ?_
        intro hh0
        rw [hh0, pow_zero] at hq_pow
        omega
      have hlow2 : q / 2 + 1 ≤ (dirOfSet S).ncard := by rwa [hs_eq2] at hlow
      have hq_div : 2 * (q / 2) = q := Nat.mul_div_cancel' h2_dvd_q
      omega
    obtain ⟨K, hKcard, hKlin⟩ :=
      FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow hmax hs2 hf0
    have hS'_sub : ∀ u ∈ S', ∀ v ∈ S', u - v ∈ S' := by
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂
      rw [hS'_eq] at hp₁ hp₂ ⊢
      dsimp at hp₁ hp₂ ⊢
      have hneg : f (-x₂) = -f x₂ :=
        eq_neg_of_add_eq_zero_left (by rw [← hKlin.1, neg_add_cancel, hf0])
      rw [hp₁, hp₂, sub_eq_add_neg (x₁ : F), hKlin.1, hneg, ← sub_eq_add_neg]
    have hS'_smul : ∀ c ∈ K, ∀ u ∈ S', c • u ∈ S' := by
      rintro c hc ⟨x, y⟩ hp
      rw [hS'_eq] at hp ⊢
      dsimp at hp ⊢
      rw [hp, hKlin.2 c hc x]
    have hS_sub : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ S := by
      intro u hu v hv
      rw [← hS_im] at hu hv ⊢
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      rw [← map_sub]
      exact ⟨u' - v', hS'_sub u' hu' v' hv', rfl⟩
    have hS_smul : ∀ c ∈ K, ∀ u ∈ S, c • u ∈ S := by
      intro c hc u hu
      rw [← hS_im] at hu ⊢
      obtain ⟨u', hu', rfl⟩ := hu
      rw [← L.map_smul]
      exact ⟨c • u', hS'_smul c hc u' hu', rfl⟩
    refine ⟨hS_sub, Or.inr ⟨K, hKcard ▸ hs2, hKcard ▸ hs_lt_q, hS_smul, ?_⟩⟩
    rwa [hKcard]
  · -- Affine line case (`N = 1`)
    have hN1' : (FiniteField.directionSet f).ncard = 1 := hN_eq.trans hN1
    obtain ⟨m, hm_eq⟩ := Set.ncard_eq_one.mp hN1'
    have hf_lin : ∀ x : F, f x = m * x := by
      intro x
      by_cases hx0 : x = 0
      · rw [hx0, hf0, mul_zero]
      · have hmem : (f x - f 0) / (x - 0) ∈ FiniteField.directionSet f := ⟨x, 0, hx0, rfl⟩
        rw [hm_eq, Set.mem_singleton_iff, hf0, sub_zero, sub_zero, div_eq_iff hx0] at hmem
        exact hmem
    have hS'_line : S' = ((slopeDir m).submodule : Set (F × F)) := by
      ext p
      rw [hS'_eq, SetLike.mem_coe, mem_slopeDir_submodule]
      simp [hf_lin]
    have hS_line : S = ((pg1Map L (slopeDir m)).submodule : Set (F × F)) := by
      rw [← hS_im, hS'_line, linearEquiv_image_dir_submodule]
    have hd_mem_D : pg1Map L (slopeDir m) ∈ D := by
      apply hdir_sub
      have h10 : ((1 : F), m) ∈ S' := by
        rw [hS'_line, SetLike.mem_coe, mem_slopeDir_submodule]
        ring
      have hL10 : L (1, m) ∈ S := by rw [← hS_im]; exact ⟨(1, m), h10, rfl⟩
      have hne : L (1, m) - 0 ≠ 0 := by
        rw [sub_zero]
        exact fun hz => (by simp : ((1 : F), m) ≠ 0) (L.injective (hz.trans L.map_zero.symm))
      refine ⟨L (1, m), hL10, 0, h0S, hne, ?_⟩
      rw [slopeDir, pg1Map_mk]
      congr 1
      exact sub_zero _
    refine ⟨?_, Or.inl ⟨pg1Map L (slopeDir m), hd_mem_D, hS_line⟩⟩
    intro u hu v hv
    rw [hS_line] at hu hv ⊢
    exact Submodule.sub_mem _ hu hv

/-- Translated `q`-clique corollary: for any `q`-clique `S` of `directionGraph F D`
(`2 * D.ncard ≤ q + 1`) containing two points `x, y ∈ S`, `S` is invariant under translation by
`y - x` (`∀ z ∈ S, z + (y - x) ∈ S`). -/
theorem q_clique_add_sub_mem {F : Type*} [Field F] [Fintype F]
    {D : Set (PG1 F)} (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    {S : Set (F × F)} (hcardS : S.ncard = Fintype.card F)
    (hclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (directionGraph F D).Adj a b)
    {x y z : F × F} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    z + (y - x) ∈ S := by
  let S₀ : Set (F × F) := (fun p => p - x) '' S
  have hinj : Function.Injective (fun p : F × F => p - x) := sub_left_injective
  have h0S₀ : (0 : F × F) ∈ S₀ := ⟨x, hx, sub_self x⟩
  have hcardS₀ : S₀.ncard = Fintype.card F := by
    rw [Set.ncard_image_of_injective S hinj, hcardS]
  have hclq₀ : ∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → (directionGraph F D).Adj a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hadj := hclq a ha b hb hab
    rw [directionGraph_adj_iff_mem_connSet] at hadj ⊢
    rwa [sub_sub_sub_cancel_right]
  have hsub := (q_clique_zero_structure h2D h0S₀ hcardS₀ hclq₀).1
  have hz₀ : z - x ∈ S₀ := ⟨z, hz, rfl⟩
  have hy₀ : y - x ∈ S₀ := ⟨y, hy, rfl⟩
  have hxy₀ : x - y ∈ S₀ := by
    have := hsub 0 h0S₀ (y - x) hy₀
    simpa using this
  have hmem := hsub (z - x) hz₀ (x - y) hxy₀
  obtain ⟨w, hw, hw_eq⟩ := hmem
  have : w = z + (y - x) := by
    apply sub_left_injective (b := x)
    rw [hw_eq]
    ext <;> dsimp <;> ring
  rwa [← this]

end CliqueSubfieldLinearity

section PrimeSubfieldAffineness

/-- Helper: two finite additive subgroups `U₁, U₂ : AddSubgroup (F × F)` of cardinality `q`
with trivial intersection `U₁ ⊓ U₂ = ⊥` satisfy `U₁ ⊔ U₂ = ⊤`. -/
private theorem addSubgroup_sup_eq_top_of_ncard_eq {F : Type*} [Field F] [Fintype F]
    (U₁ U₂ : AddSubgroup (F × F))
    (h1 : (U₁ : Set (F × F)).ncard = Fintype.card F)
    (h2 : (U₂ : Set (F × F)).ncard = Fintype.card F)
    (hinf : U₁ ⊓ U₂ = ⊥) : U₁ ⊔ U₂ = ⊤ := by
  classical
  let _ : Fintype U₁ := Fintype.ofFinite U₁
  let _ : Fintype U₂ := Fintype.ofFinite U₂
  have hc1 : Fintype.card U₁ = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, ← h1]; rfl
  have hc2 : Fintype.card U₂ = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, ← h2]; rfl
  let φ : U₁ × U₂ → F × F := fun p => p.1.val + p.2.val
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    dsimp [φ] at heq
    have hsub : a₁.val - a₂.val = b₂.val - b₁.val :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [heq, add_comm])
    have hmem : a₁.val - a₂.val ∈ U₁ ⊓ U₂ :=
      ⟨U₁.sub_mem a₁.property a₂.property, hsub ▸ U₂.sub_mem b₂.property b₁.property⟩
    rw [hinf, AddSubgroup.mem_bot] at hmem
    have ha : a₁ = a₂ := Subtype.ext (sub_eq_zero.mp hmem)
    have hb : b₁ = b₂ := Subtype.ext (sub_eq_zero.mp (hsub ▸ hmem)).symm
    exact Prod.ext ha hb
  have hcard_eq : Fintype.card (U₁ × U₂) = Fintype.card (F × F) := by
    rw [Fintype.card_prod, Fintype.card_prod, hc1, hc2]
  have hsurj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩ |>.2
  rw [eq_top_iff]
  intro v _
  obtain ⟨⟨a, b⟩, rfl⟩ := hsurj v
  exact AddSubgroup.add_mem_sup a.property b.property

/-- **Normalized existence consequence of MPY (2026), Theorem 4.1.**
Assume that the direction sets have equal size, `3 ≤ D.ncard`, and
`2 * D.ncard ≤ Fintype.card F + 1`. An isomorphism yields an additive equivalence
`M : (F × F) ≃+ (F × F)` carrying `connSet F D` onto `connSet F D'`.
The source proves affineness for every isomorphism with `3 ≤ |D| ≤ q - 2` and normality of the
translation group. See [MPY, Section 4](https://arxiv.org/html/2612.04430v1#S4). -/
theorem exists_addEquiv_connSet_of_iso {F : Type*} [Field F] [Fintype F]
    {D D' : Set (PG1 F)} (hD3 : 3 ≤ D.ncard) (hcard_eq : D'.ncard = D.ncard)
    (h2D : 2 * D.ncard ≤ Fintype.card F + 1)
    (hiso : Nonempty (directionGraph F D ≃g directionGraph F D')) :
    ∃ M : (F × F) ≃+ (F × F), ∀ w, w ∈ connSet F D ↔ M w ∈ connSet F D' := by
  classical
  obtain ⟨iso₀⟩ := hiso
  -- Compose `iso₀` with translation by `-iso₀ 0` so `iso 0 = 0`
  let tr : Equiv.Perm (F × F) := affHomothety 1 (-iso₀ 0)
  have htr_inv : (directionGraph F D').comap tr.symm = directionGraph F D' :=
    directionGraph_isGInvariant F D' tr (affHomothety_mem 1 (-iso₀ 0))
  let iso : directionGraph F D ≃g directionGraph F D' := {
      toEquiv := iso₀.toEquiv.trans tr
      map_rel_iff' := @fun a b => by
        simp only [Equiv.trans_apply]
        have h : (directionGraph F D').Adj (tr (iso₀ a)) (tr (iso₀ b)) ↔
            (directionGraph F D').Adj (iso₀ a) (iso₀ b) := by
          have hc := congrArg (fun G => G.Adj (tr (iso₀ a)) (tr (iso₀ b))) htr_inv
          exact (by simpa [SimpleGraph.comap_adj] using hc : _ ↔ _).symm
        exact h.trans iso₀.map_rel_iff }
  have hiso0 : iso 0 = 0 := by
    change tr (iso₀ 0) = 0
    simp [tr, affHomothety]
  -- Every `F`-line `d'.submodule` with `d' ∈ D'` is a `q`-clique of `X'`, so `iso⁻¹` of it is an
  -- `AddSubgroup (F × F)` of size `q` satisfying `iso (x + u) - iso x ∈ d'.submodule`!
  have hline_clq' : ∀ d' ∈ D', ∀ a ∈ (d'.submodule : Set (F × F)),
      ∀ b ∈ (d'.submodule : Set (F × F)), a ≠ b → (directionGraph F D').Adj a b := by
    intro d' hd' a ha b hb hab
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hmem : a - b ∈ d'.submodule := d'.submodule.sub_mem ha hb
    exact ⟨hsub_ne, (mem_submodule_iff_mk_eq hsub_ne).mp hmem ▸ hd'⟩
  have hpre_sub : ∀ d' ∈ D', ∃ U : AddSubgroup (F × F),
        (U : Set (F × F)) = iso.symm '' (d'.submodule : Set (F × F)) ∧
        (U : Set (F × F)).ncard = Fintype.card F ∧
        (∀ x : F × F, ∀ u ∈ U, iso (x + u) - iso x ∈ d'.submodule) := by
    intro d' hd'
    let S : Set (F × F) := iso.symm '' (d'.submodule : Set (F × F))
    have h0S : (0 : F × F) ∈ S := ⟨0, d'.submodule.zero_mem, by
      apply iso.injective; rw [iso.apply_symm_apply, hiso0]⟩
    have hcardS : S.ncard = Fintype.card F := by
      rw [Set.ncard_image_of_injective _ iso.symm.injective, ncard_dir_submodule]
    have hclqS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (directionGraph F D).Adj a b := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h => hne (by rw [h])
      apply iso.map_rel_iff.mp
      rw [iso.apply_symm_apply, iso.apply_symm_apply]
      exact hline_clq' d' hd' a ha b hb hab
    have hsubS := (q_clique_zero_structure h2D h0S hcardS hclqS).1
    let U : AddSubgroup (F × F) := {
        carrier := S
        add_mem' := @fun a b ha hb => by
          have hneg : -b ∈ S := by simpa using hsubS 0 h0S b hb
          simpa [sub_neg_eq_add] using hsubS a ha (-b) hneg
        zero_mem' := h0S
        neg_mem' := @fun b hb => by simpa using hsubS 0 h0S b hb }
    refine ⟨U, rfl, hcardS, ?_⟩
    intro x u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [d'.submodule.zero_mem]
    · -- Follow `srgprob12.tex` lines 453–460 verbatim!
      have hadj_xu : (directionGraph F D).Adj (x + u) x := by
        have hadj_u0 : (directionGraph F D).Adj u 0 := hclqS u hu 0 h0S hu0
        rw [directionGraph_adj_iff_mem_connSet] at hadj_u0 ⊢
        simpa using hadj_u0
      have hadj_fx : (directionGraph F D').Adj (iso (x + u)) (iso x) :=
        iso.map_rel_iff.mpr hadj_xu
      obtain ⟨hdiff_ne, hd_mx⟩ := hadj_fx
      let d_mx : PG1 F := Projectivization.mk F (iso (x + u) - iso x) hdiff_ne
      have hd_mx_mem : d_mx ∈ D' := hd_mx
      -- `M_line = {iso x + w | w ∈ d_mx.submodule}` is an affine `d_mx`-line of `X'`
      let M_line : Set (F × F) := (fun w => iso x + w) '' (d_mx.submodule : Set (F × F))
      have hM_clq' : ∀ a ∈ M_line, ∀ b ∈ M_line, a ≠ b → (directionGraph F D').Adj a b := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        have hab : a ≠ b := fun h => hne (by rw [h])
        have hadj0 := hline_clq' d_mx hd_mx_mem a ha b hb hab
        rw [directionGraph_adj_iff_mem_connSet] at hadj0 ⊢
        simpa using hadj0
      let P_clq : Set (F × F) := iso.symm '' M_line
      have hP_card : P_clq.ncard = Fintype.card F := by
        rw [Set.ncard_image_of_injective _ iso.symm.injective,
          Set.ncard_image_of_injective _ (add_right_injective (iso x)), ncard_dir_submodule]
      have hP_clq : ∀ a ∈ P_clq, ∀ b ∈ P_clq, a ≠ b → (directionGraph F D).Adj a b := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        apply iso.map_rel_iff.mp
        rw [iso.apply_symm_apply, iso.apply_symm_apply]
        exact hM_clq' a ha b hb (fun h => hne (by rw [h]))
      have hx_P : x ∈ P_clq :=
        ⟨iso x, ⟨0, d_mx.submodule.zero_mem, add_zero (iso x)⟩, iso.symm_apply_apply x⟩
      have hxu_P : x + u ∈ P_clq := by
        refine ⟨iso (x + u), ⟨iso (x + u) - iso x, ?_, add_sub_cancel (iso x) (iso (x + u))⟩,
          iso.symm_apply_apply (x + u)⟩
        exact (mem_submodule_iff_mk_eq hdiff_ne).mpr rfl
      -- By `q_clique_add_sub_mem`, `P_clq` is preserved by `+ u`!
      have hP_tau : ∀ z ∈ P_clq, z + u ∈ P_clq := fun z hz => by
        have := q_clique_add_sub_mem h2D hP_card hP_clq hx_P hxu_P hz
        simpa using this
      -- Suppose `d_mx ≠ d'`; then `M_line` and `d'.submodule` meet at a unique point fixed by
      -- `y ↦ iso (iso.symm y + u)`, contradicting `u ≠ 0`!
      have hd_eq : d_mx = d' := by
        by_contra hne_d
        have hsup := dir_submodule_sup_eq_top hne_d
        have hinf := dir_submodule_inf_eq_bot hne_d
        have hmem_top : iso x ∈ d_mx.submodule ⊔ d'.submodule := by rw [hsup]; trivial
        rw [Submodule.mem_sup] at hmem_top
        obtain ⟨u₁, hu₁, w₂, hw₂, hu12⟩ := hmem_top
        let w₁ : F × F := -u₁
        have hw₁ : w₁ ∈ d_mx.submodule := d_mx.submodule.neg_mem hu₁
        have hw2_eq : iso x + w₁ = w₂ := by
          rw [← hu12]
          dsimp [w₁]
          abel
        have hw₂_M : w₂ ∈ M_line := ⟨w₁, hw₁, hw2_eq⟩
        let z₀ := iso.symm w₂
        have hz₀_U : z₀ ∈ U := ⟨w₂, hw₂, rfl⟩
        have hz₀_P : z₀ ∈ P_clq := ⟨w₂, hw₂_M, rfl⟩
        have hz₀u_U : z₀ + u ∈ U := U.add_mem hz₀_U hu
        have hz₀u_P : z₀ + u ∈ P_clq := hP_tau z₀ hz₀_P
        obtain ⟨w₂', hw₂', hw₂'_eq⟩ := hz₀u_U
        have hw₂'_val : iso (z₀ + u) = w₂' := by
          rw [← hw₂'_eq, iso.apply_symm_apply]
        obtain ⟨m', hm', hm'_eq⟩ := hz₀u_P
        have hm'_val : iso (z₀ + u) = m' := by
          rw [← hm'_eq, iso.apply_symm_apply]
        obtain ⟨w₁', hw₁', rfl⟩ := hm'
        have hdiff_mem : (w₁' - w₁) ∈ d_mx.submodule ⊓ d'.submodule := by
          refine ⟨d_mx.submodule.sub_mem hw₁' hw₁, ?_⟩
          have heq_w : w₁' - w₁ = w₂' - w₂ := by
            have h1 : iso x + w₁' = w₂' := hm'_val.symm.trans hw₂'_val
            calc w₁' - w₁ = (iso x + w₁') - (iso x + w₁) := by abel
              _ = w₂' - w₂ := by rw [h1, hw2_eq]
          rw [heq_w]
          exact d'.submodule.sub_mem hw₂' hw₂
        rw [hinf, Submodule.mem_bot] at hdiff_mem
        have hw1_eq : w₁' = w₁ := sub_eq_zero.mp hdiff_mem
        have hiso_eq : iso (z₀ + u) = iso z₀ := by
          rw [hm'_val, hw1_eq]
          dsimp
          rw [hw2_eq]
          exact (iso.apply_symm_apply w₂).symm
        have hzu_eq : z₀ + u = z₀ := iso.injective hiso_eq
        exact hu0 (add_left_cancel (hzu_eq.trans (add_zero z₀).symm))
      rw [← hd_eq]
      exact (mem_submodule_iff_mk_eq hdiff_ne).mpr rfl
  -- Now pick 3 distinct directions in `D'` and apply `map_add_of_three_cosets`!
  have hD'3 : 3 ≤ D'.ncard := hcard_eq ▸ hD3
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Set.exists_subset_card_eq hD'3
  obtain ⟨d₁, d₂, d₃, h12, h13, h23, hS₃_eq⟩ := Set.ncard_eq_three.mp hS₃_card
  have hd₁ : d₁ ∈ D' := hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₂ : d₂ ∈ D' := hS₃_sub (by rw [hS₃_eq]; simp)
  have hd₃ : d₃ ∈ D' := hS₃_sub (by rw [hS₃_eq]; simp)
  obtain ⟨U₁, hU₁_set, hU₁_card, hcos₁⟩ := hpre_sub d₁ hd₁
  obtain ⟨U₂, hU₂_set, hU₂_card, hcos₂⟩ := hpre_sub d₂ hd₂
  obtain ⟨U₃, hU₃_set, hU₃_card, hcos₃⟩ := hpre_sub d₃ hd₃
  let L₁ : AddSubgroup (F × F) := d₁.submodule.toAddSubgroup
  let L₂ : AddSubgroup (F × F) := d₂.submodule.toAddSubgroup
  let L₃ : AddSubgroup (F × F) := d₃.submodule.toAddSubgroup
  have hL_inf : ∀ {a b : PG1 F}, a ≠ b →
      a.submodule.toAddSubgroup ⊓ b.submodule.toAddSubgroup = ⊥ := by
    intro a b hab
    rw [eq_bot_iff]
    intro x hx
    have hmem : x ∈ a.submodule ⊓ b.submodule := hx
    rw [dir_submodule_inf_eq_bot hab, Submodule.mem_bot] at hmem
    exact hmem
  have hL_sup : ∀ {a b : PG1 F}, a ≠ b →
      a.submodule.toAddSubgroup ⊔ b.submodule.toAddSubgroup = ⊤ := by
    intro a b hab
    apply addSubgroup_sup_eq_top_of_ncard_eq _ _ (ncard_dir_submodule a) (ncard_dir_submodule b)
      (hL_inf hab)
  have hU_inf : ∀ {U V : AddSubgroup (F × F)} {a b : PG1 F}, a ≠ b →
      (U : Set (F × F)) = iso.symm '' (a.submodule : Set (F × F)) →
      (V : Set (F × F)) = iso.symm '' (b.submodule : Set (F × F)) →
      U ⊓ V = ⊥ := by
    intro U V a b hab hU hV
    rw [eq_bot_iff]
    intro x ⟨hxU, hxV⟩
    change x ∈ (U : Set (F × F)) at hxU
    change x ∈ (V : Set (F × F)) at hxV
    rw [hU] at hxU
    rw [hV] at hxV
    obtain ⟨w₁, hw₁, rfl⟩ := hxU
    obtain ⟨w₂, hw₂, heq⟩ := hxV
    have hw_eq : w₁ = w₂ := iso.symm.injective heq.symm
    subst hw_eq
    have hmem : w₁ ∈ a.submodule ⊓ b.submodule := ⟨hw₁, hw₂⟩
    rw [dir_submodule_inf_eq_bot hab, Submodule.mem_bot] at hmem
    rw [hmem]
    apply iso.injective
    rw [iso.apply_symm_apply, hiso0]
  have hU12i := hU_inf h12 hU₁_set hU₂_set
  have hU13i := hU_inf h13 hU₁_set hU₃_set
  have hU23i := hU_inf h23 hU₂_set hU₃_set
  have hU12s := addSubgroup_sup_eq_top_of_ncard_eq U₁ U₂ hU₁_card hU₂_card hU12i
  have hU13s := addSubgroup_sup_eq_top_of_ncard_eq U₁ U₃ hU₁_card hU₃_card hU13i
  have hU23s := addSubgroup_sup_eq_top_of_ncard_eq U₂ U₃ hU₂_card hU₃_card hU23i
  have hiso_add : ∀ x y : F × F, iso (x + y) = iso x + iso y :=
    map_add_of_three_cosets U₁ U₂ U₃ L₁ L₂ L₃ hU12i hU12s hU13i hU13s hU23i hU23s
      (hL_inf h12) (hL_sup h12) (hL_inf h13) (hL_sup h13) (hL_inf h23) (hL_sup h23)
      iso hiso0 hcos₁ hcos₂ hcos₃
  let M : (F × F) ≃+ (F × F) := {
      toEquiv := iso.toEquiv
      map_add' := hiso_add }
  refine ⟨M, fun w => ?_⟩
  rw [← directionGraph_adj_zero_iff, ← directionGraph_adj_zero_iff]
  change (directionGraph F D).Adj w 0 ↔ (directionGraph F D').Adj (iso w) 0
  conv_rhs => rw [← hiso0]
  exact iso.map_rel_iff.symm

end PrimeSubfieldAffineness

end MPY2612Sec1
