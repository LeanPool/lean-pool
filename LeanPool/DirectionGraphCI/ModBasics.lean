/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.Defs
public import LeanPool.DirectionGraphCI.ModSubfield

/-! # Translations, scalars, and the CI property for direction graphs -/

@[expose] public section

namespace MPY2612Sec1

section ConnectionSetAndGInvariance

/-- The connection set `S_D = {w ∈ F × F \ {0} | [w] ∈ D}` of `directionGraph F D`. -/
def connSet (F : Type*) [Field F] (D : Set (PG1 F)) : Set (F × F) :=
  {w : F × F | ∃ hne : w ≠ 0, Projectivization.mk F w hne ∈ D}

@[simp]
theorem mem_connSet {F : Type*} [Field F] {D : Set (PG1 F)} {w : F × F} :
    w ∈ connSet F D ↔ ∃ hne : w ≠ 0, Projectivization.mk F w hne ∈ D :=
  Iff.rfl

theorem zero_not_mem_connSet {F : Type*} [Field F] (D : Set (PG1 F)) :
    (0 : F × F) ∉ connSet F D :=
  fun ⟨hne, _⟩ => hne rfl

theorem ne_zero_of_mem_connSet {F : Type*} [Field F] {D : Set (PG1 F)} {w : F × F}
    (hw : w ∈ connSet F D) : w ≠ 0 :=
  hw.1

theorem directionGraph_adj_iff_mem_connSet {F : Type*} [Field F] {D : Set (PG1 F)}
    {u v : F × F} :
    (directionGraph F D).Adj u v ↔ u - v ∈ connSet F D :=
  Iff.rfl

theorem directionGraph_adj_zero_iff {F : Type*} [Field F] {D : Set (PG1 F)} {w : F × F} :
    (directionGraph F D).Adj w 0 ↔ w ∈ connSet F D := by
  rw [directionGraph_adj_iff_mem_connSet, sub_zero]

theorem smul_mem_connSet_iff {F : Type*} [Field F] {D : Set (PG1 F)} (c : Fˣ) (w : F × F) :
    (c : F) • w ∈ connSet F D ↔ w ∈ connSet F D := by
  constructor
  · rintro ⟨hcw, hd⟩
    have hw : w ≠ 0 := fun h0 => hcw (by simp [h0])
    refine ⟨hw, ?_⟩
    have heq : Projectivization.mk F ((c : F) • w) hcw = Projectivization.mk F w hw := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨c, Units.smul_def c w⟩
    exact heq ▸ hd
  · rintro ⟨hw, hd⟩
    have hcw : (c : F) • w ≠ 0 := smul_ne_zero (Units.ne_zero c) hw
    refine ⟨hcw, ?_⟩
    have heq : Projectivization.mk F ((c : F) • w) hcw = Projectivization.mk F w hw := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨c, Units.smul_def c w⟩
    exact heq.symm ▸ hd

theorem connSet_eq_iff {F : Type*} [Field F] {D D' : Set (PG1 F)} :
    connSet F D = connSet F D' ↔ D = D' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext d
  induction d using Projectivization.ind with
  | h v hv =>
    have hm := Set.ext_iff.mp h v
    simp only [mem_connSet] at hm
    exact ⟨fun hd => (hm.mp ⟨hv, hd⟩).2, fun hd' => (hm.mpr ⟨hv, hd'⟩).2⟩

theorem affHomothety_mem {F : Type*} [Field F] (c : Fˣ) (b : F × F) :
    affHomothety c b ∈ translationScalarGroup F :=
  ⟨c, b, rfl⟩

theorem affHomothety_symm_sub {F : Type*} [Field F] (c : Fˣ) (b u v : F × F) :
    (affHomothety c b).symm u - (affHomothety c b).symm v = c⁻¹ • (u - v) := by
  change (↑c⁻¹ : F) • (u - b) - (↑c⁻¹ : F) • (v - b) = c⁻¹ • (u - v)
  rw [← smul_sub, sub_sub_sub_cancel_right, Units.smul_def]

theorem directionGraph_isGInvariant (F : Type*) [Field F] (D : Set (PG1 F)) :
    IsGInvariant (translationScalarGroup F) (directionGraph F D) := by
  rintro _ ⟨c, b, rfl⟩
  ext u v
  simp only [SimpleGraph.comap_adj, directionGraph_adj_iff_mem_connSet,
    affHomothety_symm_sub, Units.smul_def, smul_mem_connSet_iff]

theorem gInvariant_adj_smul_sub_zero {F : Type*} [Field F] {X : SimpleGraph (F × F)}
    (hinv : IsGInvariant (translationScalarGroup F) X) (c : Fˣ) (u v : F × F) :
    X.Adj ((c : F) • (u - v)) 0 ↔ X.Adj u v := by
  have h := hinv (affHomothety c⁻¹ v) (affHomothety_mem c⁻¹ v)
  have hadj : (X.comap (affHomothety c⁻¹ v).symm).Adj u v ↔ X.Adj u v := by
    rw [h]
  simpa [SimpleGraph.comap_adj, affHomothety] using hadj

theorem g_invariant_iff_directionGraph (F : Type*) [Field F] (X : SimpleGraph (F × F)) :
    IsGInvariant (translationScalarGroup F) X ↔ ∃ D : Set (PG1 F), X = directionGraph F D := by
  constructor
  · intro hinv
    refine ⟨{d | ∃ (w : F × F) (hw : w ≠ 0), Projectivization.mk F w hw = d ∧ X.Adj w 0}, ?_⟩
    ext u v
    simp only [directionGraph, Set.mem_ofPred_eq]
    constructor
    · intro huv
      have hne : u - v ≠ 0 := sub_ne_zero.mpr (X.ne_of_adj huv)
      have h0 : X.Adj (u - v) 0 := by
        simpa using (gInvariant_adj_smul_sub_zero hinv 1 u v).mpr huv
      exact ⟨hne, u - v, hne, rfl, h0⟩
    · rintro ⟨hne, w, hw, heq, hw0⟩
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F w (u - v) hw hne).mp heq
      rw [Units.smul_def] at ha
      rw [← ha] at hw0
      exact (gInvariant_adj_smul_sub_zero hinv a u v).mp hw0
  · rintro ⟨D, rfl⟩
    exact directionGraph_isGInvariant F D

theorem comap_compl_perm {Ω : Type*} (σ : Equiv.Perm Ω) (Y : SimpleGraph Ω) :
    (Y.comap σ.symm)ᶜ = Yᶜ.comap σ.symm := by
  ext u v
  simp [SimpleGraph.compl_adj, σ.symm.injective.ne_iff]

theorem isGInvariant_compl {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) {Y : SimpleGraph Ω}
    (hY : IsGInvariant G Y) : IsGInvariant G Yᶜ := by
  intro σ hσ
  rw [← comap_compl_perm, hY σ hσ]

theorem isCIGraph_compl {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) {X : SimpleGraph Ω}
    (hCI : IsCIGraph G X) : IsCIGraph G Xᶜ := by
  refine ⟨isGInvariant_compl G hCI.1, ?_⟩
  intro X' hX' ⟨iso⟩
  let iso_c : X ≃g X'ᶜ :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := @fun a b => by
        by_cases hab : a = b
        · subst hab; simp
        · have hfab : iso a ≠ iso b := iso.injective.ne hab
          have h := iso.map_rel_iff (a := a) (b := b)
          simp only [SimpleGraph.compl_adj] at h ⊢
          tauto }
  obtain ⟨g, hg, hEq⟩ := hCI.2 X'ᶜ (isGInvariant_compl G hX') ⟨iso_c⟩
  refine ⟨g, hg, ?_⟩
  have hc := congrArg Compl.compl hEq
  simpa [compl_compl, comap_compl_perm] using hc

theorem directionGraph_compl (F : Type*) [Field F] (D : Set (PG1 F)) :
    directionGraph F Dᶜ = (directionGraph F D)ᶜ := by
  ext u v
  simp only [directionGraph, SimpleGraph.compl_adj, Set.mem_compl_iff]
  constructor
  · rintro ⟨h, hnd⟩
    exact ⟨sub_ne_zero.mp h, fun ⟨_, hd⟩ => hnd hd⟩
  · rintro ⟨hne, hna⟩
    exact ⟨sub_ne_zero.mpr hne, fun hd => hna ⟨sub_ne_zero.mpr hne, hd⟩⟩

theorem isCIGraph_directionGraph_compl_iff (F : Type*) [Field F] (D : Set (PG1 F)) :
    IsCIGraph (translationScalarGroup F) (directionGraph F D) ↔
      IsCIGraph (translationScalarGroup F) (directionGraph F Dᶜ) := by
  rw [directionGraph_compl]
  exact ⟨isCIGraph_compl _, fun hc => by simpa [compl_compl] using isCIGraph_compl _ hc⟩

end ConnectionSetAndGInvariance

section SemilinearNormalizerAndBabai

/-- An additive equivalence `g : (F × F) ≃+ (F × F)` normalizes nonzero scalar multiplications
(`∀ c : Fˣ, ∃ c' : Fˣ, ∀ y, g (c • y) = c' • g y`). -/
def IsSemilinearPerm {F : Type*} [Field F] (g : (F × F) ≃+ (F × F)) : Prop :=
  ∀ c : Fˣ, ∃ c' : Fˣ, ∀ y : F × F, g ((c : F) • y) = (c' : F) • g y

theorem isSemilinearPerm_refl (F : Type*) [Field F] :
    IsSemilinearPerm (AddEquiv.refl (F × F)) :=
  fun c => ⟨c, fun _ => rfl⟩

theorem IsSemilinearPerm.trans {F : Type*} [Field F] {g₁ g₂ : (F × F) ≃+ (F × F)}
    (h₁ : IsSemilinearPerm g₁) (h₂ : IsSemilinearPerm g₂) :
    IsSemilinearPerm (g₁.trans g₂) := by
  intro c
  obtain ⟨c₁, hc₁⟩ := h₁ c
  obtain ⟨c₂, hc₂⟩ := h₂ c₁
  exact ⟨c₂, fun y => by simp [AddEquiv.trans_apply, hc₁, hc₂]⟩

theorem IsSemilinearPerm.symm {F : Type*} [Field F] [Finite F] {g : (F × F) ≃+ (F × F)}
    (hg : IsSemilinearPerm g) : IsSemilinearPerm g.symm := by
  choose φ hφ using hg
  have hinj : Function.Injective φ := by
    intro c₁ c₂ heq
    have h1 := hφ c₁ (1, 0)
    have h2 := hφ c₂ (1, 0)
    rw [heq] at h1
    have h3 : g ((c₁ : F) • (1, 0)) = g ((c₂ : F) • (1, 0)) := h1.trans h2.symm
    have h4 : (c₁ : F) • ((1 : F), (0 : F)) = (c₂ : F) • (1, 0) := g.injective h3
    have h5 : (c₁ : F) = (c₂ : F) := by simpa using congrArg Prod.fst h4
    exact Units.ext h5
  intro c'
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hinj c'
  refine ⟨c, fun y => ?_⟩
  apply g.injective
  rw [g.apply_symm_apply, hφ c (g.symm y), g.apply_symm_apply]

theorem IsSemilinearPerm.conj_affHomothety {F : Type*} [Field F] {g : (F × F) ≃+ (F × F)}
    (hg : IsSemilinearPerm g) (c : Fˣ) (b : F × F) :
    ∃ c' : Fˣ, g.toEquiv * affHomothety c b * g.toEquiv⁻¹ = affHomothety c' (g b) := by
  obtain ⟨c', hc'⟩ := hg c
  refine ⟨c', Equiv.ext fun x => ?_⟩
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, AddEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, AddEquiv.coe_toEquiv_symm, affHomothety, Equiv.coe_fn_mk]
  rw [map_add, hc', g.apply_symm_apply]

theorem IsSemilinearPerm.mem_normalizer {F : Type*} [Field F] [Finite F]
    {g : (F × F) ≃+ (F × F)} (hg : IsSemilinearPerm g) :
    g.toEquiv ∈ Subgroup.normalizer (translationScalarGroup F : Set (Equiv.Perm (F × F))) := by
  have hgs : IsSemilinearPerm g.symm := hg.symm
  intro h
  constructor
  · rintro ⟨c, b, rfl⟩
    obtain ⟨c', hc'⟩ := hg.conj_affHomothety c b
    exact ⟨c', g b, hc'⟩
  · rintro ⟨c, b, hconj⟩
    obtain ⟨c', hc'⟩ := hgs.conj_affHomothety c b
    refine ⟨c', g.symm b, ?_⟩
    have hback := congrArg (fun σ => g.symm.toEquiv * σ * g.symm.toEquiv⁻¹) hconj
    have hlhs : g.symm.toEquiv * (g.toEquiv * h * g.toEquiv⁻¹) * g.symm.toEquiv⁻¹ = h := by
      refine Equiv.ext fun x => ?_
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [hlhs, hc'] at hback
    exact hback

theorem addEquiv_comap_directionGraph {F : Type*} [Field F] {D D' : Set (PG1 F)}
    (g : (F × F) ≃+ (F × F)) (hconn : ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D') :
    directionGraph F D' = (directionGraph F D).comap g.toEquiv.symm := by
  ext u v
  simp only [SimpleGraph.comap_adj, directionGraph_adj_iff_mem_connSet,
    AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm]
  rw [← map_sub, hconn (g.symm (u - v)), g.apply_symm_apply]

theorem linearEquiv_isSemilinearPerm {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F)) :
    IsSemilinearPerm L.toAddEquiv :=
  fun c => ⟨c, fun y => L.map_smul (c : F) y⟩

/-- Coordinatewise action `(x, y) ↦ (τ x, τ y)` of a field automorphism `τ : F ≃+* F`. -/
def ringEquivProd {F : Type*} [Field F] (τ : F ≃+* F) : (F × F) ≃+ (F × F) where
  toFun p := (τ p.1, τ p.2)
  invFun p := (τ.symm p.1, τ.symm p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp

theorem ringEquivProd_isSemilinearPerm {F : Type*} [Field F] (τ : F ≃+* F) :
    IsSemilinearPerm (ringEquivProd τ) := by
  intro c
  refine ⟨Units.map τ.toMonoidHom c, fun y => ?_⟩
  ext <;> simp [ringEquivProd]

theorem ringEquivProd_smul {F : Type*} [Field F] (τ : F ≃+* F) (c : Fˣ) (y : F × F) :
    ringEquivProd τ ((c : F) • y) = ((Units.map τ.toMonoidHom c : Fˣ) : F) • ringEquivProd τ y := by
  ext <;> simp [ringEquivProd]

/-- **Babai's Criterion**: if `M : (F × F) ≃+ (F × F)` maps `connSet F D` to `connSet F D'`,
and `u : (F × F) ≃+ (F × F)` stabilizes `connSet F D` and conjugates `Z₁ = M⁻¹ Z₀ M` back to `Z₀`
(in the sense that for each `c : Fˣ`, `u⁻¹ ∘ (c • ·) ∘ u ∈ M⁻¹ Z₀ M`), then `g = u⁻¹.trans M`
satisfies `IsSemilinearPerm g` and maps `connSet F D` to `connSet F D'`. -/
theorem babai_criterion {F : Type*} [Field F] {D D' : Set (PG1 F)}
    (M u : (F × F) ≃+ (F × F))
    (hM : ∀ w, w ∈ connSet F D ↔ M w ∈ connSet F D')
    (hu : ∀ w, w ∈ connSet F D ↔ u w ∈ connSet F D)
    (hconj : ∀ c : Fˣ, ∃ c' : Fˣ, ∀ y : F × F,
      u.symm ((c : F) • u y) = M.symm ((c' : F) • M y)) :
    ∃ g : (F × F) ≃+ (F × F),
      IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D' := by
  refine ⟨u.symm.trans M, ?_, ?_⟩
  · intro c
    obtain ⟨c', hc'⟩ := hconj c
    refine ⟨c', fun x => ?_⟩
    simp only [AddEquiv.trans_apply]
    have h := congrArg M (hc' (u.symm x))
    rw [u.apply_symm_apply, M.apply_symm_apply] at h
    exact h
  · intro w
    simp only [AddEquiv.trans_apply]
    rw [← hM (u.symm w), hu (u.symm w), u.apply_symm_apply]

end SemilinearNormalizerAndBabai

section ProjectiveLineAndThreeTransitivity

/-- Induced equivalence on `PG1 F` of an `F`-linear equivalence `L : (F × F) ≃ₗ[F] (F × F)`. -/
def pg1Map {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F)) : PG1 F ≃ PG1 F where
  toFun := Projectivization.map L.toLinearMap L.injective
  invFun := Projectivization.map L.symm.toLinearMap L.symm.injective
  left_inv d := by
    induction d using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  right_inv d := by
    induction d using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]

@[simp]
theorem pg1Map_mk {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F)) (v : F × F) (hv : v ≠ 0) :
    pg1Map L (Projectivization.mk F v hv) =
      Projectivization.mk F (L v) (fun hz => hv (L.injective (hz.trans L.map_zero.symm))) := by
  change Projectivization.map L.toLinearMap L.injective (Projectivization.mk F v hv) = _
  rw [Projectivization.map_mk]
  rfl

theorem mem_connSet_pg1Map_iff {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    (D : Set (PG1 F)) (w : F × F) :
    L w ∈ connSet F (pg1Map L '' D) ↔ w ∈ connSet F D := by
  constructor
  · rintro ⟨hLw, d, hd, heq⟩
    have hw : w ≠ 0 := fun h0 => hLw (by simp [h0])
    have heq' : pg1Map L (Projectivization.mk F w hw) = Projectivization.mk F (L w) hLw :=
      pg1Map_mk L w hw
    have hd_eq : d = Projectivization.mk F w hw :=
      (pg1Map L).injective (heq.trans heq'.symm)
    exact ⟨hw, hd_eq ▸ hd⟩
  · rintro ⟨hw, hd⟩
    have hLw : L w ≠ 0 := fun hz => hw (L.injective (hz.trans L.map_zero.symm))
    exact ⟨hLw, Projectivization.mk F w hw, hd, pg1Map_mk L w hw⟩

/-- The point at infinity `[(0, 1)]` in the projective line. -/
def pInfty (F : Type*) [Field F] : PG1 F :=
  Projectivization.mk F (0, 1) (by simp)

/-- The affine point of slope zero `[(1, 0)]`. -/
def pZero (F : Type*) [Field F] : PG1 F :=
  Projectivization.mk F (1, 0) (by simp)

/-- The affine point of slope one `[(1, 1)]`. -/
def pOne (F : Type*) [Field F] : PG1 F :=
  Projectivization.mk F (1, 1) (by simp)

@[simp]
theorem pInfty_submodule_mem_iff {F : Type*} [Field F] (p : F × F) :
    p ∈ (pInfty F).submodule ↔ p.1 = 0 := by
  rw [pInfty, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.2, by ext <;> simp [h]⟩

@[simp]
theorem pZero_submodule_mem_iff {F : Type*} [Field F] (p : F × F) :
    p ∈ (pZero F).submodule ↔ p.2 = 0 := by
  rw [pZero, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.1, by ext <;> simp [h]⟩

@[simp]
theorem pOne_submodule_mem_iff {F : Type*} [Field F] (p : F × F) :
    p ∈ (pOne F).submodule ↔ p.1 = p.2 := by
  rw [pOne, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨p.1, by ext <;> simp [h]⟩

theorem mk_eq_pInfty_iff_fst_eq_zero {F : Type*} [Field F] {v : F × F} (hv : v ≠ 0) :
    Projectivization.mk F v hv = pInfty F ↔ v.1 = 0 := by
  rw [pInfty, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg Prod.fst hc
    rw [Units.smul_def] at h
    simpa using h.symm
  · intro h
    have hv2 : v.2 ≠ 0 := fun hv2 => hv (Prod.ext h hv2)
    exact ⟨Units.mk0 v.2 hv2, by rw [Units.smul_def]; ext <;> simp [h]⟩

theorem mk_eq_pZero_iff_snd_eq_zero {F : Type*} [Field F] {v : F × F} (hv : v ≠ 0) :
    Projectivization.mk F v hv = pZero F ↔ v.2 = 0 := by
  rw [pZero, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg Prod.snd hc
    rw [Units.smul_def] at h
    simpa using h.symm
  · intro h
    have hv1 : v.1 ≠ 0 := fun hv1 => hv (Prod.ext hv1 h)
    exact ⟨Units.mk0 v.1 hv1, by rw [Units.smul_def]; ext <;> simp [h]⟩

theorem mk_eq_pOne_iff_fst_eq_snd {F : Type*} [Field F] {v : F × F} (hv : v ≠ 0) :
    Projectivization.mk F v hv = pOne F ↔ v.1 = v.2 := by
  rw [pOne, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    rw [Units.smul_def] at h1 h2
    exact h1.symm.trans h2
  · intro h
    have hv1 : v.1 ≠ 0 := fun hv1 => hv (Prod.ext hv1 (h.symm.trans hv1))
    exact ⟨Units.mk0 v.1 hv1, by rw [Units.smul_def]; ext <;> simp [h]⟩

theorem pg1Map_pInfty_mk_iff {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    {v : F × F} (hv : v ≠ 0) :
    pg1Map L (pInfty F) = Projectivization.mk F v hv ↔
      ∃ a : Fˣ, L (0, 1) = (a : F) • v := by
  rw [pInfty, pg1Map_mk, Projectivization.mk_eq_mk_iff]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

theorem pg1Map_pZero_mk_iff {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    {v : F × F} (hv : v ≠ 0) :
    pg1Map L (pZero F) = Projectivization.mk F v hv ↔
      ∃ a : Fˣ, L (1, 0) = (a : F) • v := by
  rw [pZero, pg1Map_mk, Projectivization.mk_eq_mk_iff]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

theorem pg1Map_pOne_mk_iff {F : Type*} [Field F] (L : (F × F) ≃ₗ[F] (F × F))
    {v : F × F} (hv : v ≠ 0) :
    pg1Map L (pOne F) = Projectivization.mk F v hv ↔
      ∃ a : Fˣ, L (1, 1) = (a : F) • v := by
  rw [pOne, pg1Map_mk, Projectivization.mk_eq_mk_iff]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

/-- `2 × 2` determinant `u.1 * w.2 - u.2 * w.1` on `F × F`. -/
def det2 {F : Type*} [Field F] (u w : F × F) : F :=
  u.1 * w.2 - u.2 * w.1

theorem mk_eq_mk_iff_det2_eq_zero {F : Type*} [Field F] {u w : F × F}
    (hu : u ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk F u hu = Projectivization.mk F w hw ↔ det2 u w = 0 := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp at h1 h2
    unfold det2
    rw [← h1, ← h2]
    ring
  · intro hdet
    unfold det2 at hdet
    by_cases hw1 : w.1 ≠ 0
    · have hu1 : u.1 ≠ 0 := by
        intro hu10
        rw [hu10, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
        rcases hdet with hu20 | hw10
        · exact hu (Prod.ext hu10 hu20)
        · exact hw1 hw10
      refine ⟨Units.mk0 (u.1 * w.1⁻¹) (mul_ne_zero hu1 (inv_ne_zero hw1)), ?_⟩
      rw [Units.smul_def]
      ext <;> dsimp
      · exact inv_mul_cancel_right₀ hw1 u.1
      · have heq : u.1 * w.2 = u.2 * w.1 := sub_eq_zero.mp hdet
        calc u.1 * w.1⁻¹ * w.2 = (u.1 * w.2) * w.1⁻¹ := by ring
          _ = (u.2 * w.1) * w.1⁻¹ := by rw [heq]
          _ = u.2 := mul_inv_cancel_right₀ hw1 u.2
    · have hw10 : w.1 = 0 := Classical.not_not.mp hw1
      have hw2 : w.2 ≠ 0 := fun hw20 => hw (Prod.ext hw10 hw20)
      rw [hw10, mul_zero, sub_zero, mul_eq_zero] at hdet
      have hu10 : u.1 = 0 := hdet.resolve_right hw2
      have hu2 : u.2 ≠ 0 := fun hu20 => hu (Prod.ext hu10 hu20)
      refine ⟨Units.mk0 (u.2 * w.2⁻¹) (mul_ne_zero hu2 (inv_ne_zero hw2)), ?_⟩
      rw [Units.smul_def]
      ext <;> dsimp
      · rw [hw10, hu10, mul_zero]
      · exact inv_mul_cancel_right₀ hw2 u.2

theorem pInfty_ne_pZero (F : Type*) [Field F] : pInfty F ≠ pZero F := by
  intro h
  have := (mk_eq_mk_iff_det2_eq_zero (by simp) (by simp)).mp h
  simp [det2] at this

theorem pInfty_ne_pOne (F : Type*) [Field F] : pInfty F ≠ pOne F := by
  intro h
  have := (mk_eq_mk_iff_det2_eq_zero (by simp) (by simp)).mp h
  simp [det2] at this

theorem pZero_ne_pOne (F : Type*) [Field F] : pZero F ≠ pOne F := by
  intro h
  have := (mk_eq_mk_iff_det2_eq_zero (by simp) (by simp)).mp h
  simp [det2] at this

/-- Explicit `2 × 2` linear equivalence mapping `(1, 0) ↦ e₁` and `(0, 1) ↦ e₂` whenever
`det2 e₁ e₂ ≠ 0`. -/
noncomputable def linearEquivOfBasis2 {F : Type*} [Field F] (e₁ e₂ : F × F)
    (hdet : det2 e₁ e₂ ≠ 0) : (F × F) ≃ₗ[F] (F × F) where
  toFun p := (p.1 * e₁.1 + p.2 * e₂.1, p.1 * e₁.2 + p.2 * e₂.2)
  invFun q :=
    ((q.1 * e₂.2 - q.2 * e₂.1) * (det2 e₁ e₂)⁻¹,
     (e₁.1 * q.2 - e₁.2 * q.1) * (det2 e₁ e₂)⁻¹)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring
  left_inv p := by
    ext <;> dsimp
    · have h : (p.1 * e₁.1 + p.2 * e₂.1) * e₂.2 - (p.1 * e₁.2 + p.2 * e₂.2) * e₂.1 =
          p.1 * det2 e₁ e₂ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet]
    · have h : e₁.1 * (p.1 * e₁.2 + p.2 * e₂.2) - e₁.2 * (p.1 * e₁.1 + p.2 * e₂.1) =
          p.2 * det2 e₁ e₂ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet]
  right_inv q := by
    ext <;> dsimp
    · have h : ((q.1 * e₂.2 - q.2 * e₂.1) * (det2 e₁ e₂)⁻¹) * e₁.1 +
          ((e₁.1 * q.2 - e₁.2 * q.1) * (det2 e₁ e₂)⁻¹) * e₂.1 =
          (q.1 * det2 e₁ e₂) * (det2 e₁ e₂)⁻¹ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet]
    · have h : ((q.1 * e₂.2 - q.2 * e₂.1) * (det2 e₁ e₂)⁻¹) * e₁.2 +
          ((e₁.1 * q.2 - e₁.2 * q.1) * (det2 e₁ e₂)⁻¹) * e₂.2 =
          (q.2 * det2 e₁ e₂) * (det2 e₁ e₂)⁻¹ := by unfold det2; ring
      rw [h, mul_inv_cancel_right₀ hdet]

@[simp]
theorem linearEquivOfBasis2_apply {F : Type*} [Field F] (e₁ e₂ : F × F)
    (hdet : det2 e₁ e₂ ≠ 0) (p : F × F) :
    linearEquivOfBasis2 e₁ e₂ hdet p =
      (p.1 * e₁.1 + p.2 * e₂.1, p.1 * e₁.2 + p.2 * e₂.2) := rfl

/-- **3-transitivity of `GL(2, F)` on `PG1 F`**: for any 3 pairwise distinct points
`d₁, d₂, d₃ ∈ PG1 F`, there exists `L : (F × F) ≃ₗ[F] (F × F)` sending
`(pInfty F, pZero F, pOne F) ↦ (d₁, d₂, d₃)`. -/
theorem exists_linearEquiv_pg1_three {F : Type*} [Field F] {d₁ d₂ d₃ : PG1 F}
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃) :
    ∃ L : (F × F) ≃ₗ[F] (F × F),
      pg1Map L (pInfty F) = d₁ ∧ pg1Map L (pZero F) = d₂ ∧ pg1Map L (pOne F) = d₃ := by
  induction d₁ using Projectivization.ind with
  | h v₁ hv₁ =>
    induction d₂ using Projectivization.ind with
    | h v₂ hv₂ =>
      induction d₃ using Projectivization.ind with
      | h v₃ hv₃ =>
        have hdet12 : det2 v₁ v₂ ≠ 0 :=
          mt (mk_eq_mk_iff_det2_eq_zero hv₁ hv₂).mpr h12
        have hdet32 : det2 v₃ v₂ ≠ 0 :=
          mt (mk_eq_mk_iff_det2_eq_zero hv₃ hv₂).mpr h23.symm
        have hdet13 : det2 v₁ v₃ ≠ 0 :=
          mt (mk_eq_mk_iff_det2_eq_zero hv₁ hv₃).mpr h13
        let a : F := det2 v₃ v₂ * (det2 v₁ v₂)⁻¹
        let b : F := det2 v₁ v₃ * (det2 v₁ v₂)⁻¹
        have ha : a ≠ 0 := mul_ne_zero hdet32 (inv_ne_zero hdet12)
        have hb : b ≠ 0 := mul_ne_zero hdet13 (inv_ne_zero hdet12)
        let e₁ : F × F := b • v₂
        let e₂ : F × F := a • v₁
        have hsum : e₁ + e₂ = v₃ := by
          ext <;> dsimp [e₁, e₂, a, b]
          · have h : det2 v₁ v₃ * (det2 v₁ v₂)⁻¹ * v₂.1 + det2 v₃ v₂ * (det2 v₁ v₂)⁻¹ * v₁.1 =
                (v₃.1 * det2 v₁ v₂) * (det2 v₁ v₂)⁻¹ := by unfold det2; ring
            rw [h, mul_inv_cancel_right₀ hdet12]
          · have h : det2 v₁ v₃ * (det2 v₁ v₂)⁻¹ * v₂.2 + det2 v₃ v₂ * (det2 v₁ v₂)⁻¹ * v₁.2 =
                (v₃.2 * det2 v₁ v₂) * (det2 v₁ v₂)⁻¹ := by unfold det2; ring
            rw [h, mul_inv_cancel_right₀ hdet12]
        have hdet_e : det2 e₁ e₂ ≠ 0 := by
          have heq : det2 e₁ e₂ = -(a * b * det2 v₁ v₂) := by
            dsimp [e₁, e₂, det2]; ring
          rw [heq, neg_ne_zero]
          exact mul_ne_zero (mul_ne_zero ha hb) hdet12
        let L := linearEquivOfBasis2 e₁ e₂ hdet_e
        refine ⟨L, ?_, ?_, ?_⟩
        · rw [pInfty, pg1Map_mk, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 a ha, ?_⟩
          rw [Units.smul_def]
          ext <;> simp [L, linearEquivOfBasis2, e₂]
        · rw [pZero, pg1Map_mk, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 b hb, ?_⟩
          rw [Units.smul_def]
          ext <;> simp [L, linearEquivOfBasis2, e₁]
        · rw [pOne, pg1Map_mk, Projectivization.mk_eq_mk_iff]
          refine ⟨1, ?_⟩
          have hL11 : L (1, 1) = e₁ + e₂ := by
            ext <;> simp [L, linearEquivOfBasis2]
          rw [hL11, hsum, one_smul]

end ProjectiveLineAndThreeTransitivity

section CardinalitiesAndReductions

instance instFinitePG1 (F : Type*) [Field F] [Finite F] : Finite (PG1 F) :=
  Finite.of_surjective (fun p : {v : F × F // v ≠ 0} => Projectivization.mk F p.val p.property)
    (fun d => Projectivization.ind (fun v hv => ⟨⟨v, hv⟩, rfl⟩) d)

/-- Over a finite field `F` of cardinality `q`, `connSet F {d}` has cardinality `q - 1`. -/
theorem ncard_connSet_singleton {F : Type*} [Field F] [Fintype F] (d : PG1 F) :
    (connSet F {d}).ncard = Fintype.card F - 1 := by
  classical
  induction d using Projectivization.ind with
  | h u hu =>
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    have hbij : Set.BijOn (fun a : Fˣ => (a : F) • u) Set.univ
        (connSet F {Projectivization.mk F u hu}) := by
      refine ⟨fun a _ => ?_, fun a₁ _ a₂ _ heq => ?_, fun x hx => ?_⟩
      · have hne : (a : F) • u ≠ 0 := smul_ne_zero (Units.ne_zero a) hu
        refine ⟨hne, ?_⟩
        rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff]
        exact ⟨a, Units.smul_def a u⟩
      · have hsub : ((a₁ : F) - (a₂ : F)) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact heq
        rcases smul_eq_zero.mp hsub with h0 | hu0
        · exact Units.ext (sub_eq_zero.mp h0)
        · exact absurd hu0 hu
      · obtain ⟨hxne, hxeq⟩ := hx
        rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff] at hxeq
        obtain ⟨a, ha⟩ := hxeq
        exact ⟨a, Set.mem_univ a, by simpa [Units.smul_def] using ha⟩
    exact (hbij.ncard_eq).symm

/-- Over a finite field `F` of cardinality `q`, `(connSet F D).ncard = D.ncard * (q - 1)`. -/
theorem ncard_connSet {F : Type*} [Field F] [Fintype F] (D : Set (PG1 F)) :
    (connSet F D).ncard = D.ncard * (Fintype.card F - 1) := by
  classical
  let _ : Fintype (PG1 F) := Fintype.ofFinite (PG1 F)
  obtain ⟨S, rfl⟩ : ∃ S : Finset (PG1 F), (S : Set (PG1 F)) = D :=
    ⟨D.toFinset, Set.coe_toFinset D⟩
  induction S using Finset.induction_on with
  | empty => simp [connSet]
  | insert d S hd ih =>
    have hconn_union : connSet F (↑(insert d S)) = connSet F {d} ∪ connSet F (↑S) := by
      ext w
      simp only [Finset.coe_insert, mem_connSet, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => Or.inl ⟨hw, h1⟩) (fun h2 => Or.inr ⟨hw, h2⟩),
        fun h => h.elim (fun ⟨hw, h1⟩ => ⟨hw, Or.inl h1⟩) (fun ⟨hw, h2⟩ => ⟨hw, Or.inr h2⟩)⟩
    have hdisj : Disjoint (connSet F {d}) (connSet F (↑S)) := by
      rw [Set.disjoint_left]
      rintro w ⟨hw1, rfl⟩ ⟨_, hw2⟩
      exact hd hw2
    rw [hconn_union, Set.ncard_union_eq hdisj, ncard_connSet_singleton, ih,
      Finset.coe_insert, Set.ncard_insert_of_notMem hd, add_mul, one_mul, add_comm]

/-- `Nat.card (PG1 F) = Fintype.card F + 1`. -/
theorem natCard_pg1 (F : Type*) [Field F] [Fintype F] :
    Nat.card (PG1 F) = Fintype.card F + 1 := by
  classical
  have h1 : (connSet F Set.univ).ncard = (Set.univ : Set (PG1 F)).ncard * (Fintype.card F - 1) :=
    ncard_connSet Set.univ
  have huniv : connSet F Set.univ = ({0}ᶜ : Set (F × F)) := by
    ext w
    simp [connSet]
  rw [huniv, Set.ncard_univ] at h1
  have hcompl : ({0} : Set (F × F)).ncard + (({0}ᶜ : Set (F × F))).ncard =
      Nat.card (F × F) :=
    Set.ncard_add_ncard_compl ({0} : Set (F × F))
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_prod] at hcompl
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2 : (({0}ᶜ : Set (F × F))).ncard = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    have hsq : (Fintype.card F) ^ 2 - 1 ^ 2 = (Fintype.card F + 1) * (Fintype.card F - 1) :=
      Nat.sq_sub_sq (Fintype.card F) 1
    rw [sq, one_pow] at hsq
    omega
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) h1.symm

/-- Isomorphic direction graphs over a finite field `F` have `D.ncard = D'.ncard`. -/
theorem ncard_eq_of_iso {F : Type*} [Field F] [Finite F] {D D' : Set (PG1 F)}
    (hiso : Nonempty (directionGraph F D ≃g directionGraph F D')) :
    D.ncard = D'.ncard := by
  let _ := Fintype.ofFinite F
  obtain ⟨iso⟩ := hiso
  have hbij : Set.BijOn (fun x : F × F => iso x - iso 0) (connSet F D) (connSet F D') := by
    refine ⟨fun x hx => ?_, fun x₁ _ x₂ _ heq => iso.injective (sub_left_inj.mp heq),
      fun y hy => ?_⟩
    · rw [← directionGraph_adj_zero_iff] at hx ⊢
      have hx' : (directionGraph F D').Adj (iso x) (iso 0) := iso.map_rel_iff.mpr hx
      simpa using
        (gInvariant_adj_smul_sub_zero (directionGraph_isGInvariant F D') 1 (iso x) (iso 0)).mpr hx'
    · refine ⟨iso.symm (y + iso 0), ?_, by simp⟩
      rw [← directionGraph_adj_zero_iff] at hy ⊢
      apply iso.map_rel_iff.mp
      rw [iso.apply_symm_apply]
      exact (gInvariant_adj_smul_sub_zero (directionGraph_isGInvariant F D') 1
        (y + iso 0) (iso 0)).mp (by simpa using hy)
  have hconn := hbij.ncard_eq
  rw [ncard_connSet, ncard_connSet] at hconn
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) hconn

/-- Helper: any finite set `D ⊆ PG1 F` with `D.ncard ≤ 3` can be mapped by some `L ∈ GL(2, F)`
to a standard subset of `{pInfty F, pZero F, pOne F}` depending only on `D.ncard`. -/
private lemma exists_linearEquiv_standard_of_ncard_le_three {F : Type*} [Field F] [Finite F]
    {D : Set (PG1 F)} (hD : D.ncard ≤ 3) :
    ∃ L : (F × F) ≃ₗ[F] (F × F),
      pg1Map L '' (match D.ncard with
        | 0 => ∅
        | 1 => {pInfty F}
        | 2 => {pInfty F, pZero F}
        | _ => {pInfty F, pZero F, pOne F}) = D := by
  classical
  have h3_card : ({pInfty F, pZero F, pOne F} : Finset (PG1 F)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [pZero_ne_pOne F]
    · simp [pInfty_ne_pZero F, pInfty_ne_pOne F]
  have herase : ∀ (S : Finset (PG1 F)) (a : PG1 F), S.card ≤ (S.erase a).card + 1 := fun S a => by
    by_cases ha : a ∈ S
    · rw [Finset.card_erase_add_one ha]
    · rw [Finset.erase_eq_of_notMem ha]; omega
  have hfin : D.Finite := Set.toFinite D
  rcases h : D.ncard with _ | _ | _ | _
  · have hEmpty : D = ∅ := (Set.ncard_eq_zero (s := D) hfin).mp h
    exact ⟨LinearEquiv.refl F (F × F), by simp [hEmpty]⟩
  · obtain ⟨d₁, rfl⟩ := Set.ncard_eq_one.mp h
    let rem : Finset (PG1 F) := ({pInfty F, pZero F, pOne F} : Finset (PG1 F)).erase d₁
    have hrem : 2 ≤ rem.card := by
      have := herase {pInfty F, pZero F, pOne F} d₁
      dsimp only [rem]; omega
    obtain ⟨d₂, hd₂⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
    obtain ⟨d₃, hd₃⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hd₂]; omega : 0 < (rem.erase d₂).card)
    have h12 : d₁ ≠ d₂ := (Finset.ne_of_mem_erase hd₂).symm
    have hd₃_rem : d₃ ∈ rem := Finset.mem_of_mem_erase hd₃
    have h13 : d₁ ≠ d₃ := (Finset.ne_of_mem_erase hd₃_rem).symm
    have h23 : d₂ ≠ d₃ := (Finset.ne_of_mem_erase hd₃).symm
    obtain ⟨L, hL1, _, _⟩ := exists_linearEquiv_pg1_three h12 h13 h23
    exact ⟨L, by simp [hL1]⟩
  · obtain ⟨d₁, d₂, h12, rfl⟩ := Set.ncard_eq_two.mp h
    let rem : Finset (PG1 F) :=
      (({pInfty F, pZero F, pOne F} : Finset (PG1 F)).erase d₁).erase d₂
    have hrem : 1 ≤ rem.card := by
      have h_a := herase {pInfty F, pZero F, pOne F} d₁
      have h_b := herase (({pInfty F, pZero F, pOne F} : Finset (PG1 F)).erase d₁) d₂
      dsimp only [rem]; omega
    obtain ⟨d₃, hd₃⟩ := Finset.card_pos.mp hrem
    have h23 : d₂ ≠ d₃ := (Finset.ne_of_mem_erase hd₃).symm
    have h13 : d₁ ≠ d₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd₃)).symm
    obtain ⟨L, hL1, hL2, _⟩ := exists_linearEquiv_pg1_three h12 h13 h23
    exact ⟨L, by simp [Set.image_insert_eq, hL1, hL2]⟩
  · have hn0 : ‹ℕ› = 0 := by omega
    subst hn0
    obtain ⟨d₁, d₂, d₃, h12, h13, h23, rfl⟩ := Set.ncard_eq_three.mp h
    obtain ⟨L, hL1, hL2, hL3⟩ := exists_linearEquiv_pg1_three h12 h13 h23
    exact ⟨L, by simp [Set.image_insert_eq, hL1, hL2, hL3]⟩

/-- Whenever `D.ncard = D'.ncard ≤ 3`, some `L ∈ GL(2, F)` maps `connSet F D` to `connSet F D'`. -/
theorem exists_linearEquiv_of_ncard_le_three {F : Type*} [Field F] [Finite F]
    {D D' : Set (PG1 F)} (hD : D.ncard ≤ 3) (heq : D'.ncard = D.ncard) :
    ∃ L : (F × F) ≃ₗ[F] (F × F), ∀ w, w ∈ connSet F D ↔ L w ∈ connSet F D' := by
  obtain ⟨L₁, hL₁⟩ := exists_linearEquiv_standard_of_ncard_le_three hD
  obtain ⟨L₂, hL₂⟩ := exists_linearEquiv_standard_of_ncard_le_three (heq ▸ hD)
  rw [heq] at hL₂
  let L := L₁.symm.trans L₂
  refine ⟨L, fun w => ?_⟩
  have himg : pg1Map L '' D = D' := by
    rw [← hL₁, Set.image_image]
    have hcomp : ∀ x, pg1Map L (pg1Map L₁ x) = pg1Map L₂ x := fun x => by
      induction x using Projectivization.ind with
      | h v hv =>
        simp [pg1Map_mk, L]
    rw [Set.image_congr (fun x _ => hcomp x), hL₂]
  rw [← himg, mem_connSet_pg1Map_iff]

/-- Master reduction for `EveryDirectionGraphIsCI`: reduces `IsCIGraph` across all `F` and `D`
to the regime `4 ≤ D.ncard`, `D'.ncard = D.ncard`, and `2 * D.ncard ≤ Fintype.card F + 1`. -/
theorem everyDirectionGraphIsCI_of_core
    (hcore : ∀ (F : Type) [Field F] [Fintype F] (D D' : Set (PG1 F)),
      4 ≤ D.ncard →
      D'.ncard = D.ncard →
      2 * D.ncard ≤ Fintype.card F + 1 →
      Nonempty (directionGraph F D ≃g directionGraph F D') →
      ∃ g : (F × F) ≃+ (F × F),
        IsSemilinearPerm g ∧ ∀ w, w ∈ connSet F D ↔ g w ∈ connSet F D') :
    EveryDirectionGraphIsCI := by
  have haux : ∀ (F : Type) [Field F] [Fintype F] (D : Set (PG1 F)),
      2 * D.ncard ≤ Fintype.card F + 1 →
      IsCIGraph (translationScalarGroup F) (directionGraph F D) := by
    intro F _ _ D h2D
    refine ⟨directionGraph_isGInvariant F D, ?_⟩
    intro X' hX' hiso
    obtain ⟨D', rfl⟩ := (g_invariant_iff_directionGraph F X').mp hX'
    have hcard_eq : D'.ncard = D.ncard := (ncard_eq_of_iso hiso).symm
    by_cases hle3 : D.ncard ≤ 3
    · obtain ⟨L, hL⟩ := exists_linearEquiv_of_ncard_le_three hle3 hcard_eq
      exact ⟨L.toAddEquiv.toEquiv, (linearEquiv_isSemilinearPerm L).mem_normalizer,
        addEquiv_comap_directionGraph L.toAddEquiv hL⟩
    · obtain ⟨g, hg, hconn⟩ := hcore F D D' (by omega) hcard_eq h2D hiso
      exact ⟨g.toEquiv, hg.mem_normalizer, addEquiv_comap_directionGraph g hconn⟩
  intro F _ _ D
  by_cases h2D : 2 * D.ncard ≤ Fintype.card F + 1
  · exact haux F D h2D
  · rw [isCIGraph_directionGraph_compl_iff]
    apply haux F Dᶜ
    have hsum : D.ncard + Dᶜ.ncard = Fintype.card F + 1 := by
      rw [Set.ncard_add_ncard_compl D, natCard_pg1]
    omega

end CardinalitiesAndReductions

end MPY2612Sec1
