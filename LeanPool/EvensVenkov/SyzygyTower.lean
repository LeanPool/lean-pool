/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.CyclicCohomology

/-! # Yoneda classes of cocycles of a projective resolution -/

@[expose] public section

/- Syzygy towers: Yoneda classes of cocycles of a resolution -/

namespace OMA.EV

open CategoryTheory Abelian Limits

universe w v u

/-- A resolution cut into its short exact sequences `Z (n + 1) ⟶ R n ⟶ Z n`. The object
`Z 0` is the resolved object and `Z (n + 1)` is the `n`-th syzygy. -/
structure SyzygyTower (C : Type u) [Category.{v} C] [Abelian C] where
  /-- The object of syzygies in each degree. -/
  Z : ℕ → C
  /-- The resolution object in each degree. -/
  R : ℕ → C
  /-- The inclusion of the next syzygy into a resolution object. -/
  i : ∀ n, Z (n + 1) ⟶ R n
  /-- The quotient from a resolution object onto its syzygy. -/
  p : ∀ n, R n ⟶ Z n
  w : ∀ n, (i n ≫ p n) = 0
  exact : ∀ n, (ShortComplex.mk (i n) (p n) (w n)).ShortExact

namespace SyzygyTower

variable {C : Type u} [Category.{v} C] [Abelian C] (T : SyzygyTower C)

/-- The differential of the underlying complex. -/
def d (n : ℕ) : T.R (n + 1) ⟶ T.R n := T.p (n + 1) ≫ T.i n

instance epi_p (n : ℕ) : Epi (T.p n) := (T.exact n).epi_g

instance mono_i (n : ℕ) : Mono (T.i n) := (T.exact n).mono_f

theorem i_comp_of_d_comp (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.d n ≫ f) = 0) :
    (T.i n ≫ f) = 0 := by
  rw [← cancel_epi (T.p (n + 1)), comp_zero, ← Category.assoc]
  exact hf

/-- A cocycle factors through the syzygy. -/
noncomputable def desc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) : T.Z n ⟶ Y :=
  haveI : Epi (ShortComplex.mk (T.i n) (T.p n) (T.w n)).g := T.epi_p n
  (T.exact n).exact.desc f hf

theorem p_desc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    (T.p n ≫ T.desc n f hf) = f :=
  haveI : Epi (ShortComplex.mk (T.i n) (T.p n) (T.w n)).g := T.epi_p n
  (T.exact n).exact.g_desc f hf

theorem p_desc_assoc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) {W : C}
    (h : Y ⟶ W) : (T.p n ≫ T.desc n f hf ≫ h) = (f ≫ h) := by
  rw [← Category.assoc, T.p_desc]

theorem desc_unique (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) (φ : T.Z n ⟶ Y)
    (h : (T.p n ≫ φ) = f) : T.desc n f hf = φ := by
  rw [← cancel_epi (T.p n), p_desc, h]

/-- Drop the first short exact sequence. -/
def tail : SyzygyTower C where
  Z n := T.Z (n + 1)
  R n := T.R (n + 1)
  i n := T.i (n + 1)
  p n := T.p (n + 1)
  w n := T.w (n + 1)
  exact n := T.exact (n + 1)

/-- Drop the first `a` short exact sequences. -/
def shift (a : ℕ) : SyzygyTower C where
  Z n := T.Z (a + n)
  R n := T.R (a + n)
  i n := T.i (a + n)
  p n := T.p (a + n)
  w n := T.w (a + n)
  exact n := T.exact (a + n)

/-- Image of a tower under an exact functor. -/
def map {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : SyzygyTower D where
  Z n := F.obj (T.Z n)
  R n := F.obj (T.R n)
  i n := F.map (T.i n)
  p n := F.map (T.p n)
  w n := by rw [← F.map_comp, T.w, F.map_zero]
  exact n := (T.exact n).map_of_exact F

variable [HasExt.{w} C]

/-- The Yoneda class of the resolution truncated at the `n`-th syzygy. -/
noncomputable def cls : ∀ n, Ext.{w} (T.Z 0) (T.Z n) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (cls n).comp (T.exact n).extClass rfl

theorem cls_succ (n : ℕ) :
    T.cls (n + 1) = (T.cls n).comp (T.exact n).extClass rfl := rfl

theorem cls_succ' (n : ℕ) :
    T.cls (n + 1) = (T.exact 0).extClass.comp (T.tail.cls n) (Nat.add_comm 1 n) := by
  induction n with
  | zero =>
    change (Ext.mk₀ (𝟙 _)).comp (T.exact 0).extClass rfl =
      (T.exact 0).extClass.comp (Ext.mk₀ (𝟙 _)) rfl
    rw [Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ n ih =>
    rw [cls_succ, ih]
    exact Ext.comp_assoc _ _ _ (Nat.add_comm 1 n) rfl (by omega)

theorem cls_add (a b : ℕ) :
    T.cls (a + b) = (T.cls a).comp ((T.shift a).cls b) rfl := by
  induction b with
  | zero => exact (Ext.comp_mk₀_id (T.cls a)).symm
  | succ b ih =>
    change (T.cls (a + b)).comp (T.exact (a + b)).extClass rfl = _
    rw [ih]
    exact Ext.comp_assoc _ _ _ rfl rfl rfl

/-- The class of a map out of a syzygy. -/
noncomputable def ofCycle (n : ℕ) {Y : C} (φ : T.Z n ⟶ Y) : Ext.{w} (T.Z 0) Y n :=
  (T.cls n).comp (Ext.mk₀ φ) (add_zero n)

/-- The class of a cocycle. -/
noncomputable def ofCocycle (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    Ext.{w} (T.Z 0) Y n :=
  T.ofCycle n (T.desc n f hf)

theorem ofCycle_add (n : ℕ) {Y : C} (φ ψ : T.Z n ⟶ Y) :
    T.ofCycle n (φ + ψ) = T.ofCycle n φ + T.ofCycle n ψ := by
  simp only [ofCycle, Ext.mk₀_add, Ext.comp_add]

theorem ofCocycle_add (n : ℕ) {Y : C} (f g : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0)
    (hg : (T.i n ≫ g) = 0) :
    T.ofCocycle n (f + g) (by rw [Preadditive.comp_add, hf, hg, add_zero]) =
      T.ofCocycle n f hf + T.ofCocycle n g hg := by
  rw [ofCocycle, ofCocycle, ofCocycle, ← ofCycle_add]
  congr 1
  apply desc_unique
  rw [Preadditive.comp_add, p_desc, p_desc]

theorem ofCocycle_eq (n : ℕ) {Y : C} (f g : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0)
    (hg : (T.i n ≫ g) = 0) (h : f = g) : T.ofCocycle n f hf = T.ofCocycle n g hg := by
  subst h
  rfl

/-- Coboundaries give the zero class. -/
theorem ofCocycle_coboundary (n : ℕ) {Y : C} (u : T.R n ⟶ Y) (h : (T.i (n + 1) ≫ T.d n ≫ u) = 0) :
    T.ofCocycle (n + 1) (T.d n ≫ u) h = 0 := by
  have hd : T.desc (n + 1) (T.d n ≫ u) h = (T.i n ≫ u) :=
    T.desc_unique _ _ _ _ (by rw [d, Category.assoc])
  rw [ofCocycle, hd, ofCycle, cls_succ, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero]
  have h0 : (T.exact n).extClass.comp ((Ext.mk₀ (T.i n)).comp (Ext.mk₀ u) (add_zero 0))
      (add_zero 1) = 0 := by
    rw [← Ext.comp_assoc_of_third_deg_zero]
    have := (T.exact n).extClass_comp
    change (T.exact n).extClass.comp (Ext.mk₀ (T.i n)) (add_zero 1) = 0 at this
    rw [this, Ext.zero_comp]
  rw [h0, Ext.comp_zero]

/-- Cocycles differing by a coboundary have the same class. -/
theorem ofCocycle_congr (n : ℕ) {Y : C} (f g : T.R (n + 1) ⟶ Y) (hf : (T.i (n + 1) ≫ f) = 0)
    (hg : (T.i (n + 1) ≫ g) = 0) (u : T.R n ⟶ Y) (h : f = g + (T.d n ≫ u)) :
    T.ofCocycle (n + 1) f hf = T.ofCocycle (n + 1) g hg := by
  subst h
  have hu : (T.i (n + 1) ≫ T.d n ≫ u) = 0 := by
    rw [Preadditive.comp_add, hg, zero_add] at hf
    exact hf
  rw [T.ofCocycle_add (n + 1) g (T.d n ≫ u) hg hu, T.ofCocycle_coboundary n u hu, add_zero]

theorem ofCocycle_congr_zero {Y : C} (f g : T.R 0 ⟶ Y) (hf : (T.i 0 ≫ f) = 0)
    (hg : (T.i 0 ≫ g) = 0) (h : f = g) : T.ofCocycle 0 f hf = T.ofCocycle 0 g hg := by
  subst h
  rfl

/-- The augmentation represents the identity. -/
theorem ofCocycle_p_zero : T.ofCocycle 0 (T.p 0) (T.w 0) = Ext.mk₀ (𝟙 (T.Z 0)) := by
  have hd : T.desc 0 (T.p 0) (T.w 0) = 𝟙 _ := T.desc_unique _ _ _ _ (Category.comp_id _)
  rw [ofCocycle, hd]
  change (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ (𝟙 _)) (add_zero 0) = _
  rw [Ext.mk₀_id_comp]

/-- With projective terms every class comes from a syzygy map. -/
theorem ofCycle_surjective (T : SyzygyTower C) (hT : ∀ n, Projective (T.R n)) (n : ℕ) {Y : C}
    (x : Ext.{w} (T.Z 0) Y n) : ∃ φ : T.Z n ⟶ Y, T.ofCycle n φ = x := by
  induction n generalizing T with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    exact ⟨φ, Ext.mk₀_id_comp _⟩
  | succ n ih =>
    have hproj : Projective (ShortComplex.mk (T.i 0) (T.p 0) (T.w 0)).X₂ := hT 0
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (T.exact 0) Y x
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    obtain ⟨φ, hφ⟩ := ih T.tail (fun m => hT (m + 1)) y
    refine ⟨φ, ?_⟩
    change (T.cls (n + 1)).comp (Ext.mk₀ φ) (add_zero _) = x
    rw [cls_succ', ← hy, ← hφ]
    exact Ext.comp_assoc _ _ _ (Nat.add_comm 1 n) (add_zero n) (by omega)

theorem ofCocycle_surjective (hT : ∀ n, Projective (T.R n)) (n : ℕ) {Y : C}
    (x : Ext.{w} (T.Z 0) Y n) :
    ∃ (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0), T.ofCocycle n f hf = x := by
  obtain ⟨φ, rfl⟩ := T.ofCycle_surjective hT n x
  refine ⟨T.p n ≫ φ, by rw [← Category.assoc, T.w, zero_comp], ?_⟩
  rw [ofCocycle]
  congr 1
  exact T.desc_unique _ _ _ _ rfl

/-- A morphism of towers. -/
structure Hom (T T' : SyzygyTower C) where
  /-- The induced maps between syzygies. -/
  z : ∀ n, T.Z n ⟶ T'.Z n
  /-- The component maps between resolution objects. -/
  r : ∀ n, T.R n ⟶ T'.R n
  comm_i : ∀ n, (T.i n ≫ r n) = (z (n + 1) ≫ T'.i n)
  comm_p : ∀ n, (T.p n ≫ z n) = (r n ≫ T'.p n)

theorem Hom.cls_comp {T T' : SyzygyTower C} (Φ : Hom T T') (n : ℕ) :
    (Ext.mk₀ (Φ.z 0)).comp (T'.cls n) (zero_add n) =
      (T.cls n).comp (Ext.mk₀ (Φ.z n)) (add_zero n) := by
  induction n with
  | zero =>
    change (Ext.mk₀ (Φ.z 0)).comp (Ext.mk₀ (𝟙 _)) _ = (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ (Φ.z 0)) _
    rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  | succ n ih =>
    have hnat := ShortComplex.ShortExact.extClass_naturality (T.exact n) (T'.exact n)
      (ShortComplex.Hom.mk (Φ.z (n + 1)) (Φ.r n) (Φ.z n) (Φ.comm_i n).symm (Φ.comm_p n).symm)
    change (T.exact n).extClass.comp (Ext.mk₀ (Φ.z (n + 1))) (add_zero 1) =
      (Ext.mk₀ (Φ.z n)).comp (T'.exact n).extClass (zero_add 1) at hnat
    rw [cls_succ, cls_succ, ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega), ih,
      Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega), ← hnat]
    exact (Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)).symm

theorem comp_aux {X A B Z' Y : C} {a b : ℕ} (κa : Ext.{w} X A a) (m0 : A ⟶ X)
    (κb : Ext.{w} X Z' b) (m2 : Z' ⟶ Y) (κab : Ext.{w} A B b) (m1 : B ⟶ Z')
    (hc : (Ext.mk₀ m0).comp κb (zero_add b) = κab.comp (Ext.mk₀ m1) (add_zero b)) :
    (κa.comp (Ext.mk₀ m0) (add_zero a)).comp (κb.comp (Ext.mk₀ m2) (add_zero b)) rfl =
      (κa.comp κab rfl).comp (Ext.mk₀ (m1 ≫ m2)) (add_zero (a + b)) := by
  rw [Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc (Ext.mk₀ m0) κb (Ext.mk₀ m2) (zero_add b) (add_zero b) (by omega), hc,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc κa κab (Ext.mk₀ (m1 ≫ m2)) rfl (add_zero b) (by omega)).symm

/-- A chain map lowering degrees by `a` descends to the syzygies. -/
noncomputable def homOfChain (a : ℕ) (r : ∀ n, T.R (a + n) ⟶ T.R n)
    (hr : ∀ n, (T.d (a + n) ≫ r n) = (r (n + 1) ≫ T.d n)) : Hom (T.shift a) T where
  z n := T.desc (a + n) (r n ≫ T.p n) (by
    cases n with
    | zero =>
      rw [← cancel_epi (T.p (a + 0 + 1)), comp_zero, ← Category.assoc, ← Category.assoc]
      have := hr 0
      rw [d] at this
      rw [this, Category.assoc, d, Category.assoc, T.w, comp_zero, comp_zero]
    | succ m =>
      rw [← cancel_epi (T.p (a + (m + 1) + 1)), comp_zero, ← Category.assoc, ← Category.assoc]
      have := hr (m + 1)
      rw [d] at this
      rw [this, Category.assoc, d, Category.assoc, T.w, comp_zero, comp_zero])
  r := r
  comm_i n := by
    change (T.i (a + n) ≫ r n) = (T.desc (a + (n + 1)) _ _ ≫ T.i n)
    rw [← cancel_epi (T.p (a + n + 1))]
    have := hr n
    rw [d, Category.assoc] at this
    rw [this]
    change _ = (T.p (a + (n + 1)) ≫ T.desc (a + (n + 1)) _ _ ≫ T.i n)
    rw [p_desc_assoc, d, Category.assoc]
  comm_p n := T.p_desc (a + n) _ _

/-- The Yoneda product of the class of a chain map with the class of a cocycle. -/
theorem ofCocycle_comp (a b : ℕ) (r : ∀ n, T.R (a + n) ⟶ T.R n)
    (hr : ∀ n, (T.d (a + n) ≫ r n) = (r (n + 1) ≫ T.d n)) {Y : C}
    (g : T.R b ⟶ Y) (hg : (T.i b ≫ g) = 0)
    (h₁ : (T.i a ≫ r 0 ≫ T.p 0) = 0) (h₂ : (T.i (a + b) ≫ r b ≫ g) = 0) :
    (T.ofCocycle a (r 0 ≫ T.p 0) h₁).comp (T.ofCocycle b g hg) rfl =
      T.ofCocycle (a + b) (r b ≫ g) h₂ := by
  let Φ := T.homOfChain a r hr
  obtain ⟨zb, hz⟩ : ∃ zb : T.Z (a + b) ⟶ T.Z b, zb = Φ.z b := ⟨_, rfl⟩
  have h : (T.p (a + b) ≫ zb) = (r b ≫ T.p b) := by
    rw [hz]
    exact Φ.comm_p b
  have hzb : T.desc (a + b) (r b ≫ g) h₂ = (zb ≫ T.desc b g hg) := by
    apply desc_unique
    rw [← Category.assoc, h, Category.assoc, p_desc]
  change ((T.cls a).comp (Ext.mk₀ (T.desc a (r 0 ≫ T.p 0) h₁)) (add_zero a)).comp
      ((T.cls b).comp (Ext.mk₀ (T.desc b g hg)) (add_zero b)) rfl =
    (T.cls (a + b)).comp (Ext.mk₀ (T.desc (a + b) (r b ≫ g) h₂)) (add_zero (a + b))
  rw [hzb, cls_add]
  subst hz
  exact comp_aux (T.cls a) (Φ.z 0) (T.cls b) (T.desc b g hg) ((T.shift a).cls b) (Φ.z b)
    (Φ.cls_comp b)

section Functor

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt.{w} C] [HasExt.{w} D] in
theorem map_d (n : ℕ) : (T.map F).d n = F.map (T.d n) := (F.map_comp _ _).symm

theorem map_cls (n : ℕ) : (T.cls n).mapExactFunctor F = (T.map F).cls n := by
  induction n with
  | zero =>
    change (Ext.mk₀ (𝟙 _)).mapExactFunctor F = Ext.mk₀ (𝟙 _)
    rw [Ext.mapExactFunctor_mk₀, F.map_id]
  | succ n ih =>
    rw [cls_succ, cls_succ, Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass]
    rfl

theorem map_ofCocycle (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    (T.ofCocycle n f hf).mapExactFunctor F =
      (T.map F).ofCocycle n (F.map f) (by
        change (F.map (T.i n) ≫ F.map f) = 0
        rw [← F.map_comp, hf, F.map_zero]) := by
  have hd : (T.map F).desc n (F.map f) (by
      change (F.map (T.i n) ≫ F.map f) = 0
      rw [← F.map_comp, hf, F.map_zero]) = F.map (T.desc n f hf) := by
    apply desc_unique
    change (F.map (T.p n) ≫ F.map (T.desc n f hf)) = F.map f
    rw [← F.map_comp, p_desc]
  change ((T.cls n).comp (Ext.mk₀ (T.desc n f hf)) (add_zero n)).mapExactFunctor F =
    ((T.map F).cls n).comp (Ext.mk₀ ((T.map F).desc n (F.map f) _)) (add_zero n)
  rw [hd, Ext.mapExactFunctor_comp, map_cls, Ext.mapExactFunctor_mk₀]
  rfl

end Functor

end SyzygyTower

/-- An exact complex with an augmentation onto the object it resolves. -/
structure ExactAug (C : Type u) [Category.{v} C] [Abelian C] where
  /-- The object at the end of the augmentation. -/
  X : C
  /-- The objects of the augmented chain complex. -/
  R : ℕ → C
  /-- The chain differential from degree n + 1 to degree n. -/
  d : ∀ n, R (n + 1) ⟶ R n
  /-- The augmentation from degree zero to the endpoint. -/
  ε : R 0 ⟶ X
  d_ε : (d 0 ≫ ε) = 0
  d_d : ∀ n, (d (n + 1) ≫ d n) = 0
  epi : Epi ε
  exact₀ : (ShortComplex.mk (d 0) ε d_ε).Exact
  exact : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (d_d n)).Exact

namespace ExactAug

variable {C : Type u} [Category.{v} C] [Abelian C] (A : ExactAug C)

/-- The target of the map whose kernel is the next syzygy. -/
def B : ℕ → C
  | 0 => A.X
  | n + 1 => A.R n

/-- The augmentation followed by the differentials. -/
def g : ∀ n, A.R n ⟶ A.B n
  | 0 => A.ε
  | n + 1 => A.d n

theorem d_g : ∀ n, (A.d n ≫ A.g n) = 0
  | 0 => A.d_ε
  | n + 1 => A.d_d n

/-- The syzygies. -/
noncomputable def Z : ℕ → C
  | 0 => A.X
  | n + 1 => kernel (A.g n)

/-- The corestrictions of the differentials to the syzygies. -/
noncomputable def p : ∀ n, A.R n ⟶ A.Z n
  | 0 => A.ε
  | n + 1 => kernel.lift (A.g n) (A.d n) (A.d_g n)

theorem epi_p : ∀ n, Epi (A.p n)
  | 0 => A.epi
  | 1 => A.exact₀.epi_kernelLift
  | n + 2 => (A.exact n).epi_kernelLift

theorem p_ι (n : ℕ) : (A.p (n + 1) ≫ kernel.ι (A.g n)) = A.d n := kernel.lift_ι _ _ _

theorem ι_p : ∀ n, (kernel.ι (A.g n) ≫ A.p n) = 0
  | 0 => kernel.condition A.ε
  | n + 1 => by
    change (kernel.ι (A.d n) ≫ kernel.lift (A.g n) (A.d n) (A.d_g n)) = 0
    rw [← cancel_mono (kernel.ι (A.g n)), Category.assoc, zero_comp, kernel.lift_ι]
    exact kernel.condition (A.d n)

theorem shortExact : ∀ n,
    (ShortComplex.mk (kernel.ι (A.g n)) (A.p n) (A.ι_p n)).ShortExact
  | 0 => by
    have := A.epi
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel A.ε) inferInstance A.epi
  | n + 1 => by
    have hepi := A.epi_p (n + 1)
    refine ShortComplex.ShortExact.mk' ?_ inferInstance hepi
    let S₁ := ShortComplex.mk (kernel.ι (A.g (n + 1))) (A.p (n + 1)) (A.ι_p (n + 1))
    let S₂ := ShortComplex.mk (kernel.ι (A.d n)) (A.d n) (kernel.condition (A.d n))
    let φ : S₁ ⟶ S₂ := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (kernel.ι (A.g n))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (A.p_ι n).symm)
    have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have h3 : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (A.g n)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.exact_kernel (A.d n))

/-- The syzygy tower of an exact augmented complex. -/
noncomputable def tower : SyzygyTower C where
  Z := A.Z
  R := A.R
  i n := kernel.ι (A.g n)
  p := A.p
  w := A.ι_p
  exact := A.shortExact

theorem tower_d (n : ℕ) : A.tower.d n = A.d n := A.p_ι n

end ExactAug

end OMA.EV
