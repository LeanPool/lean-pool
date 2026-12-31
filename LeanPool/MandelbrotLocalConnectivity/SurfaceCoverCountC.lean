/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountB

/-! ## C6. Lifting to the covering that belongs to the subgroup -/

@[expose] public section

open Set Filter Topology Function CategoryTheory
open scoped Finset

noncomputable section
namespace MLC.SCov

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p : C(Z, Y)} (hp : IsCoveringMap p)

/-- a lift of an open map through a local homeomorphism is open -/
lemma open_lift {A : Type} [TopologicalSpace A] (hp : IsLocalHomeomorph p) {f : A → Z}
    (hf : Continuous f) (ho : IsOpenMap (p ∘ f)) : IsOpenMap f :=
  by
  refine IsOpenMap.of_nhds_le fun a => ?_
  intro S hS
  obtain ⟨e, he, hpe⟩ := hp (f a)
  have h1 : f ⁻¹' S ∩ f ⁻¹' e.source ∈ 𝓝 a :=
    inter_mem hS (hf.continuousAt (e.open_source.mem_nhds he))
  have h2 := ho.image_mem_nhds h1
  have h3 := (p.continuous.continuousAt (x := f a)) h2
  refine mem_of_superset (inter_mem h3 (e.open_source.mem_nhds he)) ?_
  rintro z ⟨⟨b, ⟨hb, hb'⟩, e1⟩, hz⟩
  have e2 : e (f b) = e z := by rw [← hpe]; exact e1
  rw [← e.injOn hb' hz e2]; exact hb

include hp in
/-- the fundamental group of the covering has as many generators as the subgroup -/
lemma gen_cover [PathConnectedSpace Z] (z₀ : Z) {s : Finset (FundamentalGroup Y (p z₀))}
    (hs :
      (FundamentalGroup.mapOfEq p (rfl : p z₀ = p z₀)).range = Subgroup.closure (s : Set _))
    {n : ℕ} (hn : #s ≤ n) : Gen n Z :=
  by
  classical
  let f := FundamentalGroup.mapOfEq p (rfl : p z₀ = p z₀)
  have hi : Injective f := fun a b h =>
    by
    have h1 := congrArg End.asHom h
    simp only [f, FundamentalGroup.mapOfEq_apply] at h1
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl] at h1
    exact End.ext (hp.injective_path_homotopic_map z₀ z₀ h1)
  have h1 : ∀ g : s, ∃ g', f g' = g := fun g =>
    by
    have : (g : FundamentalGroup Y (p z₀)) ∈ f.range := by
      rw [hs]
      exact Subgroup.subset_closure g.property
    exact this
  choose g hg using h1
  refine
    ⟨inferInstance, z₀, Finset.univ.image g, Finset.card_image_le.trans (by simpa using hn),
      ?_⟩
  have h2 : f '' ((Finset.univ.image g : Finset _) : Set (FundamentalGroup Z z₀)) = s :=
    by
    ext x;
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_image, mem_range,
      exists_exists_eq_and, hg]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have h3 :=
    MonoidHom.map_closure f ((Finset.univ.image g : Finset _) : Set (FundamentalGroup Z z₀))
  rw [h2, ← hs] at h3
  rw [eq_top_iff]
  intro x _
  have h4 :
    f x ∈
      Subgroup.map f
        (Subgroup.closure
          ((Finset.univ.image g : Finset _) : Set (FundamentalGroup Z z₀))) :=
    by rw [h3]; exact ⟨x, rfl⟩
  obtain ⟨x', hx', e⟩ := h4
  rwa [← hi e]

/-- the point over `z` at the end of the lift of `t z` -/
def hat {z₀ : Z} (t : ∀ z : Y, FundamentalGroupoid.mk (p z₀) ⟶ FundamentalGroupoid.mk z)
    (z : Y) : Z :=
  (hp.monodromy (t z) ⟨z₀, rfl⟩).val

lemma p_hat {z₀ : Z} (t : ∀ z : Y, FundamentalGroupoid.mk (p z₀) ⟶ FundamentalGroupoid.mk z)
    (z : Y) : p (hat hp t z) = z :=
  (hp.monodromy (t z) ⟨z₀, rfl⟩).property

/--
a path whose loop `t z · γ · (t z')⁻¹` belongs to the subgroup lifts to a path from `hat z` to
`hat z'`
-/
lemma hat_end {z₀ : Z}
    (t : ∀ z : Y, FundamentalGroupoid.mk (p z₀) ⟶ FundamentalGroupoid.mk z) {z z' : Y}
    (γ : Path z z')
    (h : lp t (ar γ) ∈ (FundamentalGroup.mapOfEq p (rfl : p z₀ = p z₀)).range)
    {Γ : C(unitInterval, Z)} (h1 : p ∘ Γ = γ) (h0 : Γ 0 = hat hp t z) : Γ 1 = hat hp t z' :=
  by
  have h2 : hp.monodromy (lp t (ar γ)).asHom ⟨z₀, rfl⟩ = ⟨z₀, rfl⟩ :=
    by
    obtain ⟨g, hg⟩ := h
    rw [← hg, FundamentalGroup.mapOfEq_apply]
    exact
      hp.monodromy_eq_of_map_eq (ex := ⟨z₀, rfl⟩) (ey := ⟨z₀, rfl⟩) g.asHom
        (by
          change
            _ =
              Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.cast _ rfl rfl) rfl rfl
          rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl];
          rfl)
  have h3 : t z ≫ ar γ = (lp t (ar γ)).asHom ≫ t z' :=
    by
    change _ = (t z ≫ ar γ ≫ Groupoid.inv (t z')) ≫ t z'
    simp
  have h4 :
    hp.monodromy (ar γ) (hp.monodromy (t z) ⟨z₀, rfl⟩) = hp.monodromy (t z') ⟨z₀, rfl⟩ :=
    by
    have h5 := hp.monodromy_trans_apply (t z) (ar γ) ⟨z₀, rfl⟩
    have h6 := hp.monodromy_trans_apply (lp t (ar γ)).asHom (t z') ⟨z₀, rfl⟩
    rw [h2] at h6
    rw [← h5, ← h6]; exact congrArg (fun α => hp.monodromy α ⟨z₀, rfl⟩) h3
  have h7 := hp.monodromy_eq_apply_one (e := hp.monodromy (t z) ⟨z₀, rfl⟩) h1 h0
  rw [← h7]; exact congrArg Subtype.val h4

include hp in
/-- **The lift of a boundary circle and its collar.** -/
lemma lift_col {h : Y → Z} (ph : ∀ z, p (h z) = z) (C : Col Y)
    (H :
      ∀ z z' (γ : Path z z'),
        (∀ y, γ y ∈ range C.c) →
          ∀ Γ : C(unitInterval, Z), p ∘ Γ = γ → Γ 0 = h z → Γ 1 = h z') :
    ∃ C' : Col Z, (∀ x, p (C'.E x) = C.E x) ∧ ∀ s, C'.c s = h (C.c s) :=
  by
  have : ContractibleSpace (Ico (0 : ℝ) 1) :=
    (convex_Ico 0 1).contractibleSpace ⟨0, by norm_num⟩
  have : LocallyPathConnectedSpace (Ico (0 : ℝ) 1) :=
    (convex_Ico 0 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (⟨C.E, C.cont⟩ : C(ℝ × Ico (0 : ℝ) 1, Y)) (0, z0)
      (h (C.c 0)) (ph _)
  have hF' : ∀ x, p (F x) = C.E x := fun x => congrFun hF x
  have hc : ∀ s, F (s, z0) = h (C.c s) := fun s =>
    by
    let γ : Path (C.c 0) (C.c s) :=
      ⟨⟨fun y => C.c (y * s), C.cont.comp (by fun_prop)⟩, by simp, by simp⟩
    have :=
      H _ _ γ (fun y => ⟨_, rfl⟩) ⟨fun y => F (y * s, z0), F.continuous.comp (by fun_prop)⟩
        (by funext y; exact hF' _) (by simpa using hF0)
    simpa using this
  have hper : ∀ x : ℝ × Ico (0 : ℝ) 1, F (x.1 + 1, x.2) = F x :=
    by
    have :=
      hp.isSeparatedMap.eq_of_comp_eq hp.isLocalHomeomorph.isLocallyInjective (g₁ :=
        fun x : ℝ × Ico (0 : ℝ) 1 => F (x.1 + 1, x.2)) (g₂ := F)
        (F.continuous.comp (by fun_prop)) F.continuous
        (by funext x; simp only [comp_apply, hF']; exact C.per _ _) (0, z0)
        (by
          change F (0 + 1, z0) = F (0, z0)
          rw [hc, hc]; exact congrArg h (C.per 0 z0))
    exact fun x => congrFun this x
  refine
    ⟨⟨F, F.continuous,
        open_lift hp.isLocalHomeomorph F.continuous
          (by rw [show p ∘ F = C.E from funext hF']; exact C.opn),
        fun s r => hper (s, r), fun s s' r r' e => ?_⟩,
      hF', hc⟩
  exact C.inj _ _ _ _ (by rw [← hF', ← hF', e])

end

lemma Col.gen {Y : Type} [TopologicalSpace Y] [T2Space Y] (C : Col Y) :
    ∃ (P : Type) (_ : TopologicalSpace P) (j : C(P, Y)),
      IsEmbedding j ∧ range j = range C.c ∧ Gen 1 P :=
  circle_emb (C.cont.comp (by fun_prop)) (fun s => C.per s z0) fun s s' h =>
    (C.inj _ _ _ _ h).2

/--
**The count on a connected surface for arcs carried by disjoint pieces**, from `ArcFact` and
`CovFact`.
-/
theorem count_pc {T : ℕ → ℕ} (hT : ArcFor T) (hB : CovFact) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [PathConnectedSpace Y] (hY : HSurf Y)
    (C C' : Col Y) (hCC : Disjoint (range C.c) (range C'.c)) {ι ε : Type} [Fintype ι]
    [Fintype ε] (Q : ι → Set Y) (E : ε → unitInterval → Y) (hE : ∀ k, Continuous (E k))
    (r : ι → ℕ)
    (hQ :
      ∀ k,
        Q k = ∅ ∨
          ∃ (P : Type) (_ : TopologicalSpace P) (j : C(P, Y)),
            IsEmbedding j ∧ range j = Q k ∧ Gen (r k) P)
    (hd : ∀ k l, k ≠ l → Disjoint (Q k) (Q l)) (hC : ∃ k, Q k = range C.c)
    (hC' : ∃ k, Q k = range C'.c) (N : ℕ) (a : Fin N → unitInterval → Y)
    (ha :
      ∀ i,
        Continuous (a i) ∧
          Injective (a i) ∧
            a i 0 ∈ C.o ∧
              a i 1 ∈ C'.o ∧
                ∀ y ∈ Ioo (0 : unitInterval) 1, a i y ∉ range C.c ∧ a i y ∉ range C'.c)
    (hcar : ∀ i, Car univ Q E (a i))
    (hne :
      ∀ i j,
        i ≠ j → Disjoint (range (a i)) (range (a j)) ∧ ¬Hom univ C.o C'.o (a i) (a j)) :
    N ≤ T (∑ k, r k + Fintype.card ε) :=
  by
  classical
  have := hY.lpc
  let x₀ : Y := C.c 0
  obtain ⟨s, hs, t, ht⟩ := carrier Q E hE r hQ hd x₀
  obtain ⟨Z, _, p, z₀, h0, hZ, hp, hr⟩ := hB Y hY.slsc x₀ (Subgroup.closure (s : Set _))
  clear_value x₀
  subst h0
  have hgen := gen_cover hp z₀ hr hs
  have hT2 : T2Space Z :=
    ⟨fun x y hxy => by
      by_cases h : p x = p y
      · exact hp.isSeparatedMap x y h hxy
      · obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := t2_separation h
        exact
          ⟨_, _, h1.preimage p.continuous, h2.preimage p.continuous, h3, h4, h5.preimage p⟩⟩
  have := secondCountable_of_loc hp.isLocalHomeomorph hp.isSeparatedMap
  let h : Y → Z := hat hp t
  have ph : ∀ z, p (h z) = z := p_hat hp t
  have key :
    ∀ z z' (γ : Path z z'),
      Car univ Q E γ → ∀ Γ : C(unitInterval, Z), p ∘ Γ = γ → Γ 0 = h z → Γ 1 = h z' :=
    fun z z' γ hγ Γ h1 h2 => hat_end hp t γ (by rw [hr]; exact ht _ hγ z z' γ rfl) h1 h2
  obtain ⟨D, hD, hD'⟩ :=
    lift_col hp ph C fun z z' γ hγ =>
      key z z' γ (by obtain ⟨k, hk⟩ := hC; exact .piece k _ γ.continuous fun y => hk ▸ hγ y)
  obtain ⟨D', hE1, hE2⟩ :=
    lift_col hp ph C' fun z z' γ hγ =>
      key z z' γ
        (by obtain ⟨k, hk⟩ := hC'; exact .piece k _ γ.continuous fun y => hk ▸ hγ y)
  have hpD : ∀ z, z ∈ range D.c → p z ∈ range C.c := by rintro _ ⟨s, rfl⟩; exact ⟨s, (hD _).symm⟩
  have hpD' : ∀ z, z ∈ range D'.c → p z ∈ range C'.c := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s, (hE1 _).symm⟩
  let b : Fin N → C(unitInterval, Z) := fun i =>
    hp.liftPath ⟨a i, (ha i).1⟩ (h (a i 0)) (ph _).symm
  have hb : ∀ i y, p (b i y) = a i y := fun i y =>
    congrFun (hp.liftPath_lifts ⟨a i, (ha i).1⟩ (h (a i 0)) (ph _).symm) y
  have hb0 : ∀ i, b i 0 = h (a i 0) := fun i =>
    hp.liftPath_zero ⟨a i, (ha i).1⟩ (h (a i 0)) (ph _).symm
  have hb1 : ∀ i, b i 1 = h (a i 1) := fun i =>
    key (a i 0) (a i 1) ⟨⟨a i, (ha i).1⟩, rfl, rfl⟩ (hcar i) (b i) (funext (hb i)) (hb0 i)
  refine
    hT Z (hY.of_loc hp.isLocalHomeomorph) _ hgen D D'
      (disjoint_left.2 fun z h1 h2 => disjoint_left.1 hCC (hpD z h1) (hpD' z h2)) N
      (fun i => b i)
      (fun i =>
        ⟨(b i).continuous, fun y y' e =>
          (ha i).2.1 (by rw [← hb, ← hb]; exact congrArg p e), ?_, ?_, fun y hy =>
          ⟨fun h1 => ?_, fun h1 => ?_⟩⟩)
      fun i j hij => ⟨disjoint_left.2 ?_, fun hH => ?_⟩
  · obtain ⟨u, hu, e⟩ := (ha i).2.2.1; exact ⟨u, hu, by rw [hD', e, hb0]⟩
  · obtain ⟨u, hu, e⟩ := (ha i).2.2.2.1; exact ⟨u, hu, by rw [hE2, e, hb1]⟩
  · exact ((ha i).2.2.2.2 y hy).1 (hb i y ▸ hpD _ h1)
  · exact ((ha i).2.2.2.2 y hy).2 (hb i y ▸ hpD' _ h1)
  · rintro _ ⟨y, rfl⟩ ⟨y', e⟩
    exact
      disjoint_left.1 (hne i j hij).1 ⟨y, rfl⟩ ⟨y', by rw [← hb, ← hb]; exact congrArg p e⟩
  · refine (hne i j hij).2 ?_
    have :=
      hH.map p.continuous (S' := univ) (C := C.o) (C' := C'.o) (mapsTo_univ _ _)
        (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, (hD _).symm⟩)
        (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, (hE1 _).symm⟩)
    rwa [show p ∘ b i = a i from funext (hb i), show p ∘ b j = a j from funext (hb j)] at
      this

end MLC.SCov
