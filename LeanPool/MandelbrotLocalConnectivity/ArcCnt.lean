/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcCntD

/-!
# Counting disjoint arcs: the result

* `arcFor`: `ArcFor T` with `T n = 3 n + 3`, the statement `SCov.ArcFor` for surfaces that are
  coverings of a path component of a surface `S` with boundary circles over `ℂ` (`Over`).
* `exists_countFor`: `SCov.CountFor` from it. `count_pc` and `countFor_of` are copies of the
  theorems in `SurfaceCoverCountC`, `SurfaceCoverCountD`, with one changed line each.

Hypotheses, all PROVED elsewhere: `ArcBound` (Kahn, Lyubich, Lemma 2.6), `PunctRank` (first
homology of a punctured surface), `SCov.CovFact`. They replace
`SCov.ArcFact`.
-/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.ArcCnt
open MLC.SCov

/--
`Y` is a covering of a path component of a surface `S` with boundary circles in a surface over `ℂ`
-/
def Over (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (π : X → ℂ) (S : Set X) (x₁ : X) (p
    : Y → pathComponentIn S x₁), Sf.Hyp X ∧ IsLocalHomeomorph π ∧ Surf S ∧ IsCoveringMap p

/-- `SCov.ArcFor` with `Over Y` in place of `HSurf Y` -/
def ArcFor (T : ℕ → ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y],
    Over Y →
      ∀ n,
        Gen n Y →
          ∀ C C' : Col Y,
            Disjoint (range C.c) (range C'.c) →
              ∀ (N : ℕ) (a : Fin N → unitInterval → Y),
                (∀ i,
                    Continuous (a i) ∧
                      Injective (a i) ∧
                        a i 0 ∈ C.o ∧
                          a i 1 ∈ C'.o ∧
                            ∀ y ∈ Ioo (0 : unitInterval) 1,
                              a i y ∉ range C.c ∧ a i y ∉ range C'.c) →
                  (∀ i j,
                      i ≠ j →
                        Disjoint (range (a i)) (range (a j)) ∧
                          ¬Hom univ C.o C'.o (a i) (a j)) →
                    N ≤ T n

/-- **The count of [Jas26a, proof of Lemma 3.7]** on one surface. -/
theorem arcFor (hA : ArcBound) (hP : PunctRank) : ArcFor fun n => 3 * n + 3 :=
  fun _ _ _ _ ⟨_, _, _, _, _, _, _, hX, hπ, hS, hp⟩ _ hG C C' hd N a ha hne =>
  count_inn hA hP (inn_cover hX hπ hS hp) hG C C' hd N a ha hne

/--
**The count on a connected surface for arcs carried by disjoint pieces**. Copy of `SCov.count_pc`;
changed: the hypothesis `hO`, and its use for the covering `Z`.
-/
theorem count_pc {T : ℕ → ℕ} (hT : ArcFor T) (hB : CovFact) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [PathConnectedSpace Y] (hY : HSurf Y)
    (hO : ∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y), IsCoveringMap p → Over Z)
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
    hT Z (hO Z p hp) _ hgen D D'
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

/-- Copy of `SCov.countFor_of`; changed: the argument for `hO` of `count_pc`. -/
theorem countFor_of {T : ℕ → ℕ} (hT : ArcFor T) (hB : CovFact) :
    CountFor fun r v e => T (v * r + 2 + e) :=
  by
  classical
  intro X _ _ _ hX₀ S hS C C' hC hC' hCC r v e Q E hQ hQQ hE N a ha hne
  obtain ⟨π, hπ⟩ := hX₀.loc
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  let P : Set X := pathComponentIn S (C.c 0)
  have hcC : range C.c ⊆ S := by rintro _ ⟨s, rfl⟩; exact (hC s 0 (by norm_num)).2 le_rfl
  have hcC' : range C'.c ⊆ S := by rintro _ ⟨s, rfl⟩; exact (hC' s 0 (by norm_num)).2 le_rfl
  have h0 : C.c 0 ∈ P := mem_pathComponentIn_self (hcC ⟨0, rfl⟩)
  have hCP : range C.c ⊆ P :=
    (isPathConnected_range C.c_cont).subset_pathComponentIn ⟨0, rfl⟩ hcC
  have ho : ∀ D : SCov.Ring X, D.o ⊆ range D.c := fun D => image_subset_range _ _
  have haP : ∀ i y, a i y ∈ P := fun i =>
    stay (ha i).1.cont (ha i).1.sub (y₀ := 0) (hCP (ho C (ha i).2.1))
  have h1 : C'.c 0 ∈ P := by
    have h2 := haP ⟨0, hN⟩ 1
    change _ ∈ pathComponentIn S (C.c 0)
    rw [← pathComponentIn_congr h2]
    exact
      (isPathConnected_range C'.c_cont).subset_pathComponentIn (ho C' (ha _).2.2.1) hcC'
        ⟨0, rfl⟩
  have : PathConnectedSpace P :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_pathComponentIn (hcC ⟨0, rfl⟩))
  obtain ⟨D, hD⟩ := C.col hC h0
  obtain ⟨D', hD'⟩ := C'.col hC' h1
  have hr : range D.c = Subtype.val ⁻¹' range C.c := by
    ext x; exact
      ⟨by rintro ⟨s, rfl⟩; exact ⟨s, (hD s).symm⟩, by
        rintro ⟨s, h⟩
        exact ⟨s, Subtype.ext ((hD s).trans h)⟩⟩
  have hr' : range D'.c = Subtype.val ⁻¹' range C'.c := by
    ext x
    exact
      ⟨by rintro ⟨s, rfl⟩; exact ⟨s, (hD' s).symm⟩, by
        rintro ⟨s, h⟩
        exact ⟨s, Subtype.ext ((hD' s).trans h)⟩⟩
  have hDo : ∀ x : P, x.val ∈ C.o → x ∈ D.o := by
    rintro x ⟨s, hs, h⟩
    exact ⟨s, hs, Subtype.ext ((hD s).trans h)⟩
  have hDo' : ∀ x : P, x.val ∈ C'.o → x ∈ D'.o := by
    rintro x ⟨s, hs, h⟩
    exact ⟨s, hs, Subtype.ext ((hD' s).trans h)⟩
  let E' : Fin e → unitInterval → P := fun k =>
    if h : E k 0 ∈ P then fun y => ⟨E k y, stay (hE k).1 (hE k).2 h y⟩
    else fun _ => ⟨C.c 0, h0⟩
  have hE1 : ∀ k, E k 0 ∈ P → ∀ y, (E' k y).val = E k y := fun k h y => by
    simp only [E', dite_eq_left h]
  have hE2 : ∀ k, Continuous (E' k) := fun k =>
    by
    by_cases h : E k 0 ∈ P
    · simp only [E', dite_eq_left h]; exact (hE k).1.subtype_mk _
    · simp only [E', dite_eq_right h]; exact continuous_const
  let Q₀ : Fin v ⊕ Bool → Set X := Sum.elim Q (Bool.rec (range C.c) (range C'.c))
  let r₀ : Fin v ⊕ Bool → ℕ := Sum.elim (fun _ => r) fun _ => 1
  have hQS : ∀ k, Q₀ k ⊆ S := by rintro (k | _ | _); exacts [(hQ k).1, hcC, hcC']
  have hsum : ∑ k, r₀ k + Fintype.card (Fin e) = v * r + 2 + e := by simp [r₀]
  change N ≤ T (v * r + 2 + e)
  rw [← hsum]
  refine
    count_pc hT hB (hsurf_of_surf hS hπ)
      (fun Z _ p hp =>
        ⟨X, inferInstance, inferInstance, π, S, C.c 0, p, .of_plane hX₀, hπ, hS, hp⟩)
      D D' ?_ (fun k => Subtype.val ⁻¹' Q₀ k) E' hE2 r₀ ?_ ?_ ⟨.inr false, hr.symm⟩
      ⟨.inr true, hr'.symm⟩ N (fun i y => ⟨a i y, haP i y⟩)
      (fun i =>
        ⟨(ha i).1.cont.subtype_mk _, fun y y' h => (ha i).1.inj (congrArg Subtype.val h),
          hDo _ (ha i).2.1, hDo' _ (ha i).2.2.1, fun y hy => ?_⟩)
      (fun i =>
        ((ha i).2.2.2.comp_in hQS (fun k => (hE k).1) (fun k => (hE k).2) hE1).2 _ fun _ =>
          rfl)
      fun i j hij => ⟨disjoint_left.2 ?_, fun hH => (hne i j hij).2 ?_⟩
  · rw [hr, hr']; exact hCC.preimage _
  · rintro (k | _ | _)
    · obtain ⟨h2, h3, -⟩ := hQ k
      have := h3.1
      by_cases h : ∃ x ∈ Q k, x ∈ P
      · obtain ⟨x, hx, hxP⟩ := h
        have h4 : Q k ⊆ P := by
          change _ ⊆ pathComponentIn S (C.c 0)
          rw [← pathComponentIn_congr hxP]
          exact (isPathConnected_iff_pathConnectedSpace.2 h3.1).subset_pathComponentIn hx h2
        refine .inr ⟨Q k, inferInstance, ⟨fun x => ⟨x, h4 x.property⟩, by fun_prop⟩, ?_, ?_, h3⟩
        · exact .of_comp (by fun_prop) continuous_subtypeVal IsEmbedding.subtypeVal
        · ext x; exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      · exact .inl (eq_empty_of_forall_notMem fun x hx => h ⟨x, hx, x.property⟩)
    · right; obtain ⟨M, i1, j, h2, h3, h4⟩ := D.gen; exact ⟨M, i1, j, h2, h3.trans hr, h4⟩
    · right; obtain ⟨M, i1, j, h2, h3, h4⟩ := D'.gen; exact ⟨M, i1, j, h2, h3.trans hr', h4⟩
  · intro k l hkl
    refine Disjoint.preimage _ ?_
    rcases k with k | _ | _ <;> rcases l with l | _ | _
    exacts [hQQ k l fun h => hkl (by rw [h]), (hQ k).2.2.1, (hQ k).2.2.2, (hQ l).2.2.1.symm,
      absurd rfl hkl, hCC, (hQ l).2.2.2.symm, hCC.symm, absurd rfl hkl]
  · rw [hr, hr']; exact (ha i).1.int y hy
  · rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    exact disjoint_left.1 (hne i j hij).1 ⟨y, rfl⟩ ⟨y', congrArg Subtype.val h⟩
  · exact
      hH.map continuous_subtypeVal (fun x _ => pathComponentIn_subset x.property)
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, (hD s).symm⟩)
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, (hD' s).symm⟩)

/-- **`SCov.CountFor` without `SCov.ArcFact`.** -/
theorem exists_countFor (hA : ArcBound) (hP : PunctRank) (hB : CovFact) :
    ∃ T₀ : ℕ → ℕ → ℕ → ℕ, CountFor T₀ :=
  ⟨_, countFor_of (arcFor hA hP) hB⟩

end MLC.ArcCnt
