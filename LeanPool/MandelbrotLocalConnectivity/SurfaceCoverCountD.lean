/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountC

/-! ## C7. Components of a surface with boundary circles in an ambient surface -/

public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov

section
variable {X : Type} [TopologicalSpace X] {S : Set X} {x₁ : X}

/-- a chart of the path component at one of its points -/
lemma chart_of {x : X} (hx : x ∈ pathComponentIn S x₁) {F : ℝ × ℝ → X} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {w : ℝ × ℝ} (hw : w ∈ V) (hw0 : 0 ≤ w.2) (hF : F w = x)
    (hc : ContinuousOn F (V ∩ {z | 0 ≤ z.2})) (hi : InjOn F (V ∩ {z | 0 ≤ z.2}))
    (ho : ∀ O ⊆ V, IsOpen O → ∃ W, IsOpen W ∧ F '' (O ∩ {z | 0 ≤ z.2}) = W ∩ S) :
    ∃ e : OpenPartialHomeomorph (pathComponentIn S x₁) HP,
      (⟨x, hx⟩ : pathComponentIn S x₁) ∈ e.source :=
  by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hV w hw
  let K : Set (ℝ × ℝ) := Metric.ball w r ∩ {z | 0 ≤ z.2}
  have hKV : K ⊆ V ∩ {z | 0 ≤ z.2} := inter_subset_inter_left _ hB
  have hwK : w ∈ K := ⟨Metric.mem_ball_self hr, hw0⟩
  have hKS : F '' K ⊆ S := by obtain ⟨W, -, h⟩ := ho _ hB Metric.isOpen_ball; rw [h]; exact
      inter_subset_right
  have hK : F '' K ⊆ pathComponentIn S x₁ :=
    by
    have h1 : IsPathConnected (F '' K) :=
      (((convex_ball _ _).inter convex_HP).isPathConnected ⟨w, hwK⟩).image' (hc.mono hKV)
    refine (h1.subset_pathComponentIn (x := x) ⟨w, hwK, hF⟩ hKS).trans ?_
    rw [pathComponentIn_congr hx]
  let A : Set HP := Subtype.val ⁻¹' Metric.ball w r
  have hA : IsOpen A := Metric.isOpen_ball.preimage continuous_subtypeVal
  have hAK : ∀ z : A, z.val.val ∈ K := fun z => ⟨z.property, z.val.property⟩
  let g : A → pathComponentIn S x₁ := fun z => ⟨F z.val.val, hK ⟨_, hAK z, rfl⟩⟩
  have hg : IsOpenEmbedding g :=
    by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact ((hc.mono hKV).comp_continuous (by fun_prop) hAK).subtype_mk _
    · intro z z' h
      exact
        Subtype.ext (Subtype.ext (hi (hKV (hAK z)) (hKV (hAK z')) (congrArg Subtype.val h)))
    · intro O hO
      obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hO₁
      obtain ⟨W, hW, e⟩ :=
        ho (O₂ ∩ Metric.ball w r) (inter_subset_right.trans hB)
          (hO₂.inter Metric.isOpen_ball)
      have : g '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' O₂)) = Subtype.val ⁻¹' W :=
        by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have : F z.val.val ∈ W ∩ S := by rw [← e]; exact ⟨_, ⟨⟨hz, z.property⟩, z.val.property⟩,
                                             rfl⟩
          exact this.1
        · intro hy
          have : y.val ∈ F '' (O₂ ∩ Metric.ball w r ∩ {z | 0 ≤ z.2}) := by
            rw [e]
            exact ⟨hy, pathComponentIn_subset y.property⟩
          obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
          exact ⟨⟨⟨z, h3⟩, h2⟩, h1, Subtype.ext h4⟩
      rw [this]; exact hW.preimage continuous_subtypeVal
  have : Nonempty A := ⟨⟨⟨w, hw0⟩, show w ∈ Metric.ball w r from Metric.mem_ball_self hr⟩⟩
  refine
    ⟨(hg.toOpenPartialHomeomorph g).symm.trans
        (hA.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _),
      ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, by simp⟩
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨⟨⟨w, hw0⟩, show w ∈ Metric.ball w r from Metric.mem_ball_self hr⟩, Subtype.ext hF⟩

/-- a path component of a surface with boundary circles is a surface with boundary -/
theorem hsurf_of_surf (hS : Surf S) {π : X → ℂ} (hπ : IsLocalHomeomorph π) :
    HSurf (pathComponentIn S x₁) := by
  rintro ⟨x, hx⟩
  rcases hS x (pathComponentIn_subset hx) with h | ⟨C, hC, s, rfl⟩
  · obtain ⟨e, he, -⟩ := hπ x
    let sh : ℝ × ℝ → ℂ := fun z => ⟨z.1, z.2 - 1 + (e x).im⟩
    let sh' : ℂ → ℝ × ℝ := fun u => (u.re, u.im + 1 - (e x).im)
    have h1 : Continuous sh :=
      by
      have : sh = fun z => ((z.1 : ℝ) : ℂ) + ((z.2 - 1 + (e x).im : ℝ) : ℂ) * Complex.I :=
        by funext z; apply Complex.ext <;> simp [sh]
      rw [this]; fun_prop
    have h2 : Continuous sh' := by fun_prop
    have h3 : LeftInverse sh' sh := fun z => Prod.ext rfl (by simp only [sh, sh']; ring)
    have h4 : RightInverse sh' sh := fun z => Complex.ext rfl (by simp only [sh, sh']; ring)
    have h5 : sh ((e x).re, 1) = e x := by apply Complex.ext <;> simp [sh]
    have hop := e.isOpen_inter_preimage_symm (isOpen_interior (s := S))
    refine
      chart_of hx (F := e.symm ∘ sh) (V :=
        sh ⁻¹' (e.target ∩ e.symm ⁻¹' interior S) ∩ {z | 0 < z.2})
        ((hop.preimage h1).inter (isOpen_lt continuous_const continuous_snd)) (w :=
        ((e x).re, 1)) ⟨?_, by simp⟩ (by simp) (by rw [comp_apply, h5, e.left_inv he]) ?_ ?_
        fun O hO hO' => ⟨e.symm '' (sh '' O), ?_, ?_⟩
    · rw [mem_preimage, h5];
      exact ⟨e.map_source he, by
        rw [mem_preimage, e.left_inv he]
        exact mem_interior_iff_mem_nhds.2 h⟩
    · exact e.continuousOn_symm.comp h1.continuousOn fun z hz => hz.1.1.1
    · intro z hz z' hz' h; exact h3.injective (e.symm.injOn hz.1.1.1 hz'.1.1.1 h)
    · refine e.symm.isOpen_image_of_subset_source ?_ ?_
      · rw [image_eq_preimage_of_inverse h3 h4]; exact hO'.preimage h2
      · rintro _ ⟨z, hz, rfl⟩; exact (hO hz).1.1
    · have h6 : O ⊆ {z : ℝ × ℝ | 0 ≤ z.2} := fun z hz =>
        by
        have h7 : 0 < z.2 := (hO hz).2
        exact h7.le
      rw [inter_eq_left.2 h6, image_comp, inter_eq_left.2]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact interior_subset (hO hz).1.2
  · have hV : Ioo (s - 1 / 2) (s + 1 / 2) ×ˢ Ioo (-1 : ℝ) 1 ⊆ univ ×ˢ Ioo (-1) 1 :=
      prod_mono_left (subset_univ _)
    refine
      chart_of hx (F := C.E) (V := Ioo (s - 1 / 2) (s + 1 / 2) ×ˢ Ioo (-1) 1)
        (isOpen_Ioo.prod isOpen_Ioo) (w := (s, 0)) ⟨by constructor <;> simp, by norm_num⟩
        le_rfl rfl (C.cont.mono (inter_subset_left.trans hV)) ?_ fun O hO hO' =>
        ⟨C.E '' O, C.opn _ (hO.trans hV) hO', ?_⟩
    · rintro ⟨u, r⟩ ⟨⟨hu, hr⟩, -⟩ ⟨u', r'⟩ ⟨⟨hu', hr'⟩, -⟩ h
      obtain ⟨rfl, m, hm⟩ := C.inj _ _ _ hr _ hr' h
      have h1 : (-1 : ℝ) < m := by linarith [hu.2, hu'.1]
      have h2 : (m : ℝ) < 1 := by linarith [hu.1, hu'.2]
      have h3 : m = 0 := by
        have : (-1 : ℤ) < m := by exact_mod_cast h1
        have : m < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hm, h3]; simp
    · ext y; constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (hC z.1 z.2 (hO hz).2).2 hz'⟩
      · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨z, ⟨hz, (hC z.1 z.2 (hO hz).2).1 h⟩, rfl⟩

/-- a boundary circle of `S` as a boundary circle of the path component -/
lemma Ring.col (C : Ring X) (hC : Side S C) (h : C.c 0 ∈ pathComponentIn S x₁) :
    ∃ D : Col (pathComponentIn S x₁), ∀ s, (D.c s).val = C.c s :=
  by
  have hI : ∀ r : Ico (0 : ℝ) 1, r.val ∈ Ioo (-1 : ℝ) 1 := fun r =>
    ⟨by linarith [r.property.1], r.property.2⟩
  have hc : Continuous fun z : ℝ × Ico (0 : ℝ) 1 => C.E (z.1, z.2) :=
    C.cont.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, hI _⟩
  have hS : range (fun z : ℝ × Ico (0 : ℝ) 1 => C.E (z.1, z.2)) ⊆ S := by
    rintro _ ⟨z, rfl⟩; exact (hC _ _ (hI _)).2 z.2.property.1
  have hP :
    range (fun z : ℝ × Ico (0 : ℝ) 1 => C.E (z.1, z.2)) ⊆ pathComponentIn S x₁ :=
    by
    have : ContractibleSpace (Ico (0 : ℝ) 1) :=
      (convex_Ico 0 1).contractibleSpace ⟨0, by norm_num⟩
    refine
      ((isPathConnected_range hc).subset_pathComponentIn (x := C.c 0) ⟨(0, z0), rfl⟩
            hS).trans
        ?_
    rw [pathComponentIn_congr h]
  refine
    ⟨⟨fun z => ⟨C.E (z.1, z.2), hP ⟨z, rfl⟩⟩, hc.subtype_mk _, fun O hO => ?_,
        fun s r => Subtype.ext (C.per s r (hI r)), fun s s' r r' e => ?_⟩,
      fun s => rfl⟩
  · have hind : IsInducing fun z : ℝ × Ico (0 : ℝ) 1 => ((z.1, z.2.val) : ℝ × ℝ) :=
      IsInducing.id.prodMap IsInducing.subtypeVal
    obtain ⟨O', hO', rfl⟩ := hind.isOpen_iff.1 hO
    have h1 :=
      C.opn (O' ∩ univ ×ˢ Ioo (-1) 1) inter_subset_right
        (hO'.inter (isOpen_univ.prod isOpen_Ioo))
    convert
      h1.preimage
        (continuous_subtypeVal (p := fun x => x ∈ pathComponentIn S x₁)) using
      1
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨hz, mem_univ _, hI _⟩, rfl⟩
    · rintro ⟨⟨s, r⟩, ⟨h2, -, h3⟩, h4⟩
      have h5 : 0 ≤ r := (hC s r h3).1 (by rw [h4]; exact pathComponentIn_subset y.property)
      exact ⟨(s, ⟨r, h5, h3.2⟩), h2, Subtype.ext h4⟩
  · obtain ⟨h1, h2⟩ := C.inj _ _ _ (hI r) _ (hI r') (congrArg Subtype.val e)
    exact ⟨Subtype.ext h1, h2⟩

lemma pc_unit : PathConnectedSpace unitInterval :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)

/-- a path in `S` that starts in the path component stays in it -/
lemma stay {a : unitInterval → X} (ha : Continuous a) (hS : ∀ y, a y ∈ S)
    {y₀ : unitInterval} (h : a y₀ ∈ pathComponentIn S x₁) (y : unitInterval) :
    a y ∈ pathComponentIn S x₁ := by
  have := pc_unit
  rw [← pathComponentIn_congr h]
  exact
    (isPathConnected_range ha).subset_pathComponentIn ⟨y₀, rfl⟩
      (by rintro _ ⟨y, rfl⟩; exact hS y) ⟨y, rfl⟩

/-- carried paths of `S` are carried in the component -/
lemma Car.comp_in {ι ε : Type} {Q : ι → Set X} {E : ε → unitInterval → X}
    (hQ : ∀ k, Q k ⊆ S) (hE : ∀ k, Continuous (E k)) (hES : ∀ k y, E k y ∈ S)
    {E' : ε → unitInterval → pathComponentIn S x₁}
    (hE' : ∀ k, E k 0 ∈ pathComponentIn S x₁ → ∀ y, (E' k y).val = E k y)
    {a : unitInterval → X} (h : Car S Q E a) :
    (∀ y, a y ∈ S) ∧
      ∀ a' : unitInterval → pathComponentIn S x₁,
        (∀ y, (a' y).val = a y) → Car univ (fun k => Subtype.val ⁻¹' Q k) E' a' :=
  by
  induction h with
  | piece k a hc ha =>
    exact
      ⟨fun y => hQ k (ha y), fun a' h =>
        .piece k _
          (continuous_induced_rng.2 (by rwa [show Subtype.val ∘ a' = a from funext h]))
          fun y => by rw [mem_preimage, h]; exact ha y⟩
  | edge k =>
    refine ⟨hES k, fun a' h => ?_⟩
    have : a' = E' k :=
      funext fun y => Subtype.ext (by rw [h, hE' k (by rw [← h]; exact (a' 0).property)])
    rw [this]; exact .edge k
  | comp a b hab ha hb iha
    ihb =>
    refine ⟨join_mem iha.1 ihb.1, fun c h => ?_⟩
    have h0 : a 0 ∈ pathComponentIn S x₁ := by rw [← join_zero a b, ← h]; exact (c 0).property
    have h1 := stay (ha.cont hE) iha.1 h0
    have h2 := stay (hb.cont hE) ihb.1 (y₀ := 0) (hab ▸ h1 1)
    have :=
      Car.comp _ _ (Subtype.ext hab) (iha.2 (fun y => ⟨a y, h1 y⟩) fun _ => rfl)
        (ihb.2 (fun y => ⟨b y, h2 y⟩) fun _ => rfl)
    convert this using 1
    funext y; refine Subtype.ext ?_
    rw [h]; simp only [join]; split_ifs <;> rfl
  | htp a b ha hab
    iha =>
    obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := hab.exists_map
    refine ⟨fun y => h6 y ▸ h2 _, fun b' h => ?_⟩
    have hH : ∀ z, H z ∈ pathComponentIn S x₁ :=
      by
      have h7 : H (1, 0) ∈ pathComponentIn S x₁ := by rw [h6, ← h]; exact (b' 0).property
      intro z
      have := pc_unit
      rw [← pathComponentIn_congr h7]
      exact
        (isPathConnected_range h1).subset_pathComponentIn ⟨_, rfl⟩
          (by rintro _ ⟨y, rfl⟩; exact h2 y) ⟨z, rfl⟩
    let a' : unitInterval → pathComponentIn S x₁ := fun y => ⟨H (0, y), hH _⟩
    refine .htp a' b' (iha.2 a' h5) ?_
    have :=
      Hom.of_map (S := univ) (B := {a' 0}) (B' := {a' 1}) (H := fun z =>
        (⟨H z, hH z⟩ : pathComponentIn S x₁)) (h1.subtype_mk _) (fun _ => mem_univ _)
        (fun s => Subtype.ext ((h3 s).trans (h5 0).symm))
        (fun s => Subtype.ext ((h4 s).trans (h5 1).symm))
    convert this using 1
    funext y; exact Subtype.ext ((h y).trans (h6 y).symm)

end

/-! ## C8. The count for arcs carried by disjoint pieces -/

/--
**The count of [Jas26a, proof of Lemma 3.7]**, from the count on one surface and the existence of
coverings: `v` disjoint pieces with at most `r` generators each, two circles and `e` paths
carry a subgroup of the fundamental group with at most `v r + 2 + e` generators. -/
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
  have ho : ∀ D : Ring X, D.o ⊆ range D.c := fun D => image_subset_range _ _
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
    exact ⟨by rintro ⟨s, rfl⟩; exact ⟨s, (hD' s).symm⟩, by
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
    count_pc hT hB (hsurf_of_surf hS hπ) D D' ?_ (fun k => Subtype.val ⁻¹' Q₀ k) E' hE2 r₀
      ?_ ?_ ⟨.inr false, hr.symm⟩ ⟨.inr true, hr'.symm⟩ N (fun i y => ⟨a i y, haP i y⟩)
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

theorem exists_countFor (hA : ArcFact) (hB : CovFact) : ∃ T₀ : ℕ → ℕ → ℕ → ℕ, CountFor T₀ := by
  obtain ⟨T, hT⟩ := hA
  exact ⟨_, countFor_of hT hB⟩

end MLC.SCov
