/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcL
public import LeanPool.MandelbrotLocalConnectivity.RayLD

/-! # The piece at an inner center

`notes-review/AL-blueprint-B.md`, package T12, (S2, inner). `w = f^t(w)` is a center, `j`, `j'`
are flowers that it faces, and no `w' ≠ w` with `f^t(w')` a center separates `w` from one of them
(`AL-proof.md`, 3.5(b); proved for chains: `Gr.inner`). **`inner`**: a leaf from `j` to `j'` has a
piece in the star of `w`, and if it has only one, then the arc of this piece goes from `j + t` to
`j' + t`.

*Proof of the second part.* Before and after the piece the leaf does not cross the star of `w`
(`side_walk`). So the first half of the lifted star path starts in the sector of `j`. It meets
`f^{-t}(stars)` in `w` only. No star of `f^{-t}(stars)` separates it from the flower `j`; by
Janiszewski (`join_fin`) their union does not either. The image under `f^t` is a connected set off
the stars that joins the flower `j + t` to the start of the star path of the arc, so they are in
one cell.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.CanonProof

noncomputable section

/-! ## 1. Topology -/

/--
**finitely many disjoint closed sets, none of which separates `a` from `b`, do not separate them
together**
-/
theorem join_fin {ι : Type*} {F : ι → Set ℂ} (T : Finset ι) (hF : ∀ i ∈ T, IsClosed (F i))
    (hd : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → Disjoint (F i) (F k)) {a b : ℂ}
    (h : ∀ i ∈ T, ∃ C, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ Disjoint C (F i)) :
    b ∈ connectedComponentIn (⋃ i ∈ T, F i)ᶜ a := by
  classical
    -- a compact connected set in place of a connected one
  have cpt :
    ∀ {G C : Set ℂ},
      IsClosed G →
        IsPreconnected C →
          a ∈ C →
            b ∈ C →
              Disjoint C G →
                ∃ D, IsCompact D ∧ IsPreconnected D ∧ a ∈ D ∧ b ∈ D ∧ Disjoint D G :=
    fun {G C} hG hC ha hb hCG =>
    by
    have h1 : C ⊆ connectedComponentIn Gᶜ a :=
      hC.subset_connectedComponentIn ha (subset_compl_iff_disjoint_right.2 hCG)
    have h2 : IsPathConnected (connectedComponentIn Gᶜ a) :=
      (hG.isOpen_compl.connectedComponentIn).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 (connectedComponentIn_subset _ _ (h1 ha)))
    obtain ⟨γ, hγ⟩ := h2.joinedIn a (h1 ha) b (h1 hb)
    exact
      ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
        ⟨0, γ.source⟩, ⟨1, γ.target⟩,
        disjoint_left.2
          (by rintro _ ⟨s, rfl⟩ hs; exact connectedComponentIn_subset _ _ (hγ s) hs)⟩
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty,
      isPreconnected_univ.connectedComponentIn (mem_univ a), mem_univ]
  | insert i T hi
    ih =>
    have ih' :=
      ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
        (fun k hk l hl =>
          hd k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl))
        fun k hk => h k (Finset.mem_insert_of_mem hk)
    have cG : IsClosed (⋃ k ∈ T, F k) :=
      T.finite_toSet.isClosed_biUnion fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have cF := hF i (Finset.mem_insert_self _ _)
    obtain ⟨C, hC, ha, hb, hCF⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨C, C1, C2, C3, C4, C5⟩ := cpt cF hC ha hb hCF
    have ha' : a ∈ (⋃ k ∈ T, F k)ᶜ := by by_contra hc; rw
      [connectedComponentIn_eq_empty hc] at ih'; exact ih'
    obtain ⟨D, D1, D2, D3, D4, D5⟩ :=
      cpt cG isPreconnected_connectedComponentIn (mem_connectedComponentIn ha') ih'
        (disjoint_left.2 fun v hv hv' => connectedComponentIn_subset _ _ hv hv')
    obtain ⟨R, hR⟩ := (C1.union D1).isBounded.subset_ball 0
    have hR0 : 0 < R := by
      have := hR (Or.inl C3); rw [mem_ball] at this
      exact dist_nonneg.trans_lt this
    have cE : IsClosed (ball (0 : ℂ) R)ᶜ := isOpen_ball.isClosed_compl
    have hFG : F i ∩ (⋃ k ∈ T, F k) = ∅ :=
      by
      rw [← disjoint_iff_inter_eq_empty, disjoint_iUnion₂_right]
      exact fun k hk =>
        hd i (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk) fun e =>
          hi (e ▸ hk)
    have key :=
      MLC.MilS.jan_closed (F := F i ∪ (ball 0 R)ᶜ) (G := (⋃ k ∈ T, F k) ∪ (ball 0 R)ᶜ)
        (cF.union cE) (cG.union cE) (by
          rw [← inter_union_distrib_right, hFG, empty_union]
          exact Sides.compl_ball 0 hR0)
        C2 D2
        (C5.union_right (disjoint_compl_right_iff_subset.2 (subset_union_left.trans hR)))
        (D5.union_right (disjoint_compl_right_iff_subset.2 (subset_union_right.trans hR)))
        C3 C4 D3 D4
        (isBounded_ball.subset fun v hv => by
          by_contra hc
          exact connectedComponentIn_subset _ _ hv (Or.inl (Or.inr hc)))
    refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_) key
    rw [Finset.set_biUnion_insert]
    exact union_subset_union subset_union_left subset_union_left

variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z E : Set ℂ} {U U' : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ Θ' F f' : ℂ → ℂ} {g : ℂ → ℝ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ} {w : ℂ}

/-! ## 2. Stars at the preimages of centers -/

lemma st_disj (X : Dyn r E f' g) {w w' : ℂ} (hw : w ∈ E) (hw' : w' ∈ E) (hne : w ≠ w') :
    Disjoint (St r w) (St r w') :=
  by
  refine disjoint_left.2 ?_
  rintro v (rfl | ⟨x, s, hs, hx, rfl⟩) (h | ⟨y, l, hl, hy, h⟩)
  · exact hne h
  · exact X.esc _ _ hl (h ▸ hw)
  · exact X.esc _ _ hs (h ▸ hw')
  · exact
      disjoint_left.1 (X.ry_disj hw hw' hx hy hne) (Or.inr ⟨s, hs, rfl⟩)
        (Or.inr ⟨l, hl, h.symm⟩)

/-- the star of a point with finitely many rays is closed -/
lemma st_closed (X : Ex r E) (h : ((fun x : ℝ => Int.fract x) '' An r w).Finite) :
    IsClosed (St r w) :=
  by
  have hfr : ∀ x : ℝ, x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := fun x => by
    rw [Int.fract]
    push_cast; ring
  have e : St r w = { w } ∪ ⋃ x ∈ (fun x : ℝ => Int.fract x) '' An r w, ry r w x :=
    by
    refine
      Subset.antisymm ?_
        (union_subset (singleton_subset_iff.2 (Or.inl rfl)) (iUnion₂_subset ?_))
    · rintro v (rfl | ⟨x, s, hs, hx, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr (mem_iUnion₂.2 ⟨_, ⟨x, hx, rfl⟩, Or.inr ⟨s, hs, ?_⟩⟩)
        have := X.add x (-⌊x⌋) hs
        rwa [hfr] at this
    · rintro _ ⟨x, hx, rfl⟩
      exact Dyn.ry_sub (by have := X.ld_add (-⌊x⌋) hx; rwa [hfr] at this)
  rw [e]
  refine isClosed_singleton.union (h.isClosed_biUnion ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact X.ry_closed (by have := X.ld_add (-⌊x⌋) hx; rwa [hfr] at this)

lemma ang_fin (X : Dyn r E f' g)
    (h : ((fun x : ℝ => Int.fract x) '' An r (f'^[t] w)).Finite) :
    ((fun x : ℝ => Int.fract x) '' An r w).Finite :=
  by
  refine
    ((h.prod (Set.finite_Ico (0 : ℤ) (2 ^ t))).image fun u : ℝ × ℤ =>
          (u.1 + u.2) / 2 ^ t).subset
      ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : Ld r (Int.fract x) w := by have := X.ld_add (-⌊x⌋) hx; rwa [show x + ((-⌊x⌋ : ℤ) : ℝ)
      = Int.fract x by rw [Int.fract]; push_cast; ring] at this
  have h0 : (0 : ℝ) < 2 ^ t := by positivity
  refine
    ⟨(Int.fract (2 ^ t * Int.fract x), ⌊2 ^ t * Int.fract x⌋),
      ⟨⟨_, X.ld_iter h1 t, rfl⟩, ?_, ?_⟩, ?_⟩
  · exact Int.floor_nonneg.2 (mul_nonneg h0.le (Int.fract_nonneg _))
  · rw [Int.floor_lt]; push_cast; nlinarith [Int.fract_lt_one x]
  · change (Int.fract _ + (⌊_⌋ : ℝ)) / 2 ^ t = Int.fract x
    rw [Int.fract_add_floor]; field_simp

/-- a ray that is mapped to a ray at `z` lands at a preimage of `z` -/
lemma ld_back (X : Dyn r E (f c) g) {x : ℝ} :
    ∀ (n : ℕ) {z : ℂ}, Ld r (2 ^ n * x) z → ∃ v, (f c)^[n] v = z ∧ Ld r x v
  | 0, z, h => ⟨z, rfl, by simpa using h⟩
  | n + 1, z, h => by
    obtain ⟨y, h1, h2⟩ := Gr.half_ld X h
    obtain ⟨v, h3, h4⟩ :=
      ld_back X n (z := y)
        (by rwa [show (2 : ℝ) ^ (n + 1) * x / 2 = 2 ^ n * x by ring] at h2)
    exact ⟨v, by rw [Function.iterate_succ_apply', h3, h1], h4⟩

/-- the preimage of the stars is a union of stars -/
lemma pull_star (N : Nest c r p q K a θ Z) {v : ℂ} (hv : (f c)^[t] v ∈ Gr.Stars r Z) :
    ∃ w', (f c)^[t] w' ∈ Z ∧ v ∈ St r w' :=
  by
  obtain ⟨g, X⟩ := N.dyn
  by_cases hF : v ∈ fill c
  · obtain ⟨z, hz, h1 | ⟨x, s, hx, hs, h1⟩⟩ := hv
    · exact ⟨v, h1 ▸ hz, Or.inl rfl⟩
    · exact absurd (h1 ▸ X.mem_iter hF t) (N.ex.esc x s hs)
  · obtain ⟨x, s, hs, rfl⟩ := N.sur v hF
    rw [X.step_iter t x s hs] at hv
    obtain ⟨z, hz, h1⟩ := Gr.ray_star N (by positivity) hv
    obtain ⟨w', h2, h3⟩ := ld_back X t h1
    exact ⟨w', h2 ▸ hz, Or.inr ⟨x, s, hs, h3, rfl⟩⟩

/-- **two points that `w'` does not separate are joined off the star of `w'`** -/
lemma no_sep_join (X : Dyn r E f' g) {w w' b : ℂ} (hw : w ∈ E) (hw' : w' ∈ E) (hb : b ∈ E)
    (h1 : w ≠ w') (h2 : b ≠ w') {x y : ℝ} (hx : Ld r x w) (hy : Ld r y b)
    (hs : ¬SepA r w' (An r w) (An r b)) :
    ∃ D, IsPreconnected D ∧ w ∈ D ∧ b ∈ D ∧ Disjoint D (St r w') :=
  by
  have ryd : ∀ {v : ℂ} {x : ℝ}, v ∈ E → v ≠ w' → Ld r x v → Disjoint (ry r v x) (St r w') :=
    fun hv hne hx =>
    (st_disj X hv hw' hne).mono_left
      (Dyn.ry_sub hx)
        -- an arc without a ray at `w'`
  have key :
    ∀ {x y : ℝ},
      x ≤ y →
        ∀ {v v' : ℂ},
          v ∈ E →
            v' ∈ E →
              v ≠ w' →
                v' ≠ w' →
                  Ld r x v →
                    Ld r y v' →
                      (∀ u ∈ Icc x y, ¬Ld r u w') →
                        ∃ D, IsPreconnected D ∧ v ∈ D ∧ v' ∈ D ∧ Disjoint D (St r w') :=
    fun {x y} hxy {v v'} hv hv' n1 n2 k1 k2 hno =>
    by
    have c1 : IsPreconnected ((fun u => r u 1) '' Icc x y) :=
      isPreconnected_Icc.image _
        (X.cont.comp (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop) fun u _ =>
          ⟨mem_univ _, mem_Ioi.2 one_pos⟩)
    refine
      ⟨(ry r v x ∪ (fun u => r u 1) '' Icc x y) ∪ ry r v' y, ?_,
        Or.inl (Or.inl (Or.inl rfl)), Or.inr (Or.inl rfl),
        ((ryd hv n1 k1).union_left ?_).union_left (ryd hv' n2 k2)⟩
    · have m1 : ∀ (v : ℂ) (x : ℝ), r x 1 ∈ ry r v x := fun v x =>
        Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩
      have m2 : ∀ u ∈ Icc x y, r u 1 ∈ (fun u => r u 1) '' Icc x y := fun u hu =>
        ⟨u, hu, rfl⟩
      exact
        ((X.ry_conn k1).union (r x 1) (m1 v x) (m2 x (left_mem_Icc.2 hxy)) c1).union (r y 1)
          (Or.inr (m2 y (right_mem_Icc.2 hxy))) (m1 v' y) (X.ry_conn k2)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ (h | ⟨x', s, hs, hx', h⟩)
      · exact X.esc _ _ one_pos (h ▸ hw')
      · obtain ⟨-, n, hn⟩ := (X.inj _ _ _ _ one_pos hs).1 h
        have := X.ld_add (-n) hx'
        rw [hn] at this
        exact
          hno u hu
            (by simpa using this)
              -- move `y` into `[x, x + 1)`
  obtain ⟨n, ⟨n1, n2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos y x
  rw [zsmul_eq_mul, mul_one] at n1 n2
  have hy' := X.ld_add n hy
  set y' := y + n
  by_cases k1 : ∃ u ∈ Icc x y', Ld r u w'
  · obtain ⟨u, ⟨u1, u2⟩, hu⟩ := k1
    have hx1 : Ld r (x + 1) w := by simpa using X.ld_add 1 hx
    by_cases k2 : ∃ v ∈ Icc y' (x + 1), Ld r v w'
    · exfalso
      obtain ⟨v, ⟨v1, v2⟩, hv⟩ := k2
      have u1' : x < u := lt_of_le_of_ne u1 fun e => h1 (tendsto_nhds_unique hx (e ▸ hu))
      have u2' : u < y' := lt_of_le_of_ne u2 fun e => h2 (tendsto_nhds_unique hy' (e ▸ hu))
      have v1' : y' < v := lt_of_le_of_ne v1 fun e => h2 (tendsto_nhds_unique hy' (e ▸ hv))
      have v2' : v < x + 1 :=
        lt_of_le_of_ne v2 fun e => h1 (tendsto_nhds_unique hx1 (e ▸ hv))
      have huv := u2'.trans v1'
      have hvu : v < u + 1 := by linarith
      have int : ∀ (k : ℤ) {α : ℝ}, α - 1 < α + k → α + k < α + 1 → k = 0 :=
        fun k α h1 h2 => by
        have h3 : (-1 : ℝ) < k := by linarith
        have h4 : (k : ℝ) < 1 := by linarith
        have h5 : -1 < k := by exact_mod_cast h3
        have h6 : k < 1 := by exact_mod_cast h4
        omega
      have i1 : InA (An r b) u v :=
        (Gr.coh_an X hb hw' h2 u v hu hv huv hvu).resolve_right fun h =>
          by
          obtain ⟨k, k1, k2⟩ := h _ hy'
          obtain rfl := int k (α := y') (by linarith) (by linarith)
          push_cast at k1; linarith
      have i2 : InA (An r w) v (u + 1) :=
        (Gr.coh_an X hw hw' h1 u v hu hv huv hvu).resolve_left fun h =>
          by
          obtain ⟨k, k1, k2⟩ := h _ hx
          obtain rfl := int k (α := x) (by linarith) (by linarith)
          push_cast at k1; linarith
      exact hs (SepA.symm (fun θ n y => X.ld_add n) ⟨u, v, hu, hv, huv, hvu, i1, i2⟩)
    · push Not at k2
      obtain ⟨D, d1, d2, d3, d4⟩ := key n2.le hb hw h2 h1 hy' hx1 k2
      exact ⟨D, d1, d3, d2, d4⟩
  · push Not at k1
    exact key n1 hw hb h1 h2 hx hy' k1

/-! ## 3. One half of the star path -/

/--
`D` is one half of the lifted star path, from `ζ` to `w`; if `ζ` is in the sector of the flower
`j`, then `f^t(ζ)` is in the cell of `j + t`
-/
theorem inner_half (N : Nest c r p q K a θ Z) (hw : w ∈ Z) (hf : (f c)^[t] w = w)
    {j : ZMod p} (hj : Gr.Adj r a θ Z w j)
    (hH : ∀ w', (f c)^[t] w' ∈ Z → w' ≠ w → ¬SepA r w' (An r w) (An r (a j))) {D : Set ℂ}
    (hD : IsPreconnected D) (hwD : w ∈ D) {ζ : ℂ} (hζ : ζ ∈ D)
    (hoff : ∀ v ∈ D, v ≠ w → (f c)^[t] v ∉ Gr.Stars r Z) (hne : ζ ≠ w) {k : Pt p q}
    (hk : fl k = j) {x : ℂ} (hx : x ∈ K k)
    (hc : connectedComponentIn (St r w)ᶜ ζ = connectedComponentIn (St r w)ᶜ x) :
    (f c)^[t] ζ ∈ Gr.Cell r a Z (j + t) :=
  by
  obtain ⟨g, X⟩ := N.dyn
  obtain ⟨α, l, hα, hl, -⟩ := hj
  subst hl
  have hw' : (f c)^[t] w ∈ Z := hf.symm ▸ hw
  have hfin : {w' | (f c)^[t] w' ∈ Z}.Finite := RayL.finite_pre c t N.z_fin
  have haF : a (fl l) ∈ fill c := N.sub l (N.mem l)
  have hja : ∀ w', (f c)^[t] w' ∈ Z → a (fl l) ≠ w' := fun w' h e =>
    Gr.off_petal N t h l (e ▸ N.mem l)
  have key :=
    join_fin (F := fun w' => St r w') hfin.toFinset (a := ζ) (b := a (fl l))
      (fun w' h => st_closed N.ex (ang_fin X (N.z_ang _ (hfin.mem_toFinset.1 h))))
      (fun w' h w'' h' hne =>
        st_disj X (w_fill N (hfin.mem_toFinset.1 h)) (w_fill N (hfin.mem_toFinset.1 h'))
          hne)
      fun w' h => by
      have h := hfin.mem_toFinset.1 h
      change (f c)^[t] w' ∈ Z at h
      by_cases e : w' = w
      · subst e
        have h1 : K k ⊆ (St r w')ᶜ := fun v hv hv' =>
          disjoint_left.1 (petal_st N hw' k) (Or.inl hv) hv'
        have h2 : x ∈ connectedComponentIn (St r w')ᶜ ζ :=
          by rw [hc]; exact mem_connectedComponentIn (h1 hx)
        have h3 : ζ ∈ (St r w')ᶜ := fun h => hoff ζ hζ hne (st_stars N hw' h)
        have h4 : a (fl l) ∈ connectedComponentIn (St r w')ᶜ ζ := by
          rw [hc]
          exact (N.conn k).isPreconnected.subset_connectedComponentIn hx h1 (hk ▸ N.mem k)
        exact
          ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn h3, h4,
            disjoint_left.2 fun v hv hv' => connectedComponentIn_subset _ _ hv hv'⟩
      · obtain ⟨D', d1, d2, d3, d4⟩ :=
          no_sep_join X (N.z_sub hw) (w_fill N h) haF (Ne.symm e) (hja w' h) hα (N.land l)
            (hH w' h e)
        refine
          ⟨D ∪ D', hD.union w hwD d2 d1, Or.inl hζ, Or.inr d3,
            Disjoint.union_left (disjoint_left.2 fun v hv hv' => ?_) d4⟩
        by_cases e' : v = w
        · subst e'
          exact
            disjoint_left.1 (st_disj X (N.z_sub hw) (w_fill N h) (Ne.symm e)) (Or.inl rfl)
              hv'
        · exact hoff v hv e' (st_stars N h hv')
  set D' := connectedComponentIn (⋃ w' ∈ hfin.toFinset, St r w')ᶜ ζ
  have hζ' : ζ ∈ D' := by
    refine mem_connectedComponentIn fun h => ?_
    obtain ⟨w', h1, h2⟩ := mem_iUnion₂.1 h
    exact hoff ζ hζ hne (st_stars N (hfin.mem_toFinset.1 h1) h2)
  have hc' : Continuous (f c)^[t] := X.Pc.iterate t
  refine
    (isPreconnected_connectedComponentIn.image _
          hc'.continuousOn).subset_connectedComponentIn
      (s := (f c)^[t] '' D') (F := (Gr.Stars r Z)ᶜ) ⟨_, key, Gr.cusp_iter N _ t⟩ ?_
      ⟨ζ, hζ', rfl⟩
  rintro _ ⟨v, hv, rfl⟩ h
  obtain ⟨w', h1, h2⟩ := pull_star N h
  exact connectedComponentIn_subset _ _ hv (mem_iUnion₂.2 ⟨w', hfin.mem_toFinset.2 h1, h2⟩)

/-! ## 4. The arc of the only piece -/

/-- **`Inner`** -/
theorem inner (N : Nest c r p q K a θ Z) (T : Tm c K t U U' C Θ Θ' F)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {y : ℂ} (hy : y ∈ U')
    (hz : Θ' y ∈ Z) (hf : (f c)^[t] (Θ' y) = Θ' y) {j j' : ZMod p} (hne : j ≠ j')
    (h1 : Gr.Adj r a θ Z (Θ' y) j) (h2 : Gr.Adj r a θ Z (Θ' y) j')
    (H1 : ∀ w', (f c)^[t] w' ∈ Z → w' ≠ Θ' y → ¬SepA r w' (An r (Θ' y)) (An r (a j)))
    (H2 : ∀ w', (f c)^[t] w' ∈ Z → w' ≠ Θ' y → ¬SepA r w' (An r (Θ' y)) (An r (a j')))
    {γ : ℝ → ℂ} (X : Leaf c r K a θ t U' C Θ Θ' F γ j j') :
    (∃ (s u : ℝ) (e : CanonProof.Arc P h),
        PcF F C γ s u ∧ e.e ≠ e.f ∧ AtStar r Z U' Θ F γ s u e y) ∧
      ∀ (s u : ℝ) (e : CanonProof.Arc P h),
        PcF F C γ s u →
          e.e ≠ e.f →
            AtStar r Z U' Θ F γ s u e y →
              (∀ (s' u' : ℝ) (e' : CanonProof.Arc P h),
                  PcF F C γ s' u' → e'.e ≠ e'.f → AtStar r Z U' Θ F γ s' u' e' y → s' = s) →
                e.e = j + t ∧ e.f = j' + t :=
  by
  have hw : (f c)^[t] (Θ' y) ∈ Z := hf.symm ▸ hz
  refine
    ⟨visit N T hA X hy (by rw [← T.semi y hy]; exact hw) (sep_of_adj N hz hne h1 h2),
      fun s u e hp hef hs hu => ?_⟩
  set w := Θ' y with hwdef
  obtain ⟨g, κ, χ, g1, g2, g3, g4, Xs, hχ, x1, x2⟩ := hs
  obtain ⟨p1, p2, p3, ⟨i, hi⟩, ⟨i', hi'⟩, p6⟩ := id hp
  obtain ⟨k, k', hk, hk', hc⟩ := X.crv
  have hR : IsClosed (St r w) := by
    obtain ⟨g', Y⟩ := N.dyn
    exact st_closed N.ex (N.z_ang _ hz)
  -- The leaf before and after the piece.
  have A1 :=
    side_walk N T hw hR Subset.rfl hA hy rfl X le_rfl p1 (p2.le.trans p3)
      (leaf_ends N T (X.maps ⟨le_rfl, zero_le_one⟩) hc.start) ⟨i, hi⟩
      fun s' u' _ hu' hp' e' he' hs' => by
        have := hu s' u' e' hp' he' hs'
        have := hp'.2.1
        linarith
  have A2 :=
    side_walk N T hw hR Subset.rfl hA hy rfl X (p1.trans p2.le) p3 le_rfl ⟨i', hi'⟩
      (leaf_ends N T (X.maps ⟨zero_le_one, le_rfl⟩) hc.stop)
      fun s' u' hs'' _ hp' e' he' hs' => by
        have := hu s' u' e' hp' he' hs'
        linarith
        -- the lifted star path
  let ζ : ℝ → ℂ := fun v => Θ' (χ (κ v))
  have cζ : ContinuousOn ζ (Ioo 0 1) :=
    T.cont.comp (hχ.1.comp Xs.cont Xs.maps) fun z hz => hχ.2.1 (Xs.maps hz)
  have eζ : ∀ v ∈ Ioo (0 : ℝ) 1, (f c)^[t] (ζ v) = Θ (P e.e (κ v)) := fun v hv => by
    rw [T.semi _ (hχ.2.1 (Xs.maps hv)), hχ.2.2 _ (Xs.maps hv)]
  have ζh : ζ (1 / 2) = w := by simp only [ζ, x2]; rfl
  have ζo : ∀ v ∈ Ioo (0 : ℝ) 1, v ≠ 1 / 2 → (f c)^[t] (ζ v) ∉ Gr.Stars r Z :=
    fun v hv hv' => by
    rw [eζ v hv]
    rintro ⟨z, hz, h3 | ⟨x, l, hx, hl, h3⟩⟩
    · exact (Xs.off v hv hv' z hz).1 h3
    · exact (Xs.off v hv hv' z hz).2 x l hx hl h3
  have ζn : ∀ v ∈ Ioo (0 : ℝ) 1, v ≠ 1 / 2 → ζ v ≠ w := fun v hv hv' e =>
    ζo v hv hv' (by rw [e]; exact ⟨_, hw, Or.inl rfl⟩)
  have cells :
    ∀ {i j : ZMod p} {v : ℂ}, v ∈ Gr.Cell r a Z i → v ∈ Gr.Cell r a Z j → i = j :=
    fun {i j v} h3 h4 =>
    by
    obtain ⟨l, rfl⟩ := Ga.fl_surj (p := p) (q := q) i
    refine Gr.cell_petal N (w := a (fl l)) ?_ (N.mem l)
    have h5 : Gr.Cell r a Z j = Gr.Cell r a Z (fl l) :=
      (connectedComponentIn_eq h4).trans (connectedComponentIn_eq h3).symm
    rw [h5]; exact mem_connectedComponentIn (Gr.petal_star N (N.mem l))
  let G : ℝ → ℂ := fun v => γ (s + v * (u - s))
  have m1 : ∀ v ∈ Icc (0 : ℝ) 1, s + v * (u - s) ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have G0 : G 0 = γ s := by simp [G]
  have G1 : G 1 = γ u := by simp [G]
  have cG : ContinuousOn G (Icc 0 1) := X.cont.comp (by fun_prop) m1
  have mG : MapsTo G (Icc 0 1) U' := fun v hv => X.maps (m1 v hv)
  have cG' : ContinuousOn (fun v => G (1 - v)) (Icc 0 1) :=
    cG.comp (by fun_prop) fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have cw : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → ContinuousWithinAt f (Ioi 0) 0 :=
    fun hf =>
    (hf 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (by
        rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
        exact nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have o0 : Θ' (G 0) ∉ St r w := hit_off N T hw Subset.rfl (mG h0) (by rw [G0]; exact hi)
  have o1 : Θ' (G 1) ∉ St r w := hit_off N T hw Subset.rfl (mG h1') (by rw [G1]; exact hi')
  have hle : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · obtain ⟨ε, e1, e2⟩ :=
      low_comp N T hw hR Subset.rfl hA hχ (cw cG) (mG h0) o0 (fun v hv => ⟨g2 hv, x1 v hv⟩)
        g3
    obtain ⟨v, v1, v2⟩ :=
      ((Xs.low.eventually_lt_const e1).and
          (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 2) from
            Ioo_mem_nhdsGT (by norm_num))).exists
    have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨v2.1, v2.2.trans hle⟩
    have hsub : Icc v (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨v2.1.trans_le hx.1, hx.2.trans_lt hle⟩
    have h3 := e2 _ (Xs.maps hv) v1
    rw [G0, ← A1] at h3
    have h4 :=
      inner_half N hz hf h1 H1 (D := ζ '' Icc v (1 / 2))
        (isPreconnected_Icc.image _ (cζ.mono hsub)) ⟨1 / 2, right_mem_Icc.2 v2.2.le, ζh⟩
        ⟨v, left_mem_Icc.2 v2.2.le, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩ hx'; exact ζo x (hsub hx) fun e => hx' (by rw [e, ζh]))
        (ζn v hv v2.2.ne) hk hc.start h3
    obtain ⟨l, hl⟩ := Ga.fl_surj (p := p) (q := q) e.e
    obtain ⟨b, hb, h5⟩ := star_cell N T.m hA Xs hl
    have h6 := h5 v v2
    rw [← eζ v hv] at h6
    have h7 : b ∈ Gr.Cell r a Z e.e := Gr.flw_cell N _ (Ga.mem_flw.2 ⟨l, hl, hb⟩)
    rw [← connectedComponentIn_eq h7] at h6
    exact cells h6 h4
  · have hχ' : Lf F (P e.f) U' (h e.f) fun z => χ (e.T' z) :=
      ⟨hχ.1.comp e.L.d'.continuousOn e.L.m', fun z hz => hχ.2.1 (e.L.m' hz), fun z hz =>
        (hχ.2.2 _ (e.L.m' hz)).trans (e.L.symm.c z hz)⟩
    obtain ⟨ε, e1, e2⟩ :=
      low_comp N T hw hR Subset.rfl hA hχ' (g := fun v => e.T (g (1 - v))) (G := fun v =>
        G (1 - v)) (cw cG') (by simpa using mG h1') (by simpa using o1)
        (fun v hv =>
          ⟨e.L.m (g2 (one_sub_mem hv)), by
            rw [e.L.l _ (g2 (one_sub_mem hv))]
            exact x1 _ (one_sub_mem hv)⟩)
        (g4.comp tends_sub)
    obtain ⟨v, v1, v2⟩ :=
      ((Xs.up.eventually_lt_const e1).and
          (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (1 / 2 : ℝ) 1 from
            Ioo_mem_nhdsLT (by norm_num))).exists
    have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨half_mem.1.trans v2.1, v2.2⟩
    have hsub : Icc (1 / 2) v ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨half_mem.1.trans_le hx.1, hx.2.trans_lt v2.2⟩
    have h3 := e2 _ (e.L.m (Xs.maps hv)) v1
    rw [e.L.l _ (Xs.maps hv), sub_zero, G1, A2] at h3
    have h4 :=
      inner_half N hz hf h2 H2 (D := ζ '' Icc (1 / 2) v)
        (isPreconnected_Icc.image _ (cζ.mono hsub)) ⟨1 / 2, left_mem_Icc.2 v2.1.le, ζh⟩
        ⟨v, right_mem_Icc.2 v2.1.le, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩ hx'; exact ζo x (hsub hx) fun e => hx' (by rw [e, ζh]))
        (ζn v hv v2.1.ne') hk' hc.stop h3
    obtain ⟨l, hl⟩ := Ga.fl_surj (p := p) (q := q) e.f
    obtain ⟨b, hb, h5⟩ := star_cell N T.m hA (Xs.rev fun j => (hA j).pos) hl
    have h6 := h5 (1 - v) ⟨by linarith [v2.2], by linarith [v2.1]⟩
    have h8 : Θ (P e.f (e.T (κ v))) = (f c)^[t] (ζ v) := by
      rw [eζ v hv, e.L.c _ (Xs.maps hv)]
    change Θ (P e.f (e.T (κ (1 - (1 - v))))) ∈ _ at h6
    rw [sub_sub_cancel, h8] at h6
    have h7 : b ∈ Gr.Cell r a Z e.f := Gr.flw_cell N _ (Ga.mem_flw.2 ⟨l, hl, hb⟩)
    rw [← connectedComponentIn_eq h7] at h6
    exact cells h6 h4

end
end MLC.Nc
