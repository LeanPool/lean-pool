/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverG
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverH

/-! ## 37. The islands are coverings of punctured disks -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit)

lemma cov_away {X : Type} [TopologicalSpace X] {G : X → ℂ} {O : Set ℂ}
    (h : IsCoveringMapOn G O) {w : ℂ} (hw : w ∈ O) (hf : (G ⁻¹' { w }).Finite) {C : Set X}
    (hC : IsClosed C) (hwC : w ∉ G '' C) : ∀ᶠ v in 𝓝 w, v ∉ G '' C :=
  by
  obtain ⟨hdisc, V, hwV, hV, hV', H, hH⟩ := h w hw
  have hfin : Finite (G ⁻¹' { w }) := hf
  have key : ∀ i : G ⁻¹' { w }, ∀ᶠ v : V in 𝓝 ⟨w, hwV⟩, (H.symm (v, i)).val ∉ C := fun i =>
    by
    have h1 : Continuous fun v : V => (H.symm (v, i)).val :=
      continuous_subtypeVal.comp (H.symm.continuous.comp (by fun_prop))
    refine
      h1.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds fun h2 => hwC ⟨_, h2, ?_⟩)
    have := hH (H.symm (⟨w, hwV⟩, i)); rw [H.apply_symm_apply] at this; exact this.symm
  have h2 := (eventually_all.2 key)
  rw [nhds_subtype_eq_comap, eventually_comap] at h2
  filter_upwards [h2, hV.mem_nhds hwV] with v hv hvV
  rintro ⟨x, hx, rfl⟩
  refine hv ⟨G x, hvV⟩ rfl (H ⟨x, hvV⟩).2 ?_
  have h3 : (⟨G x, hvV⟩, (H ⟨x, hvV⟩).2) = H ⟨x, hvV⟩ :=
    Prod.ext (Subtype.ext (hH ⟨x, hvV⟩).symm) rfl
  rw [h3, H.symm_apply_apply]; exact hx

/-- **The fundamental group of an island** has at most `D q + 1` generators. -/
theorem Geo.gen (hP : PunctFact) {ι X Isl : Type} [TopologicalSpace X] [T2Space X]
    (Y : Geo ι X Isl) (I : Isl) (hc : MLC.Surf.Cell (Y.W (Y.own I)))
    (hfin : ∀ w, (Y.G ⁻¹' { w }).Finite) {q D : ℕ} (hq : (Y.CV ∩ Y.W (Y.own I)).encard ≤ q)
    (hD : Y.dg I ≤ D) (hCV : IsClosed Y.CV) : Gen (D * q + 1) (Y.ile I) :=
  by
  obtain ⟨β, hβ, hr⟩ := hc
  have hGW : ∀ y : Y.ile I, Y.G y ∈ range β := fun y => by rw [hr]; exact Y.ile_W I y y.property
  choose f hf using hGW
  have hfc : Continuous f :=
    by
    refine hβ.isInducing.continuous_iff.2 ?_
    have : β ∘ f = fun y : Y.ile I => Y.G y := funext hf
    rw [this]; exact Y.cont.comp continuous_subtypeVal
  have hoff : ∀ y, f y ∉ β ⁻¹' Y.CV := fun y h => Y.off y (by rw [← hf y]; exact h)
  have hO : IsOpen (β ⁻¹' Y.CV)ᶜ := (hCV.preimage hβ.continuous).isOpen_compl
  have hfib : ∀ w, f ⁻¹' { w } ⊆ Subtype.val ⁻¹' (Y.G ⁻¹' {β w}) :=
    fun w y (hy : f y = w) => by change Y.G y = β w; rw [← hf y, hy]
  have hloc : IsLocalHomeomorph f :=
    by
    have h1 : IsLocalHomeomorph fun y : Y.ile I => Y.G y :=
      Y.loc.comp (Y.ile_open I).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact
      IsLocalHomeomorph.of_comp (g := β)
        (by rwa [show β ∘ f = fun y : Y.ile I => Y.G y from funext hf]) hβ.isLocalHomeomorph
        hfc
  refine
    hP (Y.ile I) f (β ⁻¹' Y.CV) q D ?_ ?_ hoff
      (isConnected_iff_connectedSpace.1 (Y.ile_conn I).isConnected) fun w => ?_
  · refine le_trans ?_ hq
    rw [← hβ.injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨u, hu, rfl⟩; exact ⟨hu, hr ▸ ⟨u, rfl⟩⟩
  · refine IsCoveringMapOn.of_isCoveringMap_subtype hO hoff ?_
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine
      IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun C hC => ?_) (fun w _ => ?_)
        fun x _ => ?_
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨w, hw⟩ hwC
      have hwW : β w ∈ Y.W (Y.own I) := hr ▸ ⟨w, rfl⟩
      have h1 : β w ∉ Y.G '' closure (Subtype.val '' C) :=
        by
        rintro ⟨y, hy, e⟩
        obtain ⟨J, hJ, hyJ⟩ := Y.ile_at (Y.own I) y (e ▸ hwW)
        obtain ⟨_, h2, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.1 hy _ (Y.ile_open J) hyJ
        obtain rfl := Y.ile_disj _ _ _ h2 z.property
        have h3 : (⟨y, hyJ⟩ : Y.ile J) ∈ C := by
          rw [← hC.closure_eq, closure_subtype]; exact hy
        exact hwC ⟨⟨y, hyJ⟩, h3, Subtype.ext (hβ.injective (by rw [hf]; exact e))⟩
      have h2 := cov_away Y.cov (w := β w) hw (hfin _) isClosed_closure h1
      have h3 :
        ∀ᶠ v : ↥(β ⁻¹' Y.CV)ᶜ in 𝓝 ⟨w, hw⟩, β v ∉ Y.G '' closure (Subtype.val '' C) :=
        ((hβ.continuous.comp continuous_subtypeVal).tendsto
              (⟨w, hw⟩ : ↥(β ⁻¹' Y.CV)ᶜ)).eventually
          h2
      filter_upwards [h3] with v hv
      rintro ⟨x, hx, rfl⟩
      exact hv ⟨x, subset_closure ⟨x, hx, rfl⟩, (hf x).symm⟩
    · refine ((hfin (β w)).preimage Subtype.val_injective.injOn).subset ?_
      intro y hy; exact hfib w (congrArg Subtype.val hy)
    · have h1 : IsLocalHomeomorph fun x => (⟨f x, hoff x⟩ : ↥(β ⁻¹' Y.CV)ᶜ) :=
        IsLocalHomeomorph.of_comp (g := Subtype.val) hloc
          hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hfc.subtype_mk _)
      exact h1.isLocalHomeomorphOn x (mem_univ x)
  · refine le_trans ?_ ((Y.fib I (β w)).trans (by exact_mod_cast hD))
    rw [← Subtype.val_injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y.property, hfib w hy⟩

/-! ## 38. The number of classes ([Jas26a, proof of Lemma 3.7]) -/

/-- the bound for one pair of circles -/
def bd (T₀ : ℕ → ℕ → ℕ → ℕ) (r v e : ℕ) : ℕ :=
  ∑ v' ∈ Finset.range (v + 1), ∑ e' ∈ Finset.range (e + 1), T₀ r v' e'

lemma le_bd (T₀ : ℕ → ℕ → ℕ → ℕ) (r : ℕ) {v e v' e' : ℕ} (hv : v' ≤ v) (he : e' ≤ e) :
    T₀ r v' e' ≤ bd T₀ r v e :=
  (Finset.single_le_sum (f := fun e' => T₀ r v' e') (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le he))).trans
    (Finset.single_le_sum (f := fun v' => ∑ e' ∈ Finset.range (e + 1), T₀ r v' e')
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hv)))

section
variable {X Isl Λ C : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {A : Arch X Isl} {Z : Sys A Λ} {B : Rim A} (W : Pas Z C) (hX : Uz.PlaneCov X)
  {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀)

omit [T2Space X] [SecondCountableTopology X] in
/-- representatives of the classes that occur -/
lemma edges {j : ℕ} (hj : 1 ≤ j) {P : Set Λ} (hP : ∀ ℓ ∈ P, Z.Hits ℓ j) {E : Finset C}
    (hE : ∀ ℓ ∈ P, ∀ n < Z.M ℓ j, W.cls ℓ n ∈ E) :
    ∃ e ≤ #E,
      ∃ u : Fin e → unitInterval → X,
        (∀ k, Continuous (u k) ∧ ∀ y, u k y ∈ A.S ∅) ∧
          ∀ ℓ ∈ P, ∀ n < Z.M ℓ j, ∃ k, Seq A (cut (Z.γ ℓ) (Z.c ℓ n) (Z.d ℓ n)) (u k) :=
  by
  classical
  let E' : Finset C := E.filter fun s => ∃ ℓ ∈ P, ∃ n < Z.M ℓ j, W.cls ℓ n = s
  have h1 :
    ∀ s : E',
      ∃ u : unitInterval → X,
        (Continuous u ∧ ∀ y, u y ∈ A.S ∅) ∧
          ∀ ℓ ∈ P,
            ∀ n < Z.M ℓ j, W.cls ℓ n = s → Seq A (cut (Z.γ ℓ) (Z.c ℓ n) (Z.d ℓ n)) u :=
    by
    rintro ⟨s, hs⟩
    obtain ⟨-, ℓ', hℓ', n', hn', rfl⟩ := Finset.mem_filter.1 hs
    refine
      ⟨cut (Z.γ ℓ') (Z.c ℓ' n') (Z.d ℓ' n'), ?_, fun ℓ hℓ n hn e =>
        W.cls_eq ℓ ℓ' j j hj hj (hP _ hℓ) (hP _ hℓ') n n' hn hn' e⟩
    obtain ⟨J, J', H⟩ := W.cls_eq ℓ' ℓ' j j hj hj (hP _ hℓ') (hP _ hℓ') n' n' hn' hn' rfl
    obtain ⟨G, k1, k2, k3, k4, k5, k6⟩ := H.exists_map
    exact ⟨by rw [← funext k5]; exact k1.comp (by fun_prop), fun y => k5 y ▸ k2 _⟩
  choose u hu hu' using h1
  refine
    ⟨#E', Finset.card_filter_le _ _, fun k => u (E'.equivFin.symm k), fun k => hu _,
      fun ℓ hℓ n hn => ?_⟩
  have h2 : W.cls ℓ n ∈ E' := Finset.mem_filter.2 ⟨hE ℓ hℓ n hn, ℓ, hℓ, n, hn, rfl⟩
  exact ⟨E'.equivFin ⟨_, h2⟩, by
    change Seq A _ (u (E'.equivFin.symm (E'.equivFin _)))
    rw [Equiv.symm_apply_apply]
    exact hu' _ ℓ hℓ n hn rfl⟩

omit [T2Space X] [SecondCountableTopology X] in
lemma card_le {I : Isl} [Fintype (B.Cir I)] {D : ℕ}
    (h : Nat.card (B.Cir I) ≤ D) : Fintype.card (B.Cir I) ≤ D := by
  rwa [Nat.card_eq_fintype_card] at h

include hT hX in
/-- the classes of prefixes -/
theorem topo_pre {j : ℕ} (hj : 1 ≤ j) (P : Finset Λ) {R I : Isl} {bf : Set Isl} (hP : ∀ ℓ ∈ P,
    Z.Hits ℓ j ∧ (∀ I, Z.st ℓ ∉ A.intr I) ∧ Z.v ℓ 0 = some R ∧ Z.v ℓ (Z.M ℓ j) = some I ∧ Z.bef ℓ
    j = bf)
    (hRf : Finite (B.Cir R)) (hIf : Finite (B.Cir I)) {D r : ℕ} (hRD : Nat.card (B.Cir R) ≤ D)
        (hID : Nat.card (B.Cir I) ≤ D) {V : Finset Isl} (hV : bf ⊆ V) (hG : ∀ J ∈ bf, Gen r (W.Q J))
    {E : Finset C} (hE : ∀ ℓ ∈ P, ∀ n < Z.M ℓ j, W.cls ℓ n ∈ E) : #(P.image (Z.pcls B j))
        ≤ D + D + D * D * bd T₀ r #V #E := by
  classical
  have := Fintype.ofFinite (B.Cir R); have := Fintype.ofFinite (B.Cir I)
  obtain ⟨e, he, u, hu, hu'⟩ := edges W hj (P := {ℓ | ℓ ∈ P}) (fun ℓ hℓ => (hP ℓ hℓ).1) hE
  have hst : ∀ ℓ ∈ P, Z.st ℓ ∈ A.isle R ∧ Z.en ℓ j ∈ A.isle I := fun ℓ hℓ => by
    obtain ⟨h1, -, h2, h3, -⟩ := hP ℓ hℓ
    have w := h1.wk hj
    obtain ⟨J, h4, h5⟩ := w.mem_c 0 w.pos; obtain ⟨J', h6, h7⟩ := w.at_d w.pos le_rfl
    obtain rfl := Option.some.inj (h2.symm.trans h4); obtain rfl := Option.some.inj (h3.symm.trans
        h6)
    exact ⟨h5, h7⟩
  refine (count_circles P (fun ℓ => Z.pre ℓ j) (Z.pcls B j) (B.ring R) (B.ring I) (fun ℓ hℓ => ?_)
      (fun ℓ hℓ => ?_) (fun ℓ hℓ ℓ' hℓ' hne => ?_) (t := bd T₀ r #V #E) fun κ κ' N a ha hne =>
      ?_).trans ?_
  · obtain ⟨h1, h0, -⟩ := hP ℓ hℓ
    have w := h1.wk hj
    obtain ⟨κ, s, hs, e⟩ := B.cover R _ (hst ℓ hℓ).1 (A.mem_S.2 ⟨w.mem_W _ ⟨le_rfl, w.c0_lt.le⟩,
        fun I _ => h0 I⟩)
    exact ⟨κ, s, by rw [Sys.pre_zero]; exact e.symm⟩
  · obtain ⟨h1, -⟩ := hP ℓ hℓ
    have h2 := h1.term_S hj 1
    rw [Sys.term, cut_one] at h2
    obtain ⟨κ, s, hs, e⟩ := B.cover I _ (hst ℓ hℓ).2 h2
    exact ⟨κ, s, by rw [Sys.pre_one]; exact e.symm⟩
  · have w := (hP ℓ hℓ).1.wk hj; have w' := (hP ℓ' hℓ').1.wk hj
    rw [Sys.pre, Sys.pre, range_cut w.c0_lt, range_cut w'.c0_lt]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact hne (congrArg Prod.fst (Z.inj (x₁ := (ℓ', y')) (x₂ := (ℓ, y)) (Z.sub ℓ' j hj (hP ℓ'
        hℓ').1 hy') (Z.sub ℓ j hj (hP ℓ hℓ).1 hy) e)).symm
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.zero_le _
    have ha' : ∀ i, Z.st (a i) ∈ (B.ring R κ).o ∧ Z.en (a i) j ∈ (B.ring I κ').o := fun i => by
      have := (ha i).2; rwa [Sys.pre_zero, Sys.pre_one] at this
    have hRI := ((hP _ (ha ⟨0, hN⟩).1).1.arc_pre hj (ha' ⟨0, hN⟩).1 (ha' ⟨0, hN⟩).2).2.2.2
    let V' : Finset Isl := V.filter (· ∈ bf)
    let Q : Fin #V' → Set X := fun k => W.Q (V'.equivFin.symm k).val
    have hV' : ∀ k, (V'.equivFin.symm k).val ∈ bf := fun k => (Finset.mem_filter.1 (V'.equivFin.symm
        k).property).2
    have hRn : R ∉ bf := fun hR => by
      have h4 := hP _ (ha ⟨0, hN⟩).1
      rw [← h4.2.2.2.2] at hR
      obtain ⟨i, i1, i2, i3⟩ := hR
      have w := h4.1.wk hj
      have h5 : Z.M (a ⟨0, hN⟩) i < Z.M (a ⟨0, hN⟩) j := Walks.hit_lt_hit i2 h4.1.ex
      have h6 : 0 < Z.M (a ⟨0, hN⟩) i := hit_pos i1 (h4.1.mono (le_of_lt i2)).ex
      obtain ⟨J, h7, h8⟩ := w.mem_c _ h5
      obtain rfl := Option.some.inj (i3.symm.trans h7)
      have h9 := w.le 0 (by omega)
      have h10 := w.c_mono (n := 1) (n' := Z.M (a ⟨0, hN⟩) i) (by omega) h5
      exact w.noret _ ⟨(w.lt 0 w.pos).trans_le (h9.trans h10), (w.lt _ h5).trans_le (w.c_last
          h5).2⟩ _ h8 h4.2.2.1
    have hIn : I ∉ bf := fun hI => by
      have h4 := hP _ (ha ⟨0, hN⟩).1
      rw [← h4.2.2.2.2] at hI
      obtain ⟨i, i1, i2, i3⟩ := hI
      obtain ⟨x, h5, h6⟩ := hit_new hj h4.1.ex
      have h7 : Z.v (a ⟨0, hN⟩) (Z.M (a ⟨0, hN⟩) j) = some x := h5
      obtain rfl := Option.some.inj (h4.2.2.2.1.symm.trans h7)
      have h8 : Z.M (a ⟨0, hN⟩) i < Z.M (a ⟨0, hN⟩) j := Walks.hit_lt_hit i2 h4.1.ex
      exact h6 (mem_met.2 ⟨Z.M (a ⟨0, hN⟩) i, Nat.le_sub_one_of_lt h8, i3⟩)
    have hRb : ∀ k, (V'.equivFin.symm k).val ≠ R := fun k he => hRn (he ▸ hV' k)
    have hIb : ∀ k, (V'.equivFin.symm k).val ≠ I := fun k he => hIn (he ▸ hV' k)
    have hQ1 : ∀ k J (κ : B.Cir J), (V'.equivFin.symm k).val ≠ J → Disjoint (Q k) (range (B.ring J
        κ).c) := fun k J κ hne => disjoint_left.2 (by
      rintro _ hx ⟨s, rfl⟩; exact hne (W.Q_disj _ _ _ hx (W.isle_Q _ (B.sub J κ s))))
    refine (hT X hX (A.S bf) (B.surf bf) (B.ring R κ) (B.ring I κ') (B.side R κ bf hRn)
        (B.side I κ' bf hIn) ?_ r #V' e Q u
      (fun k => ⟨W.Q_S _ _ (hV' k), hG _ (hV' k), hQ1 k R κ (hRb k), hQ1 k I κ' (hIb k)⟩)
      (fun k l hkl => disjoint_left.2 fun x hx hx' => hkl (V'.equivFin.symm.injective (Subtype.ext
          (W.Q_disj _ _ _ hx hx')))) (fun k => ⟨(hu k).1, fun y => A.S_mono (empty_subset _)
          ((hu k).2 y)⟩)
      N (fun i => Z.pre (a i) j) (fun i => ?_) fun i i' hii => ⟨?_, fun hH => ?_⟩).trans (le_bd T₀
          r (Finset.card_filter_le _ _) he)
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨s', e⟩
      exact hRI (A.disj _ _ _ (B.sub R κ s) (by rw [← e]; exact B.sub I κ' s'))
    · have h4 := hP _ (ha i).1
      refine ⟨?_, (ha i).2.1, (ha i).2.2, ?_⟩
      · have := (h4.1.arc_pre hj (ha' i).1 (ha' i).2).1; rwa [h4.2.2.2.2] at this
      · have := h4.1.car W hj (ha' i).1 (ha' i).2 (Q := Sum.elim Q (Bool.rec (range (B.ring R
          κ).c) (range (B.ring I κ').c))) (E := u) (fun n hn => hu' _ (ha i).1 n hn)
          (fun J hJ => ?_) ⟨.inr false, rfl⟩ ⟨.inr true, rfl⟩
        · rwa [h4.2.2.2.2] at this
        · rw [h4.2.2.2.2] at hJ
          exact ⟨.inl (V'.equivFin ⟨J, Finset.mem_filter.2 ⟨hV hJ, hJ⟩⟩), by simp [Q]⟩
    · have hne' : a i ≠ a i' := fun e => hne i i' hii (by rw [e])
      have w := (hP _ (ha i).1).1.wk hj; have w' := (hP _ (ha i').1).1.wk hj
      rw [Sys.pre, Sys.pre, range_cut w.c0_lt, range_cut w'.c0_lt]
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
      exact hne' (congrArg Prod.fst (Z.inj (x₁ := (a i', y')) (x₂ := (a i, y)) (Z.sub _ j hj (hP _
          (ha i').1).1 hy') (Z.sub _ j hj (hP _ (ha i).1).1 hy) e)).symm
    · have h4 := hP _ (ha i).1; have h5 := hP _ (ha i').1
      exact hne i i' hii ((Z.pcls_eq B).2 (.inr ⟨h4.1, h5.1, h4.2.2.2.2.trans h5.2.2.2.2.symm, R,
          I, κ, κ', by rw [h4.2.2.2.2]; exact hH⟩))
  · gcongr <;> exact card_le (by assumption)

include hT hX in
/-- the classes of terminal segments -/
theorem topo_term {j : ℕ} (hj : 1 ≤ j) (P : Finset Λ) {I : Isl} {V : Finset Isl}
    (hP :
      ∀ ℓ ∈ P,
        Z.Hits ℓ j ∧ Z.v ℓ (Z.M ℓ j) = some I ∧ ∀ J, Z.v ℓ (Z.M ℓ j - 1) = some J → J ∈ V)
    (hf : ∀ J, Finite (B.Cir J)) {D : ℕ} (hD : ∀ J ∈ V, Nat.card (B.Cir J) ≤ D)
    (hID : Nat.card (B.Cir I) ≤ D) {E : Finset C}
    (hE : ∀ ℓ ∈ P, ∀ n < Z.M ℓ j, W.cls ℓ n ∈ E) :
    #(P.image (Z.lcls B j)) ≤ #V * D + D + #V * D * D * bd T₀ 0 0 #E :=
  by
  classical
  have : ∀ J, Fintype (B.Cir J) := fun J => Fintype.ofFinite (B.Cir J)
  obtain ⟨e, he, u, hu, hu'⟩ := edges W hj (P := {ℓ | ℓ ∈ P}) (fun ℓ hℓ => (hP ℓ hℓ).1) hE
  have hM : ∀ ℓ ∈ P, Z.M ℓ j - 1 < Z.M ℓ j := fun ℓ hℓ => by
    have := ((hP ℓ hℓ).1.wk hj).pos; omega
  have t0 : ∀ ℓ, Z.term ℓ j 0 = Z.γ ℓ (Z.c ℓ (Z.M ℓ j - 1)) := fun ℓ => cut_zero
  have t1 : ∀ ℓ, Z.term ℓ j 1 = Z.en ℓ j := fun ℓ => cut_one
  have hd :
    ∀ ℓ ∈ P, ∀ ℓ' ∈ P, ℓ ≠ ℓ' → Disjoint (range (Z.term ℓ j)) (range (Z.term ℓ' j)) :=
    fun ℓ hℓ ℓ' hℓ' hne => by
    obtain ⟨h1, h2⟩ := (hP ℓ hℓ).1.last hj; obtain ⟨h1', h2'⟩ := (hP ℓ' hℓ').1.last hj
    rw [Sys.term, Sys.term, range_cut h1, range_cut h1']
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact
      hne
        (congrArg Prod.fst
            (Z.inj (x₁ := (ℓ', y')) (x₂ := (ℓ, y)) (Z.sub ℓ' j hj (hP ℓ' hℓ').1 (h2' hy'))
              (Z.sub ℓ j hj (hP ℓ hℓ).1 (h2 hy)) e)).symm
  refine
    (count_circles (K := Σ J : V, B.Cir J.val) P (fun ℓ => Z.term ℓ j) (Z.lcls B j)
          (fun k => B.ring k.1.val k.2) (B.ring I) (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_) hd (t :=
          bd T₀ 0 0 #E) fun κ κ' N a ha hne => ?_).trans
      ?_
  · obtain ⟨J, h2, h3⟩ := ((hP ℓ hℓ).1.wk hj).mem_c _ (hM ℓ hℓ)
    obtain ⟨κ, s, hs, e⟩ := B.cover J _ h3 (t0 ℓ ▸ (hP ℓ hℓ).1.term_S hj 0)
    exact ⟨⟨⟨J, (hP ℓ hℓ).2.2 J h2⟩, κ⟩, s, by rw [t0]; exact e.symm⟩
  · obtain ⟨J, h2, h3⟩ := ((hP ℓ hℓ).1.wk hj).at_d ((hP ℓ hℓ).1.wk hj).pos le_rfl
    obtain rfl := Option.some.inj ((hP ℓ hℓ).2.1.symm.trans h2)
    obtain ⟨κ, s, hs, e⟩ :=
      B.cover I _ h3 (show Z.en ℓ j ∈ A.S ∅ by rw [← t1 ℓ]; exact (hP ℓ hℓ).1.term_S hj 1)
    exact ⟨κ, s, by rw [t1]; exact e.symm⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.zero_le _
    obtain ⟨⟨R, hR⟩, κ⟩ := κ
    simp only at ha
    have har := fun i => (hP _ (ha i).1).1.arc_term hj (ha i).2.1 (t1 _ ▸ (ha i).2.2)
    refine
      (hT X hX (A.S ∅) (B.surf ∅) (B.ring R κ) (B.ring I κ') (B.side R κ ∅ (by simp))
            (B.side I κ' ∅ (by simp)) ?_ 0 0 e (fun k => k.elim0) u (fun k => k.elim0)
            (fun k => k.elim0) hu N (fun i => Z.term (a i) j)
            (fun i => ⟨(har i).1, (ha i).2.1, (ha i).2.2, ?_⟩) fun i i' hii =>
            ⟨hd _ (ha i).1 _ (ha i').1 fun e => hne i i' hii (by rw [e]), fun hH =>
              ?_⟩).trans
        (le_bd T₀ 0 le_rfl he)
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨s', e⟩
      exact (har ⟨0, hN⟩).2 (A.disj _ _ _ (B.sub R κ s) (by rw [← e]; exact B.sub I κ' s'))
    · obtain ⟨k, J, J', H⟩ := hu' _ (ha i).1 _ (hM _ (ha i).1)
      have h1 := Sys.Hom.ends H
      obtain ⟨G, k1, k2, k3, k4, k5, k6⟩ := H.exists_map
      obtain rfl := A.disj _ _ _ h1.1.1 (B.o_S (ha i).2.1).2
      obtain rfl := A.disj _ _ _ h1.1.2 (B.o_S (ha i).2.2).2
      refine
        Car.slide (k := .inr false) (k' := .inr true) k1 k2 k5 k6 (fun s => ?_)
          (fun s => ?_) (.edge k)
      · refine
          B.track (f := fun s => G (s, 0)) (k1.comp (by fun_prop)) (fun s => ⟨k3 s, k2 _⟩)
            (s₀ := 0) ?_ s
        show G (0, 0) ∈ _
        rw [k5]; obtain ⟨s, -, e⟩ := (ha i).2.1; exact ⟨s, e⟩
      · refine
          B.track (f := fun s => G (s, 1)) (k1.comp (by fun_prop)) (fun s => ⟨k4 s, k2 _⟩)
            (s₀ := 0) ?_ s
        show G (0, 1) ∈ _
        rw [k5]; obtain ⟨s, -, e⟩ := (ha i).2.2; exact ⟨s, e⟩
    · exact
        hne i i' hii
          ((Z.lcls_eq B).2 (.inr ⟨(hP _ (ha i).1).1, (hP _ (ha i').1).1, R, I, κ, κ', hH⟩))
  · have h1 : Fintype.card (Σ J : V, B.Cir J.val) ≤ #V * D :=
      by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ D fun J _ => card_le (hD J.val J.property)).trans ?_
      simp
    gcongr <;> exact card_le (by assumption)

end
end MLC.SCov
