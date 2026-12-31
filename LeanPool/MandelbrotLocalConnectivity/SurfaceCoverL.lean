/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverK
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimG

/-! ## 22. The Galois closure is such a covering -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf

section Conc
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  (R : Frame F x₀ K n) (o : R.Sheet)

omit [NeZero p] in
lemma GS_off (x : R.Sg o) : R.GS o x ∉ CV F x₀ n := fun h => R.Fr_sub o x.property ⟨_, h, rfl⟩

omit [NeZero p] in
/--
a point of the regular part has a neighborhood on which the restrictions to components are constant
-/
lemma nb_conn {f : R.Fam} {O : Set ℂ} (hO : IsOpen O) (hf : Pw.gp o f ∈ O \ R.P) :
    ∃ N : Set R.Fam, IsOpen N ∧ IsPreconnected N ∧ f ∈ N ∧ N ⊆ Pw.gp o ⁻¹' (O \ R.P) :=
  by
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f) hf.2
  have h3 : ε f ∈ ε.target ∩ (O \ R.P) := ⟨ε.map_source h1, h2 ▸ hf⟩
  obtain ⟨r, hr, h4⟩ :=
    Metric.isOpen_iff.1 (ε.open_target.inter (hO.sdiff R.slit.fin.isClosed)) _ h3
  refine
    ⟨ε.symm '' Metric.ball (ε f) r,
      ε.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun u hu => (h4 hu).1,
      (convex_ball _ _).isPreconnected.image _
        (ε.continuousOn_symm.mono fun u hu => (h4 hu).1),
      ⟨_, Metric.mem_ball_self hr, ε.left_inv h1⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change Pw.gp o (ε.symm u) ∈ O \ R.P
  rw [h2, ε.right_inv (h4 hu).1]; exact (h4 hu).2

omit [NeZero p] in
/-- `G : Σ → ℂ` is a covering away from the critical values -/
theorem cov_GS : IsCoveringMapOn (R.GS o) (CV F x₀ n)ᶜ := by
  refine IsCoveringMapOn.of_isCoveringMap_subtype (finite_CV F x₀ n).isClosed.isOpen_compl (GS_off
      R o) ?_
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  set f : R.Sg o → ↥(CV F x₀ n)ᶜ := fun x => ⟨R.GS o x, GS_off R o x⟩
  have hf : Continuous f := (R.cont_GS o).subtype_mk _
  refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ (fun w _ => ?_) fun x _ => ?_
  · intro C hC
    obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨w, hw⟩ hwC
    -- the closed set in the fiber power
    have hwP : R.Ψ w ∉ R.P := by rintro ⟨u, hu, e⟩; exact hw (R.Ψ.injective e ▸ hu)
    set D : Set R.Fam := closure (C' ∩ R.Fr o)
    have h1 : IsClosed (Pw.gp o '' D) := Pw.isClosedMap_gp R.proper_G o _ isClosed_closure
    have h2 : R.Ψ w ∉ Pw.gp o '' D := by
      rintro ⟨u, hu, e⟩
      obtain ⟨N, hN, hNc, huN, hNP⟩ := nb_conn R o isOpen_univ (f := u) ⟨mem_univ _, e ▸ hwP⟩
      obtain ⟨v, hv, hvC, hvF⟩ := mem_closure_iff.1 hu N hN huN
      have h3 : u ∈ R.Fr o := R.Fr_conn o hNc (fun f hf => (hNP hf).2) hv hvF huN
      have h4 : u ∈ C' := by
        have : u ∈ closure C' := closure_mono inter_subset_left hu
        rwa [hC'.closure_eq] at this
      exact hwC ⟨⟨u, h3⟩, h4, Subtype.ext (R.Ψ.injective e)⟩
    have h5 : ∀ᶠ v : ↥(CV F x₀ n)ᶜ in 𝓝 ⟨w, hw⟩, R.Ψ v ∉ Pw.gp o '' D :=
      (R.Ψ.continuous.comp continuous_subtypeVal).continuousAt.eventually (p := fun v => v ∉
          Pw.gp o '' D) (h1.isOpen_compl.mem_nhds h2)
    filter_upwards [h5] with v hv
    rintro ⟨x, hx, rfl⟩
    exact hv ⟨x.val, subset_closure ⟨hx, x.property⟩, rfl⟩
  · have h1 : ((Pw.gp o : R.Fam → ℂ) ⁻¹' {R.Ψ w}).Finite := by
      have h2 : (Set.pi univ fun _ : R.Sheet => R.G ⁻¹' {R.Ψ w}).Finite := Set.Finite.pi fun _ =>
          R.finite_fiber _
      refine Set.Finite.of_finite_image (h2.subset ?_) Pw.val_inj.injOn
      rintro _ ⟨f, hf, rfl⟩ x -
      change R.G (f.val x) = R.Ψ w
      rw [Pw.gp_eq o f x]; exact hf
    refine Set.Finite.of_finite_image (h1.subset ?_) (Subtype.val_injective (p :=
        fun f => f ∈ R.Fr o)).injOn
    rintro _ ⟨x, hx, rfl⟩
    change R.Ψ (R.GS o x) = R.Ψ w
    exact congrArg R.Ψ (congrArg Subtype.val hx)
  · -- a local homeomorphism
    have hlo : IsLocalHomeomorph f := by
      have h1 : IsOpenEmbedding (Subtype.val : ↥(CV F x₀ n)ᶜ → ℂ) := (finite_CV F x₀
          n).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
      have h2 : IsLocalHomeomorph (R.GS o) := by
        have h3 : IsLocalHomeomorph fun x : R.Sg o => R.Ψ.symm (Pw.gp o x.val) := by
          refine R.Ψ.symm.isLocalHomeomorph.comp ?_
          rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
          have h4 : IsLocalHomeomorphOn (Pw.gp o : R.Fam → ℂ) (R.Fr o) := fun f hf =>
              Pw.locHomeo_gp R.cont_G R.locHomeo_G o (R.Fr_sub o hf)
          exact h4.comp
            ((R.isOpen_Fr o).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
            fun x _ => x.property
        have e : (fun x : R.Sg o => R.Ψ.symm (Pw.gp o x.val)) = R.GS o :=
            by funext x; rw [R.gp_eq_GS]; simp
        rwa [e] at h3
      exact IsLocalHomeomorph.of_comp (g := Subtype.val) h2 h1.isLocalHomeomorph hf
    exact hlo.isLocalHomeomorphOn x (mem_univ x)

variable {R o}

omit [NeZero p] in
lemma mem_W' {i : ZMod p} {x : R.Sg o} (h : R.GS o x ∈ R.W i) :
    Pw.gp o x.val ∈ Sq (R.a i) R.δ \ R.P :=
  ⟨h, R.Fr_sub o x.property⟩

omit [NeZero p] in
lemma ile_eq {I : R.Isl o} {x : R.Sg o} (h : x.val ∈ I.val.2) :
    ∃ h1 : R.GS o x ∈ R.W I.val.1, R.island o I.val.1 x.val x.property (mem_W' h1) = I :=
  by
  obtain ⟨⟨i, D⟩, f, hf, hi, e⟩ := I
  simp only at hi e h ⊢
  subst e
  have h1 := connectedComponentIn_subset _ _ h
  refine ⟨h1.1, ?_⟩
  exact Subtype.ext (congrArg (Prod.mk i) (connectedComponentIn_eq h).symm)

variable (R o)

omit [NeZero p] in
/-- at most `|H i|` points of an island lie over a point -/
theorem fib_le (I : R.Isl o) (w : ℂ) :
    ({x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w }).encard ≤ Nat.card (R.H I.val.1) :=
  by
  classical
  set i :=
    I.val.1
      -- the generic case
  have gen :
    ∀ w,
      R.Ψ w ∈ Om R.P →
        w ∈ R.W i →
          ({x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w }).encard ≤ Nat.card (R.H i) :=
    by
    intro w hw hwW
    set A := {x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w }
    rcases A.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h]; simp
    have hx : ∀ x ∈ A, ∃ g : R.Mon, R.fp o g (R.Ψ w) = x.val ∧ R.isl o i g = I := fun x hx =>
      by
      have e : Pw.gp o x.val = R.Ψ w := congrArg R.Ψ hx.2
      obtain ⟨g, hg⟩ := R.exists_fp o x.property (e ▸ hw)
      rw [e] at hg
      refine ⟨g, hg, ?_⟩
      obtain ⟨h1, h2⟩ := ile_eq hx.1
      rw [← h2]
      refine (R.island_eq o _ _ _ _).2 ?_
      have hc1 : IsPreconnected (R.fp o g '' (Sq (R.a i) R.δ ∩ Om R.P)) :=
        (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1.image _
          (((R.gslit o).s_cont _).mono inter_subset_right)
      refine
        hc1.subset_connectedComponentIn (F := Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P))
          ⟨R.c i, R.c_mem i, rfl⟩ ?_ ⟨R.Ψ w, ⟨hwW, hw⟩, hg⟩
      rintro _ ⟨u, hu, rfl⟩; change Pw.gp o (R.fp o g u) ∈ Sq (R.a i) R.δ \ R.P;
      rw [R.gp_fp o _ hu.2]; exact ⟨hu.1, Om_sub hu.2⟩
    obtain ⟨g₀, h1, h2⟩ := hx a ha
    have hy :
      ∀ x : A,
        ∃ h : R.H i,
          ∀ g : R.Mon, (g : Equiv.Perm R.Sheet) = h * g₀ → R.fp o g (R.Ψ w) = x.val.val :=
      fun x => by
      obtain ⟨g, h3, h4⟩ := hx x x.property
      obtain ⟨h, hh, h5⟩ := (R.isl_eq o i g₀ g).1 (h2.trans h4.symm)
      exact
        ⟨⟨h, hh⟩, fun g' hg' => by
          rw [← h3]; congr 1
          exact Subtype.ext (hg'.trans h5.symm)⟩
    choose f hf using hy
    have hinj : Injective f := fun x y e =>
      by
      have h3 := hf x ⟨f x * g₀, R.Mon.mul_mem (R.H_le i (f x).property) g₀.property⟩ rfl
      have h4 := hf y ⟨f x * g₀, R.Mon.mul_mem (R.H_le i (f x).property) g₀.property⟩ (by rw [e])
      exact Subtype.ext (Subtype.ext (h3.symm.trans h4))
    have : Finite (R.H i) := inferInstance
    have hfA : Finite A := Finite.of_injective f hinj
    have hfin : A.Finite := Set.toFinite A
    rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
    exact_mod_cast Nat.card_le_card_of_injective f hinj
  by_cases hw : w ∈ R.W i \ CV F x₀ n
  swap
  · have : {x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w } = ∅ :=
      by
      refine eq_empty_of_forall_notMem fun x hx => hw ?_
      have h2 : R.GS o x = w := hx.2
      rw [← h2]; exact ⟨(ile_eq hx.1).choose, GS_off R o x⟩
    rw [this];
    simp
      -- move to a generic point
  have hO : IsOpen (R.W i \ CV F x₀ n) :=
    ((R.nbds.cell i).isOpen).sdiff (finite_CV F x₀ n).isClosed
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨u, ⟨w', hw', rfl⟩, hu⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty (R.Ψ '' Metric.ball w r)
      (R.Ψ.isOpenMap _ Metric.isOpen_ball) ⟨_, w, Metric.mem_ball_self hr, rfl⟩
  have hl :
    ∀ x : ↥({x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w }),
      ∃ s : ℂ → R.Sg o,
        ContinuousOn s (Metric.ball w r) ∧
          s w = x ∧ ∀ u ∈ Metric.ball w r, R.GS o (s u) = u :=
    fun x =>
    exists_lift (cov_GS R o) (convex_ball w r) Metric.isOpen_ball continuousOn_id
      (fun u hu => (hb hu).2) (Metric.mem_ball_self hr) x.property.2
  choose s hs1 hs2 hs3 using hl
  have hm : ∀ x, s x w' ∈ {x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w' } := fun x =>
    by
    refine ⟨?_, hs3 x w' hw'⟩
    obtain ⟨h1, h2⟩ := ile_eq x.property.1
    have h3 : I.val.2 = connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) x.val.val :=
      congrArg (fun q : R.Isl o => q.val.2) h2.symm
    change (s x w').val ∈ I.val.2
    rw [h3]
    have h4 : IsPreconnected ((fun u => (s x u).val) '' Metric.ball w r) :=
      (convex_ball w r).isPreconnected.image _
        (continuous_subtypeVal.comp_continuousOn (hs1 x))
    refine
      h4.subset_connectedComponentIn
        ⟨w, Metric.mem_ball_self hr, congrArg Subtype.val (hs2 x)⟩ ?_ ⟨w', hw', rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mem_W' (x := s x u) (by rw [hs3 x u hu]; exact (hb hu).1)
  have hinj :
    Injective fun x =>
      (⟨s x w', hm x⟩ : ↥({x : R.Sg o | x.val ∈ I.val.2} ∩ R.GS o ⁻¹' { w' })) :=
    fun x y e =>
    by
    have :=
      lift_unique (cov_GS R o) (convex_ball w r).isPreconnected (hs1 x) (hs1 y)
        (fun u hu => (hs3 x u hu).trans (hs3 y u hu).symm) (fun _ _ => GS_off R o _) hw'
        (congrArg Subtype.val e) (Metric.mem_ball_self hr)
    rw [hs2, hs2] at this; exact Subtype.ext this
  exact (Function.Embedding.encard_le ⟨_, hinj⟩).trans (gen w' hu (hb hw').1)

/-- a space with a local homeomorphism to the plane is locally path connected -/
lemma lpc {X : Type} [TopologicalSpace X] {π : X → ℂ} (h : IsLocalHomeomorph π) :
    LocallyPathConnectedSpace X :=
  by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U hU hx
  obtain ⟨ε, h1, -⟩ := h x
  obtain ⟨r, hr, h4⟩ :=
    Metric.isOpen_iff.1 (ε.isOpen_inter_preimage_symm hU) (ε x)
      ⟨ε.map_source h1, by rw [mem_preimage, ε.left_inv h1]; exact hx⟩
  have hb :=
    ε.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      fun u (hu : u ∈ Metric.ball (ε x) r) => (h4 hu).1
  have hx' : x ∈ ε.symm '' Metric.ball (ε x) r :=
    ⟨_, Metric.mem_ball_self hr, ε.left_inv h1⟩
  refine mem_of_superset (hb.mem_nhds hx') ?_
  have h5 : IsPathConnected (ε.symm '' Metric.ball (ε x) r) :=
    ((convex_ball _ _).isPathConnected ⟨_, Metric.mem_ball_self hr⟩).image'
      (ε.continuousOn_symm.mono fun u hu => (h4 hu).1)
  exact h5.subset_pathComponentIn hx' (by rintro _ ⟨u, hu, rfl⟩; exact (h4 hu).2)

omit [NeZero p] in
/-- `Σ` is a covering of an open subset of the plane -/
lemma planeCov_GS : Uz.PlaneCov (R.Sg o) :=
  Uz.PlaneCov.of_on (finite_CV F x₀ n).isClosed.isOpen_compl (cov_GS R o) (GS_off R o)

omit [NeZero p] in
lemma loc_GS : IsLocalHomeomorph (R.GS o) :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    ((cov_GS R o).isLocalHomeomorphOn.mono fun x _ => GS_off R o x)

variable {R} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

omit [NeZero p] in
lemma ile_isOpen (I : R.Isl o) : IsOpen {x : R.Sg o | x.val ∈ I.val.2} :=
  by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h1, h2⟩ := ile_eq hx
  have h3 : I.val.2 = connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a I.val.1) R.δ \ R.P)) x.val :=
    congrArg (fun q : R.Isl o => q.val.2) h2.symm
  obtain ⟨N, hN, hNc, hxN, hNP⟩ := nb_conn R o (isOpen_Sq _ _) (mem_W' h1)
  filter_upwards [(hN.preimage continuous_subtypeVal).mem_nhds hxN] with y hy
  show y.val ∈ I.val.2
  rw [h3]; exact hNc.subset_connectedComponentIn hxN hNP hy

omit [NeZero p] in
lemma ile_pc (I : R.Isl o) : IsPathConnected {x : R.Sg o | x.val ∈ I.val.2} :=
  by
  have := lpc (loc_GS R o)
  refine ((ile_isOpen o I).isConnected_iff_isPathConnected).1 ?_
  obtain ⟨q, f, hf, hi, e⟩ := I
  have h1 : IsConnected q.2 := by rw [← e]; exact isConnected_connectedComponentIn_iff.2 hi
  have h2 : q.2 ⊆ R.Fr o :=
    R.Fr_conn o h1.isPreconnected
      (fun u hu => by rw [← e] at hu; exact (connectedComponentIn_subset _ _ hu).2)
      (by rw [← e]; exact mem_connectedComponentIn hi) hf
  have h3 : Subtype.val '' {x : R.Sg o | x.val ∈ q.2} = q.2 := by
    ext u; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hu => ⟨⟨u, h2 hu⟩, hu, rfl⟩⟩
  exact
    ⟨⟨⟨f, hf⟩, by change f ∈ q.2; rw [← e]; exact mem_connectedComponentIn hi⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 (by rw [h3]; exact h1.isPreconnected)⟩

/-- **The covering `G`** with the thin disks. -/
def geo (hn : (n : ZMod p) = 0) (T : Strips R U h P) {t₀ η t : ℝ}
    (H : Fine R hn U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U) : Geo (ZMod p) (R.Sg o) (R.Isl o)
    where
  finι := inferInstance
  fin := by
    have : Finite R.Mon := inferInstance
    exact
      Finite.of_surjective (fun q : ZMod p × R.Mon => R.isl o q.1 q.2) fun I => by
        obtain ⟨i, g, h⟩ := R.isl_surj o I; exact ⟨(i, g), h⟩
  G := R.GS o
  U := U
  K := K
  h := h
  P := P
  CV := CV F x₀ n
  W := R.W
  t := t
  t₀ := t₀
  own I := I.val.1
  ile I := {x | x.val ∈ I.val.2}
  dg I := Nat.card (R.H I.val.1)
  cov := cov_GS R o
  off := GS_off R o
  CV_sub := by rintro _ ⟨k, -, rfl⟩; exact mem_iUnion.2 ⟨_, R.cyc.cv k⟩
  hU := T.hU
  P_cov i := (T.cov i).cover
  P_int i z hz m := T.P_int i hz m
  P_open i O hO hO' := T.P_open i hO' hO
  collar i := (T.cov i).collar
  t_pos := H.pos
  t_lt := by linarith [H.le_η, H.η_le, H.pos]
  t₀_lt := H.thin.lt
  W_open i := (R.nbds.cell i).isOpen
  W_disj i j u hi hj := by by_contra hne; exact disjoint_left.1 (R.nbds.disj i j hne) hi hj
  sub := H.thin.sub
  W_U := hRU
  dich i j z hz
    hj := by
    have h1 := H.thin.lt i; have h2 := H.le_η; have h3 := H.η_le; have h4 := H.pos
    rcases Pre_dich T H ⟨hz, j, hj⟩ with h5 | h5
    · exact .inl ((T.low H.thin (by linarith) ⟨hz.1, by linarith⟩).1 hj)
    · exact .inr (by linarith)
  ile_at i x
    hx :=
    ⟨R.island o i x.val x.property (mem_W' hx), rfl,
      mem_connectedComponentIn (F := Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) (mem_W' hx)⟩
  ile_W I x hx := (ile_eq hx).choose
  ile_open := ile_isOpen o
  ile_disj I J x hI
    hJ := by
    obtain ⟨h1, h2⟩ := ile_eq hI; obtain ⟨h3, h4⟩ := ile_eq hJ
    have h5 : I.val.1 = J.val.1 := by
        by_contra hne; exact disjoint_left.1 (R.nbds.disj _ _ hne) h1 h3
    rw [← h2, ← h4]; congr
  ile_conn := ile_pc o
  fib := fib_le R o

/-- the intermediate surface `U_n` -/
def mid (hn : (n : ZMod p) = 0) (T : Strips R U h P) {t₀ η t : ℝ}
    (H : Fine R hn U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U) (C : Covers R h P t₀) :
    Mid (geo o hn T H hRU) R.Disk where
  vp := R.vp o
  g := F^[n]
  vp_cont := R.cont_vp o
  g_cov := R.dbl.cov_iter n
  G_eq _ := rfl
  ov D := D.val.1
  dset D := D.val.2
  dset_disj D D' z h1 h2 := disk_unique h1 h2
  down := R.down o
  ov_down I := rfl
  vp_ile I x
    hx := by
    obtain ⟨h1, h2⟩ := ile_eq hx
    rw [← h2, R.down_island]; exact mem_connectedComponentIn h1
  Q := C.Q
  k := C.k
  Q_cont := C.cont
  g_Q := C.g_Q
  Q_surj D x hx z hz
    e := by
    replace hz : z ∈ S t₀ := hz
    replace e : F^[n] x = P D.val.1 z := e
    have h1 : x ∈ C.Q D '' S t₀ :=
      by
      rw [C.low D t₀ H.thin.pos le_rfl]
      refine ⟨⟨hx, ?_⟩, fun h2 => ?_⟩
      · change F^[n] x ∈ Vt K P t₀ D.val.1; rw [e]; exact .inr ⟨z, hz, rfl⟩
      · have h3 : F^[n] x ∈ ⋃ i, K i := h2
        rw [e] at h3
        exact (T.maps _ (S_mono (by linarith [H.thin.lt D.val.1, T.pos D.val.1]) hz)).2 h3
    obtain ⟨w, hw, rfl⟩ := h1
    have hS : ∀ {z : ℂ}, z ∈ S t₀ → z ∈ S (h D.val.1 / 2) := fun hz =>
      S_mono (H.thin.lt _).le hz
    have hS' : ∀ {z : ℂ}, z ∈ S t₀ → z ∈ S (h D.val.1) := fun hz =>
      S_mono (by linarith [H.thin.lt D.val.1, T.pos D.val.1]) hz
    obtain ⟨m, hm⟩ :=
      (T.cov D.val.1).collar.inj z (hS hz) w (hS hw)
        (by rw [← C.g_Q D w (hS' hw)]; exact e.symm)
    exact ⟨m, by rw [hm]⟩
  k_min := C.k_min

end Conc
end MLC.SCov
