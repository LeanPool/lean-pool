/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GrA

/-! # Waves, I: sectors

Package W4, part A (hand proofs: `notes-review/W4-blueprint.md`).
* `remove`: a full continuum minus countably many open connected sets, each with at most one
  frontier point in it, is a full continuum;
* `pullSec`: the preimage of a sector without the critical value consists of two sectors. With a
  continuous root of `v - c` on the closed sector.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-! ## 1. Removing sets -/

/--
removal of countably many open connected sets `V i` with at most one frontier point in the full
continuum `E` leaves a full continuum
-/
def Remove : Prop :=
  ∀ (ι : Type) [Countable ι] (E : Set ℂ) (V : ι → Set ℂ) (e : ℂ),
    IsCompact E →
      IsConnected E →
        IsPreconnected Eᶜ →
          e ∈ E →
            (∀ i, IsOpen (V i)) →
              (∀ i, IsPreconnected (V i)) →
                (∀ i, (V i \ E).Nonempty) →
                  (∀ i, (frontier (V i) ∩ E).Subsingleton) →
                    (∀ i, e ∉ V i) →
                      IsCompact (E \ ⋃ i, V i) ∧
                        IsConnected (E \ ⋃ i, V i) ∧ IsPreconnected (E \ ⋃ i, V i)ᶜ

/-- one sector -/
lemma remove_one {E V : Set ℂ} (hE : IsPreconnected E) (hc : IsClosed E) (hV : IsOpen V)
    (hf : (frontier V ∩ E).Subsingleton) : IsPreconnected (E \ V) := by
  have hd : IsClosed (E \ V) := hc.sdiff hV
  -- a closed part of `E \ V` that contains the frontier point is closed together with `E ∩ V`
  have key : ∀ A B : Set ℂ, IsClosed A → IsClosed B → E \ V ⊆ A ∪ B → (E \ V ∩ B).Nonempty → (E \
      V ∩ (A ∩ B)) = ∅ → frontier V ∩ E ⊆ A → E \ V ∩ A = ∅ ∧ E ∩ V = ∅ := fun A B hA hB hAB h1 h2
      h3 => by
    have h4 : IsClosed ((E \ V ∩ A) ∪ (E ∩ closure V)) := (hd.inter hA).union (hc.inter
        isClosed_closure)
    have h5 : IsClosed (E \ V ∩ B) := hd.inter hB
    have h6 : (E ∩ ((E \ V ∩ A ∪ E ∩ closure V) ∩ (E \ V ∩ B))) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hzE, h7, h8, h9⟩ := hz
      have h10 : z ∈ A := by
        rcases h7 with h7 | h7
        · exact h7.2
        · exact h3 ⟨by rw [hV.frontier_eq]; exact ⟨h7.2, h8.2⟩, hzE⟩
      exact eq_empty_iff_forall_notMem.1 h2 z ⟨h8, h10, h9⟩
    by_contra hcon
    have h7 : (E ∩ (E \ V ∩ A ∪ E ∩ closure V)).Nonempty := by
      by_contra h
      refine hcon ⟨?_, ?_⟩ <;> refine eq_empty_of_forall_notMem fun z hz => h ⟨z, ?_, ?_⟩
      · exact hz.1.1
      · exact Or.inl hz
      · exact hz.1
      · exact Or.inr ⟨hz.1, subset_closure hz.2⟩
    have h8 := isPreconnected_closed_iff.1 hE _ _ h4 h5 (fun z hz => ?_) h7 (h1.mono fun z (hz : z
        ∈ E \ V ∩ B) => ⟨hz.1.1, hz⟩)
    · rw [h6] at h8; exact h8.ne_empty rfl
    · by_cases h : z ∈ V
      · exact Or.inl (Or.inr ⟨hz, subset_closure h⟩)
      · rcases hAB ⟨hz, h⟩ with h' | h'
        · exact Or.inl (Or.inl ⟨⟨hz, h⟩, h'⟩)
        · exact Or.inr ⟨⟨hz, h⟩, h'⟩
  refine isPreconnected_closed_iff.2 fun A B hA hB hAB h1 h2 => ?_
  by_contra h3
  rw [not_nonempty_iff_eq_empty] at h3
  rcases (frontier V ∩ E).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact h1.ne_empty (key A B hA hB hAB h2 h3 (by rw [h]; exact empty_subset _)).1
  · have h4 : frontier V ∩ E ⊆ {x} := fun z hz => hf hz hx
    have h5 : x ∈ E \ V := ⟨hx.2, by have := hx.1; rw [hV.frontier_eq] at this; exact this.2⟩
    rcases hAB h5 with h | h
    · exact h1.ne_empty (key A B hA hB hAB h2 h3 (h4.trans (singleton_subset_iff.2 h))).1
    · exact h2.ne_empty (key B A hB hA (by rwa [union_comm]) h1 (by rwa [inter_comm B A])
        (h4.trans (singleton_subset_iff.2 h))).1

/-- **Removing sectors from a full continuum.** -/
theorem remove : Remove := fun ι _ E V e hE hEc hf he hV hVc hne hfr heV => by
  have hU : IsOpen (⋃ i, V i) := isOpen_iUnion hV
  refine ⟨hE.diff hU, ⟨⟨e, he, by simpa using heV⟩, ?_⟩, ?_⟩
  · rcases isEmpty_or_nonempty ι with h | h
    · simpa using hEc.isPreconnected
    obtain ⟨u, hu⟩ := exists_surjective_nat ι
    -- the first `k` sets removed
    have h1 : ∀ k : ℕ, IsPreconnected (E \ ⋃ i ∈ Finset.range k, V (u i)) := fun k => by
      induction k with
      | zero => simpa using hEc.isPreconnected
      | succ k ih =>
        have e1 : E \ ⋃ i ∈ Finset.range (k + 1), V (u i) = (E \ ⋃ i ∈ Finset.range k, V (u i))
            \ V (u k) := by
          ext z; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists,
              Nat.lt_succ_iff_lt_or_eq]
          exact ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (Or.inl hi)⟩, h.2 k (Or.inr rfl)⟩,
              fun h => ⟨h.1.1, fun i hi => hi.elim (h.1.2 i) fun hi => hi ▸ h.2⟩⟩
        rw [e1]
        exact remove_one ih (hE.isClosed.sdiff (isOpen_biUnion fun i _ => hV _)) (hV _)
            ((hfr _).anti (inter_subset_inter_right _ sdiff_subset))
    have e2 : E \ ⋃ i, V i = ⋂ k : ℕ, E \ ⋃ i ∈ Finset.range k, V (u i) := by
      ext z; simp only [Set.mem_sdiff, mem_iUnion, mem_iInter, Finset.mem_range, not_exists]
      exact ⟨fun h k => ⟨h.1, fun i _ => h.2 _⟩, fun h => ⟨(h 0).1,
          fun i => by obtain ⟨k, rfl⟩ := hu i; exact (h (k + 1)).2 k (Nat.lt_succ_self k)⟩⟩
    rw [e2]
    exact TauCeti.isPreconnected_iInter_of_directed (Antitone.directed_ge fun a b hab =>
        sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun i hi => Finset.mem_range.2
        ((Finset.mem_range.1 hi).trans_le hab)))
      (fun k => hE.diff (isOpen_biUnion fun i _ => hV _)) h1
  · have e3 : (E \ ⋃ i, V i)ᶜ = Eᶜ ∪ ⋃ i, (Eᶜ ∪ V i) := by
      ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_iUnion, mem_union, not_and, not_not]
      constructor
      · intro h; by_cases hz : z ∈ E
        · obtain ⟨i, hi⟩ := h hz; exact Or.inr ⟨i, Or.inr hi⟩
        · exact Or.inl hz
      · rintro (h | ⟨i, h | h⟩) hz
        · exact absurd hz h
        · exact absurd hz h
        · exact ⟨i, h⟩
    rw [e3]
    obtain ⟨w, hw⟩ : (Eᶜ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      exact noncompact_univ ℂ (h ▸ hE)
    rcases isEmpty_or_nonempty ι with h | h
    · simpa using hf
    refine hf.union w hw (mem_iUnion.2 ⟨Classical.arbitrary ι, Or.inl hw⟩) (isPreconnected_iUnion
        ⟨w, mem_iInter.2 fun i => Or.inl hw⟩ fun i => ?_)
    obtain ⟨z, hz, hz'⟩ := hne i
    exact hf.union z hz' hz (hVc i)

/-! ## 2. The preimage of a sector -/

lemma c_fill {c : ℂ} (hc : c ∈ M) : c ∈ fill c := by
  have := (MilS.itf.dyn hc).PK 0 (zero_fill hc); simpa [f] using this

/-- a tail of a ray is closed -/
lemma tail_closed {r : ℝ → ℝ → ℂ} {K : Set ℂ} (E : Ex r K) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    IsClosed (r θ '' Ici u) :=
  by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT⟩ := E.inf (ball z 1) isBounded_ball
  have hc : IsClosed (r θ '' Icc u T) :=
    (isCompact_Icc.image_of_continuousOn
        ((E.cray θ).mono fun t ht => show (0 : ℝ) < t from hu.trans_le ht.1)).isClosed
  by_contra hcon
  have hz' : z ∉ r θ '' Icc u T := fun ⟨t, ht, e⟩ => hcon ⟨t, ht.1, e⟩
  obtain ⟨w, ⟨h1, h2⟩, ⟨t, ht, rfl⟩⟩ :=
    mem_closure_iff.1 hz _ (isOpen_ball.inter hc.isOpen_compl) ⟨mem_ball_self one_pos, hz'⟩
  rcases le_total t T with h | h
  · exact h2 ⟨t, ⟨ht, h⟩, rfl⟩
  · exact hT θ t h (hu.trans_le ht) h1

/-- a component of the complement of two rays at `x` contains a ray -/
lemma comp_ray {c x w : ℂ} {s s' : ℝ} (hc : c ∈ M) (hx : x ∈ fill c) (l : Ld (Rb c) s x)
    (l' : Ld (Rb c) s' x) (hw : w ∉ ry (Rb c) x s ∪ ry (Rb c) x s') :
    ∃ θ u : ℝ,
      0 < u ∧
        ∀ v, 0 < v → Rb c θ v ∈ connectedComponentIn (ry (Rb c) x s ∪ ry (Rb c) x s')ᶜ w :=
  by
  have X := MilS.itf.dyn hc
  set F := ry (Rb c) x s ∪ ry (Rb c) x s' with hF
  have hFc : IsClosed F := (X.ry_closed l).union (X.ry_closed l')
  set W := connectedComponentIn Fᶜ w with hW
  have hWo : IsOpen W := hFc.isOpen_compl.connectedComponentIn
  by_cases h : W ⊆ fill c
  · exfalso
      -- the frontier of `W` is at most `{x}`
    have h1 : closure W ⊆ fill c := (Tn.fill_compact hc).isClosed.closure_subset_iff.2 h
    have h2 : ∀ z ∈ closure W, z ≠ x → z ∈ W := fun z hz hzx =>
      McL.comp_rel_closed hz fun h' =>
        hzx
          (by
            rcases h' with h' | h'
            exacts [X.mem_K_ry (h1 hz) h', X.mem_K_ry (h1 hz) h'])
    have h3 : IsPreconnected ({ x }ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num) x).isPreconnected
    have h4 : W ⊆ { x }ᶜ := fun z hz e =>
      connectedComponentIn_subset _ _ hz (Or.inl (Or.inl e))
    have h5 : ({ x }ᶜ : Set ℂ) ⊆ W :=
      by
      refine
        h3.subset_left_of_subset_union hWo isClosed_closure.isOpen_compl
          (disjoint_left.2 fun z h h' => h' (subset_closure h)) (fun z hz => ?_)
          ⟨w, h4 (mem_connectedComponentIn hw), mem_connectedComponentIn hw⟩
      by_cases h' : z ∈ closure W
      exacts [Or.inl (h2 z h' hz), Or.inr h']
    exact
      X.esc 0 1 one_pos
        (h (h5 fun e => X.esc 0 1 one_pos (by rw [mem_singleton_iff.1 e]; exact hx)))
  · obtain ⟨v, hv, hv'⟩ := not_subset.1 h
    obtain ⟨θ, h1⟩ := ray_surj MilS.itf.boe MilS.itf.eq hc hv'
    have hu := Gr_pos hv'
    refine ⟨θ, _, hu, fun t ht => ?_⟩
    rw [hW, connectedComponentIn_eq hv]
    refine
      (isPreconnected_Ioi.image _ (X.cray θ)).subset_connectedComponentIn ⟨_, hu, h1.symm⟩
        ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨a, ha, rfl⟩ h'
    refine connectedComponentIn_subset _ _ hv ?_
    have key : ∀ x₀, Rb c θ a ∈ ry (Rb c) x x₀ → v ∈ ry (Rb c) x x₀ := fun x₀ h =>
      by
      obtain ⟨k, hk⟩ := X.ray_mem_ry hx ha h
      rw [hk, X.ry_add]; exact Or.inr ⟨_, hu, h1.symm⟩
    exact h'.imp (key s) (key s')

/-- **a root of `v - c` on the closed sector** -/
lemma root {c x : ℂ} {s s' : ℝ} (hc : c ∈ M) (hx : x ∈ fill c) (l : Ld (Rb c) s x)
    (l' : Ld (Rb c) s' x) (hcV : c ∉ Sec (Rb c) x s s') (hcx : c ≠ x) :
    ∃ q : ℂ → ℂ,
      ContinuousOn q (Sec (Rb c) x s s' ∪ (ry (Rb c) x s ∪ ry (Rb c) x s')) ∧
        (∀ v, q v ^ 2 = v - c) :=
  by
  have X := MilS.itf.dyn hc
  set F := ry (Rb c) x s ∪ ry (Rb c) x s' with hF
  have hFc : IsClosed F := (X.ry_closed l).union (X.ry_closed l')
  have hcF : c ∉ F := fun h =>
    hcx (h.elim (X.mem_K_ry (c_fill hc)) (X.mem_K_ry (c_fill hc)))
  obtain ⟨θ, u, hu, h1⟩ := comp_ray hc hx l l' hcF
  set W := connectedComponentIn Fᶜ c with hW
  have hWo : IsOpen W := hFc.isOpen_compl.connectedComponentIn
  have hWV : Disjoint W (Sec (Rb c) x s s') := disjoint_left.2 fun z h h' => hcV (by
    rw [Sec, connectedComponentIn_eq h', ← connectedComponentIn_eq h];
          exact mem_connectedComponentIn hcF)
  obtain ⟨p, hp⟩ :=
    ((hWo.isConnected_iff_isPathConnected).1
          (isConnected_connectedComponentIn_iff.2 hcF)).joinedIn
      _ (mem_connectedComponentIn hcF) _ (h1 u hu)
  set G := range p ∪ Rb c θ '' Ici u with hG
  have hGW : G ⊆ W := by
    rintro _ (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [hp a, h1 a (hu.trans_le ha)]
  have g1 : IsClosed G :=
    (isCompact_range p.continuous).isClosed.union (tail_closed X.toEx θ hu)
  have g2 : IsPreconnected G :=
    (isPreconnected_range p.continuous).union (Rb c θ u) ⟨1, p.target⟩
      ⟨u, self_mem_Ici, rfl⟩
      (isPreconnected_Ici.image _ ((X.cray θ).mono fun t ht => hu.trans_le ht))
  have g3 : ¬Bornology.IsBounded G := fun h =>
    by
    obtain ⟨T, hT⟩ := X.inf G h
    exact
      hT θ (max T u) (le_max_left _ _) (hu.trans_le (le_max_right _ _))
        (Or.inr ⟨_, mem_Ici.2 (le_max_right _ _), rfl⟩)
  obtain ⟨L, L1, L2⟩ := Pb.log_off g1 g2 g3 (x := c) (Or.inl ⟨0, p.source⟩)
  classical
  refine ⟨fun v => if v ∈ G then (v - c) ^ (1 / 2 : ℂ) else exp (L v / 2), ?_, fun v => ?_⟩
  · have hsub : Sec (Rb c) x s s' ∪ F ⊆ Gᶜ :=
      by
      rintro z (h | h) h'
      exacts [disjoint_left.1 hWV (hGW h') h, connectedComponentIn_subset _ _ (hGW h') h]
    exact ((L1.mono hsub).div_const 2).cexp.congr fun v hv => ite_eq_right (hsub hv)
  · by_cases h : v ∈ G
    · simp only [ite_eq_left h]; rw [one_div]; exact Complex.cpow_nat_inv_pow _ two_ne_zero
    · simp only [ite_eq_right h]; rw [← exp_natCast_mul, ← L2 v h]; congr 1; push_cast; ring

/-- the preimage of a sector without the critical value consists of two sectors -/
def PullSec : Prop :=
  ∀ (c x : ℂ) (s s' : ℝ) (z : ℂ),
    c ∈ M →
      x ∈ fill c →
        s < s' →
          s' < s + 1 →
            Ld (Rb c) s x →
              Ld (Rb c) s' x →
                c ∉ Sec (Rb c) x s s' →
                  c ≠ x →
                    f c z ∈ Sec (Rb c) x s s' →
                      ∃ x₁,
                        f c x₁ = x ∧
                          ∃ m : ℤ,
                            Ld (Rb c) ((s + m) / 2) x₁ ∧
                              Ld (Rb c) ((s' + m) / 2) x₁ ∧
                                z ∈ Sec (Rb c) x₁ ((s + m) / 2) ((s' + m) / 2) ∧
                                  MapsTo (f c) (Sec (Rb c) x₁ ((s + m) / 2) ((s' + m) / 2))
                                    (Sec (Rb c) x s s')

/-- **The preimage of a sector.** -/
theorem pullSec : PullSec := fun c x s s' z hc hx h0 h1 l l' hcV hcx hz => by
  have X := MilS.itf.dyn hc
  have hJ : Fib.Janiszewski := MilS.itf.jan
  obtain ⟨q₀, a1, a2⟩ := root hc hx l l' hcV hcx
  set V := Sec (Rb c) x s s' with hV
  set F := ry (Rb c) x s ∪ ry (Rb c) x s' with hF
  -- the root with `q (f z) = z`
  obtain ⟨q, b1, b2, b3⟩ : ∃ q : ℂ → ℂ, ContinuousOn q (V ∪ F) ∧ (∀ v, f c (q v) = v) ∧ q (f c z)
      = z := by
    have e : ∀ v, f c (q₀ v) = v := fun v => by simp only [f]; rw [a2]; ring
    rcases Rg.f_sq.1 (e (f c z)) with h | h
    · exact ⟨q₀, a1, e, h⟩
    · exact ⟨fun v => -q₀ v, a1.neg, fun v => by rw [Rg.f_neg]; exact e v, by simp only [h,
        neg_neg]⟩
  have hq0 : ∀ v, v ≠ c → q v ≠ 0 := fun v hv h => hv (by rw [← b2 v, h]; simp [f])
  have hcK : c ∈ fill c := c_fill hc
  -- the sign on the closed box of rays
  have m1 : ∀ θ ∈ Icc s s', ∀ u, 0 < u → Rb c θ u ∈ V ∪ F := fun θ hθ u hu => by
    rcases hθ.1.eq_or_lt with rfl | h
    · exact Or.inr (Or.inl (Or.inr ⟨u, hu, rfl⟩))
    rcases hθ.2.eq_or_lt with rfl | h'
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))
    · exact Or.inl (X.mem_sec hx h0 h1 ⟨h, h'⟩ hu)
  have hbc : IsPreconnected (Icc s s' ×ˢ Ioi (0 : ℝ)) := isPreconnected_Icc.prod isPreconnected_Ioi
  have c1 : ContinuousOn (fun p : ℝ × ℝ => q (Rb c p.1 p.2)) (Icc s s' ×ˢ Ioi 0) :=
      b1.comp (X.cont.mono (prod_mono_left (subset_univ _))) fun p hp => m1 _ hp.1 _ hp.2
  have c2 : ContinuousOn (fun p : ℝ × ℝ => Rb c (p.1 / 2) (p.2 / 2)) (Icc s s' ×ˢ Ioi 0) :=
      X.cont.comp (f := fun p : ℝ × ℝ => (p.1 / 2, p.2 / 2)) (by fun_prop) fun p hp => ⟨mem_univ
      _, half_pos (mem_Ioi.1 hp.2)⟩
  have c3 : ∀ p ∈ Icc s s' ×ˢ Ioi (0 : ℝ), q (Rb c p.1 p.2) = Rb c (p.1 / 2) (p.2 / 2)
      ∨ q (Rb c p.1 p.2) = -Rb c (p.1 / 2) (p.2 / 2) := fun p hp => by
    refine Rg.f_sq.1 (?_ : f c _ = f c _)
    rw [b2, X.step _ _ (half_pos hp.2)]; congr 1 <;> ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ θ ∈ Icc s s', ∀ u, 0 < u → q (Rb c θ u) = Rb c ((θ + m) / 2) (u / 2)
      := by
    have h3 := hbc.eq_or_eq_neg_of_sq_eq c1 c2 (fun p hp => by rcases c3 p hp with h | h <;> simp
        only [Pi.pow_apply, h, neg_sq]) fun {p} hp h => X.esc (p.1 / 2 + 1 / 2) (p.2 / 2)
        (half_pos hp.2) (by
      rw [X.neg _ _ (half_pos hp.2), h, neg_zero]; exact zero_fill hc)
    rcases h3 with h | h
    · exact ⟨0, fun θ hθ u hu => by have := h (show (θ, u)
      ∈ Icc s s' ×ˢ Ioi (0 : ℝ) from ⟨hθ, hu⟩); simpa using this⟩
    · exact ⟨1, fun θ hθ u hu => by
        have := h (show (θ, u) ∈ Icc s s' ×ˢ Ioi (0 : ℝ) from ⟨hθ, hu⟩)
        simp only [Pi.neg_apply] at this
        rw [this, ← X.neg _ _ (half_pos hu)]; congr 1; push_cast; ring⟩
  -- landing
  have hland : ∀ θ ∈ Icc s s', Ld (Rb c) θ x → (∀ u, 0 < u → Rb c θ u ∈ F) → Ld (Rb c) ((θ + m)
      / 2) (q x) := fun θ hθ hl hF' => by
    have hxF : x ∈ V ∪ F := Or.inr (Or.inl (Or.inl rfl))
    have h3 : Tendsto (fun u : ℝ => Rb c θ (2 * u)) (𝓝[>] 0) (𝓝[V ∪ F] x) := by
      have h4 : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_const_mul (2 : ℝ)).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos two_pos (mem_Ioi.1 hu)
      exact tendsto_nhdsWithin_iff.2 ⟨hl.comp h4,
        by filter_upwards [self_mem_nhdsWithin]
        with u hu using Or.inr (hF' _ (mul_pos two_pos (mem_Ioi.1 hu)))⟩
    refine ((b1 x hxF).tendsto.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Function.comp, hm θ hθ _ (mul_pos two_pos (mem_Ioi.1 hu))]; congr 1; ring
  have k1 := hland s ⟨le_rfl, h0.le⟩ l fun u hu => Or.inl (Or.inr ⟨u, hu, rfl⟩)
  have k2 := hland s' ⟨h0.le, le_rfl⟩ l' fun u hu => Or.inr (Or.inr ⟨u, hu, rfl⟩)
  have hx₁ : q x ∈ fill c := Gr.fill_back (by rw [b2]; exact hx)
  have g0 : (s + m) / 2 < (s' + m) / 2 := by linarith
  have g1 : (s' + m) / 2 < (s + m) / 2 + 1 := by linarith
  set mid := (s + s') / 2 with hmid
  have hmi : mid ∈ Ioo s s' := ⟨by rw [hmid]; linarith, by rw [hmid]; linarith⟩
  have hmm : (mid + m) / 2 ∈ Ioo ((s + m) / 2) ((s' + m) / 2) := ⟨by linarith [hmi.1],
      by linarith [hmi.2]⟩
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVF : ∀ v ∈ V, v ∉ F := fun v hv => connectedComponentIn_subset _ _ hv
  -- the rays at `q x` go to `F`
  have hray : ∀ {θ w y}, f c y = x → w ∈ ry (Rb c) y θ → f c w ∈ ry (Rb c) x (2 * θ) :=
      fun {θ w y} hy h => by
    have := X.map_ry (y := y) 1 h
    simpa [hy] using this
  have e1 : ry (Rb c) x (2 * ((s + m) / 2)) = ry (Rb c) x s := by rw [show 2 * ((s + m) / 2) =
      s + m by ring, X.ry_add]
  have e2 : ry (Rb c) x (2 * ((s' + m) / 2)) = ry (Rb c) x s' := by rw [show 2 * ((s' + m) / 2) =
      s' + m by ring, X.ry_add]
  refine ⟨q x, b2 x, m, k1, k2, ?_, ?_⟩
  · -- `q V` is in the sector
    refine comp_sub (X.avoid hx₁ g1 hmm one_pos |> fun h => by rwa [show (mid + m) / 2 = ((s + m)
        / 2 + (s' + m) / 2) / 2 by rw [hmid]; ring] at h) (hVc.image q (b1.mono
        subset_union_left)) ?_
      ⟨Rb c mid 2, X.mem_sec hx h0 h1 hmi two_pos, rfl⟩
        (by rw [hm mid ⟨hmi.1.le, hmi.2.le⟩ 2 two_pos]; exact
        X.mem_sec hx₁ g0 g1 hmm (by norm_num)) ⟨f c z, hz, b3⟩
    rintro _ ⟨v, hv, rfl⟩ h
    refine hVF v hv ?_
    rw [← b2 v]
    exact h.imp (fun h => e1 ▸ hray (b2 x) h) fun h => e2 ▸ hray (b2 x) h
  · -- the image of the sector does not meet `F`
    have hne : -q x ≠ q x := fun h => hq0 x hcx.symm (by
      have : (2 : ℂ) * q x = 0 := by linear_combination -h
      simpa using this)
    have hx₂ : -q x ∈ fill c := X.nK _ hx₁
    set V₁ := Sec (Rb c) (q x) ((s + m) / 2) ((s' + m) / 2) with hV₁
    have n1 := X.ld_neg k1; have n2 := X.ld_neg k2
    -- the pair of rays at `-q x`
    have hdis : Disjoint (ry (Rb c) (-q x) ((s + m) / 2 + 1 / 2) ∪ ry (Rb c) (-q x) ((s' + m)
        / 2 + 1 / 2)) V₁ := by
      refine disjoint_left.2 fun w hw hw' => ?_
      have h3 : ry (Rb c) (-q x) ((s + m) / 2 + 1 / 2) ∪ ry (Rb c) (-q x) ((s' + m) / 2 + 1 / 2)
          ⊆ V₁ := by
        refine comp_sub (X.avoid hx₁ g1 hmm one_pos |> fun h => by rwa [show (mid + m) / 2 =
            ((s + m) / 2 + (s' + m) / 2) / 2 by rw [hmid]; ring] at h) (X.pair_conn n1 n2) ?_ hw hw'
        rintro v (hv | hv) (h | h)
        exacts [disjoint_left.1 (X.ry_disj hx₂ hx₁ n1 k1 hne) hv h, disjoint_left.1 (X.ry_disj hx₂
            hx₁ n1 k2 hne) hv h, disjoint_left.1 (X.ry_disj hx₂ hx₁ n2 k1 hne) hv h,
            disjoint_left.1 (X.ry_disj hx₂ hx₁ n2 k2 hne) hv h]
      obtain ⟨k, k3, k4⟩ := X.angle_sec hJ hx₁ g0 g1 k1 k2 one_pos (h3 (Or.inl (Or.inr ⟨1,
          mem_Ioi.2 one_pos, rfl⟩)))
      have h4 : (-1 : ℝ) < k := by linarith
      have h5 : (k : ℝ) < 0 := by linarith
      have h4 : (-1 : ℤ) < k := by exact_mod_cast h4
      have h5 : k < 0 := by exact_mod_cast h5
      omega
    have hm2 : Rb c ((mid + m) / 2) 1 ∈ V₁ := X.mem_sec hx₁ g0 g1 hmm one_pos
    have him : f c (Rb c ((mid + m) / 2) 1) ∈ V := by
      rw [X.step _ _ one_pos, show 2 * ((mid + m) / 2) = mid + m by ring, X.add _ _ (by norm_num)]
      exact X.mem_sec hx h0 h1 hmi (by norm_num)
    have hfc : Continuous (f c) := (Pseudo.f_iter_diff c 1).continuous
    have hsub : f c '' V₁ ⊆ V := by
      refine comp_sub (X.avoid hx h1 hmi one_pos) (isPreconnected_connectedComponentIn.image _
          hfc.continuousOn) ?_ (mem_image_of_mem _ hm2) him
      rintro _ ⟨w, hw, rfl⟩ h
      -- `w` is on a ray at `q x` or at `-q x`
      have fin : ∀ θ, (θ = (s + m) / 2 ∨ θ = (s' + m) / 2) → f c w ∈ ry (Rb c) x (2 * θ)
          → False := fun θ hθ h => by
        rcases h with h | ⟨u, hu', h⟩
        · rcases Rg.f_sq.1 ((h : f c w = x).trans (b2 x).symm) with rfl | rfl
          · exact connectedComponentIn_subset _ _ hw (Or.inl (Or.inl rfl))
          · exact disjoint_left.1 hdis (Or.inl (Or.inl rfl)) hw
        · have hu : 0 < u := hu'
          have h3 : f c w = f c (Rb c θ (u / 2)) :=
            by rw [X.step _ _ (half_pos hu), ← h]; congr 1; ring
          rcases Rg.f_sq.1 h3 with rfl | rfl
          · refine connectedComponentIn_subset _ _ hw ?_
            rcases hθ with rfl | rfl
            exacts [Or.inl (Or.inr ⟨_, mem_Ioi.2 (half_pos hu), rfl⟩), Or.inr (Or.inr ⟨_,
                mem_Ioi.2 (half_pos hu), rfl⟩)]
          · refine disjoint_left.1 hdis ?_ hw
            rcases hθ with rfl | rfl
            exacts [Or.inl (Or.inr ⟨_, mem_Ioi.2 (half_pos hu), X.neg _ _ (half_pos hu)⟩),
                Or.inr (Or.inr ⟨_, mem_Ioi.2 (half_pos hu), X.neg _ _ (half_pos hu)⟩)]
      rcases h with h | h
      exacts [fin _ (Or.inl rfl) (by rwa [e1]), fin _ (Or.inr rfl) (by rwa [e2])]
    exact fun w hw => hsub (mem_image_of_mem _ hw)

end MLC.Wv
