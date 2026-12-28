/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzD
public import LeanPool.MandelbrotLocalConnectivity.StrI
public import LeanPool.MandelbrotLocalConnectivity.LevA

/-! # A periodic critical nest gives a renormalization

Paper proof: `notes-review/Yoccoz-proof.md`, section 5.
* `sc_pre`: the preimage under `f_b` of a simply connected domain that contains `b` is simply
  connected;
* `interp`: **interpolation**: from `closure (T^j V₀) ⊆ V₀`, `T X = V₁ ∩ g⁻¹ X`, to a simply
  connected `V` with `closure (T V) ⊆ V`;
* `Pz.{img_iter, inj_iter, pre_crit}`: iterates on pieces;
* `perRen : PerRen`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-! ### Topology -/

lemma sc_pre {b : ℂ} {D : Set ℂ} (ho : IsOpen D) (hs : IsSimplyConnected D) (hne : D ≠ univ)
    (hb : b ∈ D) : IsSimplyConnected (f b ⁻¹' D) :=
  by
  obtain ⟨χ, hχ⟩ := riem hyps.riem ho hs hne hb
  obtain ⟨ψ, M⟩ := LitRen.Mod.first hχ
  exact simply_unif M.src

/-- simply connected domains between a compact set and a simply connected domain -/
lemma chain {V₀ K : Set ℂ} (ho : IsOpen V₀) (hs : IsSimplyConnected V₀) (hne : V₀ ≠ univ)
    {a : ℂ} (ha : a ∈ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀) :
    ∃ O : ℕ → Set ℂ,
      K ⊆ O 0 ∧
        ∀ i,
          IsOpen (O i) ∧ IsSimplyConnected (O i) ∧ O i ⊆ V₀ ∧ closure (O i) ⊆ O (i + 1) :=
  by
  obtain ⟨φ, hφ⟩ := riem hyps.riem ho hs hne ha
  obtain ⟨χ, h1, h2, h3, h4⟩ := hφ.exists_inv
  have hKc : IsCompact (χ '' K) := hK.image_of_continuousOn (h1.continuousOn.mono hKV)
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ χ '' K ⊆ ball 0 r :=
    by
    obtain ⟨r, hr, hr'⟩ :=
      exists_pos_lt_subset_ball one_pos hKc.isClosed
        (show χ '' K ⊆ ball 0 1 by rintro _ ⟨x, hx, rfl⟩; exact h2 (hKV hx))
    exact ⟨r, hr.1, hr.2, hr'⟩
  have hd : ∀ i : ℕ, (1 - r) / (i + 1) ≤ 1 - r := fun i =>
    div_le_self (by linarith) (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith)
  have hd' : ∀ i : ℕ, 0 < (1 - r) / (i + 1) := fun i =>
    div_pos (by linarith) (by positivity)
  set s : ℕ → ℝ := fun i => 1 - (1 - r) / (i + 1) with hsd
  have s1 : ∀ i, s i < 1 := fun i => by have := hd' i; simp only [hsd]; linarith
  have s0 : ∀ i, 0 < s i := fun i => by have := hd i; simp only [hsd]; linarith
  have s2 : ∀ i, s i < s (i + 1) := fun i =>
    by
    simp only [hsd]; push_cast
    have : (1 - r) / ((i : ℝ) + 1 + 1) < (1 - r) / (i + 1) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
    linarith
  have hsub : ∀ i, ball (0 : ℂ) (s i) ⊆ ball 0 1 := fun i => ball_subset_ball (s1 i).le
  refine
    ⟨fun i => φ '' ball 0 (s i), fun x hx => ⟨χ x, ?_, h4 x (hKV hx)⟩, fun i =>
      ⟨?_, ?_, ?_, ?_⟩⟩
  · have : s 0 = r := by simp [hsd]
    rw [this]; exact hr (mem_image_of_mem _ hx)
  · have : φ '' ball 0 (s i) = V₀ ∩ χ ⁻¹' ball 0 (s i) :=
      by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩
        exact
          ⟨hφ.image ▸ mem_image_of_mem _ (hsub i ht), by
            rw [mem_preimage, h3 t (hsub i ht)]; exact ht⟩
      · rintro ⟨hx, hx'⟩; exact ⟨χ x, hx', h4 x hx⟩
    change IsOpen (φ '' ball 0 (s i)); rw [this];
    exact h1.continuousOn.isOpen_inter_preimage ho isOpen_ball
  · refine
      Lev.sc_img ((convex_ball (0 : ℂ) (s i)).isSimplyConnected ⟨0, mem_ball_self (s0 i)⟩)
        (hφ.diff.continuousOn.mono (hsub i)) (h1.continuousOn.mono ?_) fun z hz =>
        h3 z (hsub i hz)
    rintro _ ⟨t, ht, rfl⟩; exact hφ.image ▸ mem_image_of_mem _ (hsub i ht)
  · rintro _ ⟨t, ht, rfl⟩; exact hφ.image ▸ mem_image_of_mem _ (hsub i ht)
  · have hc : IsCompact (φ '' closedBall 0 (s i)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hφ.diff.continuousOn.mono (closedBall_subset_ball (s1 i)))
    exact
      (closure_minimal (image_mono ball_subset_closedBall) hc.isClosed).trans
        (image_mono (closedBall_subset_ball (s2 i)))

lemma comp_comp {A B : Set ℂ} {x : ℂ} (hx : x ∈ A ∩ B) :
    connectedComponentIn (connectedComponentIn A x ∩ B) x =
      connectedComponentIn (A ∩ B) x :=
  by
  refine
    Subset.antisymm
      (connectedComponentIn_mono _
        (inter_subset_inter_left _ (connectedComponentIn_subset _ _)))
      ?_
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
      (subset_inter ?_ ((connectedComponentIn_subset _ _).trans inter_subset_right))
  exact connectedComponentIn_mono _ inter_subset_left

/-- the components of finite intersections -/
lemma sc_fin {S : ℕ → Set ℂ} {x : ℂ} (n : ℕ)
    (h : ∀ i < n, IsOpen (S i) ∧ IsSimplyConnected (S i) ∧ x ∈ S i) :
    IsSimplyConnected (connectedComponentIn (⋂ i < n, S i) x) := by
  induction n with
  | zero =>
    simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using
      PlaneArcs.simply_univC
  | succ n
    ih =>
    have e : ⋂ i < n + 1, S i = (⋂ i < n, S i) ∩ S n :=
      by
      ext y; simp only [mem_iInter, mem_inter_iff, Nat.lt_succ_iff_lt_or_eq]
      exact
        ⟨fun h => ⟨fun i hi => h i (Or.inl hi), h n (Or.inr rfl)⟩, fun h i hi =>
          hi.elim (h.1 i) fun e => e ▸ h.2⟩
    have ho : IsOpen (⋂ i < n, S i) :=
      (finite_lt_nat n).isOpen_biInter fun i hi => (h i (by simp at hi; omega)).1
    have hx : x ∈ ⋂ i < n, S i := mem_iInter₂.2 fun i hi => (h i (by omega)).2.2
    obtain ⟨a1, a2, a3⟩ := h n (by omega)
    rw [e, ← comp_comp ⟨hx, a3⟩]
    exact
      McL.sc_comp_inter ho.connectedComponentIn a1 (ih fun i hi => h i (by omega)) a2
        ⟨mem_connectedComponentIn hx, a3⟩

/-- **Interpolation** -/
theorem interp {V₀ V₁ A : Set ℂ} {g : ℂ → ℂ} (hg : Continuous g) (o0 : IsOpen V₀)
    (s0 : IsSimplyConnected V₀) (n0 : V₀ ≠ univ) (o1 : IsOpen V₁) (h10 : V₁ ⊆ V₀)
    (hcl : ∀ x ∈ closure V₁, g x ∈ V₀ → x ∈ V₁) (hsc : ∀ X ⊆ V₀, IsOpen X → IsSimplyConnected X →
        g 0 ∈ X → IsSimplyConnected (V₁ ∩ g ⁻¹' X))
    {j : ℕ} (hj : 0 < j) (hj' : closure ((fun X => V₁ ∩ g ⁻¹' X)^[j] V₀) ⊆ V₀) (hjc : IsCompact
        (closure ((fun X => V₁ ∩ g ⁻¹' X)^[j] V₀)))
    (hA : IsPreconnected A) (h0 : (0 : ℂ) ∈ A) (hg0 : g 0 ∈ A) (hAT : ∀ i, i ≤ 2 * j → A ⊆ (fun X
        => V₁ ∩ g ⁻¹' X)^[i] V₀) :
    ∃ V, IsOpen V ∧ IsSimplyConnected V ∧ V ⊆ V₀ ∧ A ⊆ V ∧ closure (V₁ ∩ g ⁻¹' V) ⊆ V := by
  set T : Set ℂ → Set ℂ := fun X => V₁ ∩ g ⁻¹' X with hT
  have hmono : Monotone T := fun X Y h => inter_subset_inter_right _ (preimage_mono h)
  have hTo : ∀ X, IsOpen X → IsOpen (T X) := fun X h => o1.inter (h.preimage hg)
  have hTV : ∀ i X, X ⊆ V₀ → T^[i] X ⊆ V₀ := fun i X hX => by
    cases i with
    | zero => exact hX
    | succ i => rw [Function.iterate_succ_apply']; exact inter_subset_left.trans h10
  obtain ⟨O, hO0, hO⟩ := chain o0 s0 n0 (hAT 0 (by omega) h0) hjc hj'
  -- the sets `T^i O_i`
  have hAS : ∀ i ≤ j, ∀ k, A ⊆ T^[i] (O k) := fun i hi k => by
    have h1 : T^[j] V₀ ⊆ O k := by
      refine subset_closure.trans (hO0.trans ?_)
      induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (subset_closure.trans (hO k).2.2.2)
    refine Subset.trans ?_ (hmono.iterate i h1)
    rw [← Function.iterate_add_apply]; exact hAT _ (by omega)
  have hS : ∀ i ≤ j, ∀ k, IsOpen (T^[i] (O k)) ∧ IsSimplyConnected (T^[i] (O k)) := fun i => by
    induction i with
    | zero => exact fun _ k => ⟨(hO k).1, (hO k).2.1⟩
    | succ i ih =>
      intro hi k
      obtain ⟨a1, a2⟩ := ih (by omega) k
      rw [Function.iterate_succ_apply']
      exact ⟨hTo _ a1, hsc _ (hTV i _ (hO k).2.2.1) a1 a2 (hAS i (by omega) k hg0)⟩
  set S : ℕ → Set ℂ := fun i => T^[i] (O i) with hSd
  have hcT : ∀ X Y, closure X ⊆ Y → Y ⊆ V₀ → closure (T X) ⊆ T Y := fun X Y h1 h2 x hx => by
    have h3 : g x ∈ closure X := by
      have : closure (T X) ⊆ g ⁻¹' closure X := closure_minimal (inter_subset_right.trans
          (preimage_mono subset_closure)) (isClosed_closure.preimage hg)
      exact this hx
    exact ⟨hcl x (closure_mono inter_subset_left hx) (h2 (h1 h3)), h1 h3⟩
  have hcI : ∀ i X Y, closure X ⊆ Y → Y ⊆ V₀ → closure (T^[i] X) ⊆ T^[i] Y := fun i => by
    induction i with
    | zero => exact fun X Y h _ => h
    | succ i ih =>
      intro X Y h1 h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hcT _ _ (ih X Y h1 h2) (hTV i Y h2)
  set D : Set ℂ := ⋂ i < j, S i with hD
  have hAD : A ⊆ D := fun x hx => mem_iInter₂.2 fun i hi => hAS i hi.le i hx
  have hDo : IsOpen D := (finite_lt_nat j).isOpen_biInter fun i hi => (hS i (le_of_lt hi) i).1
  set V := connectedComponentIn D 0 with hV
  have hVD : V ⊆ D := connectedComponentIn_subset _ _
  have hVi : ∀ i < j, V ⊆ S i := fun i hi x hx => mem_iInter₂.1 (hVD hx) i hi
  have hAV : A ⊆ V := hA.subset_connectedComponentIn h0 hAD
  have hV0 : V ⊆ V₀ := (hVi 0 hj).trans (hO 0).2.2.1
  have hVs : IsSimplyConnected V := sc_fin j fun i hi => ⟨(hS i hi.le i).1, (hS i hi.le i).2,
      hAS i hi.le i h0⟩
  have hTVs := hsc V hV0 hDo.connectedComponentIn hVs (hAV hg0)
  refine ⟨V, hDo.connectedComponentIn, hVs, hV0, hAV, ?_⟩
  have h01 : (0 : ℂ) ∈ V₁ := (hAT 1 (by omega) h0).1
  refine hTVs.isPathConnected.isConnected.isPreconnected.closure.subset_connectedComponentIn
      (subset_closure ⟨h01, hAV hg0⟩) fun x hx => mem_iInter₂.2 fun i hi => ?_
  change x ∈ closure (T V) at hx
  cases i with
  | zero =>
    have h1 : T V ⊆ T^[j] V₀ := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      exact hmono ((hVi k (by omega)).trans (hmono.iterate k (hO k).2.2.1))
    exact hO0 (closure_mono h1 hx)
  | succ i =>
    have h1 : T V ⊆ T^[i + 1] (O i) := by rw [Function.iterate_succ_apply']; exact hmono (hVi i
        (by omega))
    exact hcI (i + 1) _ _ (hO i).2.2.2 (hO (i + 1)).2.2.1 (closure_mono h1 hx)

/-- the preimage of a simply connected set under an injective holomorphic function -/
lemma sc_inj {Y X : Set ℂ} {F : ℂ → ℂ} (ho : IsOpen Y) (hs : IsSimplyConnected Y)
    (hne : Y ≠ univ) (hF : DifferentiableOn ℂ F Y) (hi : InjOn F Y)
    (hX : IsSimplyConnected X) (hXY : X ⊆ F '' Y) : IsSimplyConnected (Y ∩ F ⁻¹' X) :=
  by
  obtain ⟨a, ha⟩ := hs.isPathConnected.nonempty
  obtain ⟨φ, hφ⟩ := riem hyps.riem ho hs hne ha
  have hm : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ Y := fun t ht => hφ.image ▸ mem_image_of_mem _ ht
  have h1 : Unif (fun t => F (φ t)) (F '' Y) (F (φ 0)) :=
    ⟨hF.comp hφ.diff hm, fun s hs t ht e => hφ.inj hs ht (hi (hm s hs) (hm t ht) e), by
      rw [← hφ.image, image_image], rfl⟩
  obtain ⟨χ, k1, k2, k3, k4⟩ := h1.exists_inv
  have e : Y ∩ F ⁻¹' X = (fun x => φ (χ x)) '' X :=
    by
    ext y; constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨F y, hy', hi (hm _ (k2 (hXY hy'))) hy (k4 _ (hXY hy'))⟩
    · rintro ⟨x, hx, rfl⟩;
      exact ⟨hm _ (k2 (hXY hx)), by rw [mem_preimage]; exact (k4 _ (hXY hx)).symm ▸ hx⟩
  rw [e]
  refine
    Lev.sc_img (ψ := F) hX
      (hφ.diff.continuousOn.comp (k1.continuousOn.mono hXY) fun x hx => k2 (hXY hx))
      (hF.continuousOn.mono ?_) fun x hx => k4 _ (hXY hx)
  rintro _ ⟨x, hx, rfl⟩; exact hm _ (k2 (hXY hx))

/-! ### Iterates on pieces -/

variable {Θ : Finset ℝ} {c α : ℂ} {n : ℕ}

namespace Pz
variable (Z : Pz Θ c α)
include Z
variable {x : ℂ}

lemma orb_off (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (i n : ℕ) : (f c)^[i] x ∉ G Θ n c := by
  rw [Z.G_K (Prim.fill_iter hx i), ← Function.iterate_add_apply]; exact ho _

/-- **`f^i` maps pieces onto pieces** -/
theorem img_iter (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (i n : ℕ) :
    (f c)^[i] '' P Θ (n + i) c x = P Θ n c ((f c)^[i] x) := by
  induction i generalizing x with
  | zero => simp
  | succ i
    ih =>
    rw [Function.iterate_succ, image_comp, ← Nat.add_assoc,
      Z.P_image hx (Z.orb_off hx ho 0 _)]
    exact
      ih (by simpa using Prim.fill_iter hx 1) fun n => by
        rw [← Function.iterate_succ_apply]; exact ho _

theorem inj_iter (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (i n : ℕ)
    (h : ∀ j < i, (0 : ℂ) ∉ P Θ (n + (i - j)) c ((f c)^[j] x)) :
    InjOn (f c)^[i] (P Θ (n + i) c x) := by
  induction i generalizing x with
  | zero => exact injOn_id _
  | succ i ih =>
    rw [Function.iterate_succ]
    refine
      (ih (x := f c x) (by simpa using Prim.fill_iter hx 1)
            (fun n => by rw [← Function.iterate_succ_apply]; exact ho _) fun j hj =>
            ?_).comp
        (Z.P_inj hx (Z.orb_off hx ho 0 _) (h 0 (by omega))) ?_
    · have := h (j + 1) (by omega)
      rwa [Nat.add_sub_add_right, Function.iterate_succ_apply] at this
    · rw [mapsTo_iff_image_subset]; exact (Z.P_image hx (Z.orb_off hx ho 0 _)).le

omit Z in
lemma P_symm {y : ℂ} (hx : x ∈ P Θ n c x) (h : y ∈ P Θ n c x) : x ∈ P Θ n c y := by
  rw [P_same h]; exact hx

lemma zero_fill : (0 : ℂ) ∈ fill c := Z.hc

/-- the critical piece is the full preimage of the critical value piece -/
theorem pre_crit (ho : ∀ n, (f c)^[n] 0 ≠ α) (n : ℕ) :
    f c ⁻¹' P Θ n c c = P Θ (n + 1) c 0 :=
  by
  have h0 := Z.orb_off Z.zero_fill ho 0 (n + 1)
  have hi := Z.P_image Z.zero_fill h0
  have e : f c 0 = c := by simp [f]
  rw [e] at hi
  refine
    Subset.antisymm (fun w hw => ?_) fun w hw => by
      rw [mem_preimage, ← hi]
      exact mem_image_of_mem _ hw
  rw [mem_preimage, ← hi] at hw
  obtain ⟨u, hu, hu'⟩ := hw
  rcases f_pm hu' with h | h
  · exact h ▸ hu
  · have h1 : Neg.neg '' P Θ (n + 1) c 0 ⊆ P Θ (n + 1) c 0 :=
      by
      refine
        (isPreconnected_connectedComponentIn.image _
              continuous_neg.continuousOn).subset_connectedComponentIn
          ⟨0, P_mem h0, neg_zero⟩ ?_
      rintro _ ⟨v, hv, rfl⟩ h2
      refine connectedComponentIn_subset _ _ hv ?_
      have : f c (-v) = f c v := by simp [f]
      change (f c)^[n + 1] v ∈ G0 Θ c
      rw [Function.iterate_succ_apply, ← this, ← Function.iterate_succ_apply]; exact h2
    exact h1 ⟨u, hu, by rw [h, neg_neg]⟩

/-- a nest that does not end at an iterated preimage of `α` is compactly nested -/
theorem nest_close (hx : x ∈ fill c)
    (h : ∀ z s, (f c)^[s] z = α → ∃ n, z ∉ closure (P Θ n c x)) (m : ℕ) :
    ∃ N, closure (P Θ N c x) ⊆ P Θ m c x :=
  by
  have ha : ∀ {a b : ℕ}, a ≤ b → closure (P Θ b c x) ⊆ closure (P Θ a c x) := fun h =>
    closure_mono (Z.P_anti hx h)
  refine
    exists_subset_nhds_of_isCompact' (V := fun n => closure (P Θ n c x))
      (Antitone.directed_ge fun a b h => ha h) (fun n => (Z.P_bdd hx).isCompact_closure)
      (fun n => isClosed_closure) ((Z.P_open).mem_nhdsSet.2 fun w hw => ?_)
  rw [mem_iInter] at hw
  have hgr : ∀ n, Gr c w ≤ (1 / 2) ^ n := fun n =>
    closure_minimal (fun v hv => (Z.P_gr hx hv).le) (isClosed_le Z.dyn.gc continuous_const)
      (hw n)
  have hw0 : w ∈ fill c := by
    by_contra h1
    exact
      absurd
        (ge_of_tendsto'
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1))
          hgr)
        (not_le.2 (Gr_pos h1))
  by_contra h1
  obtain ⟨k, hk⟩ := h w m ((Z.G_K hw0).1 (Z.P_clos (hw m) h1))
  exact hk (hw k)

/-- `f^i` maps the closure of a piece into the closure of the image piece -/
lemma clos_iter (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (i n : ℕ) :
    MapsTo (f c)^[i] (closure (P Θ (n + i) c x)) (closure (P Θ n c ((f c)^[i] x))) :=
  by
  rw [← Z.img_iter hx ho i n]
  exact fun w hw =>
    image_closure_subset_closure_image ((f_cont c).iterate i) (mem_image_of_mem _ hw)

omit Z in
lemma G_add {m k : ℕ} : x ∈ G Θ (m + k) c ↔ (f c)^[k] x ∈ G Θ m c := by
  change (f c)^[m + k] x ∈ G0 Θ c ↔ (f c)^[m] ((f c)^[k] x) ∈ G0 Θ c
  rw [Function.iterate_add_apply]

omit Z in
lemma w_succ (i : ℕ) : (f c)^[i] c = (f c)^[i + 1] 0 := by
  rw [Function.iterate_succ_apply]; simp [f]

/--
**the primitive case**: the return map of a periodic critical nest is quadratic-like, and its
small Julia sets are disjoint
-/
theorem prim_ren (ho : ∀ n, (f c)^[n] 0 ≠ α)
    (hE : ∀ z s, (f c)^[s] z = α → ∃ n, z ∉ closure (P Θ n c 0)) {q : ℕ} (hq : 0 < q)
    (hper : ∀ n, (f c)^[q] 0 ∈ P Θ n c 0)
    (hmin : ∀ i, 0 < i → i < q → ∃ n, (f c)^[i] 0 ∉ P Θ n c 0) : Renorm c q :=
  by
  have h0 := Z.zero_fill
  have hw : ∀ i, (f c)^[i] 0 ∈ fill c := fun i => Prim.fill_iter h0 i
  have hzz : ∀ n, (0 : ℂ) ∈ P Θ n c 0 := fun n => P_mem (Z.orb_off h0 ho 0 n)
  have hN : ∀ k n, (f c)^[q * k] 0 ∈ P Θ n c 0 := fun k => by
    induction k with
    | zero => exact hzz
    | succ k ih =>
      intro n
      have h1 := Z.img_iter h0 ho (q * k) n
      rw [P_same (ih n)] at h1
      rw [← h1, Nat.mul_succ, Function.iterate_add_apply]
      exact mem_image_of_mem _ (hper _)
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, 0 < i → i < q → (f c)^[i] 0 ∉ P Θ m c 0 :=
    by
    have : ∀ᶠ m in atTop, ∀ i ∈ {i | i < q}, 0 < i → (f c)^[i] 0 ∉ P Θ m c 0 :=
      by
      refine (eventually_all_finite (finite_lt_nat q)).2 fun i hi => ?_
      by_cases h : 0 < i
      · obtain ⟨n, hn⟩ := hmin i h hi
        filter_upwards [eventually_ge_atTop n] with m hm _ h' using hn (Z.P_anti h0 hm h')
      · exact Eventually.of_forall fun m h' => (h h').elim
    obtain ⟨m, hm⟩ := this.exists
    exact ⟨m, fun i h1 h2 => hm i h2 h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  set g := (f c)^[r + 1] with hg
  have hgf : ∀ x, g x = (f c)^[r] (f c x) := fun x => Function.iterate_succ_apply _ _ _
  have hgc : Continuous g := (f_cont c).iterate _
  set V : ℕ → Set ℂ := fun k => P Θ (m + (r + 1) * k) c 0 with hV
  set Y := P Θ (m + r) c c with hY
  have hcf : c ∈ fill c := by simpa [f] using hw 1
  have hoc : ∀ n, (f c)^[n] c ≠ α := fun n => by rw [w_succ]; exact ho _
  have hYs : IsSimplyConnected Y := Z.P_sc hcf (Z.orb_off hcf hoc 0 _)
  have hYn : Y ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ Z.P_bdd hcf)
  have hpre : ∀ k, f c ⁻¹' P Θ (m + (r + 1) * k + r) c c = V (k + 1) := fun k => by
    rw [Z.pre_crit ho]; change P _ _ _ _ = P _ _ _ _; congr 1; ring
  have hinj : InjOn (f c)^[r] Y :=
    Z.inj_iter hcf hoc r m fun j hj h =>
      by
      rw [w_succ] at h
      exact
        hm (j + 1) (by omega) (by omega)
          (Z.P_anti h0 (Nat.le_add_right _ _) (P_symm (P_mem (Z.orb_off h0 ho _ _)) h))
  have himg : ∀ k, (f c)^[r] '' P Θ (m + (r + 1) * k + r) c c = V k := fun k => by
    rw [Z.img_iter hcf hoc, w_succ]; exact P_same (hper _)
  have himg0 : (f c)^[r] '' Y = V 0 := himg 0
  have hT : ∀ X ⊆ V 0, V 1 ∩ g ⁻¹' X = f c ⁻¹' (Y ∩ (f c)^[r] ⁻¹' X) := fun X _ =>
    by
    rw [← hpre 0]; ext x
    simp only [mem_inter_iff, mem_preimage, hgf]; rfl
  have hVa : ∀ {a b : ℕ}, a ≤ b → V b ⊆ V a := fun h =>
    Z.P_anti h0 (by have := Nat.mul_le_mul_left (r + 1) h; omega)
  have hVk : ∀ k, V 1 ∩ g ⁻¹' V k = V (k + 1) := fun k =>
    by
    rw [hT _ (hVa (Nat.zero_le _)), ← hpre k]
    congr 1
    have hs : P Θ (m + (r + 1) * k + r) c c ⊆ Y := Z.P_anti hcf (by omega)
    refine
      Subset.antisymm ?_ fun y hy =>
        ⟨hs hy, by rw [mem_preimage, ← himg k]; exact mem_image_of_mem _ hy⟩
    rintro y ⟨hy, hy'⟩
    rw [mem_preimage, ← himg k] at hy'
    obtain ⟨u, hu, hu'⟩ := hy'
    exact hinj (hs hu) hy hu' ▸ hu
  have hTk : ∀ i, (fun X => V 1 ∩ g ⁻¹' X)^[i] (V 0) = V i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; exact hVk i
  obtain ⟨N, hNc⟩ := Z.nest_close h0 hE m
  have hjV : closure (V (N + 1)) ⊆ V 0 :=
    (closure_mono (Z.P_anti h0 (by nlinarith))).trans hNc
  have hsub : ∀ X ⊆ V 0, X ⊆ (f c)^[r] '' Y := fun X hX => by rw [himg0]; exact hX
  have hFd : DifferentiableOn ℂ (f c)^[r] Y := (Pseudo.f_iter_diff c r).differentiableOn
  have hsD :
    ∀ X ⊆ V 0,
      IsOpen X →
        IsSimplyConnected X →
          g 0 ∈ X →
            IsOpen (Y ∩ (f c)^[r] ⁻¹' X) ∧
              IsSimplyConnected (Y ∩ (f c)^[r] ⁻¹' X) ∧
                Y ∩ (f c)^[r] ⁻¹' X ≠ univ ∧ c ∈ Y ∩ (f c)^[r] ⁻¹' X :=
    fun X hX hXo hXs hX0 =>
    ⟨Z.P_open.inter (hXo.preimage ((f_cont c).iterate r)),
      sc_inj Z.P_open hYs hYn hFd hinj hXs (hsub X hX), fun h =>
      hYn (univ_subset_iff.1 (h ▸ inter_subset_left)), P_mem (Z.orb_off hcf hoc 0 _), by
      rw [mem_preimage, w_succ]; exact hX0⟩
  have hcl1 : ∀ x ∈ closure (V 1), g x ∈ V 0 → x ∈ V 1 := fun x hx hx' =>
    by
    by_contra h1
    have h2 : x ∈ G Θ (m + (r + 1) * 1) c := Z.P_clos hx h1
    rw [mul_one, G_add] at h2
    exact connectedComponentIn_subset _ _ hx' h2
  obtain ⟨W, w1, w2, w3, w4, w5⟩ :=
    interp (V₀ := V 0) (V₁ := V 1) (A := V (2 * (N + 1))) hgc Z.P_open
      (Z.P_sc h0 (Z.orb_off h0 ho 0 _))
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ Z.P_bdd h0)) Z.P_open (hVa zero_le_one)
      hcl1
      (fun X hX hXo hXs hX0 =>
        by
        obtain ⟨a1, a2, a3, a4⟩ := hsD X hX hXo hXs hX0
        rw [hT X hX]; exact sc_pre a1 a2 a3 a4)
      (Nat.succ_pos N) (by rw [hTk]; exact hjV)
      (by rw [hTk]; exact (Z.P_bdd h0).isCompact_closure)
      isPreconnected_connectedComponentIn (hzz _) (hper _)
      (fun i hi => by rw [hTk]; exact hVa hi)
  obtain ⟨a1, a2, a3, a4⟩ := hsD W w3 w1 w2 (w4 (hper _))
  obtain ⟨χ, hχ⟩ := riem hyps.riem a1 a2 a3 a4
  have eU := hT W w3
  have hbU : Bornology.IsBounded (V 1 ∩ g ⁻¹' W) := (Z.P_bdd h0).subset inter_subset_left
  have hQ : QL g (V 1 ∩ g ⁻¹' W) W :=
    by
    rw [eU] at w5 hbU ⊢
    refine
      ql_of_sq hχ (hFd.mono inter_subset_left) (hinj.mono inter_subset_left) ?_
        (fun z _ => hgf z) hbU.isCompact_closure w5
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hy; obtain ⟨x, hx, rfl⟩ := hsub W w3 hy; exact ⟨x, ⟨hx, hy⟩, rfl⟩
  set U := V 1 ∩ g ⁻¹' W with hU
  have hit : ∀ n, g^[n] 0 = (f c)^[(r + 1) * n] 0 := fun n => by
    rw [hg, ← Function.iterate_mul]
  have h0K : (0 : ℂ) ∈ Kf g U := fun n =>
    ⟨by rw [hit]; exact hN _ _, by rw [mem_preimage, ←
      Function.iterate_succ_apply' g, hit]; exact w4 (hN _ _)⟩
  have hK : IsConnected (Kf g U) :=
    ⟨⟨0, h0K⟩, McL.QE.conn hQ hgc (Pseudo.isOpenMap_iter c _) h0K⟩
  have hTop : TopQL c (r + 1) U W := topQL hQ
  obtain ⟨β, b1, b2, b3, -⟩ := hyps.one_point Str.strExists hq hTop hK
  have hKV : ∀ k, Kf g U ⊆ V k := fun k => by
    induction k with
    | zero => exact fun x hx => hVa zero_le_one (hx 0).1
    | succ k ih => exact fun x hx => by rw [← hVk]; exact ⟨(hx 0).1, ih (Kf_maps hx)⟩
  have hKn : ∀ n, Kf g U ⊆ P Θ n c 0 := fun n => (hKV n).trans (Z.P_anti h0 (by nlinarith))
  have h1q : 1 < r + 1 := by
    by_contra h1
    have hr : r = 0 := by omega
    subst hr
    obtain ⟨a, ha, b, hb, fa, fb, -, hab, -⟩ := QE.fix hQ (Pseudo.f_iter_diff c _)
    have hα : α ∉ U := fun h =>
      connectedComponentIn_subset _ _ (hVa zero_le_one h.1)
        ((Z.G_K Z.αK).2 (Function.iterate_fixed Z.fix _))
    have key : ∀ x ∈ U, g x = x → x = 1 - α := fun x hx hx' =>
      by
      have e1 : x ^ 2 + c = x := hx'
      have e2 : α ^ 2 + c = α := Z.fix
      have : (x - α) * (x - (1 - α)) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h ▸ hx) hα
      · exact sub_eq_zero.1 h
    have h2 := hab ((key a ha fa).trans (key b hb fb).symm)
    have hd : ∀ x, deriv (f c) x = 2 * x := fun x =>
      by
      have : HasDerivAt (f c) (2 * x) x :=
        by
        have h5 := (hasDerivAt_pow 2 x).add_const c
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h5; exact h5
      exact this.deriv
    have h3 : g = f c := by rw [hg]; exact Function.iterate_one _
    rw [h3, hd, key a ha fa] at h2
    have h4 := Z.rep
    rw [hd, show 2 * α = 1 by linear_combination -h2] at h4
    simp at h4
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := hTop
  refine
    ⟨h1q, U, W, β, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, hK, b1, b2, b3,
      fun i k hik hk z hz => ?_⟩
  exfalso
  obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩ := hz
  obtain ⟨n, hn⟩ := hmin (i + (r + 1 - k)) (by omega) (by omega)
  have hP : ∀ n, P Θ n c ((f c)^[i] 0) = P Θ n c ((f c)^[k] 0) := fun n =>
    by
    have e1 : (f c)^[i] u ∈ P Θ n c ((f c)^[i] 0) := by
      rw [← Z.img_iter h0 ho]
      exact mem_image_of_mem _ (hKn _ hu)
    have e2 : (f c)^[i] u ∈ P Θ n c ((f c)^[k] 0) := by
      rw [← huv, ← Z.img_iter h0 ho]
      exact mem_image_of_mem _ (hKn _ hv)
    rw [← P_same e1, P_same e2]
  have h5 :=
    Z.img_iter (hw i) (fun n => by rw [← Function.iterate_add_apply]; exact ho _)
      (r + 1 - k) n
  rw [hP] at h5
  have h6 :=
    Z.img_iter (hw k) (fun n => by rw [← Function.iterate_add_apply]; exact ho _)
      (r + 1 - k) n
  rw [h5, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show r + 1 - k + k = r + 1 by omega, P_same (hper n), Nat.add_comm] at h6
  exact hn (h6 ▸ P_mem (Z.orb_off h0 ho _ _))

/-- **the satellite case**: the critical nest is at an iterated preimage of `α` -/
theorem per_sat (ho : ∀ n, (f c)^[n] 0 ≠ α) {z : ℂ} {s : ℕ} (hz : (f c)^[s] z = α)
    (hE : ∀ n, z ∈ closure (P Θ n c 0)) {q : ℕ} (hq : 0 < q)
    (hper : ∀ n, (f c)^[q] 0 ∈ P Θ n c 0) : ∃ p, Renorm c p :=
  by
  have h0 := Z.zero_fill
  have hN : ∀ k n, (f c)^[q * k] 0 ∈ P Θ n c 0 := fun k => by
    induction k with
    | zero => exact fun n => P_mem (Z.orb_off h0 ho 0 n)
    | succ k ih =>
      intro n
      have h1 := Z.img_iter h0 ho (q * k) n
      rw [P_same (ih n)] at h1
      rw [← h1, Nat.mul_succ, Function.iterate_add_apply]
      exact mem_image_of_mem _ (hper _)
  refine Z.sat_ren fun k => ?_
  have h1 := Z.clos_iter h0 ho (q * s + 1) k (hE _)
  have h2 : (f c)^[q * s + 1] z = α :=
    by
    obtain ⟨i, hi⟩ : ∃ i, q * s + 1 = i + s :=
      ⟨q * s + 1 - s, by have := Nat.le_mul_of_pos_left s hq; omega⟩
    rw [hi, Function.iterate_add_apply, hz]; exact Function.iterate_fixed Z.fix _
  have h3 : (f c)^[q * s + 1] 0 ∈ P Θ k c c :=
    by
    have h4 := Z.P_image h0 (Z.orb_off h0 ho 0 (k + 1))
    rw [show f c 0 = c by simp [f]] at h4
    rw [← h4, Function.iterate_succ_apply']; exact mem_image_of_mem _ (hN _ _)
  rw [h2, P_same h3] at h1
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter h0 1
  exact
    Z.piece_sk (by rw [Gr_fill hcf]; positivity) h1
      (P_mem (Z.orb_off hcf (fun n => by rw [w_succ]; exact ho _) 0 _))

theorem per_ren (ho : ∀ n, (f c)^[n] 0 ≠ α) {q : ℕ} (hq : 0 < q)
    (hper : ∀ n, (f c)^[q] 0 ∈ P Θ n c 0) : ∃ p, Renorm c p := by
  classical
  by_cases hE : ∀ z s, (f c)^[s] z = α → ∃ n, z ∉ closure (P Θ n c 0)
  · have hex : ∃ q, 0 < q ∧ ∀ n, (f c)^[q] 0 ∈ P Θ n c 0 := ⟨q, hq, hper⟩
    exact
      ⟨_,
        Z.prim_ren ho hE (Nat.find_spec hex).1 (Nat.find_spec hex).2 fun i h1 h2 => by
          have := Nat.find_min hex h2; push Not at this; exact this h1⟩
  · push Not at hE
    obtain ⟨z, s, hz, h⟩ := hE
    exact Z.per_sat ho hz h hq hper

end Pz

lemma Base.orb_ne {W α d} {Θ : Finset ℝ} (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep)
    (n : ℕ) : (f d)^[n] 0 ≠ α d :=
  by
  have Z := B.pz hd hm.1
  cases n with
  | zero => exact Z.α0.symm
  | succ n =>
    rw [← Pz.w_succ]
    exact fun h =>
      off B hm hd n ((Z.G_K (by simpa [f] using Prim.fill_iter Z.zero_fill 1)).2 h)

/-- **the target `PerRen`** -/
theorem perRen : PerRen := fun {_ _ _ _} B hd hm _ hp h =>
  (B.pz hd hm.1).per_ren (B.orb_ne hd hm) hp h

end MLC.Yoc
