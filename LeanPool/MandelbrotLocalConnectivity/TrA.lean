/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdA
public import LeanPool.MandelbrotLocalConnectivity.MilSJ
public import LeanPool.MandelbrotLocalConnectivity.YzM

/-! # From `d` to `τ(d)`, I: finite cuts; one pair of parameter rays is enough

Paper proof: `notes-review/Trans-proof.md`, sections 1 and 3.
* `Cutp X c y`: a finite set cuts `c` from `y` in `X`, in the sense of connected sets near both;
  **`cik_of_cuts`**: if `c` is cut from all other points outside a countable set, `X` is locally
  connected at `c`;
* `cut_pair`: a pair of parameter rays with one landing point that separates `c` and `y`;
* `low_join`: two points of `M` that are not separated by such a pair are joined at small level;
* **`join_all`**: if no pair of finitely many parameter rays separates two points of `M`, all the
  rays together do not separate them. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi)

variable {X : Set ℂ} {a b c y v : ℂ} {θ θ' s : ℝ}

/-- a finite set cuts `c` from `y` in `X` -/
def Cutp (X : Set ℂ) (c y : ℂ) : Prop :=
  ∃ F : Set ℂ,
    F.Finite ∧
      ∃ U ∈ 𝓝 c,
        ∃ V ∈ 𝓝 y,
          ∀ N ⊆ X \ F, IsPreconnected N → (N ∩ U).Nonempty → (N ∩ V).Nonempty → False

/-- **Local connectivity from finite cuts**, up to a countable set. -/
theorem cik_of_cuts (hX : IsPreconnected X) (hc : IsCompact X) (hcX : c ∈ X) {E : Set ℂ}
    (hE : E.Countable) (h : ∀ y ∈ X, y ∉ E → y ≠ c → Cutp X c y) : Bd.Cik X c :=
  by
  by_contra hbad
  obtain ⟨ε, hε, x, hxZ, hlim, hsph, hfin⟩ := Bd.bad_seq hX hc hcX hbad
  set Z := X ∩ closedBall c ε with hZ
  have hZc : IsCompact Z := hc.inter_right isClosed_closedBall
  set C : ℕ → Set ℂ := fun k => connectedComponentIn Z (x k) with hC
  have hCZ : ∀ k, C k ⊆ Z := fun k => connectedComponentIn_subset _ _
  have hCc : ∀ k, IsPreconnected (C k) := fun k => isPreconnected_connectedComponentIn
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  set L := Bd.ulim 𝒰 C with hL
  have hLZ : L ⊆ Z := Bd.ulim_sub hZc.isClosed hCZ
  have hLp : IsPreconnected L := Bd.ulim_conn hZc hCZ hCc
  have hpL : c ∈ L :=
    Bd.mem_ulim (Eventually.of_forall fun k => mem_connectedComponentIn (hxZ k))
      (hlim.mono_left h𝒰)
  obtain ⟨e, heL, he⟩ : ∃ e ∈ L, dist e c = ε :=
    by
    choose y hy hy' using hsph
    obtain ⟨e, -, h1⟩ :=
      hZc.ultrafilter_le_nhds (𝒰.map y)
        (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun k => hCZ k (hy k))))
    have h2 : Tendsto y 𝒰 (𝓝 e) := h1
    exact
      ⟨e, Bd.mem_ulim (Eventually.of_forall hy) h2,
        mem_sphere.1 (isClosed_sphere.mem_of_tendsto h2 (Eventually.of_forall hy'))⟩
  obtain ⟨y, hyL, hyE, hyc⟩ : ∃ y ∈ L, y ∉ E ∧ y ≠ c :=
    by
    by_contra! hcon
    have h1 : Ioo 0 ε ⊆ (fun z => dist z c) '' E := fun ρ hρ =>
      by
      obtain ⟨q, hq, hqρ⟩ :=
        Bd.cross hLp hpL heL (p := c) (ρ := ρ) (by rw [dist_self]; exact hρ.1.le)
          (by rw [he]; exact hρ.2.le)
      refine ⟨q, by_contra fun h2 => ?_, hqρ⟩
      rw [hcon q hq h2, dist_self] at hqρ; exact hρ.1.ne hqρ
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hε)) ((hE.image _).mono h1)
  obtain ⟨F, hF, U, hU, V, hV, hN⟩ := h y (hLZ hyL).1 hyE hyc
  have h1 : ∀ᶠ k in atTop, ∀ v ∈ F, v ∉ C k :=
    (eventually_all_finite hF).2 fun v _ => hfin v
  obtain ⟨k, h2, h3, h4⟩ := ((h1.filter_mono h𝒰).and ((hpL U hU).and (hyL V hV))).exists
  exact hN (C k) (fun z hz => ⟨(hCZ k hz).1, fun h => h2 z h hz⟩) (hCc k) h3 h4

lemma comp_eq {Z : Set ℂ} {x z w : ℂ} (h1 : z ∈ connectedComponentIn Z x)
    (h2 : z ∈ connectedComponentIn Z w) : w ∈ connectedComponentIn Z x :=
  by
  rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, h2⟩)

/-- a pair of rays with one landing point cuts -/
theorem cut_pair (hv : v ∈ M) (l : PLands Phi θ v) (l' : PLands Phi θ' v)
    (hc : c ∉ cut Phi θ θ' v) (hy : y ∉ cut Phi θ θ' v)
    (h : y ∉ connectedComponentIn (cut Phi θ θ' v)ᶜ c) : Cutp M c y :=
  by
  have hcl := isClosed_cut itf.ext l l'
  refine
    ⟨{ v }, finite_singleton v, _,
      hcl.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hc), _,
      hcl.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy),
      fun N hN hNc h1 h2 => ?_⟩
  obtain ⟨p, hp, hp'⟩ := h1
  obtain ⟨q, hq, hq'⟩ := h2
  have h3 : N ⊆ (cut Phi θ θ' v)ᶜ := fun z hz hzc =>
    (hN hz).2
      (by
        have h4 : z ∈ M ∩ cut Phi θ θ' v := ⟨(hN hz).1, hzc⟩
        rwa [(line_cut itf.ext hv l l').2] at h4)
  have h4 := hNc.subset_connectedComponentIn hp h3 hq
  rw [← connectedComponentIn_eq hp'] at h4
  exact h (comp_eq h4 hq')

lemma lowS_closed (s : ℝ) : IsClosed {c : ℂ | s ≤ Gr c c} :=
  isClosed_le continuous_const Yoc.gr_cont

lemma comp_mono' {A B : Set ℂ} (h : A ⊆ B) {x : ℂ} :
    connectedComponentIn Bᶜ x ⊆ connectedComponentIn Aᶜ x :=
  connectedComponentIn_mono _ (compl_subset_compl.2 h)

/-- **Joined at small level.** -/
theorem low_join (hv : v ∈ M) (l : PLands Phi θ v) (l' : PLands Phi θ' v) (ha : a ∈ M)
    (hb : b ∈ M) (h : b ∈ connectedComponentIn (cut Phi θ θ' v)ᶜ a) (hs : 0 < s) :
    b ∈ connectedComponentIn ({c | s ≤ Gr c c} ∪ cut Phi θ θ' v)ᶜ a :=
  by
  have hcl := isClosed_cut itf.ext l l'
  set K := cut Phi θ θ' v with hK
  set Z := ({c | s ≤ Gr c c} ∪ K)ᶜ with hZ
  have hZo : IsOpen Z := ((lowS_closed s).union hcl).isOpen_compl
  set O := connectedComponentIn Kᶜ a with hO
  have hvK : v ∈ K := Or.inr rfl
  obtain ⟨ε, hε, hεs⟩ :=
    Metric.isOpen_iff.1 (lowS_closed s).isOpen_compl v
      (by change ¬s ≤ Gr v v; rw [Yoc.gr_M hv]; linarith)
  obtain ⟨δ, hδ, -, hj⟩ := near_conn itf.ext hv l l' a hε
  have haK : a ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨b, h⟩
  have hMZ : ∀ x ∈ M, x ∈ O → x ∈ Z := fun x hx hxO h1 =>
    h1.elim
      (fun h2 => by
        have h2 : s ≤ Gr x x := h2
        rw [Yoc.gr_M hx] at h2; linarith)
      fun h2 => connectedComponentIn_subset _ _ hxO h2
  have hsub : ∀ x ∈ O, connectedComponentIn Z x ⊆ O := fun x hx => by
    rw [hO, connectedComponentIn_eq hx];
    exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right)
  have key : ∀ x ∈ M, x ∈ O → (connectedComponentIn Z x ∩ ball v δ).Nonempty :=
    fun x hx hxO => by
    by_contra hcon
    have h1 := conn_piece Btt.conn_M.isPreconnected itf.ext hv l l' a
    obtain ⟨z, -, hz, hz'⟩ :=
      h1 (connectedComponentIn Z x)
        ((⋃ w ∈ Z \ connectedComponentIn Z x, connectedComponentIn Z w) ∪ ball v δ)
        hZo.connectedComponentIn
        ((isOpen_biUnion fun w _ => hZo.connectedComponentIn).union isOpen_ball)
        (fun w hw => by
          by_cases h2 : w ∈ connectedComponentIn Z x
          · exact Or.inl h2
          · refine Or.inr ?_
            rcases hw.2 with h3 | h3
            · exact
                Or.inl
                  (mem_iUnion₂.2
                    ⟨w, ⟨hMZ w hw.1 h3, h2⟩, mem_connectedComponentIn (hMZ w hw.1 h3)⟩)
            · rw [show w = v from h3]; exact Or.inr (mem_ball_self hδ))
        ⟨x, ⟨hx, Or.inl hxO⟩, mem_connectedComponentIn (hMZ x hx hxO)⟩
        ⟨v, ⟨hv, Or.inr rfl⟩, Or.inr (mem_ball_self hδ)⟩
    rcases hz' with h2 | h2
    · obtain ⟨w, hw, h3⟩ := mem_iUnion₂.1 h2
      exact hw.2 (comp_eq hz h3)
    · exact hcon ⟨z, hz, h2⟩
  have haO : a ∈ O := mem_connectedComponentIn haK
  obtain ⟨p, hp, hp'⟩ := key a ha haO
  obtain ⟨q, hq, hq'⟩ := key b hb h
  have h1 := hj p ⟨hsub a haO hp, hp'⟩ q ⟨hsub b h hq, hq'⟩
  have hbZ : ball v ε \ K ⊆ Z := by
    rintro z ⟨h3, h4⟩ (h5 | h5)
    exacts [hεs h3 h5, h4 h5]
  have h2 : q ∈ connectedComponentIn Z p := connectedComponentIn_mono _ hbZ h1
  rw [← connectedComponentIn_eq hp] at h2
  exact comp_eq h2 hq

/-- **One pair is enough.** -/
theorem join_all (hs : 0 < s) (ha : a ∈ M) (hb : b ∈ M) (w : ℝ → ℂ) (Θ : Finset ℝ)
    (h0 : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 1) (hw : ∀ θ ∈ Θ, w θ ∈ M ∧ PLands Phi θ (w θ))
    (hp : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, w θ = w θ' → b ∈ connectedComponentIn (cut Phi θ θ' (w θ))ᶜ a)
    (hne : Θ.Nonempty) :
    b ∈ connectedComponentIn ({c | s ≤ Gr c c} ∪ ⋃ θ ∈ Θ, ry (rayG Phi) (w θ) θ)ᶜ a := by
  classical
  have E := WakeD.param_ex itf.ext
  induction hne using Finset.Nonempty.cons_induction with
  | singleton θ =>
    obtain ⟨h1, h2⟩ := hw θ (by simp)
    have h3 := low_join h1 h2 h2 ha hb (hp θ (by simp) θ (by simp) rfl) hs
    rwa [cut_eq, union_self, ←
      Finset.set_biUnion_singleton θ fun θ => ry (rayG Phi) (w θ) θ] at h3
  | cons θ Θ hθ hne
    ih =>
    have ih :=
      ih (fun φ hφ => h0 φ (by simp [hφ])) (fun φ hφ => hw φ (by simp [hφ]))
        fun φ hφ φ' hφ' => hp φ (by simp [hφ]) φ' (by simp [hφ'])
    obtain ⟨h1, h2⟩ := hw θ (by simp)
    set H : Set ℂ := {c | s ≤ Gr c c} with hH
    set R : ℝ → Set ℂ := fun θ => ry (rayG Phi) (w θ) θ with hR
    have hRc : ∀ φ ∈ Finset.cons θ Θ hθ, IsClosed (R φ) := fun φ hφ =>
      E.ry_closed (hw φ hφ).2
    have hRp : ∀ φ ∈ Finset.cons θ Θ hθ, IsPreconnected (H ∪ R φ) := fun φ hφ =>
      by
      obtain ⟨u, hu⟩ : ∃ u, u = max s 1 := ⟨_, rfl⟩
      have hu0 : 0 < u := by rw [hu]; positivity
      exact
        (Yoc.param_up hs).union (rayG Phi φ u)
          (by change s ≤ _; rw [Yoc.gr_ray φ hu0, hu]; exact le_max_left _ _)
          (Or.inr ⟨u, hu0, rfl⟩) (E.ry_conn (hw φ hφ).2)
    set F := H ∪ ⋃ φ ∈ Θ, R φ with hF
    have hFc : IsClosed F :=
      (lowS_closed s).union
        (isClosed_biUnion_finset fun φ hφ => hRc φ (by simp [hφ]))
          -- the rays meet only at the landing points
    have hmeet : ∀ φ ∈ Θ, ∀ z ∈ R θ, z ∈ R φ → z = w θ ∧ w θ = w φ := fun φ hφ z hz hz' =>
      by
      obtain ⟨g1, g2⟩ := hw φ (by simp [hφ])
      rcases hz with hz | ⟨u, hu, rfl⟩ <;> rcases hz' with hz' | ⟨u', hu', e⟩
      · have e1 : z = w θ := hz
        have e2 : z = w φ := hz'
        exact ⟨e1, e1.symm.trans e2⟩
      · have e1 : z = w θ := hz
        exact
          absurd
            (show rayG Phi φ u' ∈ M by rw [show rayG Phi φ u' = z from e, e1]; exact h1)
            (Crossing.rayG_notMem itf.ext φ hu')
      · exact
          absurd (show rayG Phi θ u ∈ M by rw [show rayG Phi θ u = w φ from hz']; exact g1)
            (Crossing.rayG_notMem itf.ext θ hu)
      · obtain ⟨-, m, hm⟩ := (E.inj _ _ _ _ hu' hu).1 e
        have p1 := h0 θ (by simp); have p2 := h0 φ (by simp [hφ])
        have m1 : (m : ℝ) < 1 := by linarith
        have m2 : (-1 : ℝ) < m := by linarith
        have m3 : m = 0 := by
          have a1 : m < 1 := by exact_mod_cast m1
          have a2 : -1 < m := by exact_mod_cast m2
          omega
        have e0 : θ = φ := by rw [m3, Int.cast_zero] at hm; linarith
        exact absurd (e0 ▸ hφ) hθ
    have hbd : ∀ G : Set ℂ, Bornology.IsBounded (connectedComponentIn (F ∪ G)ᶜ a) :=
      fun G =>
      by
      refine
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + 2 * Real.exp s)).subset
          fun z hz => ?_
      have h3 : ¬s ≤ Gr z z := fun h =>
        connectedComponentIn_subset _ _ hz (Or.inl (Or.inl h))
      rw [Yoc.gr_two] at h3
      exact mem_closedBall_zero_iff.2 (Btt.bdd_of_Gr (by linarith))
    have hun : ∀ G : Set ℂ, H ∪ ⋃ φ ∈ Finset.cons θ Θ hθ, R φ ⊆ F ∪ (H ∪ (G ∪ R θ)) :=
      fun G z hz => by
      rcases hz with h | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨φ, hφ, h6⟩ := mem_iUnion₂.1 h
        rcases Finset.mem_cons.1 hφ with e | hφ
        · exact Or.inr (Or.inr (Or.inr (e ▸ h6)))
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨φ, hφ, h6⟩))
    have haM :
      ∀ θ' ∈ Finset.cons θ Θ hθ,
        w θ = w θ' → b ∈ connectedComponentIn (H ∪ (R θ' ∪ R θ))ᶜ a :=
      fun θ' hθ' e =>
      by
      have h3 := low_join h1 h2 (e ▸ (hw θ' hθ').2) ha hb (hp θ (by simp) θ' hθ' e) hs
      rw [cut_eq] at h3
      have e1 : ry (rayG Phi) (w θ) θ ∪ ry (rayG Phi) (w θ) θ' = R θ' ∪ R θ := by
        rw [union_comm]; simp only [hR, e]
      rwa [e1] at h3
    have hself :
      ∀ {S : Set ℂ}, b ∈ connectedComponentIn Sᶜ a → a ∈ connectedComponentIn Sᶜ a :=
      fun h => mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, h⟩)
    have hdis : ∀ S : Set ℂ, Disjoint (connectedComponentIn Sᶜ a) S := fun S =>
      disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
    by_cases hex : ∃ θ' ∈ Θ, w θ = w θ'
    · obtain ⟨θ', hθ', e⟩ := hex
      have h3 := haM θ' (by simp [hθ']) e
      refine
        comp_mono' (hun (R θ'))
          (jan_closed hFc
            ((lowS_closed s).union ((hRc θ' (by simp [hθ'])).union (hRc θ (by simp)))) ?_
            isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn (hdis _)
            (hdis _) (hself ih) ih (hself h3) h3 (hbd _))
      have e1 : F ∩ (H ∪ (R θ' ∪ R θ)) = H ∪ R θ' :=
        by
        ext z; constructor
        · rintro ⟨h4 | h4, h5 | h5 | h5⟩
          · exact Or.inl h4
          · exact Or.inl h4
          · exact Or.inl h4
          · exact Or.inl h5
          · exact Or.inr h5
          · obtain ⟨φ, hφ, h4⟩ := mem_iUnion₂.1 h4
            rw [(hmeet φ hφ z h5 h4).1, e]; exact Or.inr (Or.inl rfl)
        · rintro (h4 | h4)
          · exact ⟨Or.inl h4, Or.inl h4⟩
          · exact ⟨Or.inr (mem_iUnion₂.2 ⟨θ', hθ', h4⟩), Or.inr (Or.inl h4)⟩
      rw [e1]; exact hRp θ' (by simp [hθ'])
    · push Not at hex
      have h3 := haM θ (by simp) rfl
      refine
        comp_mono' (hun (R θ))
          (jan_closed hFc
            ((lowS_closed s).union ((hRc θ (by simp)).union (hRc θ (by simp)))) ?_
            isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn (hdis _)
            (hdis _) (hself ih) ih (hself h3) h3 (hbd _))
      have e1 : F ∩ (H ∪ (R θ ∪ R θ)) = H := by
        ext z; constructor
        · rintro ⟨h4 | h4, h5 | h5⟩
          · exact h4
          · exact h4
          · exact h5
          · obtain ⟨φ, hφ, h4⟩ := mem_iUnion₂.1 h4
            exact absurd (hmeet φ hφ z (h5.elim id id) h4).2 (hex φ hφ)
        · exact fun h4 => ⟨Or.inl h4, Or.inl h4⟩
      rw [e1]; exact Yoc.param_up hs

end MLC.Tr
