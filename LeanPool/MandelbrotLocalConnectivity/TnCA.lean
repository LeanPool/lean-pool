/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAB

/-! # The tuning data, package C, I: the four rays move continuously

Paper proof: `notes-review/TunPackages-proof.md`, C1 to C4.
* `avoid_pt`: a point off a closed ray that lands at a repelling (pre)periodic point stays off it,
  for nearby points and parameters in `M`;
* `comp_near`: then being in one component of the complement of such rays is an open condition;
* `Dyn.mem_sec₂`: the rays of both arcs are in `Sec'`;
* `far`, `inn`: **`x ∉ closure S_c` and `x ∈ S_c` are open conditions in `(c, x)`**, `S_c = Sec'`.
  -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section

namespace MLC.StarRot.Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
  {y y' α c : ℂ} {n : ℕ} {t t' : ℝ}
include X

/-- **The rays of the second arc are in `Sec'`.** -/
lemma mem_sec₂ (hn2 : 2 ≤ n) (hb : Bornology.IsBounded {z | g z ≤ 2})
    (hs : ∀ z, 0 < g z → ∃ θ, z = r θ (g z)) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') {θ u : ℝ} (hθ : θ ∈ Ioo (t' - (t' - t) / 2 ^ n) t')
    (hu : 0 < u) : r θ u ∈ Sec' r n y y' t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have n5 : 4 * ((t' - t) / 2 ^ n) ≤ t' - t :=
    by
    have h2 : (4 : ℝ) ≤ 2 ^ n := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn2
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hab : t + (t' - t) / 2 ^ n < t' - (t' - t) / 2 ^ n := by linarith
  set a := t + (t' - t) / 2 ^ n
  set b := t' - (t' - t) / 2 ^ n
  set x :=
    t +
      (t' - t) /
        2 ^
          (n + 1)
            -- the ray is connected, so one level is enough
  suffices h1 : r θ 1 ∈ Sec' r n y y' t t'
    by
    refine
      comp_sub (X.mid_mem C Q)
        (X.pre (O := { θ } ×ˢ Ioi 0) (isPreconnected_singleton.prod isPreconnected_Ioi)
          (prod_mono (subset_univ _) Subset.rfl))
        ?_ ⟨(θ, 1), ⟨rfl, mem_Ioi.2 one_pos⟩, rfl⟩ h1 ⟨(θ, u), ⟨rfl, hu⟩, rfl⟩
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    have hv : 0 < v := hv
    rintro (h | h)
    · exact X.avoid C.mem (by linarith) ⟨by linarith [hθ.1], hθ.2⟩ hv h
    · refine
        X.avoid (t := b) (t' := a + 1) Q.mem' (by linarith) ⟨hθ.1, by linarith [hθ.2]⟩ hv ?_
      have := X.ry_add (y := y') a 1
      rw [Int.cast_one] at this
      rw [this]; exact h.symm
  have hG : IsClosed {z | 2 ≤ g z} := isClosed_le continuous_const X.gc
  have hGc : IsPreconnected {z | 2 ≤ g z} :=
    by
    have h1 : {z | 2 ≤ g z} = (fun q : ℝ × ℝ => r q.1 q.2) '' (univ ×ˢ Ici 2) :=
      by
      ext z; constructor
      · intro hz
        have hz : 2 ≤ g z := hz
        obtain ⟨φ, e⟩ := hs z (by linarith)
        exact ⟨(φ, g z), ⟨mem_univ _, hz⟩, e.symm⟩
      · rintro ⟨⟨φ, v⟩, ⟨-, hv⟩, rfl⟩
        have hv : 2 ≤ v := hv
        change 2 ≤ g (r φ v); rw [X.gr _ _ (by linarith)]; exact hv
    rw [h1];
    exact
      X.pre (isPreconnected_univ.prod isPreconnected_Ici)
        (prod_mono Subset.rfl fun v hv => by
          have hv : 2 ≤ v := hv
          exact mem_Ioi.2 (by linarith))
  have hdis : (ry r y t ∪ ry r y t') ∩ (ry r y' b ∪ ry r y' a) = ∅ :=
    by
    refine
      disjoint_iff_inter_eq_empty.1
        (Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
    exacts [X.ry_disj C.mem Q.mem' C.land Q.land' Q.ne.symm,
      X.ry_disj C.mem Q.mem' C.land Q.land Q.ne.symm,
      X.ry_disj C.mem Q.mem' C.land' Q.land' Q.ne.symm,
      X.ry_disj C.mem Q.mem' C.land' Q.land Q.ne.symm]
  have box :
    ∀ p q : ℝ, IsPreconnected ((fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo p q ×ˢ Ioo 0 2)) :=
    fun p q =>
    X.pre (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (prod_mono (subset_univ _) fun v hv => hv.1)
  have hsub :
    ((ry r y t ∪ ry r y t') ∪ {z | 2 ≤ g z} ∪ ((ry r y' b ∪ ry r y' a) ∪ {z | 2 ≤ g z}))ᶜ ⊆
      (ry r y t ∪ ry r y t' ∪ (ry r y' a ∪ ry r y' b))ᶜ :=
    by
    refine compl_subset_compl.2 ?_
    rintro z (h | h | h)
    exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inl (Or.inl h))]
  have key :=
    MilS.jan_closed (F := (ry r y t ∪ ry r y t') ∪ {z | 2 ≤ g z}) (G :=
      (ry r y' b ∪ ry r y' a) ∪ {z | 2 ≤ g z}) (a := r x 1) (b := r θ 1)
      (((X.ry_closed C.land).union (X.ry_closed C.land')).union hG)
      (((X.ry_closed Q.land').union (X.ry_closed Q.land)).union hG)
      (by rw [← inter_union_distrib_right, hdis, empty_union]; exact hGc) (box t t')
      (box b (a + 1))
      (by
        rw [disjoint_left]; rintro _ ⟨⟨φ, v⟩, ⟨h1, h2⟩, rfl⟩ (h | h)
        · exact X.avoid C.mem (by linarith) h1 h2.1 h
        · have h : 2 ≤ g (r φ v) := h
          rw [X.gr _ _ h2.1] at h; exact absurd h (not_le.2 h2.2))
      (by
        rw [disjoint_left]; rintro _ ⟨⟨φ, v⟩, ⟨h1, h2⟩, rfl⟩ (h | h)
        · refine X.avoid (t := b) (t' := a + 1) Q.mem' (by linarith) h1 h2.1 ?_
          have := X.ry_add (y := y') a 1
          rw [Int.cast_one] at this
          rw [this]; exact h
        · have h : 2 ≤ g (r φ v) := h
          rw [X.gr _ _ h2.1] at h; exact absurd h (not_le.2 h2.2))
      ⟨(x, 1),
        ⟨⟨by simp only [x]; linarith, by simp only [x]; linarith⟩, by norm_num, by
          norm_num⟩,
        rfl⟩
      ⟨(θ, 1), ⟨⟨by linarith [hθ.1], hθ.2⟩, by norm_num, by norm_num⟩, rfl⟩
      ⟨(x + 1, 1),
        ⟨⟨by simp only [x, b]; linarith, by simp only [x, a]; linarith⟩, by norm_num, by
          norm_num⟩,
        by have := X.add x 1 one_pos; rw [Int.cast_one] at this; exact this⟩
      ⟨(θ, 1), ⟨⟨hθ.1, by simp only [a]; linarith [hθ.2]⟩, by norm_num, by norm_num⟩, rfl⟩
      (hb.subset fun z hz =>
        by
        have h1 := connectedComponentIn_subset _ _ hz
        have h2 : ¬2 ≤ g z := fun h => h1 (Or.inl (Or.inr h))
        exact (not_le.1 h2).le)
  exact connectedComponentIn_mono _ hsub key

end MLC.StarRot.Dyn

namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS
open MLC.Tun (Po Co Kn)
open MLC.Pseudo (Lands withEnd)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open MLC.FinOrb (Gr)

variable {n : ℕ} {t t' : ℝ} {r c c₀ : ℂ}

open Classical in
/-- the landing point of the ray `θ` -/
def ld (c : ℂ) (θ : ℝ) : ℂ := if h : ∃ w, Lands Rb c θ w then h.choose else 0

lemma ld_eq {θ : ℝ} {w : ℂ} (h : Lands Rb c θ w) : ld c θ = w := by
  have h1 : ∃ w, Lands Rb c θ w := ⟨w, h⟩
  rw [ld, dite_eq_left h1]; exact tendsto_nhds_unique h1.choose_spec h

/-- **A point off a stable ray stays off it.** -/
lemma avoid_pt (hc : c₀ ∈ M) {θ : ℝ} {l k : ℕ} {w p₀ : ℂ} (hk : 0 < k)
    (hper : ∃ m : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + m) (hl : Lands Rb c₀ θ w)
    (hfix : (f c₀)^[l + k] w = (f c₀)^[l] w) (hrep : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] w)‖)
    (h0 : ∀ i, (f c₀)^[i] w ≠ 0) (hp : p₀ ∉ ry (Rb c₀) w θ) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p₀), q.1 ∈ M → q.2 ∉ ry (Rb q.1) (ld q.1 θ) θ :=
  by
  have H := hyps
  obtain ⟨B, hB, v, v0, hv, hcont⟩ := H.rays.stab c₀ hc θ l k w hk hper hl hfix hrep h0
  set G : ℂ × ℝ → ℂ := fun x => withEnd (v x.1) (Rb x.1 θ) x.2
  set T := Gr c₀ p₀ + 1
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p₀), Gr q.1 q.2 < T :=
    (isOpen_lt LitRen.Gr_joint continuous_const).mem_nhds
      (by change Gr c₀ p₀ < T; simp only [T]; linarith)
  have h2 :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p₀), ∀ u ∈ Icc (0 : ℝ) T, q.1 ∈ M → 0 ≤ u → G (q.1, u) ≠ q.2 :=
    by
    refine
      isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (q : ℂ × ℂ) u =>
        q.1 ∈ M → 0 ≤ u → G (q.1, u) ≠ q.2) fun u hu => ?_
    have hne : G (c₀, u) ≠ p₀ := fun h =>
      hp
        (by
          rw [← h]
          by_cases hu0 : u = 0
          · left; simp only [G, hu0, Pseudo.withEnd_zero, v0]; rfl
          · right; exact ⟨u, lt_of_le_of_ne hu.1 (Ne.symm hu0), by
                simp only [G]
                rw [Pseudo.withEnd_ne _ _ hu0]⟩)
    obtain ⟨O₁, O₂, o1, o2, m1, m2, hd⟩ := t2_separation hne
    have h3 := (hcont (c₀, u) ⟨⟨mem_of_mem_nhds hB, hc⟩, hu.1⟩).eventually (o1.mem_nhds m1)
    rw [eventually_nhdsWithin_iff] at h3
    have c1 : Tendsto (fun z : (ℂ × ℂ) × ℝ => (z.1.1, z.2)) (𝓝 ((c₀, p₀), u)) (𝓝 (c₀, u)) :=
      (by fun_prop : Continuous fun z : (ℂ × ℂ) × ℝ => (z.1.1, z.2)).tendsto _
    have c2 : Tendsto (fun z : (ℂ × ℂ) × ℝ => z.1.2) (𝓝 ((c₀, p₀), u)) (𝓝 p₀) :=
      (by fun_prop : Continuous fun z : (ℂ × ℂ) × ℝ => z.1.2).tendsto _
    have c3 : Tendsto (fun z : (ℂ × ℂ) × ℝ => z.1.1) (𝓝 ((c₀, p₀), u)) (𝓝 c₀) :=
      (by fun_prop : Continuous fun z : (ℂ × ℂ) × ℝ => z.1.1).tendsto _
    filter_upwards [c1.eventually h3, c2.eventually (o2.mem_nhds m2), c3.eventually hB] with
      z a1 a2 a3 hzM hz e
    have a4 : G (z.1.1, z.2) ∈ O₁ := a1 ⟨⟨a3, hzM⟩, hz⟩
    exact disjoint_left.1 hd a4 (by rw [e]; exact a2)
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p₀), q.1 ∈ B :=
    (continuous_fst.tendsto (c₀, p₀)).eventually hB
  have hT : 0 ≤ T := by have := FinOrb.Gr_nonneg c₀ p₀; simp only [T]; linarith
  filter_upwards [h1, h2, h3] with q a1 a2 a3 hq h
  have e := ld_eq (hv q.1 ⟨a3, hq⟩)
  rw [e] at h
  rcases h with h | ⟨u, hu, h⟩
  · refine a2 0 ⟨le_rfl, hT⟩ hq le_rfl ?_
    simp only [G, Pseudo.withEnd_zero]; exact h.symm
  · have hu : 0 < u := hu
    have h4 : Gr q.1 q.2 = u := by rw [← h]; exact (H.dyn hq).gr _ _ hu
    refine a2 u ⟨hu.le, by rw [← h4]; exact a1.le⟩ hq hu.le ?_
    simp only [G]; rw [Pseudo.withEnd_ne _ _ hu.ne']; exact h

/-- **Components persist.** -/
lemma comp_near {E : ℂ → Set ℂ} {x₀ p₀ : ℂ} (hE0 : IsClosed (E c₀))
    (hE : ∀ z ∉ E c₀, ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z), q.1 ∈ M → q.2 ∉ E q.1)
    (h : x₀ ∈ connectedComponentIn (E c₀)ᶜ p₀) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, x₀, p₀),
      q.1 ∈ M → q.2.1 ∈ connectedComponentIn (E q.1)ᶜ q.2.2 :=
  by
  have hp : p₀ ∈ (E c₀)ᶜ := by by_contra hn; rw [connectedComponentIn_eq_empty hn] at h; exact h
  have ho : IsOpen (connectedComponentIn (E c₀)ᶜ p₀) :=
    hE0.isOpen_compl.connectedComponentIn
  obtain ⟨γ, hγ⟩ :=
    (ho.isConnected_iff_isPathConnected.1
          ⟨⟨x₀, h⟩, isPreconnected_connectedComponentIn⟩).joinedIn
      x₀ h p₀ (mem_connectedComponentIn hp)
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds h)
  obtain ⟨δ, hδ, h2⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds (mem_connectedComponentIn hp))
  set K := closedBall x₀ ε ∪ range γ ∪ closedBall p₀ δ
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).union (isCompact_range γ.continuous)).union
      (isCompact_closedBall _ _)
  have hKc : IsPreconnected K :=
    IsPreconnected.union p₀ (Or.inr ⟨1, γ.target⟩) (mem_closedBall_self hδ.le)
      (IsPreconnected.union x₀ (mem_closedBall_self hε.le) ⟨0, γ.source⟩
        (convex_closedBall _ _).isPreconnected (isPreconnected_range γ.continuous))
      (convex_closedBall _ _).isPreconnected
  have hKs : ∀ z ∈ K, z ∉ E c₀ :=
    by
    rintro z ((hz | ⟨s, rfl⟩) | hz)
    exacts [connectedComponentIn_subset _ _ (h1 hz), connectedComponentIn_subset _ _ (hγ s),
      connectedComponentIn_subset _ _ (h2 hz)]
  have h3 :=
    hK.eventually_forall_of_forall_eventually (x₀ := c₀) (P := fun b z => b ∈ M → z ∉ E b)
      fun z hz => hE z (hKs z hz)
  filter_upwards [(continuous_fst.tendsto (c₀, x₀, p₀)).eventually h3,
    ((continuous_fst.comp continuous_snd).tendsto (c₀, x₀, p₀)).eventually
      (closedBall_mem_nhds x₀ hε),
    ((continuous_snd.comp continuous_snd).tendsto (c₀, x₀, p₀)).eventually
      (closedBall_mem_nhds p₀ hδ)] with
    q a1 a2 a3 hq
  exact
    hKc.subset_connectedComponentIn (Or.inr a3) (fun z hz => a1 z hz hq)
      (Or.inl (Or.inl a2))

/-- a bounded nonempty open set has an infinite boundary -/
lemma no_finite {W : Set ℂ} (ho : IsOpen W) (hb : Bornology.IsBounded W) (hne : W.Nonempty)
    {A : Set ℂ} (hA : A.Finite) (hf : frontier W ⊆ A) : False :=
  by
  have hc : IsPreconnected Aᶜ :=
    by
    have := (FinOrb.isConnected_compl_finset hA.toFinset).isPreconnected
    rwa [hA.coe_toFinset] at this
  obtain ⟨x, hx⟩ := hne
  have h0 : (W ∩ Aᶜ).Nonempty := by
    by_contra h
    have h1 : W ⊆ A := fun z hz => by by_contra hzA; exact h ⟨z, hz, hzA⟩
    exact (infinite_of_mem_nhds x (ho.mem_nhds hx)) (hA.subset h1)
  have h1 : Aᶜ ⊆ W :=
    hc.subset_of_closure_inter_subset ho (by rw [inter_comm]; exact h0) fun z hz =>
      by
      by_contra hzW
      exact hz.2 (hf ⟨hz.1, by rwa [ho.interior_eq]⟩)
  have h2 : (univ : Set ℂ) ⊆ W ∪ A := fun z _ =>
    (em (z ∈ A)).elim Or.inr fun h => Or.inl (h1 h)
  exact NormedSpace.unbounded_univ ℝ ℂ ((hb.union hA.isBounded).subset h2)

/-! ## The region at a parameter -/

/-- the four closed rays -/
def E4 (n : ℕ) (t t' : ℝ) (c : ℂ) : Set ℂ :=
  ry (Rb c) (ld c t) t ∪ ry (Rb c) (ld c t') t' ∪
    (ry (Rb c) (ld c (t + (t' - t) / 2 ^ n)) (t + (t' - t) / 2 ^ n) ∪
      ry (Rb c) (ld c (t' - (t' - t) / 2 ^ n)) (t' - (t' - t) / 2 ^ n))

/-- the region `Sec'` -/
def S4 (n : ℕ) (t t' : ℝ) (c : ℂ) : Set ℂ :=
  connectedComponentIn (E4 n t t' c)ᶜ (Rb c (t + (t' - t) / 2 ^ (n + 1)) 1)

/-- all data at a parameter of the wake; `K'` is the filled set at the critical value -/
theorem data4 (P : Po n t t' r) (hc : c ∈ M) (hw : c ∈ WP Phi t t' r) :
    ∃ y y' α U' U e,
      Data Rb c n y t t' y' α U' U e ∧
        ld c t = y ∧
          ld c t' = y ∧
            ld c (t + (t' - t) / 2 ^ n) = y' ∧
              ld c (t' - (t' - t) / 2 ^ n) = y' ∧
                E4 n t t' c =
                    ry (Rb c) y t ∪ ry (Rb c) y t' ∪
                      (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪
                        ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) ∧
                  S4 n t t' c = Sec' (Rb c) n y y' t t' :=
  by
  obtain ⟨y, C, hrep⟩ := sector P hc hw
  obtain ⟨y', α, U', U, e, D⟩ := exists_data hc C hrep
  have e1 := ld_eq C.land; have e2 := ld_eq C.land'; have e3 := ld_eq D.pull.land;
  have e4 := ld_eq D.pull.land'
  have e5 :
    E4 n t t' c =
      ry (Rb c) y t ∪ ry (Rb c) y t' ∪
        (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) :=
    by rw [E4, e1, e2, e3, e4]
  exact ⟨y, y', α, U', U, e, D, e1, e2, e3, e4, e5, by rw [S4, e5]; rfl⟩

lemma e4_closed (P : Po n t t' r) (hc : c ∈ M) (hw : c ∈ WP Phi t t' r) :
    IsClosed (E4 n t t' c) :=
  by
  obtain ⟨y, y', α, U', U, e, D, -, -, -, -, e5, -⟩ := data4 P hc hw
  have X := hyps.dyn hc
  rw [e5]
  exact
    ((X.ry_closed D.crit.land).union (X.ry_closed D.crit.land')).union
      ((X.ry_closed D.pull.land).union (X.ry_closed D.pull.land'))

/-- `y` and `y'` are in the closure of the region -/
lemma ends_mem {y y' α : ℂ} (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t')
    (Q : Pull (Rb c) (fill c) (f c) n y y' α t t') :
    y ∈ closure (Sec' (Rb c) n y y' t t') ∧ y' ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  have X := hyps.dyn hc
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num C
  refine ⟨base_mem X C fun θ hθ u hu => X.mem_sec' C Q hθ hu, ?_⟩
  have h1 :
    ∀ u : ℝ, 0 < u → Rb c (t + (t' - t) / 2 ^ n) u ∈ closure (Sec' (Rb c) n y y' t t') :=
    fun u hu =>
    by
    have h2 : ContinuousAt (fun θ : ℝ => Rb c θ u) (t + (t' - t) / 2 ^ n) :=
      by
      have h3 : ContinuousOn (fun θ : ℝ => Rb c θ u) univ :=
        X.cont.comp (f := fun θ : ℝ => (θ, u)) (by fun_prop) fun θ _ => ⟨mem_univ _, hu⟩
      exact h3.continuousAt univ_mem
    refine
      mem_closure_of_tendsto
        (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (t + (t' - t) / 2 ^ n)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show t < t + (t' - t) / 2 ^ n by linarith)] with θ
      hθ using X.mem_sec' C Q hθ hu
  exact
    isClosed_closure.mem_of_tendsto Q.land
      (by filter_upwards [self_mem_nhdsWithin] with u hu using h1 u hu)

/-- the orbit of a repelling periodic point does not meet `0` -/
lemma orb_ne {y : ℂ} (hn : 0 < n) (hf : (f c)^[n] y = y) (hr : 1 < ‖deriv (f c)^[n] y‖)
    (i : ℕ) : (f c)^[i] y ≠ 0 := fun h =>
  by
  have h1 := mult_shift hn hf i
  rw [h, (FinOrb.iter_deriv c 0 n).deriv,
    Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)] at h1
  rw [← h1, norm_zero] at hr; linarith

/-- **The four rays move continuously.** -/
theorem e4_near (P : Po n t t' r) (hc : c₀ ∈ M) (hw : c₀ ∈ WP Phi t t' r) {z : ℂ}
    (hz : z ∉ E4 n t t' c₀) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z), q.1 ∈ M → q.2 ∉ E4 n t t' q.1 :=
  by
  obtain ⟨y, y', α, U', U, e, D, -, -, -, -, e5, -⟩ := data4 P hc hw
  have X := hyps.dyn hc
  have hn := npos P
  have C := D.crit; have Q := D.pull
  rw [e5] at hz
  simp only [mem_union, not_or] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have oy := orb_ne hn C.fix D.rep
  have oy' : ∀ i, (f c₀)^[i] y' ≠ 0 := fun i h =>
    by
    rcases lt_or_ge i n with hi | hi
    · have m1 : y' ∈ Kf (f c₀)^[n] U' := by
        rw [D.Kf]
        refine ⟨Q.mem', fun k => ?_⟩
        rcases k with _ | k
        · exact (ends_mem hc C Q).2
        · rw [Function.iterate_succ_apply, Q.map', Function.iterate_fixed C.fix];
          exact (ends_mem hc C Q).1
      have m2 : deriv (f c₀)^[n] y' = 0 :=
        by
        rw [(FinOrb.iter_deriv c₀ y' n).deriv]
        exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (by rw [h, mul_zero])
      have m3 : y' = e := (McL.QE.deriv_iff D.ql (Pseudo.f_iter_diff c₀ n) (m1 0)).1 m2
      have m4 : c₀ = y := by rw [← D.val, ← m3, Q.map']
      refine connectedComponentIn_subset _ _ C.crit (Or.inl (Or.inl ?_)); exact m4
    · refine oy (i - n) ?_
      rw [← Q.map', ← Function.iterate_add_apply, Nat.sub_add_cancel hi]; exact h
  obtain ⟨m, hm⟩ := C.per; obtain ⟨m', hm'⟩ := C.per'
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hfix' : (f c₀)^[n + n] y' = (f c₀)^[n] y' := by
    rw [Function.iterate_add_apply, Q.map', C.fix]
  have g1 :=
    avoid_pt hc (l := 0) (k := n) hn ⟨m, by simpa using hm⟩ C.land (by simpa using C.fix)
      D.rep oy h1
  have g2 :=
    avoid_pt hc (l := 0) (k := n) hn ⟨m', by simpa using hm'⟩ C.land' (by simpa using C.fix)
      D.rep oy h2
  have g3 :=
    avoid_pt hc (l := n) (k := n) (θ := t + (t' - t) / 2 ^ n) hn
      ⟨m' + (2 ^ n - 1) * m,
        by
        have h5 : (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m := by
          field_simp
          linear_combination hm
        rw [pow_add, mul_assoc, h5]; push_cast; linear_combination hm'⟩
      Q.land hfix' (by rw [Q.map']; exact D.rep) oy' h3
  have g4 :=
    avoid_pt hc (l := n) (k := n) (θ := t' - (t' - t) / 2 ^ n) hn
      ⟨m + (2 ^ n - 1) * m',
        by
        have h5 : (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m' := by
          field_simp
          linear_combination hm'
        rw [pow_add, mul_assoc, h5]; push_cast; linear_combination hm⟩
      Q.land' hfix' (by rw [Q.map']; exact D.rep) oy' h4
  filter_upwards [g1, g2, g3, g4] with q a1 a2 a3 a4 hq
  rintro ((h | h) | h | h)
  exacts [a1 hq h, a2 hq h, a3 hq h, a4 hq h]

/-- a ray point moves continuously -/
lemma ray_near (hc : c₀ ∈ M) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousWithinAt (fun c => Rb c θ u) M c₀ :=
  (hyps.rays.cont (c₀, θ, u) ⟨hc, mem_univ _, hu⟩).comp (f := fun c : ℂ => (c, θ, u))
    (by fun_prop : Continuous fun c : ℂ => (c, θ, u)).continuousWithinAt fun c hc =>
    ⟨hc, mem_univ _, hu⟩

/-- being in the component of a ray point is an open condition -/
lemma ray_comp (P : Po n t t' r) (hc : c₀ ∈ M) (hw : c₀ ∈ WP Phi t t' r) {x₀ : ℂ} {θ u : ℝ}
    (hu : 0 < u) (h : x₀ ∈ connectedComponentIn (E4 n t t' c₀)ᶜ (Rb c₀ θ u)) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, x₀),
      q.1 ∈ M → q.2 ∈ connectedComponentIn (E4 n t t' q.1)ᶜ (Rb q.1 θ u) :=
  by
  have h1 := comp_near (e4_closed P hc hw) (fun z hz => e4_near P hc hw hz) h
  have h2 :
    Tendsto (fun q : ℂ × ℂ => (q.1, q.2, Rb q.1 θ u)) (𝓝[{q | q.1 ∈ M}] (c₀, x₀))
      (𝓝 (c₀, x₀, Rb c₀ θ u)) :=
    by
    refine
      (continuous_fst.tendsto _ |>.mono_left nhdsWithin_le_nhds).prodMk_nhds
        ((continuous_snd.tendsto _ |>.mono_left nhdsWithin_le_nhds).prodMk_nhds ?_)
    exact
      (ray_near hc θ hu).tendsto.comp
        (tendsto_nhdsWithin_iff.2
          ⟨continuous_fst.tendsto _ |>.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩)
  have h3 := h2.eventually h1
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [h3] with q hq hM using hq hM hM

/-- **`x ∈ S_c` is an open condition.** -/
theorem inn (P : Po n t t' r) (hc : c₀ ∈ M) (hw : c₀ ∈ WP Phi t t' r) {x₀ : ℂ}
    (h : x₀ ∈ S4 n t t' c₀) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, x₀), q.1 ∈ M → q.2 ∈ S4 n t t' q.1 :=
  ray_comp P hc hw one_pos h

/-- **`x ∉ closure S_c` is an open condition**, at a point of the filled Julia set. -/
theorem far (P : Po n t t' r) (hc : c₀ ∈ M) (hw : c₀ ∈ WP Phi t t' r) {x₀ : ℂ}
    (hx : x₀ ∈ fill c₀) (h : x₀ ∉ closure (S4 n t t' c₀)) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, x₀), q.1 ∈ M → q.2 ∉ closure (S4 n t t' q.1) :=
  by
  have H := hyps
  obtain ⟨y, y', α, U', U, e, D, -, -, -, -, e5, e6⟩ := data4 P hc hw
  have X := H.dyn hc
  have C := D.crit; have Q := D.pull
  obtain ⟨k1, k2⟩ := ends_mem hc C Q
  have hEK : ∀ z ∈ E4 n t t' c₀, z ∈ fill c₀ → z = y ∨ z = y' := fun z hz hzK =>
    by
    rw [e5] at hz
    rcases hz with (hz | hz) | hz | hz
    exacts [Or.inl (X.mem_K_ry hzK hz), Or.inl (X.mem_K_ry hzK hz),
      Or.inr (X.mem_K_ry hzK hz), Or.inr (X.mem_K_ry hzK hz)]
  have hxE : x₀ ∉ E4 n t t' c₀ := fun hz =>
    h (by
        rw [e6]; rcases hEK _ hz hx with rfl | rfl
        exacts [k1, k2])
        -- a point of a ray in the component of `x₀`
  have hcl := e4_closed P hc hw
  have hK : IsClosed (fill c₀) :=
    by
    have : fill c₀ = {z | Gr c₀ z = 0} := by
      ext z; exact ⟨fun hz => X.gK z hz, fun hz => by by_contra h1; exact (Gr_pos h1).ne' hz⟩
    rw [this]; exact isClosed_eq X.gc continuous_const
  have hKb : Bornology.IsBounded (fill c₀) :=
    (Btt.level_bdd c₀ 0).subset fun z hz => (X.gK z hz).le
  obtain ⟨p, hp, hpK⟩ : ∃ p ∈ connectedComponentIn (E4 n t t' c₀)ᶜ x₀, p ∉ fill c₀ :=
    by
    by_contra! h1
    refine
      no_finite hcl.isOpen_compl.connectedComponentIn (hKb.subset h1)
        ⟨x₀, mem_connectedComponentIn hxE⟩ ((finite_singleton y').insert y) fun z hz => ?_
    exact
      hEK z (Near.frontier_comp hcl x₀ hz)
        (closure_minimal h1 hK (frontier_subset_closure hz))
  obtain ⟨θ, hθ⟩ := ray_surj H.boe H.eq hc hpK
  have hu := Gr_pos hpK
  set u := Gr c₀ p
  have hx' : x₀ ∈ connectedComponentIn (E4 n t t' c₀)ᶜ (Rb c₀ θ u) := by
    rw [← hθ, ← connectedComponentIn_eq hp]; exact mem_connectedComponentIn hxE
  have hpS : Rb c₀ θ u ∉ S4 n t t' c₀ := fun h1 =>
    h (subset_closure (by rw [S4, connectedComponentIn_eq h1]; exact hx'))
  have hwo : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, x₀), q.1 ∈ WP Phi t t' r :=
    (continuous_fst.tendsto _).eventually ((wp_open P).mem_nhds hw)
  filter_upwards [ray_comp P hc hw hu hx', hwo] with q a1 a2 hq h1
  obtain ⟨y₁, y₁', α₁, U₁', U₁, e₁, D₁, -, -, -, -, i5, i6⟩ := data4 P hq a2
  have a3 := a1 hq
  have h2 : q.2 ∈ S4 n t t' q.1 := by
    rw [i6] at h1 ⊢
    refine (H.dyn hq).closure_sec' D₁.crit D₁.pull h1 ?_
    have := connectedComponentIn_subset _ _ a3
    rwa [i5] at this
  have h3 : Rb q.1 θ u ∈ S4 n t t' q.1 :=
    by
    have h4 : Rb q.1 θ u ∈ (E4 n t t' q.1)ᶜ := by
      by_contra h5
      rw [connectedComponentIn_eq_empty h5] at a3
      exact a3
    rw [S4, connectedComponentIn_eq h2, ← connectedComponentIn_eq a3];
    exact mem_connectedComponentIn h4
  rw [i6] at h3
  obtain ⟨k, hk⟩ := (H.dyn hq).angle_sec' H.jan D₁.crit D₁.pull hu h3
  refine hpS ?_
  rw [e6, ← X.add θ k hu]
  rcases hk with hk | hk
  · exact X.mem_sec' C Q hk hu
  · exact
      X.mem_sec₂ P.two_le (Btt.level_bdd c₀ 2)
        (fun z hz =>
          ray_surj H.boe H.eq hc fun h5 => by rw [X.gK z h5] at hz; exact lt_irrefl _ hz)
        C Q hk hu

end MLC.Tn
