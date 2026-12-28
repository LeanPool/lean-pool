/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvE

/-!
# Waves, VI: sides of the obstacles

Package W4, D2 (`notes-review/W4-blueprint.md`). The obstacle of level `k` at the place `j` is
mapped by `f^{(j+1)P}` onto the petal of level `k`. A region at the obstacle between two rays of
the band is lifted to the strip 0 of the level `N` (`lift`).
There it is in the band, and its images under `f^{(j+1)P}`, `f^{(j+1)P+n_k}`, … are in the strip 0
of the level `k`. So a point of the tree in the last image comes from the obstacle.

* `Cx.nest`: the angles of the strip of a deeper level are angles of the strip of the level `N`;
  `Cx.ray_B`: the rays of the band;
* `Cx.obs_side`, **`obstSide`**.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

lemma int_zero {k : ℤ} (h : (-1 : ℝ) < k) (h' : (k : ℝ) < 1) : k = 0 := by
  have h1 : (-1 : ℤ) < k := by exact_mod_cast h
  have h2 : k < (1 : ℤ) := by exact_mod_cast h'
  omega

/-- the digits of `j` turns -/
lemma en_ints {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K)
    (e : Bool) (m : ℕ) : ∃ A : ℤ, ∀ x, 2 ^ (n * m) * hh (en t t' e) (n * m) x = x + A := by
  induction m with
  | zero => exact ⟨0, fun x => by simp [hh_zero]⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih; obtain ⟨B, hB⟩ := en_int L e
    refine ⟨B + 2 ^ n * A, fun x => ?_⟩
    rw [mul_add, mul_one, ← hh_hh, pow_add]
    push_cast; linear_combination 2 ^ n * hA (hh (en t t' e) n x) + hB x

/-- a point of the strip that is in `K` after `r` turns in the strip is in `K` -/
lemma back_all {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K) {w : ℂ}
    {r : ℕ} (h : ∀ q ≤ r, (f c)^[n * q] w ∈ Sec' (Rb c) n y y' t t')
    (h1 : (f c)^[n * r] w ∈ K) : w ∈ K :=
  by
  have h2 : ∀ q ≤ r, (f c)^[n * (r - q)] w ∈ K := fun q hq => by
    induction q with
    | zero => exact h1
    | succ q ih =>
      refine K_back L (subset_closure (h _ (by omega))) ?_
      rw [iter_add,
        show n + n * (r - (q + 1)) = n * (r - q) by
          rw [show r - q = r - (q + 1) + 1 by omega]; ring];
      exact ih (by omega)
  have h3 := h2 r le_rfl
  rwa [Nat.sub_self, mul_zero] at h3

/-- a good arc for each number of turns -/
lemma ga_ex {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K) (d : Bool)
    (r : ℕ) : ∃ u u', Ga c n t t' K d r u u' := by
  induction r with
  | zero => exact ⟨_, _, ga_zero L d⟩
  | succ r ih => obtain ⟨u, u', h⟩ := ih; exact ⟨_, _, ga_succ L h false⟩

section
variable {c y y' v v' : ℂ} {P m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}
  (H : Cx c y y' v v' P m t t' s s' K K₂ x)
namespace Cx
include H
local notation "S'" => Sec' (Rb c) P y y' t t'
local notation "GG" => G c P t t' s s' x
local notation "OO" => Og c P t t' s s' x
local notation "BB" => Bn c P t t' s s' x

/-- an angle that ends in the strip is an angle of the strip -/
lemma ang_S {α : ℝ} {p : ℂ} (hα : α ∈ Icc t t') (hp : p ∈ S') (l : Ld (Rb c) α p) :
    α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  obtain ⟨u, h1, h2⟩ := ((l.eventually (H.op_S.mem_nhds hp)).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk⟩ := H.L.A.angle_sec' h2 h1
  have : k = 0 :=
    int_zero (by rcases hk with h | h <;> linarith [h.1, h.2, hα.1, hα.2])
      (by rcases hk with h | h <;> linarith [h.1, h.2, hα.1, hα.2])
  subst this; simpa using hk

/-- **the angles of a deeper strip are angles of the strip** -/
lemma nest {n' : ℕ} {τ τ' : ℝ} {w w' : ℂ} {K' : Set ℂ} (L' : Lv c n' τ τ' w w' K') (hK : K' ⊆ K₂)
    (hτ : τ ∈ Icc s s') (hτ' : τ' ∈ Icc s s') {α : ℝ} (hα : α ∈ Icc τ (τ + (τ' - τ) / 2 ^ n')
    ∪ Icc (τ' - (τ' - τ) / 2 ^ n') τ') :
    α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  obtain ⟨m1, m2, m3, m4, m5⟩ := nums L'
  have o := H.hs; have o' := H.hs'
  have hy' : w' ∈ K' := by
    refine K_back L' ?_ (by rw [show (f c)^[n'] w' = w from L'.map']; exact L'.I.ymem)
    exact isClosed_closure.mem_of_tendsto L'.A.l₃ (by
      filter_upwards [self_mem_nhdsWithin] with v hv using
      four_clos L' (Or.inl ⟨by linarith, le_rfl⟩) hv)
  have io : ∀ β ∈ Icc τ τ', β ∈ Icc t t' := fun β hβ => ⟨by linarith [hβ.1, hτ.1, o.1],
      by linarith [hβ.2, hτ'.2, o'.2]⟩
  have a1 := H.ang_S (io τ ⟨le_rfl, m2.le⟩) (H.K₂S (hK L'.I.ymem)) L'.A.C.land
  have a2 := H.ang_S (io τ' ⟨m2.le, le_rfl⟩) (H.K₂S (hK L'.I.ymem)) L'.A.C.land'
  have a3 := H.ang_S (io _ ⟨by linarith, by linarith⟩) (H.K₂S (hK hy')) L'.A.l₃
  have a4 := H.ang_S (io _ ⟨by linarith, by linarith⟩) (H.K₂S (hK hy')) L'.A.l₄
  -- the small interval is shorter than the gap
  have two : ∀ (a : ℝ) (k : ℕ), 0 < a → 2 ≤ k → a / 2 ^ k ≤ a / 4 := fun a k ha hk => by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    exact div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
  have b1 := two (t' - t) P (by linarith) H.L.two
  have b2 := two (τ' - τ) n' (by linarith) L'.two
  have b3 : τ' - τ < t' - t := by linarith [hτ.1, hτ'.2, o.1, o'.2]
  rcases hα with h | h
  · rcases a1 with a1 | a1 <;> rcases a3 with a3 | a3
    · exact Or.inl ⟨by linarith [a1.1, h.1], by linarith [a3.2, h.2]⟩
    · exfalso; linarith [a1.2, a3.1]
    · exfalso; linarith [a1.1, a3.2]
    · exact Or.inr ⟨by linarith [a1.1, h.1], by linarith [a3.2, h.2]⟩
  · rcases a4 with a4 | a4 <;> rcases a2 with a2 | a2
    · exact Or.inl ⟨by linarith [a4.1, h.1], by linarith [a2.2, h.2]⟩
    · exfalso; linarith [a4.2, a2.1]
    · exfalso; linarith [a4.1, a2.2]
    · exact Or.inr ⟨by linarith [a4.1, h.1], by linarith [a2.2, h.2]⟩

/-- the two angles of the chain with a parameter in `(s, s')` -/
lemma en_ord (e : Bool) (j : ℕ) {u : ℝ} (hu : u ∈ Ioo s s') :
    hh (en t t' e) (P * (j + 1)) u ∈ Ioo (hh t (P * (j + 1)) s) (hh t' (P * (j + 1)) s') ∧
      hh (en t t' e) (P * (j + 1)) u ∉
        Icc (hh t (P * (j + 1)) s') (hh t' (P * (j + 1)) s) :=
  by
  obtain ⟨o1, o2, o3⟩ := H.ord j
  have h1 := hh_lt (a := en t t' e) (P * (j + 1)) hu.1;
  have h2 := hh_lt (a := en t t' e) (P * (j + 1)) hu.2
  cases e <;> simp only [en, Bool.false_eq_true, ite_false, ite_true] at h1 h2 ⊢
  exacts [⟨⟨h1, by linarith⟩, fun h => by linarith [h.1]⟩,
    ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩]

/-- **the rays of the band** -/
lemma ray_B (e : Bool) (j : ℕ) {u r : ℝ} (hu : u ∈ Icc s s') (hr : 0 < r) :
    Rb c (hh (en t t' e) (P * (j + 1)) u) r ∈ BB j :=
  by
  have h0 : ∀ u ∈ Ioo s s', Rb c (hh (en t t' e) (P * (j + 1)) u) r ∈ BB j := fun u hu =>
    by
    obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
    obtain ⟨o1, o2, o3⟩ := H.ord j
    have i1 := (H.l_io j H.hs).1; have i2 := (H.l_io j H.hs').2;
    have i3 := (H.l_io j H.hs').1; have i4 := (H.l_io j H.hs).2
    obtain ⟨h1, h2⟩ := H.en_ord e j hu
    refine
      ⟨subset_closure
          (H.dy.mem_sec (H.xf (j + 1)) (by linarith) (by linarith [i1.1, i2.2]) h1 hr),
        fun h => ?_⟩
    obtain ⟨k, hk⟩ :=
      H.dy.angle_sec Tn.hyps.jan (H.xf j) o2 (by linarith [i3.1, i4.2]) (H.inn j).1
        (H.inn j).2 hr h
    have : k = 0 :=
      int_zero (by linarith [hk.1, h1.2, i3.1, i2.2]) (by linarith [hk.2, h1.1, i4.2, i1.1])
    subst this
    rw [Int.cast_zero, add_zero] at hk; exact h2 (Ioo_subset_Icc_self hk)
  have h1 : ContinuousAt (fun u' : ℝ => Rb c (hh (en t t' e) (P * (j + 1)) u') r) u :=
    (H.dy.cont.continuousAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (hh (en t t' e) (P * (j + 1)) u, r))
            ⟨mem_univ _, hr⟩)).comp
      (f := fun u' : ℝ => (hh (en t t' e) (P * (j + 1)) u', r)) (by unfold hh; fun_prop)
  refine
    (H.cl_B j).closure_subset
      (h1.continuousWithinAt.mem_closure (s := Ioo s s') ?_ fun u' h' => h0 u' h')
  rwa [closure_Ioo H.ss.ne]

/-- **The sides of an obstacle.** `(u, u')` is a good arc of the petal of the level `n'`, `e` is
the side of the chain. -/
theorem obs_side {n' : ℕ} {τ τ' : ℝ} {w w' : ℂ} {K' : Set ℂ} (L' : Lv c n' τ τ' w w' K')
    (hK : K' ⊆ K₂) (hτ : τ ∈ Icc s s') (hτ' : τ' ∈ Icc s s') {N i₀ : ℕ} (hN : N ∣ n') {E : Set ℂ}
    (hE : E ⊆ fill c)
    {i j a l r : ℕ} (hi : i < P) (e0 : a * P + i = l + n' * r + P * (j + 1)) (hl : l < n')
        (hli : l % N = i₀ % N) {d : Bool} {u u' : ℝ} (h : Ga c n' τ τ' K' d r u u') (e : Bool) :
    Side c ((f c)^[i] '' Obs c P t t' s s' x K' j) ((f c)^[a * P] ⁻¹' Tre c n' τ τ' w w' N i₀ E)
        (2 ^ i * hh (en t t' e) (P * (j + 1)) u) (2 ^ i * hh (en t t' e) (P * (j + 1)) u') := by
  obtain ⟨Φ, b, ε, N₁, X₁⟩ := H.L.X
  obtain ⟨Φ', b', ε', N₁', X₁'⟩ := L'.X
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  obtain ⟨m1, m2, m3, m4, m5⟩ := nums L'
  have X := H.dy
  have q : (0 : ℝ) < 2 ^ i := by positivity
  have qJ : (0 : ℝ) < 2 ^ (P * (j + 1)) := by positivity
  obtain ⟨A, hA⟩ := en_ints H.L e (j + 1)
  set ex : ℝ → ℝ := hh (en t t' e) (P * (j + 1)) with hex
  have us : ∀ v ∈ Icc τ τ', v ∈ Icc s s' := fun v hv => ⟨hτ.1.trans hv.1, hv.2.trans hτ'.2⟩
  have st : ∀ v ∈ Icc s s', v ∈ Ioo t t' := fun v hv => ⟨H.hs.1.trans_le hv.1, hv.2.trans_lt
      H.hs'.2⟩
  -- the two rays end in the obstacle
  have land : ∀ v ∈ Icc τ τ', (∃ p ∈ K', Ld (Rb c) v p) → ∃ p ∈ Obs c P t t' s s' x K' j,
      Ld (Rb c) (ex v) p := fun v hv ⟨p, hp, l⟩ => by
    obtain ⟨p', h1, h2⟩ := pow_ld X (P * (j + 1)) (X.ld_add A l)
    rw [← hA v, mul_div_cancel_left₀ _ qJ.ne'] at h2
    refine ⟨p', ⟨(H.cl_B j).mem_of_tendsto h2 (by
      filter_upwards [self_mem_nhdsWithin] with r hr using H.ray_B e j (us v hv) hr), ?_⟩, h2⟩
    rw [mem_preimage, Nat.mul_comm, h1]; exact hp
  obtain ⟨p, hp, l1⟩ := land u h.mem h.land; obtain ⟨p', hp', l2⟩ := land u' h.mem' h.land'
  have hlt : ex u < ex u' := hh_lt _ h.lt
  have hwd : 2 ^ i * ex u' < 2 ^ i * ex u + 1 := by
    have h1 : 2 ^ (P * (j + 1)) * (ex u' - ex u) = u' - u := by linear_combination hA u' - hA u
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ (P * (j + 1)) := pow_le_pow_right₀ (by norm_num) (hi.le.trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_pos.2 hlt).le
    linarith [h.mem.1, h.mem'.2]
  obtain ⟨o1, o2, o3, o4, o5⟩ := H.obs L' hK j
  have hco := (Pseudo.f_iter_diff c i).continuous
  have hOf : Obs c P t t' s s' x K' j ⊆ fill c := fun z hz => H.L.I.sub (o4 hz)
  have R : Rg2 c ((f c)^[i] '' Obs c P t t' s s' x K' j) ((f c)^[i] p) ((f c)^[i] p')
      (2 ^ i * ex u) (2 ^ i * ex u') :=
    ⟨H.hc, o1.image hco, (o2.image _ hco.continuousOn).isPreconnected, Tn.borsuk _ _ o1 o3
        hco.continuousOn ((X₁.inj_i hi).mono fun z hz => subset_closure (H.B_sub j hz.1)),
        by rintro _ ⟨w, hw, rfl⟩; exact X.mem_iter (hOf hw) i,
      mem_image_of_mem _ hp, mem_image_of_mem _ hp', X.ld_iter l1 i, X.ld_iter l2 i,
          mul_lt_mul_of_pos_left hlt q, hwd⟩
  refine ⟨R.lt, R.lt1, _, R.hz, _, R.hz', R.l, R.l', disjoint_left.2 fun z hz hzR => ?_⟩
  -- the angles of the arc
  have arc : ∀ θ ∈ Ioo (ex u) (ex u'), ∃ σ ∈ Ioo u u', θ = ex σ := fun θ hθ => hh_ex _ _ hθ
  have usI : ∀ σ ∈ Ioo u u', σ ∈ Ioo s s' := fun σ hσ => ⟨(us _ h.mem).1.trans_lt hσ.1,
      hσ.2.trans_le (us _ h.mem').2⟩
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := lift H.L hi R fun θ hθ => by
    obtain ⟨σ, hσ, rfl⟩ := arc θ hθ
    have := H.lr j (st σ (Ioo_subset_Icc_self (usI σ hσ)))
    cases e
    exacts [Or.inl this.1, Or.inr this.2]
  have hm : (ex u + ex u') / 2 ∈ Ioo (ex u) (ex u') := ⟨by linarith, by linarith⟩
  have clN : ∀ θ ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t',
      Rb c θ 1 ∈ closure S' := fun θ hθ => subset_closure (ray_strip0 H.L hθ one_pos)
  -- `W` is in the band
  have hWB : W ⊆ BB j := by
    obtain ⟨g1, g2, g3⟩ := H.ord j
    have i1 := H.lr j H.hs; have i2 := H.lr j H.hs'
    have av : ∀ α p₀, Ld (Rb c) α p₀ → α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t)
        / 2 ^ P) t' → α ∉ Ioo (hh t (P * (j + 1)) s) (hh t (P * (j + 1)) s') → α ∉ Ioo (hh t' (P *
        (j + 1)) s) (hh t' (P * (j + 1)) s') → Disjoint W (ry (Rb c) p₀ α) :=
      fun α p₀ l hα h1 h2 => disjoint_left.2 fun w hw => by
        refine w5 0 α p₀ l (fun θ hθ => ?_) (clN α hα) (fun θ hθ k ek => ?_) w hw
        · obtain ⟨σ, hσ, rfl⟩ := arc θ hθ
          rw [pow_zero, one_mul]; exact subset_closure (H.B_sub j (H.ray_B e j
              (Ioo_subset_Icc_self (usI σ hσ)) one_pos))
        · obtain ⟨σ, hσ, rfl⟩ := arc θ hθ
          have j1 := (H.en_ord e j (usI σ hσ))
          have i1' := (H.l_io j H.hs).1; have i2' := (H.l_io j H.hs').2
          rw [pow_zero, one_mul] at ek
          have hα' : α ∈ Ioo t t' := by rcases hα with h | h <;> constructor <;> linarith [h.1, h.2]
          have : k = 0 := int_zero (by linarith [j1.1.1, hα'.2, i1'.1]) (by linarith [j1.1.2,
              hα'.1, i2'.2])
          subst this
          rw [Int.cast_zero, add_zero] at ek
          have c1 := hh_lt (a := en t t' e) (P * (j + 1)) (usI σ hσ).1; have c2 := hh_lt (a :=
              en t t' e) (P * (j + 1)) (usI σ hσ).2
          rw [← hex, ek] at c1 c2
          cases e
          exacts [h1 ⟨c1, c2⟩, h2 ⟨c1, c2⟩]
    have ray := w4 _ hm 1 one_pos
    have rayB : Rb c ((ex u + ex u') / 2) 1 ∈ BB j := by
      obtain ⟨σ, hσ, e1⟩ := arc _ hm
      rw [e1]; exact H.ray_B e j (Ioo_subset_Icc_self (usI σ hσ)) one_pos
    have rayO : Rb c ((ex u + ex u') / 2) 1 ∈ OO j := by
      obtain ⟨σ, hσ, e1⟩ := arc _ hm
      rw [e1]; exact H.dy.mem_sec (H.xf (j + 1)) (by linarith) (by linarith [i1.1.1, i2.2.2])
          (H.en_ord e j (usI σ hσ)).1 one_pos
    have a1 := av _ _ (H.out j).1 (Or.inl i1.1) (fun h => lt_irrefl _ h.1) (fun h => by linarith
        [h.1])
    have a2 := av _ _ (H.out j).2 (Or.inr i2.2) (fun h => by linarith [h.2]) (fun h => lt_irrefl _
        h.2)
    have a3 := av _ _ (H.inn j).1 (Or.inl i2.1) (fun h => lt_irrefl _ h.2) (fun h => by linarith
        [h.1])
    have a4 := av _ _ (H.inn j).2 (Or.inr i1.2) (fun h => by linarith [h.2]) (fun h => lt_irrefl _
        h.1)
    refine fun z hz => ⟨subset_closure ?_, fun hG => ?_⟩
    · have := w1.subset_connectedComponentIn ray (F := (ry (Rb c) (x (j + 1)) (hh t (P * (j + 1))
        s) ∪ ry (Rb c) (x (j + 1)) (hh t' (P * (j + 1)) s'))ᶜ) fun z hz h => h.elim
        (disjoint_left.1 a1 hz) (disjoint_left.1 a2 hz)
      rw [← connectedComponentIn_eq rayO] at this; exact this hz
    · have := w1.subset_connectedComponentIn hz (F := (ry (Rb c) (x j) (hh t (P * (j + 1)) s')
        ∪ ry (Rb c) (x j) (hh t' (P * (j + 1)) s))ᶜ) fun z hz h => h.elim (disjoint_left.1 a3 hz)
        (disjoint_left.1 a4 hz)
      rw [← connectedComponentIn_eq hG] at this; exact rayB.2 (this ray)
  -- the images are in the strip of the level `n'`
  have hst : ∀ q ≤ r, ∀ w₀ ∈ W, (f c)^[n' * q] ((f c)^[P * (j + 1)] w₀) ∈ Sec' (Rb c)
      n' w w' τ τ' := fun q hq => by
    have ang : ∀ θ ∈ Ioo (ex u) (ex u'), ∃ φ ∈ Ioo τ (τ + (τ' - τ) / 2 ^ n') ∪ Ioo (τ' - (τ' - τ)
        / 2 ^ n') τ', ∃ a : ℤ, 2 ^ (n' * q + P * (j + 1)) * θ = φ + a := fun θ hθ => by
      obtain ⟨σ, hσ, rfl⟩ := arc θ hθ
      obtain ⟨φ, hφ, a, ha⟩ := h.str q hq σ hσ
      refine ⟨φ, hφ, a + 2 ^ (n' * q) * A, ?_⟩
      rw [pow_add]
      push_cast
      linear_combination 2 ^ (n' * q) * hA σ + ha
    have dis : ∀ α p₀, Ld (Rb c) α p₀ → α ∈ Icc τ τ' → α ∈ Icc τ (τ + (τ' - τ) / 2 ^ n')
        ∪ Icc (τ' - (τ' - τ) / 2 ^ n') τ' → α ∉ Ioo τ (τ + (τ' - τ) / 2 ^ n') ∪ Ioo (τ' - (τ' - τ)
        / 2 ^ n') τ' →
        Disjoint ((f c)^[n' * q + P * (j + 1)] '' W) (ry (Rb c) ((f c)^[0] p₀) (2 ^ 0 * α)) :=
            fun α p₀ l hα h1 h2 => by
      rw [pow_zero, one_mul, Function.iterate_zero, id]
      refine disjoint_left.2 ?_
      rintro _ ⟨w₀, hw, rfl⟩
      refine w5 _ α p₀ l (fun θ hθ => ?_) (clN α (H.nest L' hK hτ hτ' h1)) (fun θ hθ k ek => ?_)
          w₀ hw
      · obtain ⟨φ, hφ, a, ha⟩ := ang θ hθ
        rw [ha, X.add _ _ one_pos]; exact clN φ (H.nest L' hK hτ hτ' (hφ.imp (fun h =>
            Ioo_subset_Icc_self h) fun h => Ioo_subset_Icc_self h))
      obtain ⟨φ, hφ, a, ha⟩ := ang θ hθ
      have e' : φ = α + ((k - a : ℤ) : ℝ) := by push_cast; linarith
      have hφ' : φ ∈ Ioo τ τ' := by rcases hφ with h | h <;> constructor <;> linarith [h.1, h.2]
      have k0 : k - a = 0 := int_zero (by linarith [hα.2, hφ'.1]) (by linarith [hα.1, hφ'.2])
      rw [k0, Int.cast_zero, add_zero] at e'
      exact h2 (e' ▸ hφ)
    have h1 := L'.strip_sub (i := 0) (w1.image _ (Pseudo.f_iter_diff c (n' * q + P * (j +
        1))).continuous.continuousOn) ⟨Rb c (2 ^ (n' * q + P * (j + 1)) * ((ex u + ex u') / 2))
        (2 ^ (n' * q + P * (j + 1)) * 1), ⟨_, w4 _ hm 1 one_pos, X.step_iter _ _ _ one_pos⟩, by
        obtain ⟨φ, hφ, a, ha⟩ := ang _ hm
        rw [Sp, Function.iterate_zero, image_id, ha, X.add _ _ (by positivity)]; exact ray_strip0
            L' hφ (by positivity)⟩
      (dis τ w L'.A.C.land ⟨le_rfl, m2.le⟩ (Or.inl ⟨le_rfl, by linarith⟩) (by rintro (h | h)
          <;> linarith [h.1, h.2])) (dis τ' w L'.A.C.land' ⟨m2.le, le_rfl⟩ (Or.inr ⟨by linarith,
          le_rfl⟩) (by rintro (h | h) <;> linarith [h.1, h.2]))
      (dis _ w' L'.A.l₃ ⟨by linarith, by linarith⟩ (Or.inl ⟨by linarith, le_rfl⟩)
          (by rintro (h | h) <;> linarith [h.1, h.2])) (dis _ w' L'.A.l₄ ⟨by linarith,
          by linarith⟩ (Or.inr ⟨le_rfl, by linarith⟩) (by rintro (h | h) <;> linarith [h.1, h.2]))
    intro w₀ hw
    have := h1 (mem_image_of_mem _ hw)
    rwa [Sp, Function.iterate_zero, image_id, ← iter_add] at this
  -- the point is in the obstacle
  obtain ⟨w₀, hw, rfl⟩ : z ∈ (f c)^[i] '' W := by rw [w3]; exact hzR
  have e1 : (f c)^[a * P] ((f c)^[i] w₀) = (f c)^[l] ((f c)^[n' * r] ((f c)^[P * (j + 1)] w₀)) :=
      by rw [iter_add, iter_add, iter_add, e0]
  rw [mem_preimage, e1] at hz
  obtain ⟨k, hk, hk'⟩ := tre_strip L' hN hE hl hli hz (mem_image_of_mem _ (hst r le_rfl w₀ hw))
  have h1 : (f c)^[n' * r] ((f c)^[P * (j + 1)] w₀) ∈ K' := by rw [← X₁'.inj_i
      hl (X₁'.cl hk) (subset_closure (hst r le_rfl w₀ hw)) hk']; exact hk
  have h2 := back_all L' (fun q hq => hst q hq w₀ hw) h1
  exact connectedComponentIn_subset _ _ (w3 ▸ mem_image_of_mem _ hw : (f c)^[i] w₀ ∈ Rgn c ((f
      c)^[i] '' Obs c P t t' s s' x K' j) ((f c)^[i] p) ((f c)^[i] p') (2 ^ i * ex u)
      (2 ^ i * ex u'))
    (Or.inl ⟨w₀, ⟨hWB hw, by rw [mem_preimage, Nat.mul_comm]; exact h2⟩, rfl⟩)
end Cx
end

section levels
variable (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ) (x : ℕ → ℂ)

/--
D2: the obstacle `f^i(Ob k j)` at the time `m = s P`; `ε` = the two sides of the chain, `d` = any
side of the petal `l` in the image. The class condition: fat `M = n (N-1)`: always; thin `M = n
(N+1)`, `i₀ = i + (q-1)P`: if `q ∣ s`, `q ∣ j`.
-/
def ObstSide : Prop :=
  Nst c (N + 2) n t t' y y' K →
    1 ≤ N →
      Chn c N n t t' y K x →
        ∀ k,
          k = N + 1 ∨ k = N + 2 →
            ∀ (M i₀ : ℕ) (E : Set ℂ),
              0 < M →
                M ∣ n k →
                  E ⊆ fill c →
                    ∀ i < n N,
                      ∀ j s,
                        j < s →
                          (i + (s - j - 1) * n N) % M = i₀ % M →
                            ∀ l,
                              l = (i + (s - j - 1) * n N) % n k →
                                ∀ T,
                                  T = Tre c (n k) (t k) (t' k) (y k) (y' k) M i₀ E →
                                    ∀ d (ε : Bool),
                                      ∃ X : ℝ × ℝ,
                                        (if ε then
                                            hh (t' N) (n N * (j + 1)) (t k) ≤ X.1 ∧
                                              X.2 ≤ hh (t' N) (n N * (j + 1)) (t' k)
                                          else
                                            hh (t N) (n N * (j + 1)) (t k) ≤ X.1 ∧
                                              X.2 ≤ hh (t N) (n N * (j + 1)) (t' k)) ∧
                                          Onto (s * n N) (2 ^ i * X.1, 2 ^ i * X.2)
                                              (sd (n k) (t k) (t' k) l d) ∧
                                            Side c ((f c)^[i] '' Ob c N n t t' K x k j)
                                              ((f c)^[s * n N] ⁻¹' T) (2 ^ i * X.1)
                                              (2 ^ i * X.2)

variable {c N n t t' y y' K x}

/-- the levels `N+1`, `N+2` in the level `N+1` -/
lemma lv_in (S : Nst c (N + 2) n t t' y y' K) {k : ℕ} (hk : k = N + 1 ∨ k = N + 2) :
    Lv c (n k) (t k) (t' k) (y k) (y' k) (K k) ∧
      K k ⊆ K (N + 1) ∧
        t k ∈ Icc (t (N + 1)) (t' (N + 1)) ∧ t' k ∈ Icc (t (N + 1)) (t' (N + 1)) :=
  by
  have L := S.lv (N + 1) (by omega) (by omega)
  rcases hk with rfl | rfl
  · exact ⟨L, Subset.rfl, ⟨le_rfl, L.A.C.lt.le⟩, ⟨L.A.C.lt.le, le_rfl⟩⟩
  · have L' := S.lv (N + 2) (by omega) le_rfl
    have h : n (N + 1) < n (N + 2) := S.mono (by omega) le_rfl
    exact
      ⟨L', (L.K_sub L' h).1, Ioo_subset_Icc_self (L.isDeep L' h).mem,
        Ioo_subset_Icc_self (L.isDeep L' h).mem'⟩

/-- **The sides of the obstacles.** -/
theorem obstSide : ObstSide c N n t t' y y' K x :=
  fun S hN C k hk M i₀ E _ hM hE i hi j s hj hcl l hl T hT d ε =>
  by
  have H := cx_of S hN C
  obtain ⟨L', hK, hτ, hτ'⟩ := lv_in S hk
  have hn : 0 < n k := by have := L'.two; omega
  set b := i + (s - j - 1) * n N with hb
  have hln : l < n k := hl ▸ Nat.mod_lt _ hn
  have hbl : b = l + n k * (b / n k) := by rw [hl, Nat.mod_add_div]
  have e0 : s * n N + i = l + n k * (b / n k) + n N * (j + 1) :=
    by
    rw [← hbl, hb]; obtain ⟨g, rfl⟩ : ∃ g, s = g + j + 1 := ⟨s - j - 1, by omega⟩
    rw [show g + j + 1 - j - 1 = g by omega]; ring
  obtain ⟨u, u', G⟩ := ga_ex L' d (b / n k)
  obtain ⟨A, hA⟩ := en_ints H.L ε (j + 1)
  have hs :=
    H.obs_side L' hK hτ hτ' (i₀ := i₀) hM hE hi e0 hln
      (by rw [hl, Nat.mod_mod_of_dvd _ hM]; exact hcl) G ε
  refine
    ⟨(hh (en (t N) (t' N) ε) (n N * (j + 1)) u, hh (en (t N) (t' N) ε) (n N * (j + 1)) u'),
      ?_, ?_, by rw [ob_eq H, hT]; exact hs⟩
  · have h1 := hh_le (a := en (t N) (t' N) ε) (n N * (j + 1)) G.mem.1;
    have h2 := hh_le (a := en (t N) (t' N) ε) (n N * (j + 1)) G.mem'.2
    cases ε <;> simp only [en, Bool.false_eq_true, ite_false, ite_true] at h1 h2 ⊢ <;>
      exact ⟨h1, h2⟩
  · obtain ⟨a, a1, a2⟩ := G.onto
    have e2 :
      ∀ z : ℝ,
        (2 : ℝ) ^ (s * n N) * (2 ^ i * hh (en (t N) (t' N) ε) (n N * (j + 1)) z) =
          2 ^ l * (2 ^ (n k * (b / n k)) * z) + ((2 ^ (l + n k * (b / n k)) * A : ℤ) : ℝ) :=
      fun z => by rw [← mul_assoc, ← pow_add, e0, pow_add, mul_assoc, hA]; push_cast; ring
    rw [sd_eq]
    exact
      ⟨2 ^ l * a + 2 ^ (l + n k * (b / n k)) * A, by simp only [e2, a1]; push_cast; ring, by
        simp only [e2, a2]; push_cast; ring⟩
end levels

end MLC.Wv
