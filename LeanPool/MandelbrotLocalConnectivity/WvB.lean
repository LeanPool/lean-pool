/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvA

/-! # Waves, II: the trees

Package W4, part B (hand proofs: `notes-review/W4-blueprint.md`, section 1).
* `Lv.K_off`: the petals of a level do not meet the sectors at `y'`; no petal but the first one
  meets the sector at `y`;
* `Lv.pull_lc`: the components of the preimages of the sector `Lc` at `y'`;
* `tree`: a full continuum minus these preimages is a full continuum, invariant, with nothing but
  the petal in each strip;
* `fat`: the petals of one level are not in the strips of the next level in other petals. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

/-! ## 1. The petals and the sectors at `y'` -/

lemma K_mul (L : Lv c n t t' y y' K) {w : ℂ} (hw : w ∈ K) (q : ℕ) : (f c)^[n * q] w ∈ K :=
  by rw [Function.iterate_mul]; exact L.I.maps.iterate q hw

lemma K_clos (L : Lv c n t t' y y' K) {w : ℂ} (hw : w ∈ K) :
    w ∈ closure (Sec' (Rb c) n y y' t t') := by rw [L.kf] at hw; exact hw.2 0

/-- **The petals do not meet `Lc`, and only the petal `0` meets the critical value sector.**
-/
theorem K_off (L : Lv c n t t' y y' K) {w : ℂ} (hw : w ∈ K) (j : ℕ) :
    (f c)^[j] w ∉ Pb.Lc c n y' t t' ∧ (¬n ∣ j → (f c)^[j] w ∉ Sec (Rb c) y t t') :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  have key : ¬n ∣ j → (f c)^[j] w ∉ Sec (Rb c) y t t' := fun hj h =>
    by
    have h0 : 0 < j % n := Nat.pos_of_ne_zero fun h => hj (Nat.dvd_of_mod_eq_zero h)
    have h1 := K_clos L (K_mul L hw (j / n))
    have h2 : (f c)^[j % n] ((f c)^[n * (j / n)] w) ∈ Sec (Rb c) y t t' := by
      rwa [iter_add, Nat.mod_add_div]
    obtain ⟨v, hv, hv'⟩ :=
      mem_closure_iff.1 h1 _ (L.A.secO.preimage (Pseudo.f_iter_diff c (j % n)).continuous)
        h2
    exact X.orb_off h0 (Nat.mod_lt _ L.hn) hv' hv
  refine ⟨fun h => ?_, key⟩
  by_cases hj : n ∣ j
  · obtain ⟨q, rfl⟩ := hj
    exact disjoint_left.1 (Pb.lc_clos' L.A) h (K_clos L (K_mul L hw q))
  · exact key hj (Pb.lc_sub L.A h)

/-- rays at the orbit of `y` do not meet `Lc` -/
lemma orb_lc (L : Lv c n t t' y y' K) (j : ℕ) {θ : ℝ} (h : Ld (Rb c) θ ((f c)^[j] y)) :
    Disjoint (ry (Rb c) ((f c)^[j] y) θ) (Pb.Lc c n y' t t') :=
  (L.dyn.orbit_ry L.A.hJ L.A.C j h).mono_right (Pb.lc_sub L.A)

/-! ## 2. The preimages of `Lc` -/

/-- **The component of `f^{-m}(Lc)` that contains `z`** is a sector. -/
theorem pull_lc (L : Lv c n t t' y y' K) (hcr : ∀ k, (f c)^[k] c ≠ y) (m : ℕ) :
    ∀ z,
      (f c)^[m] z ∈ Pb.Lc c n y' t t' →
        ∃ x,
          (f c)^[m] x = y' ∧
            ∃ k : ℤ,
              Ld (Rb c) ((t + (t' - t) / 2 ^ n + k) / 2 ^ m) x ∧
                Ld (Rb c) ((t' - (t' - t) / 2 ^ n + k) / 2 ^ m) x ∧
                  z ∈
                      Sec (Rb c) x ((t + (t' - t) / 2 ^ n + k) / 2 ^ m)
                        ((t' - (t' - t) / 2 ^ n + k) / 2 ^ m) ∧
                    MapsTo (f c)^[m]
                      (Sec (Rb c) x ((t + (t' - t) / 2 ^ n + k) / 2 ^ m)
                        ((t' - (t' - t) / 2 ^ n + k) / 2 ^ m))
                      (Pb.Lc c n y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num L.A
  induction m with
  | zero =>
    exact fun z hz =>
      ⟨y', rfl, 0, by simpa using L.A.l₃, by simpa using L.A.l₄, by simpa using hz,
        fun w hw => by simpa using hw⟩
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply] at hz
    obtain ⟨x, hx, k, l1, l2, h1, h2⟩ := ih _ hz
    set u := t + (t' - t) / 2 ^ n with hu
    set u' := t' - (t' - t) / 2 ^ n with hu'
    have p : (0 : ℝ) < 2 ^ m := by positivity
    have p1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have e : (u' + k) / 2 ^ m - (u + k) / 2 ^ m = (u' - u) / 2 ^ m := by ring
    have h3 : 0 < (u' - u) / 2 ^ m := div_pos (by linarith) p
    have h4 : (u' - u) / 2 ^ m < 1 := (div_lt_one p).2 (by linarith)
    obtain ⟨x₁, a1, j, a2, a3, a4, a5⟩ :=
      pullSec c x _ _ z L.hc
        (by have h := L.A.land_K L.A.l₃; rw [← hx] at h; exact Gr.fill_iter m h)
        (by linarith) (by linarith) l1 l2 (fun h => (K_off L L.I.cmem m).1 (h2 h))
        (fun h => hcr (n + m) (by rw [← iter_add, congrArg (f c)^[m] h, hx, L.map'])) h1
    have e1 :
      ∀ v : ℝ, ((v + k) / 2 ^ m + j) / 2 = (v + ((k + 2 ^ m * j : ℤ) : ℝ)) / 2 ^ (m + 1) :=
      fun v => by push_cast; rw [pow_succ]; field_simp; ring
    rw [e1, e1] at a4 a5
    rw [e1] at a2 a3
    exact
      ⟨x₁, by rw [Function.iterate_succ_apply, a1, hx], _, a2, a3, a4, fun w hw => by
        rw [Function.iterate_succ_apply]; exact h2 (a5 hw)⟩

/-! ## 3. The tree -/

/-- the two sectors in the strip that are mapped to `L` in one turn -/
def Dl (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) : Set ℂ :=
  Sec' (Rb c) n y y' t t' ∩ (f c)^[n] ⁻¹' Pb.Lc c n y' t t'

/--
the tree: the points of `E` of which no iterate by `f^{kM}` is in `f^i(Dl)`, for the petals `i ≡
i₀ (mod M)`
-/
def Tre (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (M i₀ : ℕ) (E : Set ℂ) : Set ℂ :=
  {z |
    z ∈ E ∧ ∀ k i, i < n → i % M = i₀ % M → (f c)^[k * M] z ∉ (f c)^[i] '' Dl c n t t' y y'}

lemma dl_lc {i : ℕ} (hi : i < n) {z : ℂ} (h : z ∈ (f c)^[i] '' Dl c n t t' y y') :
    (f c)^[n - i] z ∈ Pb.Lc c n y' t t' :=
  by
  obtain ⟨w, hw, rfl⟩ := h
  rw [iter_add, Nat.sub_add_cancel hi.le]; exact hw.2

/-- the petals do not meet `f^i(Dl)` -/
lemma petal_dl (L : Lv c n t t' y y' K) {w : ℂ} (hw : w ∈ K) (j : ℕ) {i : ℕ} (hi : i < n) :
    (f c)^[j] w ∉ (f c)^[i] '' Dl c n t t' y y' := fun h =>
  by
  have := dl_lc hi h
  rw [iter_add] at this
  exact (K_off L hw _).1 this

/--
a connected set that is mapped into `Lc` in `n - i` steps and meets the strip `i` is in `f^i(Dl)`
-/
lemma sub_dl (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n) {T : Set ℂ}
    (hT : IsPreconnected T) (h : (T ∩ Sp c n t t' y y' i).Nonempty)
    (hm : MapsTo (f c)^[n - i] T (Pb.Lc c n y' t t')) : T ⊆ (f c)^[i] '' Dl c n t t' y y' :=
  by
  have X := L.dyn
  have key :
    ∀ {p : ℂ} {θ : ℝ} {j : ℕ},
      Ld (Rb c) θ p → (f c)^[n - i] p = (f c)^[j] y → Disjoint T (ry (Rb c) p θ) :=
    fun {p θ j} hl e =>
    disjoint_left.2 fun z hz hz' =>
      by
      have h1 := X.map_ry (n - i) hz'
      have h2 := X.ld_iter hl (n - i)
      rw [e] at h1 h2
      exact disjoint_left.1 (orb_lc L j h2) h1 (hm hz)
  have e1 : (f c)^[n - i] ((f c)^[i] y) = (f c)^[0] y := by
    rw [iter_add, Nat.sub_add_cancel hi.le]; exact L.fix
  have e2 : (f c)^[n - i] ((f c)^[i] y') = (f c)^[0] y := by
    rw [iter_add, Nat.sub_add_cancel hi.le]; exact L.map'
  have h1 :=
    L.strip_sub hT h (key (L.ld_u i) e1) (key (X.ld_iter L.A.C.land' i) e1)
      (key (X.ld_iter L.A.l₃ i) e2) (key (X.ld_iter L.A.l₄ i) e2)
  intro z hz
  obtain ⟨w, hw, rfl⟩ := h1 hz
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  have := hm hz
  rwa [iter_add, Nat.sub_add_cancel hi.le] at this

/--
**The first exit.** A point of the strip that is in the filled set and not in `K` enters `Dl`.
-/
lemma exit (L : Lv c n t t' y y' K) {w : ℂ} (hw : w ∈ Sec' (Rb c) n y y' t t')
    (hf : w ∈ fill c) (hK : w ∉ K) : ∃ m, (f c)^[n * m] w ∈ Dl c n t t' y y' := by
  classical
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  have h : ∃ m, ((f c)^[n])^[m] w ∉ closure (Sec' (Rb c) n y y' t t') :=
    by
    by_contra h
    push Not at h
    exact hK (by rw [L.kf]; exact ⟨hf, h⟩)
  have h1 := Nat.find_spec h
  rcases hm : Nat.find h with _ | m
  · rw [hm] at h1; exact absurd (subset_closure hw) h1
  have h2 := not_not.1 (Nat.find_min h (m := m) (by omega))
  rw [hm, Function.iterate_succ_apply'] at h1
  have h3 := (Pb.clos_dec L.A (X.clos_two h2).2).resolve_left h1
  exact ⟨m, by rw [Function.iterate_mul]; exact ⟨X.clos_in h2 (Pb.lc_sub L.A h3), h3⟩⟩

/-- the frontier of a sector is on its rays -/
lemma sec_front {r : ℝ → ℝ → ℂ} {x : ℂ} {a a' : ℝ} (ho : IsOpen (Sec r x a a')) :
    frontier (Sec r x a a') ⊆ ry r x a ∪ ry r x a' := fun z hz =>
  by
  by_contra h
  rw [ho.frontier_eq] at hz
  exact hz.2 (McL.comp_rel_closed hz.1 h)

/-- B1. The hypothesis on the critical orbit holds if there is a next level (`crit_off`). -/
def Tree : Prop :=
  ∀ (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (K E : Set ℂ) (M i₀ : ℕ),
    Lv c n t t' y y' K →
      (∀ k, (f c)^[k] c ≠ y) →
        0 < M →
          M ∣ n →
            IsCompact E →
              IsConnected E →
                IsPreconnected Eᶜ →
                  E ⊆ fill c →
                    MapsTo (f c)^[M] E E →
                      (E ∩ (f c)^[i₀] '' K).Nonempty →
                        ∀ T,
                          T = Tre c n t t' y y' M i₀ E →
                            IsCompact T ∧
                              IsConnected T ∧
                                IsPreconnected Tᶜ ∧
                                  MapsTo (f c)^[M] T T ∧
                                    /- nothing else in the strip of a petal -/
                                    (∀ i < n,
                                        i % M = i₀ % M →
                                          T ∩ Sp c n t t' y y' i ⊆ (f c)^[i] '' K) ∧
                                      /- all petals of the level -/
                                      (∀ j, (f c)^[j] '' K ∩ E ⊆ T) ∧
                                        /- fat parts -/
                                        ∀ A ⊆ E,
                                          (∀ k i,
                                              i < n →
                                                i % M = i₀ % M →
                                                  Disjoint ((f c)^[k * M] '' A)
                                                    (Sp c n t t' y y' i)) →
                                            A ⊆ T

/-- **The trees.** -/
theorem tree : Tree := fun c n t t' y y' K E M i₀ L hcr hM hMn hE hEc hEf hEK hEM hne T hT => by
  have X := L.dyn
  obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num L.A
  set u := t + (t' - t) / 2 ^ n with hu
  set u' := t' - (t' - t) / 2 ^ n with hu'
  -- the removed sectors
  let P : ℕ × ℤ → ℂ → Prop := fun p x => Ld (Rb c) ((u + p.2) / 2 ^ p.1) x ∧ Ld (Rb c) ((u' + p.2)
      / 2 ^ p.1) x ∧ ∃ k i, i < n ∧ i % M = i₀ % M ∧ Sec (Rb c) x ((u + p.2) / 2 ^ p.1)
      ((u' + p.2) / 2 ^ p.1) ⊆ (f c)^[k * M] ⁻¹' ((f c)^[i] '' Dl c n t t' y y')
  let ι := {p : ℕ × ℤ // ∃ x, P p x}
  choose x hx using fun p : ι => p.property
  let V : ι → Set ℂ := fun p => Sec (Rb c) (x p) ((u + p.val.2) / 2 ^ p.val.1) ((u' + p.val.2)
      / 2 ^ p.val.1)
  have hlt : ∀ p : ℕ × ℤ, (u + p.2) / 2 ^ p.1 < (u' + p.2) / 2 ^ p.1 ∧ (u' + p.2)
      / 2 ^ p.1 < (u + p.2) / 2 ^ p.1 + 1 := fun p => by
    have q : (0 : ℝ) < 2 ^ p.1 := by positivity
    have e : (u' + p.2) / 2 ^ p.1 - (u + p.2) / 2 ^ p.1 = (u' - u) / 2 ^ p.1 := by ring
    have h3 : 0 < (u' - u) / 2 ^ p.1 := div_pos (by linarith) q
    have h4 : (u' - u) / 2 ^ p.1 < 1 := (div_lt_one q).2 (by
      linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := p.1)])
    constructor <;> linarith
  have hxf : ∀ p : ι, x p ∈ fill c := fun p => L.A.land_K (hx p).1
  have hVo : ∀ p : ι, IsOpen (V p) := fun p => ((X.ry_closed (hx p).1).union (X.ry_closed (hx
      p).2.1)).isOpen_compl.connectedComponentIn
  have hTE : T = E \ ⋃ p, V p := by
    rw [hT]; ext z; simp only [Tre, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists]
    refine and_congr_right fun hz => ⟨fun h p hp => ?_, fun h k i hi hi₀ hk => ?_⟩
    · obtain ⟨k, i, hi, hi₀, hs⟩ := (hx p).2.2
      exact h k i hi hi₀ (hs hp)
    · have h1 := dl_lc hi hk
      rw [iter_add] at h1
      obtain ⟨x₁, a1, j, a2, a3, a4, a5⟩ := pull_lc L hcr _ z h1
      have h2 : P (n - i + k * M, j) x₁ := ⟨a2, a3, k, i, hi, hi₀, by
        have h3 := sub_dl L hi (T := (f c)^[k * M] '' Sec (Rb c) x₁ ((u + j) / 2 ^ (n - i + k *
            M)) ((u' + j) / 2 ^ (n - i + k * M))) (isPreconnected_connectedComponentIn.image _
            (Pseudo.f_iter_diff c _).continuous.continuousOn)
          ⟨_, mem_image_of_mem _ a4, by obtain ⟨w, hw, e⟩ := hk; exact ⟨w, hw.1, e⟩⟩
              (by rintro _ ⟨w, hw, rfl⟩; rw [iter_add]; exact a5 hw)
        exact fun w hw => h3 (mem_image_of_mem _ hw)⟩
      refine h ⟨(n - i + k * M, j), x₁, h2⟩ ?_
      have h3 : x ⟨(n - i + k * M, j), x₁, h2⟩ = x₁ := tendsto_nhds_unique (hx ⟨(n - i + k * M,
          j), x₁, h2⟩).1 a2
      simp only [V, h3]; exact a4
  have hpet : ∀ j, (f c)^[j] '' K ∩ E ⊆ T := by
    rintro j _ ⟨⟨w, hw, rfl⟩, h2⟩
    rw [hT]
    exact ⟨h2, fun k i hi _ h => by rw [iter_add] at h; exact petal_dl L hw _ hi h⟩
  obtain ⟨e, he, he'⟩ := hne
  have heT := hpet i₀ ⟨he', he⟩
  obtain ⟨r1, r2, r3⟩ := remove ι E V e hE hEc hEf he hVo (fun p =>
      isPreconnected_connectedComponentIn) (fun p => by
      refine ⟨Rb c (((u + p.val.2) / 2 ^ p.val.1 + (u' + p.val.2) / 2 ^ p.val.1) / 2) 1,
          X.mem_sec (hxf p)
          (hlt p.val).1 (hlt p.val).2 ⟨by linarith [(hlt p.val).1],
              by linarith [(hlt p.val).1]⟩ one_pos,
          fun h => X.esc _ _ one_pos (hEK h)⟩)
    (fun p => by
      have h1 : frontier (V p) ∩ E ⊆ {x p} := fun z hz => by
        rcases sec_front (hVo p) hz.1 with h | h
        exacts [X.mem_K_ry (hEK hz.2) h, X.mem_K_ry (hEK hz.2) h]
      exact subsingleton_singleton.anti h1)
    (fun p h => by rw [hTE] at heT; exact heT.2 (mem_iUnion.2 ⟨p, h⟩))
  rw [← hTE] at r1 r2 r3
  refine ⟨r1, r2, r3, fun z hz => ?_, fun i hi hi₀ => ?_, hpet, fun A hA h => ?_⟩
  · rw [hT] at hz ⊢
    refine ⟨hEM hz.1, fun k i hi hi₀ => ?_⟩
    rw [iter_add, ← Nat.succ_mul]; exact hz.2 _ i hi hi₀
  · rintro _ ⟨hz, w, hw, rfl⟩
    rw [hT] at hz
    by_contra h
    obtain ⟨m, hm⟩ := exit L hw (Gr.fill_iter i (hEK hz.1)) fun h1 => h (mem_image_of_mem _ h1)
    obtain ⟨q, hq⟩ := hMn
    refine hz.2 (q * m) i hi hi₀ ?_
    rw [iter_add, show q * m * M + i = i + n * m by rw [hq]; ring, ← iter_add]
    exact mem_image_of_mem _ hm
  · rw [hT]
    refine fun z hz => ⟨hA hz, fun k i hi hi₀ h1 => ?_⟩
    obtain ⟨w, hw, e⟩ := h1
    exact disjoint_left.1 (h k i hi hi₀) (mem_image_of_mem _ hz) ⟨w, hw.1, e⟩

/-! ## 4. Two levels -/

/-- if there is a deeper level, the critical orbit does not meet the orbit of `y` -/
theorem crit_off {v v' : ℂ} {m : ℕ} {s s' : ℝ} {K₂ : Set ℂ} (L : Lv c n t t' y y' K)
    (L₂ : Lv c m s s' v v' K₂) (h : n < m) (k j : ℕ) : (f c)^[k] c ≠ (f c)^[j] y := fun e =>
  by
  have hm := L₂.hn
  have h1 : (f c)^[m * k] c ∈ K₂ := K_mul L₂ L₂.I.cmem k
  have h2 := (L.K_sub L₂ h).2 h1
  have h3 : (f c)^[m * k] c = (f c)^[m * k - k + j] y := by
    rw [← iter_add, ← e, iter_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hm)]
  exact L.orb_not _ (h3 ▸ L.sub h2)

/-- a petal is not in the strip of another petal -/
lemma petal_strip (L : Lv c n t t' y y' K) {i j : ℕ} (hi : i < n) (hij : j % n ≠ i) :
    Disjoint ((f c)^[j] '' K) (Sp c n t t' y y' i) :=
  disjoint_left.2 fun z hz hz' => by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨v, hv, e⟩ := hz'
    have h1 := L.maps hv
    rw [show (f c)^[n] v = (f c)^[n - i + j] w by
        rw [← iter_add, ← e, iter_add, Nat.sub_add_cancel hi.le]] at h1
    refine (K_off L hw _).2 (fun h => hij ?_) h1
    have h2 : (n - i + j) % n = 0 := Nat.mod_eq_zero_of_dvd h
    have h3 := Nat.mod_lt j L.hn
    have h4 := Nat.mod_add_div j n
    have h5 : (n - i + j % n) % n = 0 := by rw [← h2, Nat.add_mod_mod]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h5
    have h6 : q = 1 :=
      by
      have : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega
      have : q < 2 := by by_contra h; have := Nat.mul_le_mul_left n (not_lt.1 h); omega
      omega
    rw [h6, mul_one] at hq; omega

end MLC.Wv
