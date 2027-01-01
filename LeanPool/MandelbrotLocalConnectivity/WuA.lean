/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvE

/-!
# Waves, VI: separation

Package W4, D3, D4, E2 (`notes-review/W4-blueprint.md`; statements of
`notes-review/tests/BlueW.lean`).

* **`separ`** (D3): an obstacle with one ray on each side separates what is before the place `j`
  from what is not before the place `j+1`;
* **`island`** (D4): the island of level `N+2` through a thin obstacle stays in the petal `P_j`;
* **`behind`** (E2): what is seen from the arc `(b, a+1)` of a continuum `E` is not in a sector
  `(e, e')` at a point of `E`, `a < e < e' < b`. `E` need not be full: `compl_comp` fills it.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-! ## 1. The complement of a component -/

/--
the closure of a component of the complement of a closed set is in the component and the set
-/
lemma clos_comp (E : Set ℂ) (p : ℂ) :
    closure (connectedComponentIn Eᶜ p) ⊆ connectedComponentIn Eᶜ p ∪ E := fun z hz =>
  by
  by_cases h : z ∈ E
  · exact Or.inr h
  refine Or.inl ?_
  by_cases hp : p ∈ Eᶜ
  · exact
      (isPreconnected_connectedComponentIn.subset_closure
            (subset_insert z _ |>.trans' Subset.rfl)
            (insert_subset hz subset_closure)).subset_connectedComponentIn
        (Or.inr (mem_connectedComponentIn hp))
        (insert_subset h (connectedComponentIn_subset _ _)) (mem_insert _ _)
  · rw [connectedComponentIn_eq_empty hp] at hz; simp at hz

/--
**The complement of a component of the complement of a closed connected set is connected.**
-/
theorem compl_comp {E : Set ℂ} (hE : IsClosed E) (hc : IsConnected E) (p : ℂ) :
    IsPreconnected (connectedComponentIn Eᶜ p)ᶜ :=
  by
  obtain ⟨x, hx⟩ := hc.nonempty
  refine isPreconnected_of_forall x fun z hz => ?_
  by_cases hzE : z ∈ E
  · exact
      ⟨E, fun w hw hw' => connectedComponentIn_subset _ _ hw' hw, hx, hzE,
        hc.isPreconnected⟩
  set V := connectedComponentIn Eᶜ z with hV
  have hzV : z ∈ V := mem_connectedComponentIn hzE
  have hVo : IsOpen V := hE.isOpen_compl.connectedComponentIn
  have h1 : (closure V ∩ E).Nonempty := by
    by_contra h
    have h2 : IsClosed V :=
      isClosed_of_closure_subset fun w hw =>
        (clos_comp E z hw).resolve_right fun h' => h ⟨w, hw, h'⟩
    have h3 : V = univ := IsClopen.eq_univ ⟨h2, hVo⟩ ⟨z, hzV⟩
    exact connectedComponentIn_subset _ _ (h3 ▸ mem_univ x : x ∈ V) hx
  obtain ⟨w, hw, hwE⟩ := h1
  refine
    ⟨closure V ∪ E, ?_, Or.inr hx, Or.inl (subset_closure hzV),
      isPreconnected_connectedComponentIn.closure.union w hw hwE hc.isPreconnected⟩
  rintro u (hu | hu) hu'
  · rcases clos_comp E z hu with h | h
    · exact hz (by rw [connectedComponentIn_eq hu', ← connectedComponentIn_eq h]; exact hzV)
    · exact connectedComponentIn_subset _ _ hu' h
  · exact connectedComponentIn_subset _ _ hu' hu

/-! ## 2. The region behind (E2) -/

/--
E2, the topological half of (6.3): what is seen from the arc `(b, a+1)` of `∂E` is not in the
sector `(e, e')` at a point of `E`
-/
def Behind : Prop :=
  ∀ (c : ℂ) (E : Set ℂ) (x z z' : ℂ) (a b e e' : ℝ),
    c ∈ M →
      IsCompact E →
        IsConnected E →
          E ⊆ fill c →
            x ∈ E →
              z ∈ E →
                z' ∈ E →
                  a < e →
                    e < e' →
                      e' < b →
                        b < a + 1 →
                          Ld (Rb c) a z →
                            Ld (Rb c) b z' →
                              Ld (Rb c) e x →
                                Ld (Rb c) e' x →
                                  Disjoint (closure (Rgn c E z' z b (a + 1)))
                                    (Sec (Rb c) x e e')

theorem behind : Behind := fun c E x z z' a b e e' hc hE hEc hEf hx hz hz' h1 h2 h3 h4 la lb le
    le' => by
  have X := dynM hc
  have hla : Ld (Rb c) (a + 1) z := by simpa using X.ld_add 1 la
  -- the filled set
  set p := Rb c ((b + (a + 1)) / 2) 1 with hp
  set U := connectedComponentIn Eᶜ p with hU
  have hUo : IsOpen U := hE.isClosed.isOpen_compl.connectedComponentIn
  have hpE : p ∉ E := fun h => X.esc _ _ one_pos (hEf h)
  have hfull : (fill c)ᶜ ⊆ U := fun w hw => by
    obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc hw
    refine (X.box_conn (min θ ((b + (a + 1)) / 2) - 1) (max θ ((b + (a + 1)) / 2)
        + 1)).subset_connectedComponentIn ⟨((b + (a + 1)) / 2, 1), ⟨⟨?_, ?_⟩, mem_Ioi.2 one_pos⟩,
        rfl⟩ ?_ ⟨(θ, u), ⟨⟨?_, ?_⟩, hu⟩, rfl⟩
    · linarith [min_le_right θ ((b + (a + 1)) / 2)]
    · linarith [le_max_right θ ((b + (a + 1)) / 2)]
    · rintro _ ⟨q, hq, rfl⟩ h; exact X.esc _ _ hq.2 (hEf h)
    · linarith [min_le_left θ ((b + (a + 1)) / 2)]
    · linarith [le_max_left θ ((b + (a + 1)) / 2)]
  have hEU : E ⊆ Uᶜ := fun w hw h => connectedComponentIn_subset _ _ h hw
  have hUf : Uᶜ ⊆ fill c := compl_subset_comm.1 hfull
  have R : Rg2 c Uᶜ z' z b (a + 1) := ⟨hc, (Tn.fill_compact hc).of_isClosed_subset
      hUo.isClosed_compl hUf, compl_comp hE.isClosed hEc p, by rw [compl_compl]; exact
      isPreconnected_connectedComponentIn, hUf, hEU hz', hEU hz, lb, hla, h4, by linarith⟩
  -- the region does not see the difference
  have h5 : Rgn c E z' z b (a + 1) ⊆ Rgn c Uᶜ z' z b (a + 1) := by
    have h6 : Rgn c E z' z b (a + 1) ⊆ U := connectedComponentIn_mono _ (compl_subset_compl.2
        subset_union_left)
    have h7 : p ∈ (E ∪ (ry (Rb c) z' b ∪ ry (Rb c) z (a + 1)))ᶜ := fun h => R.off (θ :=
        (b + (a + 1)) / 2) ⟨by linarith, by linarith⟩ one_pos (h.imp_left fun h => hEU h)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h7) fun w hw => ?_
    rintro (h | h)
    · exact h (h6 hw)
    · exact connectedComponentIn_subset _ _ hw (Or.inr h)
  have noint : ∀ θ, a < θ → θ < b → ∀ k : ℤ, θ + k ∉ Ioo b (a + 1) := fun θ g1 g2 k hk => by
    have g3 : (0 : ℝ) < k := by linarith [hk.1]
    have g4 : (k : ℝ) < 1 := by linarith [hk.2]
    have g3 : (0 : ℤ) < k := by exact_mod_cast g3
    have g4 : k < (1 : ℤ) := by exact_mod_cast g4
    omega
  have hxf := hEf hx
  have d1 := R.rys le (noint e h1 (by linarith))
  have d2 := R.rys le' (noint e' (by linarith) h3)
  have hSo : IsOpen (Sec (Rb c) x e e') := ((X.ry_closed le).union (X.ry_closed
      le')).isOpen_compl.connectedComponentIn
  refine Disjoint.closure_left ?_ hSo
  refine disjoint_left.2 fun w hw hw' => ?_
  -- otherwise the region is in the sector
  have h8 : Rgn c Uᶜ z' z b (a + 1) ⊆ Sec (Rb c) x e e' := by
    unfold Sec at hw' ⊢
    rw [connectedComponentIn_eq hw']
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (h5 hw) fun u hu => by
      rintro (h | h)
      · exact disjoint_left.1 d1 hu h
      · exact disjoint_left.1 d2 hu h
  obtain ⟨k, k1, k2⟩ := X.angle_sec Tn.hyps.jan hxf h2 (by linarith) le le' one_pos (h8 R.mid)
  have g3 : (-1 : ℝ) < k := by linarith
  have g4 : (k : ℝ) < 0 := by linarith
  exact int_no g3 g4

/-! ## 3. Separation by an obstacle (D3) -/

/-- no translate of `p` is in the arc -/
lemma arc_no {p u u' : ℝ} (h1 : p ≤ u) (h2 : u' ≤ p + 1) (k : ℤ) : p + k ∉ Ioo u u' := fun hk => by
  have g3 : (0 : ℝ) < k := by linarith [hk.1]
  have g4 : (k : ℝ) < 1 := by linarith [hk.2]
  have g3 : (0 : ℤ) < k := by exact_mod_cast g3
  have g4 : k < (1 : ℤ) := by exact_mod_cast g4
  omega

lemma arc_no' {p u u' : ℝ} (h1 : u' ≤ p) (h2 : p - 1 ≤ u) (k : ℤ) : p + k ∉ Ioo u u' := fun hk => by
  have h3 := arc_no (p := p - 1) (u := u) (u' := u') h2 (by linarith) (k + 1)
  exact h3 (by push_cast; constructor <;> linarith [hk.1, hk.2])

/-- a connected set that meets a sector and not its rays is in it -/
lemma sub_sec {c x w : ℂ} {s s' : ℝ} {W : Set ℂ} (hW : IsPreconnected W) (hw : w ∈ W)
    (hw' : w ∈ Sec (Rb c) x s s') (h1 : Disjoint W (ry (Rb c) x s))
    (h2 : Disjoint W (ry (Rb c) x s')) : W ⊆ Sec (Rb c) x s s' :=
  by
  unfold Sec at hw' ⊢
  rw [connectedComponentIn_eq hw']
  refine hW.subset_connectedComponentIn hw fun u hu => ?_
  rintro (h | h)
  · exact disjoint_left.1 h1 hu h
  · exact disjoint_left.1 h2 hu h

/-- a sector does not meet a ray of an angle outside, if the end is not in it -/
lemma sec_ry {c x q : ℂ} {s s' θ : ℝ} (hc : c ∈ M) (hx : x ∈ fill c) (h0 : s < s')
    (h1 : s' < s + 1) (l : Ld (Rb c) s x) (l' : Ld (Rb c) s' x)
    (hθ : ∀ k : ℤ, θ + k ∉ Ioo s s') (hq : q ∉ Sec (Rb c) x s s') :
    Disjoint (Sec (Rb c) x s s') (ry (Rb c) q θ) :=
  disjoint_left.2 fun w hw hw' =>
    by
    rcases hw' with rfl | ⟨v, hv, rfl⟩
    · exact hq hw
    · obtain ⟨k, hk⟩ := (dynM hc).angle_sec Tn.hyps.jan hx h0 h1 l l' hv hw
      exact hθ k hk

section levels
variable (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ) (x : ℕ → ℂ)

/--
D3: the obstacle with one ray on each side separates what is before the place `j` from what is not
before the place `j+1`
-/
def Separ : Prop :=
  Nst c (N + 2) n t t' y y' K →
    1 ≤ N →
      Chn c N n t t' y K x →
        ∀ k,
          k = N + 1 ∨ k = N + 2 →
            ∀ i < n N,
              ∀ j,
                ∀ S,
                  S = (f c)^[i] '' Ob c N n t t' K x k j →
                    ∀
                      a ∈
                        Icc (hh (t N) (n N * (j + 1)) (t k))
                          (hh (t N) (n N * (j + 1)) (t' k)),
                      ∀
                        b ∈
                          Icc (hh (t' N) (n N * (j + 1)) (t k))
                            (hh (t' N) (n N * (j + 1)) (t' k)),
                        ∀ z ∈ S,
                          ∀ z' ∈ S,
                            Ld (Rb c) (2 ^ i * a) z →
                              Ld (Rb c) (2 ^ i * b) z' →
                                ∀ C,
                                  IsPreconnected C →
                                    Disjoint C
                                        (S ∪
                                          (ry (Rb c) z (2 ^ i * a) ∪
                                            ry (Rb c) z' (2 ^ i * b))) →
                                      (C ∩ closure (Gs c N n t t' x i j)).Nonempty →
                                        C ⊆ Gs c N n t t' x i (j + 1)

/--
D4 (step 3): the island of level `N+2` through a thin obstacle stays in the petal `P_j`; with the
last clause of `Obst` two such islands are different
-/
def Island : Prop :=
  Nst c (N + 2) n t t' y y' K →
    1 ≤ N →
      Chn c N n t t' y K x →
        ∀ i < n N,
          ∀ j m,
            (j + 1) * n N ≤ m →
              ∀ z ∈ (f c)^[i] '' Ob c N n t t' K x (N + 2) j,
                connectedComponentIn ((f c)^[m] ⁻¹' PBw.Lit c (n (N + 2))) z ⊆
                  (f c)^[i] '' Ob c N n t t' K x (N + 1) j

variable {c N n t t' y y' K x}

theorem separ : Separ c N n t t' y y' K x := fun S hN C k hk i hi j T hT a ha b hb z hz z' hz' la
    lb D hD hdis hne => by
  have H := cx_of S hN C
  have hc := H.hc
  have X := dynM hc
  obtain ⟨o1, o2, o3, o4, -, -, -, -, o5, -⟩ := obst S hN C i hi k hk j T hT
  have hTf : T ⊆ fill c := o4.trans (by rintro _ ⟨w, hw, rfl⟩; exact X.mem_iter (H.L.I.sub hw) i)
  -- the angles of the level `k`
  have hk' : t (N + 1) ≤ t k ∧ t' k ≤ t' (N + 1) := by
    rcases hk with rfl | rfl
    · exact ⟨le_rfl, le_rfl⟩
    · have := H.L₂.isDeep (S.lv (N + 2) (by omega) le_rfl) (S.mono (by omega) le_rfl)
      exact ⟨this.mem.1.le, this.mem'.2.le⟩
  have q : (0 : ℝ) < 2 ^ i := by positivity
  have a1 := mul_le_mul_of_nonneg_left ((hh_le _ hk'.1).trans ha.1) q.le
  have a2 := mul_le_mul_of_nonneg_left (ha.2.trans (hh_le _ hk'.2)) q.le
  have b1 := mul_le_mul_of_nonneg_left ((hh_le _ hk'.1).trans hb.1) q.le
  have b2 := mul_le_mul_of_nonneg_left (hb.2.trans (hh_le _ hk'.2)) q.le
  have od := H.ord' j
  have c1 := mul_le_mul_of_nonneg_left od.1 q.le
  have c2 := mul_le_mul_of_nonneg_left od.2 q.le
  obtain ⟨κ, k0, k0', k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi j
  obtain ⟨κ', l0, l0', l1, l2, l3, l4, l5, l6⟩ := H.gi_ang hi (j + 1)
  obtain rfl : κ' = κ := l0'.trans k0'.symm
  obtain ⟨h0, h1, h2⟩ := H.gi_ld i j
  obtain ⟨h0', h1', h2'⟩ := H.gi_ld i (j + 1)
  change (D ∩ closure (Gi c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x i j)).Nonempty at hne
  change Disjoint T (Gi c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x i j) at o5
  change D ⊆ Gi c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x i (j + 1)
  have hGo := H.op_Gi i j
  unfold Gi at hne o5 hGo ⊢
  rw [k0] at h2 hne o5 hGo; rw [l0] at h2' ⊢
  have lb' : Ld (Rb c) (2 ^ i * b - κ') z' := by have := X.ld_add (-κ') lb; rwa [Int.cast_neg,
      ← sub_eq_add_neg] at this
  have eb : ry (Rb c) z' (2 ^ i * b) = ry (Rb c) z' (2 ^ i * b - κ') := by rw [← X.ry_add (2 ^ i *
      b) (-κ'), Int.cast_neg, ← sub_eq_add_neg]
  rw [eb] at hdis
  have R : Rg2 c T z z' (2 ^ i * a) (2 ^ i * b - κ') := ⟨hc, o1, o2.isPreconnected, o3, hTf, hz,
      hz', la, lb', by linarith, by linarith⟩
  set A := 2 ^ i * hh (t N) (n N * (j + 1)) (t' (N + 1)) with hA
  set B := 2 ^ i * hh (t' N) (n N * (j + 1)) (t (N + 1)) - κ' with hB
  have hAB : A < B := by linarith
  have hB1 : B < A + 1 := by linarith
  -- the sector before the place `j` misses the obstacle and the rays
  have d1 := sec_ry (θ := 2 ^ i * a) hc h0 hAB hB1 h1 h2 (arc_no (by linarith) (by linarith))
      (disjoint_left.1 o5 hz)
  have d2 := sec_ry (θ := 2 ^ i * b - κ') hc h0 hAB hB1 h1 h2 (arc_no' (by linarith)
      (by linarith)) (disjoint_left.1 o5 hz')
  obtain ⟨w, hwD, hw⟩ := hne
  set F := T ∪ (ry (Rb c) z (2 ^ i * a) ∪ ry (Rb c) z' (2 ^ i * b - κ')) with hF
  have hFc : IsClosed F := o1.isClosed.union ((X.ry_closed la).union (X.ry_closed lb'))
  have hwF : w ∈ Fᶜ := fun h => disjoint_left.1 hdis hwD h
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hw _ hFc.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hwF)
  have s1 : Sec (Rb c) ((f c)^[i] (x j)) A B ⊆ connectedComponentIn Fᶜ w := by
    rw [connectedComponentIn_eq hv]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hv' fun u hu => ?_
    rintro (h | h | h)
    · exact disjoint_left.1 o5 h hu
    · exact disjoint_left.1 d1 hu h
    · exact disjoint_left.1 d2 hu h
  -- so the piece is the region between the two rays
  have hm : (A + B) / 2 ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have r1 := s1 (X.mem_sec h0 hAB hB1 hm one_pos)
  have r2 : Rb c ((A + B) / 2) 1 ∈ Rgn c T z z' (2 ^ i * a) (2 ^ i * b - κ') := R.ray_in ⟨by
      linarith [hm.1], by linarith [hm.2]⟩ one_pos
  have e : connectedComponentIn Fᶜ w = Rgn c T z z' (2 ^ i * a) (2 ^ i * b - κ') := by
    rw [connectedComponentIn_eq r1]; exact (connectedComponentIn_eq r2).symm
  have s2 : D ⊆ Rgn c T z z' (2 ^ i * a) (2 ^ i * b - κ') := e ▸ hD.subset_connectedComponentIn
      hwD fun u hu h => disjoint_left.1 hdis hu h
  exact s2.trans (sub_sec isPreconnected_connectedComponentIn r2 (X.mem_sec h0' (by linarith)
      (by linarith) ⟨by linarith [hm.1], by linarith [hm.2]⟩ one_pos)
    (R.rys h1' (arc_no (by linarith) (by linarith))) (R.rys h2' (arc_no' (by linarith)
        (by linarith))))

/-! ## 4. Islands (D4) -/

/--
a connected subset of the filled set that meets a petal, and of which no point is mapped to the
orbit of the root point, is in the strip of the petal
-/
lemma in_strip {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K)
    {A : Set ℂ} (hA : IsPreconnected A) (hAf : A ⊆ fill c)
    (ho : ∀ w ∈ A, ∀ k j, (f c)^[k] w ≠ (f c)^[j] y) {i : ℕ}
    (h : (A ∩ (f c)^[i] '' K).Nonempty) : A ⊆ Sp c n t t' y y' i :=
  by
  have X := L.dyn
  have hy' : (f c)^[n] ((f c)^[i] y') = (f c)^[i] y := by
    rw [iter_add, Nat.add_comm, ← iter_add, L.map']
  have key :
    ∀ {p : ℂ} {θ : ℝ} {k j : ℕ}, (f c)^[k] p = (f c)^[j] y → Disjoint A (ry (Rb c) p θ) :=
    fun {p θ k j} e =>
    disjoint_left.2 fun w hw hw' =>
      by
      rcases hw' with rfl | ⟨v, hv, rfl⟩
      · exact ho _ hw k j e
      · exact X.esc _ _ hv (hAf hw)
  refine L.strip_sub hA ?_ (key (k := 0) rfl) (key (k := 0) rfl) (key hy') (key hy')
  obtain ⟨_, hw, u, hu, rfl⟩ := h
  refine ⟨_, hw, u, TnI.sec'_of L.A (K_clos L hu) (L.I.sub hu) ?_ ?_, rfl⟩
  · rintro rfl; exact ho _ hw 0 i rfl
  · rintro rfl; exact ho _ hw n i hy'

/-- **such a set is in the petal** -/
theorem in_petal {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K)
    {A : Set ℂ} (hA : IsPreconnected A) (hAf : A ⊆ fill c)
    (ho : ∀ w ∈ A, ∀ k j, (f c)^[k] w ≠ (f c)^[j] y) {i : ℕ} (hi : i < n)
    (h : (A ∩ (f c)^[i] '' K).Nonempty) : A ⊆ (f c)^[i] '' K := fun w hw =>
  by
  have X := L.dyn
  obtain ⟨u, hu, rfl⟩ := in_strip L hA hAf ho h hw
  obtain ⟨_, hz, z, hzK, rfl⟩ := h
  refine ⟨u, ?_, rfl⟩
  rw [L.kf]
  refine ⟨Gr.fill_iter i (hAf hw), fun k => ?_⟩
  rcases k with _ | k
  · exact subset_closure hu
  have e : ∀ v, ((f c)^[n])^[k + 1] v = (f c)^[n - i + n * k] ((f c)^[i] v) := fun v => by
    rw [← Function.iterate_mul, iter_add]; congr 1; rw [Nat.mul_succ]; omega
  have hzz : ((f c)^[n])^[k + 1] z ∈ K := L.I.maps.iterate (k + 1) hzK
  have h1 :=
    in_strip L (A := (f c)^[n - i + n * k] '' A) (i := 0)
      (hA.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact X.mem_iter (hAf hv) _)
      (by rintro _ ⟨v, hv, rfl⟩ k' j'; rw [iter_add]; exact ho v hv _ _)
      ⟨_, mem_image_of_mem _ hz, _, hzz, e z⟩
  rw [e]
  obtain ⟨u', hu', e'⟩ := h1 (mem_image_of_mem _ hw)
  exact subset_closure (e' ▸ hu')

/-- **no point of a petal of a deeper level is mapped to the orbit of the root point** -/
lemma deep_off {c y y' v v' : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}
    (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m) {w : ℂ} {r : ℕ}
    (hw : w ∈ (f c)^[r] '' K₂) (k j : ℕ) : (f c)^[k] w ≠ (f c)^[j] y := fun e =>
  by
  obtain ⟨u, hu, rfl⟩ := hw
  have hm := L₂.hn
  have h1 : (f c)^[m * (k + r)] u ∈ K₂ := K_mul L₂ hu _
  have h2 : (f c)^[m * (k + r)] u = (f c)^[m * (k + r) - (k + r) + j] y := by
    rw [← iter_add, ← e, iter_add, iter_add, Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hm)]
  exact L.orb_not _ (h2 ▸ L.sub ((L.K_sub L₂ h).2 h1))

theorem island : Island c N n t t' y y' K x := fun S hN C i hi j m _ z hz w hw => by
  have H := cx_of S hN C
  have hc := H.hc
  have X := dynM hc
  have L' := S.lv (N + 2) (by omega) le_rfl
  have l1 : n (N + 1) < n (N + 2) := S.mono (by omega) le_rfl
  have hcoi := (Pseudo.f_iter_diff c i).continuous
  obtain ⟨Φ, b, ε, N₀, X₀⟩ := H.ctx
  have hinj := X₀.inj_i hi
  set F := (f c)^[m] ⁻¹' PBw.Lit c (n (N + 2)) with hF
  set I := connectedComponentIn F z with hI
  have hIc : IsPreconnected I := isPreconnected_connectedComponentIn
  have hzF : z ∈ F := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
  have hzI : z ∈ I := mem_connectedComponentIn hzF
  -- the island is in petals of the level `N+2` at the time `m`
  have hlit : ∀ u ∈ PBw.Lit c (n (N + 2)), ∃ r, u ∈ (f c)^[r] '' K (N + 2) := fun u hu => by
    obtain ⟨r, -, hu⟩ := mem_iUnion₂.1 hu
    rw [L'.kn, ← image_comp, ← Function.iterate_add] at hu
    exact ⟨_, hu⟩
  have hIf : I ⊆ fill c := fun u hu => by
    obtain ⟨r, q, hq, e⟩ := hlit _ (connectedComponentIn_subset F z hu)
    exact Gr.fill_iter m (e ▸ X.mem_iter (L'.I.sub hq) r)
  have off : ∀ {y₁ y₁' : ℂ} {n₁ : ℕ} {s s' : ℝ} {K₁ : Set ℂ}, Lv c n₁ s s' y₁ y₁' K₁ → n₁ < n (N +
      2) → ∀ u ∈ I, ∀ k r, (f c)^[k] u ≠ (f c)^[r] y₁ := fun {y₁ y₁' n₁ s s' K₁} L₁ h₁ u hu k r e
      => by
    obtain ⟨r', hr⟩ := hlit _ (connectedComponentIn_subset F z hu)
    refine deep_off L₁ L' h₁ hr k (m + r) ?_
    rw [iter_add, Nat.add_comm, ← iter_add, e, iter_add]
  -- so it is in the petal of the level `N`
  rw [ob_eq H] at hz ⊢
  obtain ⟨z₀, hz₀, ez⟩ := hz
  have hz₀S := H.B_sub j hz₀.1
  obtain ⟨-, -, -, g4, -⟩ := H.obs L' (H.L₂.K_sub L' l1).1 j
  have i1 : I ⊆ (f c)^[i] '' K N := in_petal H.L hIc hIf (off H.L (H.h.trans l1)) hi ⟨z, hzI, z₀,
      g4 hz₀, ez⟩
  -- its lift to the strip 0
  have hcl : K N ⊆ closure (Sec' (Rb c) (n N) (y N) (y' N) (t N) (t' N)) := fun u hu => K_clos H.L
      hu
  have hFc : IsClosed F := by
    refine IsClosed.preimage (Pseudo.f_iter_diff c m).continuous ?_
    refine (Finset.finite_toSet (Finset.range (n (N + 2)))).isClosed_biUnion fun r _ => ?_
    rw [L'.kn]
    exact (((K_cpt L').image (Pseudo.f_iter_diff c _).continuous).image (Pseudo.f_iter_diff c
        _).continuous).isClosed
  have hIcl : IsClosed I := isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure
      hzI) (hFc.closure_subset_iff.2 (connectedComponentIn_subset _ _)))
  set A := K N ∩ (f c)^[i] ⁻¹' I with hA
  have eA : (f c)^[i] '' A = I := by
    refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hu.2) fun u hu => ?_
    obtain ⟨u', hu', rfl⟩ := i1 hu
    exact ⟨u', ⟨hu', hu⟩, rfl⟩
  have hAc : IsPreconnected A := (conn_of_image ((K_cpt H.L).inter_right (hIcl.preimage hcoi))
      hcoi.continuousOn (hinj.mono (inter_subset_left.trans hcl)) (by rw [eA]; exact ⟨⟨z, hzI⟩,
      hIc⟩)).isPreconnected
  have hzA : z₀ ∈ A := ⟨g4 hz₀, show (f c)^[i] z₀ ∈ I by rw [ez]; exact hzI⟩
  -- it does not meet the rays at the places
  have key : ∀ {θ : ℝ} (r : ℕ), Disjoint A (ry (Rb c) (x r) θ) := fun {θ} r => disjoint_left.2 fun
      u hu hu' => by
    have hf : u ∈ fill c := H.L.I.sub hu.1
    obtain rfl := X.mem_K_ry hf hu'
    refine off H.L₂ l1 _ hu.2 (n N * r) i ?_
    rw [iter_add, Nat.add_comm, ← iter_add, H.pw_x]
  have hz₀R : z₀ ∉ RJ c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x j := by
    rintro ((h | h) | (h | h))
    · exact disjoint_left.1 (key _) hzA h
    · exact disjoint_left.1 (key _) hzA h
    · exact disjoint_left.1 (key _) hzA h
    · exact disjoint_left.1 (key _) hzA h
  have i2 : A ⊆ Bn c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x j := fun u hu => by
    refine ⟨subset_closure (sub_sec hAc hzA (H.B_off hz₀.1 hz₀R) (key _) (key _) hu),
        fun h => hz₀.1.2 ?_⟩
    exact sub_sec hAc hu h (key _) (key _) hzA
  -- the image is in the petal of the level `N+1`
  have i3 : (f c)^[(j + 1) * n N] '' I ⊆ (f c)^[i] '' K (N + 1) := by
    refine in_petal H.L₂ (hIc.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn)
        (by rintro _ ⟨u, hu, rfl⟩; exact X.mem_iter (hIf hu) _) ?_ (hi.trans H.h) ⟨_,
        mem_image_of_mem _ hzI, (f c)^[(j + 1) * n N] z₀, (H.L₂.K_sub L' l1).1 hz₀.2, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ k r; rw [iter_add]; exact off H.L₂ l1 u hu _ _
    · rw [← ez, iter_add, iter_add, Nat.add_comm]
  obtain ⟨u, hu, rfl⟩ := i1 hw
  have huA : u ∈ A := ⟨hu, hw⟩
  refine ⟨u, ⟨i2 huA, ?_⟩, rfl⟩
  obtain ⟨u', hu', e⟩ := i3 (mem_image_of_mem _ hw)
  rw [iter_add, Nat.add_comm, ← iter_add] at e
  have h7 : (f c)^[(j + 1) * n N] u ∈ K N := by rw [Nat.mul_comm]; exact K_mul H.L hu _
  have := hinj (hcl (H.K₂K hu')) (hcl h7) e
  exact mem_preimage.2 (this ▸ hu')
end levels

end MLC.Wv
