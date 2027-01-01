/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgF
public import LeanPool.MandelbrotLocalConnectivity.CkA

/-! # Nested satellite levels, VII: chains exist; bushes; the same copies

* `Lv.K_sub`: the little filled Julia set of an inner level is in the strip `0` of the outer one,
  and in its little filled Julia set; `Nst.petal_sub`: `f^i(Kn c (n k)) ⊆ f^{i % n j}(Kn c (n j))`
  for `j ≤ k`;
* `exists_chain`: **an infinitely renormalizable parameter whose copies are all satellite copies
  has a `Nc.Chain` of every length**, with `renPeriods c = {n 1 < n 2 < …}`; so the hypotheses of
  `nestEx` are satisfied;
* `flower_comp`: the components of the union of all petals are the flowers; `bush_comp`: the same
  for `⋃_{i<m} f^i(Kn c m)`;
* `same_symm`, `same_periods`, `same_satFrom`: parameters in the same small copies. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain Cen Pt fl NestP)

/-! ## 1. Nested little sets -/

/-- an inner little set is in the strip `0` and in the outer little set -/
theorem Lv.K_sub {c y y' v v' : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} (L : Lv c n t t' y y'
    K) (L₂ : Lv c m s s' v v' K₂) (h : n < m) : K₂ ⊆ K ∧ K₂ ⊆ Sec' (Rb c) n y y' t t' := by
  have X := L.dyn
  obtain ⟨q, hq⟩ := (L.isDeep L₂ h).dvd
  have hn := L.hn
  have hm := L₂.hn
  have hy : y ∉ K₂ := fun h1 => by
    have h2 := L₂.I.fix y t (by rw [hq]; exact LitRen.fix_mul L.A.C.per q) L.A.C.land h1
    exact L.orb_ne L₂ h 0 0 h2.symm
  -- no point of `K₂` is ever mapped to `y` by an iterate of `f^n`
  have hno : ∀ x ∈ K₂, ∀ j, (f c)^[n * j] x ≠ y := fun x hx j e => by
    have h1 : (f c)^[m * j] x ∈ K₂ := by rw [Function.iterate_mul]; exact (L₂.I.maps.iterate _) hx
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    rw [hq, show n * (a + 1) * j = n * (a * j) + n * j by ring, ← iter_add, e, L.fix_mul] at h1
    exact hy h1
  have key : ∀ j, (f c)^[n * j] '' K₂ ⊆ Sec' (Rb c) n y y' t t' := fun j => by
    have hK : ∀ z ∈ (f c)^[n * j] '' K₂, z ∈ fill c ∧ z ≠ y ∧ z ≠ y' := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨X.mem_iter (L₂.I.sub hx) _, hno x hx j, fun e => hno x hx (j + 1) ?_⟩
      rw [show n * (j + 1) = n + n * j by ring, ← iter_add, e, L.map']
    have hd : ∀ {p : ℂ} {θ : ℝ}, (p = y ∨ p = y') → Disjoint ((f c)^[n * j] '' K₂) (ry (Rb c) p θ)
        := fun {p θ} hp => disjoint_left.2 fun z hz h1 => by
      have h2 := X.mem_K_ry (hK z hz).1 h1
      rcases hp with rfl | rfl
      exacts [(hK z hz).2.1 h2, (hK z hz).2.2 h2]
    have h1 := L.strip_sub (i := 0) (L₂.I.conn.image _ (Pseudo.f_iter_diff c (n *
        j)).continuous.continuousOn) ⟨(f c)^[n * j] v, mem_image_of_mem _ L₂.I.ymem,
        by have := L.in_strip L₂ h (n * j); rwa [Nat.mul_mod_right] at this⟩
      (hd (Or.inl rfl)) (hd (Or.inl rfl)) (hd (Or.inr rfl)) (hd (Or.inr rfl))
    rwa [Sp, Function.iterate_zero, image_id] at h1
  refine ⟨fun z hz => ?_, by simpa using key 0⟩
  rw [L.kf]
  refine ⟨L₂.I.sub hz, fun j => subset_closure (key j ?_)⟩
  rw [← Function.iterate_mul]
  exact mem_image_of_mem _ hz

lemma image_mod {c : ℂ} {n : ℕ} {A : Set ℂ} (h : (f c)^[n] '' A = A) (i : ℕ) :
    (f c)^[i] '' A = (f c)^[i % n] '' A :=
  by
  have h1 : ∀ q, (f c)^[n * q] '' A = A := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add, image_comp, h, ih]
  conv_lhs => rw [← Nat.mod_add_div i n, Function.iterate_add, image_comp, h1]

/-- **the petals of the levels are nested** -/
theorem petal_sub {c y y' v v' : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}
    (L : Lv c n t t' y y' K) (T : Pet c n y K) (L₂ : Lv c m s s' v v' K₂) (h : n < m)
    (i : ℕ) : (f c)^[i] '' Kn c m ⊆ (f c)^[i % n] '' Kn c n :=
  by
  obtain ⟨q, hq⟩ := (L.isDeep L₂ h).dvd
  have hn := L.hn
  have hq0 : 0 < q :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; have := L₂.hn; omega
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  have e : ∀ j, (f c)^[j] '' K = (f c)^[(j + 1) % n] '' Kn c n := fun j => by
    rw [← T.succ, image_mod T.cyc]
  rw [L₂.kn, ← image_comp, ← Function.iterate_add]
  refine (image_mono (L.K_sub L₂ h).1).trans ?_
  rw [e, show i + (m - 1) + 1 = i + n * (a + 1) by have := L₂.hn; omega,
    Nat.add_mul_mod_self_left]

/-! ## 2. Chains exist -/

local notation "𝕋" => Tn.TT Tn.dht

/-- **An infinitely renormalizable parameter of satellite type has chains of every length.**
-/
theorem exists_chain {c : M} (hi : (renPeriods c).Infinite) (hs : Wr.SatFrom 0 c) :
    ∃ (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
      StrictMono n ∧
        renPeriods c = range (fun k => n (k + 1)) ∧ ∀ N, 1 ≤ N → Chain c N n t t' ρ y :=
  by
  have S := Tn.sys Tn.dht
  have L := Ck.out.ren
  obtain ⟨l, hl⟩ := (Wr.infRen_of L hi).exists_itin
  have hQ : (𝕋).Quarter := ⟨fun i x => (Tn.co_card (S.po i) (S.mem i x)).2⟩
  have h :
    ∀ k,
      ∃ t t' r y,
        Po ((𝕋).lvlPeriod l (k + 1)) t t' r ∧
          (c : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' r ∧
            (c : ℂ) ≠ r ∧ Ld (Rb c) t y ∧ Ld (Rb c) t' y :=
    fun k => by
    obtain ⟨t, t', P, T, -⟩ := S.word Tn.dht ((𝕋).pre l k) (l k)
    have hp : (𝕋).pre l (k + 1) = (𝕋).pre l k ++ [l k] := by
      simp [TuningData.pre, List.range_succ]
    rw [← hp, ← Lit.lvl_eq] at P T
    have h1 : (c : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' ((𝕋).root ((𝕋).pre l (k + 1))) :=
      by rw [← T.img]; exact mem_image_of_mem _ (hl (k + 1))
    have h2 : (c : ℂ) ≠ (𝕋).root ((𝕋).pre l (k + 1)) := fun e =>
      TuningData.Itin.ne_root (𝕋) hl (k + 1) (Subtype.ext (e.trans T.root.symm))
    obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P h1 h2
    obtain ⟨U, D⟩ := Z.D
    exact ⟨t, t', _, y, P, h1, h2, D.crit.land, D.crit.land'⟩
  choose t t' ρ y h1 h2 h3 h4 h5 using h
  have hmono := Wr.lvl_mono l
  refine
    ⟨(𝕋).lvlPeriod l, fun k => t (k - 1), fun k => t' (k - 1), fun k => ρ (k - 1), fun k =>
      y (k - 1), hmono, Ck.periods_eq hl, fun N hN =>
      ⟨hN, by simp [TuningData.lvlPeriod], fun k _ => ⟨hmono (Nat.lt_succ_self k), ?_⟩,
        fun k _ => h1 k, fun k _ => ⟨h2 k, h3 k⟩, fun k _ =>
        hs _ _ _ _ (Nat.zero_le _) (h1 k) (h2 k), fun k _ => ⟨h4 k, h5 k⟩,
        fun k _ m s s' u a1 a2 P hc => ?_⟩⟩
  · rw [(𝕋).lvlPeriod_succ]; exact Dvd.intro _ rfl
  · obtain ⟨j, rfl, -, -⟩ := Wr.level_of S Tn.dht L hl P hc
    have b1 := hmono.lt_iff_lt.1 a1
    have b2 := hmono.lt_iff_lt.1 a2
    omega

/-- the same for the hypotheses of `Wr.DLFib`, with the bound for the relative periods -/
theorem exists_chain_feig {c : M} {b : ℕ} (hs : Wr.SatFrom 0 c)
    (hF : TuningData.FeigType (renPeriods c) b) :
    ∃ (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
      StrictMono n ∧
        renPeriods c = range (fun k => n (k + 1)) ∧
          (∀ k, n (k + 1) ≤ b * n k) ∧ ∀ N, 1 ≤ N → Chain c N n t t' ρ y :=
  by
  obtain ⟨n, t, t', ρ, y, h1, h2, h3⟩ := exists_chain (Ck.infinite_of hF) hs
  refine ⟨n, t, t', ρ, y, h1, h2, fun k => ?_, h3⟩
  have hk : n k ∈ insert 1 (renPeriods c) :=
    by
    rcases k with _ | k
    · exact Or.inl (h3 1 le_rfl).zero
    · exact Or.inr (h2 ▸ ⟨k, rfl⟩)
  obtain ⟨m', a1, a2, a3⟩ := hF _ hk
  rw [h2] at a1
  obtain ⟨j, rfl⟩ := a1
  exact (h1.monotone (Nat.succ_le_of_lt (h1.lt_iff_lt.1 a2))).trans a3

/-! ## 3. The flowers are the components -/

section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ}

/-- the flower `j` -/
def Flw (K : Pt p q → Set ℂ) (j : ZMod p) : Set ℂ := ⋃ i ∈ {i : Pt p q | fl i = j}, K i

lemma flw_conn (H : NestP c r p q K a θ) (j : ZMod p) : IsPreconnected (Flw K j) :=
  by
  refine
    isPreconnected_sUnion (a j) (K '' {i | fl i = j}) ?_ ?_ |> fun h => by
      rwa [sUnion_image] at h
  · rintro _ ⟨i, rfl, rfl⟩; exact H.mem i
  · rintro _ ⟨i, -, rfl⟩; exact (H.conn i).isPreconnected

lemma flw_cpt (H : NestP c r p q K a θ) (j : ZMod p) : IsCompact (Flw K j) :=
  (Set.toFinite _).isCompact_biUnion fun i _ => H.cpt i

/-- **the flowers are the components of the union of the petals** -/
theorem flower_comp (H : NestP c r p q K a θ) {i : Pt p q} {x : ℂ} (hx : x ∈ K i) :
    connectedComponentIn (⋃ i, K i) x = Flw K (fl i) :=
  by
  have hx' : x ∈ Flw K (fl i) := mem_biUnion (show i ∈ {i' | fl i' = fl i} from rfl) hx
  refine
    Subset.antisymm ?_
      ((flw_conn H _).subset_connectedComponentIn hx'
        (iUnion₂_subset fun i _ => subset_iUnion K i))
  have hC : IsPreconnected (connectedComponentIn (⋃ i, K i) x) :=
    isPreconnected_connectedComponentIn
  have h1 : IsClosed (⋃ k ∈ {i' : Pt p q | fl i' ≠ fl i}, K k) :=
    ((Set.toFinite {i' : Pt p q | fl i' ≠ fl i}).isCompact_biUnion fun i _ =>
        H.cpt i).isClosed
  have h2 : Disjoint (Flw K (fl i)) (⋃ k ∈ {i' : Pt p q | fl i' ≠ fl i}, K k) :=
    by
    simp only [Flw, disjoint_iUnion_left, disjoint_iUnion_right]
    intro j hj j' hj'
    have a1 : fl j' = fl i := hj'
    have a2 : fl j ≠ fl i := hj
    exact H.disj _ _ (by rw [a1]; exact a2.symm)
  have h3 :
    connectedComponentIn (⋃ i, K i) x ⊆
      Flw K (fl i) ∪ ⋃ k ∈ {i' : Pt p q | fl i' ≠ fl i}, K k :=
    fun z hz =>
    by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
    by_cases h : fl j = fl i
    · exact Or.inl (mem_biUnion (show j ∈ {i' | fl i' = fl i} from h) hj)
    · exact Or.inr (mem_biUnion (show j ∈ {i' | fl i' ≠ fl i} from h) hj)
  rcases
    isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _ (flw_cpt H (fl i)).isClosed h1 h3
      (by rw [h2.inter_eq, inter_empty]) with
    h | h
  · exact h
  · exact
      (disjoint_left.1 h2 hx' (h (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩)))).elim
end

/--
**the bushes**: for two consecutive periods `p`, `m` the component of `⋃_{i<m} f^i(Kn c m)` that
contains `f^i(Kn c m)` is the union of the sets `f^k(Kn c m)`, `k ≡ i mod p`
-/
theorem bush_comp {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : Chain c N n t t' ρ y) {i : ℕ} (hi : i < n N) {x : ℂ}
    (hx : x ∈ (f c)^[i] '' Kn c (n N)) :
    connectedComponentIn (⋃ k ∈ Finset.range (n N), (f c)^[k] '' Kn c (n N)) x =
      ⋃ k ∈ {k | k < n N ∧ k % n (N - 1) = i % n (N - 1)}, (f c)^[k] '' Kn c (n N) :=
  by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := C.pos; omega⟩
  obtain ⟨y', K, S⟩ := exists_nst C
  obtain ⟨q, hq⟩ := S.dvd M (by omega)
  have h1 := S.n_pos (k := M) (by omega)
  have h2 := S.n_pos (k := M + 1) le_rfl
  have : NeZero (n M) := ⟨h1.ne'⟩
  have : NeZero q := ⟨fun h => by rw [h, mul_zero] at hq; omega⟩
  have hm : q * n M = n (M + 1) := by rw [hq, mul_comm]
  obtain ⟨θ, H⟩ := nestEx c _ n t t' ρ y C (n M) q rfl hm
  have hv : ∀ k < n (M + 1), ((k : ℕ) : Pt (n M) q).val = k := fun k hk => by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (hm ▸ hk)
  have hKn : Kn c (q * n M) = Kn c (n (M + 1)) := congrArg _ hm
  have e1 :
    (⋃ k ∈ Finset.range (n (M + 1)), (f c)^[k] '' Kn c (n (M + 1))) =
      ⋃ i : Pt (n M) q, (f c)^[i.val] '' Kn c (q * n M) :=
    by
    rw [hKn]; ext z; simp only [mem_iUnion, Finset.mem_range, exists_prop]; constructor
    · rintro ⟨k, hk, hz⟩; exact ⟨(k : ZMod _), by rwa [hv k hk]⟩
    · rintro ⟨i, hz⟩; exact ⟨i.val, hm ▸ ZMod.val_lt i, hz⟩
  have hx' : x ∈ (f c)^[((i : ℕ) : Pt (n M) q).val] '' Kn c (q * n M) := by
    rwa [hv i hi, hKn]
  rw [e1, flower_comp H.toNestP hx', Nat.add_sub_cancel]
  unfold Flw
  rw [hKn]; ext z; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]; constructor
  · rintro ⟨k, hk, hz⟩
    refine ⟨k.val, ⟨hm ▸ ZMod.val_lt k, ?_⟩, hz⟩
    rw [fl_val, fl_natCast, ZMod.natCast_eq_natCast_iff'] at hk; exact hk
  · rintro ⟨k, ⟨hk, hk'⟩, hz⟩
    refine ⟨(k : ZMod _), ?_, by rwa [hv k hk]⟩
    rw [fl_natCast, fl_natCast, ZMod.natCast_eq_natCast_iff']; exact hk'

/-! ## 4. The same small copies -/

/-- **`SameCopies` is symmetric** for infinitely renormalizable parameters -/
theorem same_symm {c c' : M} (hi : (renPeriods c).Infinite) (h : Wr.SameCopies c c') :
    Wr.SameCopies c' c := by
  have S := Tn.sys Tn.dht
  obtain ⟨l, hl⟩ := (Wr.infRen_of Ck.out.ren hi).exists_itin
  exact
    (Wr.sameCopies_iff S Tn.dht Ck.out.ren
          ((Wr.sameCopies_iff S Tn.dht Ck.out.ren hl).1 h)).2
      hl

theorem same_periods {c c' : M} (hi : (renPeriods c).Infinite) (h : Wr.SameCopies c c') :
    renPeriods c' = renPeriods c :=
  by
  obtain ⟨l, hl⟩ := (Wr.infRen_of Ck.out.ren hi).exists_itin
  rw [Ck.periods_eq hl,
    Ck.periods_eq ((Wr.sameCopies_iff (Tn.sys Tn.dht) Tn.dht Ck.out.ren hl).1 h)]

theorem same_satFrom {c c' : M} {N : ℕ} (hi : (renPeriods c).Infinite)
    (h : Wr.SameCopies c c') (hs : Wr.SatFrom N c) : Wr.SatFrom N c' :=
  fun n t t' r hn P hc => hs n t t' r hn P (same_symm hi h _ _ _ _ P hc)

theorem same_feig {c c' : M} {b : ℕ} (h : Wr.SameCopies c c')
    (hF : TuningData.FeigType (renPeriods c) b) : TuningData.FeigType (renPeriods c') b :=
  by rw [same_periods (Ck.infinite_of hF) h]; exact hF

theorem same_trans {c c' c'' : M} (h : Wr.SameCopies c c') (h' : Wr.SameCopies c' c'') :
    Wr.SameCopies c c'' := fun n t t' r P hc => h' n t t' r P (h n t t' r P hc)

end MLC.Rg
